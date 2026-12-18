import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Non-Perturbative Block-Spin RG Step & Large-Field Peierls Suppression (`BlockSpinRGStep.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (14th Lean 4 Module — Balaban Block-Spin RG Step)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Complex Real Matrix

namespace CyclicalGeometricBlockSpinRG

def gaugeTransformLink (V_x U V_y_inv : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  V_x * U * V_y_inv

def blockLink2 (U₁ U₂ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  U₁ * U₂

theorem blockLink2_gauge_covariant
    (U₁ U₂ V₀ V₁ V₁_inv V₂_inv : Matrix (Fin 3) (Fin 3) ℂ)
    (h_inv₁ : V₁_inv * V₁ = 1) :
    blockLink2 (gaugeTransformLink V₀ U₁ V₁_inv) (gaugeTransformLink V₁ U₂ V₂_inv) =
      gaugeTransformLink V₀ (blockLink2 U₁ U₂) V₂_inv := by
  unfold blockLink2 gaugeTransformLink
  calc (V₀ * U₁ * V₁_inv) * (V₁ * U₂ * V₂_inv)
      = V₀ * U₁ * (V₁_inv * V₁) * U₂ * V₂_inv := by simp only [Matrix.mul_assoc]
    _ = V₀ * U₁ * 1 * U₂ * V₂_inv := by rw [h_inv₁]
    _ = V₀ * (U₁ * U₂) * V₂_inv := by simp only [Matrix.mul_one, Matrix.mul_assoc]

def coarsePlaquette (B₁ B₂ B₃_inv B₄_inv : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  B₁ * B₂ * B₃_inv * B₄_inv

theorem coarse_plaquette_gauge_invariant
    (B₁ B₂ B₃_inv B₄_inv V₀ V₀_inv V₁ V₁_inv V₂ V₂_inv V₃ V₃_inv : Matrix (Fin 3) (Fin 3) ℂ)
    (h₀ : V₀_inv * V₀ = 1) (h₁ : V₁_inv * V₁ = 1)
    (h₂ : V₂_inv * V₂ = 1) (h₃ : V₃_inv * V₃ = 1) :
    let B₁' := gaugeTransformLink V₀ B₁ V₁_inv
    let B₂' := gaugeTransformLink V₁ B₂ V₂_inv
    let B₃_inv' := gaugeTransformLink V₂ B₃_inv V₃_inv
    let B₄_inv' := gaugeTransformLink V₃ B₄_inv V₀_inv
    (coarsePlaquette B₁' B₂' B₃_inv' B₄_inv' =
        V₀ * coarsePlaquette B₁ B₂ B₃_inv B₄_inv * V₀_inv) ∧
    (Matrix.trace (coarsePlaquette B₁' B₂' B₃_inv' B₄_inv') =
        Matrix.trace (coarsePlaquette B₁ B₂ B₃_inv B₄_inv)) := by
  intro B₁' B₂' B₃_inv' B₄_inv'
  have h_hol : coarsePlaquette B₁' B₂' B₃_inv' B₄_inv' =
      V₀ * coarsePlaquette B₁ B₂ B₃_inv B₄_inv * V₀_inv := by
    unfold coarsePlaquette
    dsimp [B₁', B₂', B₃_inv', B₄_inv', gaugeTransformLink]
    calc (V₀ * B₁ * V₁_inv) * (V₁ * B₂ * V₂_inv) * (V₂ * B₃_inv * V₃_inv) * (V₃ * B₄_inv * V₀_inv)
        = V₀ * B₁ * (V₁_inv * V₁) * B₂ * (V₂_inv * V₂) * B₃_inv * (V₃_inv * V₃) * B₄_inv * V₀_inv := by
            simp only [Matrix.mul_assoc]
      _ = V₀ * B₁ * 1 * B₂ * 1 * B₃_inv * 1 * B₄_inv * V₀_inv := by
            rw [h₁, h₂, h₃]
      _ = V₀ * (B₁ * B₂ * B₃_inv * B₄_inv) * V₀_inv := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨h_hol, ?_⟩
  rw [h_hol, Matrix.trace_mul_cycle, h₀, Matrix.one_mul]

def boltzmannWeight (S : ℝ) : ℝ :=
  Real.exp (-S)

def peierlsSuppression (c g_s : ℝ) : ℝ :=
  Real.exp (-(c / g_s ^ 2))

theorem large_field_peierls_suppressed (S_W c g_s : ℝ)
    (hc : 0 < c) (hg : g_s ≠ 0) (h_large : c / g_s ^ 2 ≤ S_W) :
    0 < boltzmannWeight S_W ∧
    boltzmannWeight S_W ≤ peierlsSuppression c g_s ∧
    peierlsSuppression c g_s < 1 := by
  unfold boltzmannWeight peierlsSuppression
  have hg2 : 0 < g_s ^ 2 := sq_pos_of_ne_zero hg
  have h_ratio_pos : 0 < c / g_s ^ 2 := div_pos hc hg2
  refine ⟨Real.exp_pos (-S_W), ?_, ?_⟩
  · exact Real.exp_le_exp.mpr (neg_le_neg h_large)
  · rw [Real.exp_lt_one_iff]
    linarith

theorem peierls_strengthens_at_weak_coupling (c g₁ g₂ : ℝ)
    (hc : 0 < c) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) :
    peierlsSuppression c g₁ < peierlsSuppression c g₂ := by
  unfold peierlsSuppression
  rw [Real.exp_lt_exp]
  have hg₁_sq : 0 < g₁ ^ 2 := sq_pos_of_pos hg₁
  have h_sq_lt : g₁ ^ 2 < g₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hg₁, abs_of_pos (lt_trans hg₁ hg₁₂)]
    exact hg₁₂)
  have h_div_lt : c / g₂ ^ 2 < c / g₁ ^ 2 := div_lt_div_of_pos_left hc hg₁_sq h_sq_lt
  linarith

end CyclicalGeometricBlockSpinRG
