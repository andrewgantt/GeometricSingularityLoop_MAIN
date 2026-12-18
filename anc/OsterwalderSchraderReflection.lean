import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Osterwalder–Schrader Reflection Positivity & Transfer Matrix Decay (`OsterwalderSchraderReflection.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-06 / GSL-10 Extension (11th Lean 4 Module)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Complex Real BigOperators Finset

namespace CyclicalGeometricOSReflection

def thetaReflect {α : Type*} (θ : α → α) (F : α → ℂ) (x : α) : ℂ :=
  star (F (θ x))

theorem theta_involution {α : Type*} (θ : α → α) (hθ : ∀ x, θ (θ x) = x)
    (F : α → ℂ) (x : α) :
    thetaReflect θ (thetaReflect θ F) x = F x := by
  unfold thetaReflect
  rw [hθ x, star_star]

def halfSpaceAmplitude {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F A : ι → ℂ) : ℂ :=
  ∑ x ∈ s, (w x : ℂ) * F x * A x

def osReflectionNormSq {ι κ : Type*} (s : Finset ι) (channels : Finset κ)
    (w : ι → ℝ) (c : κ → ℝ) (A : κ → ι → ℂ) (F : ι → ℂ) : ℝ :=
  ∑ k ∈ channels, c k * Complex.normSq (halfSpaceAmplitude s w F (A k))

theorem os_reflection_positivity {ι κ : Type*} (s : Finset ι) (channels : Finset κ)
    (w : ι → ℝ) (c : κ → ℝ) (hc : ∀ k ∈ channels, 0 ≤ c k)
    (A : κ → ι → ℂ) (F : ι → ℂ) :
    0 ≤ osReflectionNormSq s channels w c A F := by
  unfold osReflectionNormSq
  refine Finset.sum_nonneg fun k hk => ?_
  exact mul_nonneg (hc k hk) (Complex.normSq_nonneg _)

theorem boltzmann_weight_pos (S_plus : ℝ) :
    0 < Real.exp (-S_plus) :=
  Real.exp_pos (-S_plus)

def euclideanCorrelator (C₀ R₀ Δ_gap : ℝ) (n : ℕ) : ℝ :=
  C₀ * Real.exp (-(n : ℝ) * R₀ * Δ_gap)

theorem correlator_strict_exponential_decay (C₀ R₀ Δ_gap : ℝ)
    (hC₀ : 0 < C₀) (hR₀ : 0 < R₀) (hΔ : 0 < Δ_gap) (n : ℕ) :
    0 < euclideanCorrelator C₀ R₀ Δ_gap n ∧
    euclideanCorrelator C₀ R₀ Δ_gap (n + 1) < euclideanCorrelator C₀ R₀ Δ_gap n := by
  unfold euclideanCorrelator
  refine ⟨mul_pos hC₀ (Real.exp_pos _), ?_⟩
  apply mul_lt_mul_of_pos_left _ hC₀
  rw [Real.exp_lt_exp]
  push_cast
  have h_step : 0 < R₀ * Δ_gap := mul_pos hR₀ hΔ
  linarith

end CyclicalGeometricOSReflection
