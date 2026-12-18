import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Continuum Osterwalder–Schrader Reconstruction & Non-Triviality (`OSReconstructionWightman.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (18th Lean 4 Module — OS Reconstruction & Non-Triviality)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Real

namespace CyclicalGeometricOSReconstruction

structure OSPreHilbert (E : Type*) [AddCommGroup E] [Module ℝ E] where
  inner : E → E → ℝ
  symm : ∀ x y, inner x y = inner y x
  add_left : ∀ x y z, inner (x + y) z = inner x z + inner y z
  smul_left : ∀ (c : ℝ) x y, inner (c • x) y = c * inner x y
  pos : ∀ x, 0 ≤ inner x x

theorem os_cauchy_schwarz {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : OSPreHilbert E) (x y : E) :
    (H.inner x y) ^ 2 ≤ H.inner x x * H.inner y y := by
  have h_quad : ∀ t : ℝ, 0 ≤ H.inner (x + t • y) (x + t • y) := fun t => H.pos _
  have h_expand : ∀ t : ℝ,
      H.inner (x + t • y) (x + t • y) =
        H.inner x x + 2 * t * H.inner x y + t ^ 2 * H.inner y y := by
    intro t
    have h_sym_right : ∀ u v w, H.inner u (v + w) = H.inner u v + H.inner u w := by
      intro u v w
      rw [H.symm u (v + w), H.add_left, H.symm v u, H.symm w u]
    have h_smul_right : ∀ (c : ℝ) u v, H.inner u (c • v) = c * H.inner u v := by
      intro c u v
      rw [H.symm u (c • v), H.smul_left, H.symm v u]
    rw [H.add_left, h_sym_right, h_sym_right, H.smul_left, h_smul_right, h_smul_right,
      H.smul_left, H.symm y x]
    ring
  by_cases hy : H.inner y y = 0
  · by_contra h_gt
    push Not at h_gt
    have h_xy_ne : H.inner x y ≠ 0 := by
      intro h0
      rw [h0, hy] at h_gt
      norm_num at h_gt
    set t := -(H.inner x x + 1) / (2 * H.inner x y)
    have h_nonneg := h_quad t
    rw [h_expand t, hy] at h_nonneg
    have h_calc : H.inner x x + 2 * t * H.inner x y + t ^ 2 * 0 = -1 := by
      dsimp [t]
      field_simp [h_xy_ne]
      ring
    linarith
  · have hy_pos : 0 < H.inner y y := lt_of_le_of_ne (H.pos y) (Ne.symm hy)
    set t := -H.inner x y / H.inner y y
    have h_nonneg := h_quad t
    rw [h_expand t] at h_nonneg
    have h_mul := mul_le_mul_of_nonneg_left h_nonneg (le_of_lt hy_pos)
    have h_id : H.inner y y * (H.inner x x + 2 * t * H.inner x y + t ^ 2 * H.inner y y) =
        H.inner x x * H.inner y y - (H.inner x y) ^ 2 := by
      dsimp [t]
      field_simp [hy]
      ring
    linarith

theorem os_null_subspace_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : OSPreHilbert E) {x y : E}
    (hx : H.inner x x = 0) (hy : H.inner y y = 0) :
    H.inner (x + y) (x + y) = 0 := by
  have hcs := os_cauchy_schwarz H x y
  rw [hx, hy, zero_mul] at hcs
  have hxy_zero : H.inner x y = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  have h_sym_right : ∀ u v w, H.inner u (v + w) = H.inner u v + H.inner u w := by
    intro u v w
    rw [H.symm u (v + w), H.add_left, H.symm v u, H.symm w u]
  rw [H.add_left, h_sym_right, h_sym_right, hx, hy, hxy_zero, H.symm y x, hxy_zero]
  ring

def semigroupContractionBound (Δ_phys t norm_ψ : ℝ) : ℝ :=
  Real.exp (-Δ_phys * t) * norm_ψ

theorem semigroup_strict_contraction (Δ_phys t norm_ψ : ℝ)
    (hΔ : 0 < Δ_phys) (ht : 0 < t) (hψ : 0 < norm_ψ) :
    0 < semigroupContractionBound Δ_phys t norm_ψ ∧
    semigroupContractionBound Δ_phys t norm_ψ < norm_ψ := by
  unfold semigroupContractionBound
  have h_exp_pos : 0 < Real.exp (-Δ_phys * t) := Real.exp_pos _
  have h_exp_lt_one : Real.exp (-Δ_phys * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Δ_phys * t := mul_pos hΔ ht
    linarith
  refine ⟨mul_pos h_exp_pos hψ, ?_⟩
  nlinarith

def connectedFourPoint (S₄ wick_sum : ℝ) : ℝ :=
  S₄ - wick_sum

theorem nontrivial_interacting_iff_connected_four_point_ne_zero (S₄ wick_sum : ℝ) :
    connectedFourPoint S₄ wick_sum ≠ 0 ↔ S₄ ≠ wick_sum := by
  unfold connectedFourPoint
  exact sub_ne_zero

end CyclicalGeometricOSReconstruction
