import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Z₃ Center-Vortex Plaquette Phase Bound & Center-Disordered Cancellation (`CenterVortexZ3PlaquetteBound.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (24th Lean 4 Module — Z₃ Center-Vortex Plaquette Bound)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Complex Real

namespace CyclicalGeometricCenterVortex

def omegaZ3 : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omegaZ3_sq : omegaZ3 ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omegaZ3, sq]
    linarith
  · simp [omegaZ3, sq]
    ring

theorem z3_phase_neutrality_and_cube :
    1 + omegaZ3 + omegaZ3 ^ 2 = 0 ∧
    omegaZ3 ^ 3 = 1 := by
  rw [omegaZ3_sq]
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · simp [omegaZ3]; norm_num
    · simp [omegaZ3]
  · have h_cube : omegaZ3 ^ 3 = omegaZ3 ^ 2 * omegaZ3 := by ring
    rw [h_cube, omegaZ3_sq]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp [omegaZ3]
      linarith
    · simp [omegaZ3]
      ring

def centerPlaquetteAction (β : ℝ) (z : ℂ) : ℝ :=
  β * (1 - z.re)

theorem center_vortex_action_barrier (β : ℝ) (hβ : 0 < β) :
    centerPlaquetteAction β 1 = 0 ∧
    centerPlaquetteAction β omegaZ3 = (3 / 2) * β ∧
    centerPlaquetteAction β (omegaZ3 ^ 2) = (3 / 2) * β ∧
    0 < centerPlaquetteAction β omegaZ3 := by
  unfold centerPlaquetteAction
  rw [omegaZ3_sq]
  have h1 : β * (1 - (1 : ℂ).re) = 0 := by simp
  have hw : β * (1 - omegaZ3.re) = (3 / 2) * β := by
    simp [omegaZ3]
    ring
  have hw2 : β * (1 - (⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ : ℂ).re) = (3 / 2) * β := by
    simp
    ring
  refine ⟨h1, hw, hw2, ?_⟩
  rw [hw]
  positivity

theorem z3_center_disordered_cancellation (trU : ℂ) :
    (trU + omegaZ3 * trU + omegaZ3 ^ 2 * trU) / 3 = 0 ∧
    (1 : ℂ) ^ 3 = 1 ∧
    omegaZ3 ^ 3 = 1 ∧
    (omegaZ3 ^ 2) ^ 3 = 1 := by
  have h_neut := z3_phase_neutrality_and_cube.1
  have h_cube := z3_phase_neutrality_and_cube.2
  refine ⟨?_, by norm_num, h_cube, ?_⟩
  · have h_fac : trU + omegaZ3 * trU + omegaZ3 ^ 2 * trU = (1 + omegaZ3 + omegaZ3 ^ 2) * trU := by
      ring
    rw [h_fac, h_neut, zero_mul, zero_div]
  · have h_pow6 : (omegaZ3 ^ 2) ^ 3 = (omegaZ3 ^ 3) ^ 2 := by ring
    rw [h_pow6, h_cube]
    norm_num

end CyclicalGeometricCenterVortex
