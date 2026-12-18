import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite-Volume Lattice SU(3) Wilson Plaquette & Strong-Coupling Mass Gap (`LatticeSU3MassGapToy.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-06 / GSL-10 Extension (10th Lean 4 Module)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Complex Real Matrix

namespace CyclicalGeometricLatticeSU3

/-!
## 1. Gell-Mann Generators & Fundamental `SU(3)` Casimir Operator `C₂(3) = (4/3) I₃`
-/

def gm1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def gm2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
def gm3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def gm4 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
def gm5 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
def gm6 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
def gm7 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
def gm8 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]

lemma gm1_sq : gm1 * gm1 = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm1]

lemma gm2_sq : gm2 * gm2 = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm2]

lemma gm3_sq : gm3 * gm3 = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm3]

lemma gm4_sq : gm4 * gm4 = !![1, 0, 0; 0, 0, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm4]

lemma gm5_sq : gm5 * gm5 = !![1, 0, 0; 0, 0, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm5]

lemma gm6_sq : gm6 * gm6 = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm6]

lemma gm7_sq : gm7 * gm7 = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm7]

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
lemma gm8_sq : gm8 * gm8 = ((1 / 3 : ℝ) : ℂ) • !![1, 0, 0; 0, 1, 0; 0, 0, 4] := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 3 : ℝ) : ℂ))⁻¹ = (3 : ℂ)⁻¹ := by
    have h3 : (((Real.sqrt 3 : ℝ) : ℂ)) * (((Real.sqrt 3 : ℝ) : ℂ)) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc (((Real.sqrt 3 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 3 : ℝ) : ℂ))⁻¹
        = ((((Real.sqrt 3 : ℝ) : ℂ)) * (((Real.sqrt 3 : ℝ) : ℂ)))⁻¹ := by rw [mul_inv]
      _ = (3 : ℂ)⁻¹ := by rw [h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [gm8, hsq]
      try linear_combination 4 * hsq

/-- Quadratic Casimir operator `C₂ = ∑_{a=1}^8 (gm_a / 2)²` in the fundamental `3` representation -/
def fundCasimir : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 4 : ℝ) : ℂ) •
    (gm1 * gm1 + gm2 * gm2 + gm3 * gm3 + gm4 * gm4 + gm5 * gm5 + gm6 * gm6 + gm7 * gm7 + gm8 * gm8)

/-- Theorem 1.1: The fundamental representation Casimir operator equals `(4 / 3) I₃`. -/
theorem fundCasimir_eq_four_thirds :
    fundCasimir = ((4 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  unfold fundCasimir
  rw [gm1_sq, gm2_sq, gm3_sq, gm4_sq, gm5_sq, gm6_sq, gm7_sq, gm8_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-!
## 2. Wilson Plaquette Action Gauge Invariance
-/

/-- Wilson plaquette action `S_W(U) = β (1 - (1/3) Re Tr(U))` -/
def wilsonPlaquetteAction (β : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  β * (1 - (1 / 3) * (Matrix.trace U).re)

/-- Theorem 2.1: Gauge invariance of the Wilson plaquette action under `U ↦ V * U * V_inv`
    whenever `V_inv * V = 1`. -/
theorem wilson_action_gauge_invariant (β : ℝ) (U V V_inv : Matrix (Fin 3) (Fin 3) ℂ)
    (h_inv : V_inv * V = 1) :
    wilsonPlaquetteAction β (V * U * V_inv) = wilsonPlaquetteAction β U := by
  unfold wilsonPlaquetteAction
  have h_tr : Matrix.trace (V * U * V_inv) = Matrix.trace U := by
    rw [Matrix.trace_mul_cycle, h_inv, Matrix.one_mul]
  rw [h_tr]

/-- Theorem 2.2: The trivial vacuum configuration `U = I₃` has zero Wilson action (`S_W(I₃) = 0`). -/
theorem wilson_vacuum_action_zero (β : ℝ) :
    wilsonPlaquetteAction β 1 = 0 := by
  unfold wilsonPlaquetteAction
  simp [Matrix.trace]

/-!
## 3. Strong-Coupling Glueball Mass Gap & Representation Spectrum at Compton Spacing `a = R₀`
-/

/-- Kogut–Susskind electric energy `E(C₂) = (g_s² / (2 R₀)) * C₂` -/
def electricEnergy (g_s R₀ C₂ : ℝ) : ℝ :=
  (g_s ^ 2 / (2 * R₀)) * C₂

/-- Lowest color-singlet two-gluon glueball excitation (`C₂ = 3 + 3 = 6`) minus singlet vacuum (`C₂ = 0`) -/
def strongCouplingGlueballGap (g_s R₀ : ℝ) : ℝ :=
  electricEnergy g_s R₀ 6 - electricEnergy g_s R₀ 0

/-- Theorem 3.1 (Strict Positivity of Strong-Coupling Glueball Mass Gap):
    For any nonzero gauge coupling `g_s ≠ 0` and positive Compton lattice spacing `R₀ > 0`,
    the lowest excited glueball mass gap satisfies `Δ_gap = 3 g_s² / R₀ > 0`. -/
theorem glueball_mass_gap_pos (g_s R₀ : ℝ) (hg : g_s ≠ 0) (hR₀ : 0 < R₀) :
    strongCouplingGlueballGap g_s R₀ = 3 * g_s ^ 2 / R₀ ∧
    0 < strongCouplingGlueballGap g_s R₀ := by
  unfold strongCouplingGlueballGap electricEnergy
  have h_eq : (g_s ^ 2 / (2 * R₀)) * 6 - (g_s ^ 2 / (2 * R₀)) * 0 = 3 * g_s ^ 2 / R₀ := by
    ring
  rw [h_eq]
  refine ⟨rfl, ?_⟩
  have hg2 : 0 < g_s ^ 2 := sq_pos_of_ne_zero hg
  positivity

/-- Theorem 3.2 (Strict Ordering of Representation Energies `E(1) < E(3) < E(8) < E(8 ⊗ 8)`):
    Across Casimir eigenvalues `0 < 4/3 < 3 < 6`, the electric energies are strictly ordered. -/
theorem casimir_spectrum_ordered (g_s R₀ : ℝ) (hg : g_s ≠ 0) (hR₀ : 0 < R₀) :
    electricEnergy g_s R₀ 0 < electricEnergy g_s R₀ (4 / 3) ∧
    electricEnergy g_s R₀ (4 / 3) < electricEnergy g_s R₀ 3 ∧
    electricEnergy g_s R₀ 3 < electricEnergy g_s R₀ 6 := by
  unfold electricEnergy
  have hg2 : 0 < g_s ^ 2 := sq_pos_of_ne_zero hg
  have h_pref : 0 < g_s ^ 2 / (2 * R₀) := by positivity
  refine ⟨mul_lt_mul_of_pos_left (by norm_num) h_pref,
    mul_lt_mul_of_pos_left (by norm_num) h_pref,
    mul_lt_mul_of_pos_left (by norm_num) h_pref⟩

end CyclicalGeometricLatticeSU3
