import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open Complex Real Matrix
namespace CyclicalGeometricStrongColor

def envelopeA (p : ℝ) : ℝ := (Real.cos (Real.pi * p / 4)) ^ 2
def envelopeB (p : ℝ) : ℝ := (Real.sin (Real.pi * p / 4)) ^ 2
def phaseAlpha (p : ℝ) : ℝ := (Real.pi / 2) * Real.sin (Real.pi * p / 2)
def effectiveR (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.sin u + envelopeB p * (u / Real.pi) * Real.sin (phaseAlpha p))
def effectiveZ (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.cos u + envelopeB p * (1 - 2 * u / Real.pi) * Real.cos (phaseAlpha p))
def canonicalPhi (u v p : ℝ) : ℝ := v + u * Real.sin (Real.pi * p)

def colorOmega : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))

theorem z3_color_singlet_neutrality : 1 + colorOmega + colorOmega ^ 2 = 0 := by
  have h_cube : colorOmega ^ 3 = 1 := by
    unfold colorOmega; rw [← Complex.exp_natCast_mul]
    have h_arg : ((3 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h_arg, Complex.exp_two_pi_mul_I]
  have h_ne_one : colorOmega ≠ 1 := by
    intro h1; have h_im := congrArg Complex.im h1; unfold colorOmega at h_im
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] at h_im; simp only [Complex.one_im] at h_im
    have h_pos : 0 < Real.sin (2 * Real.pi / 3) := by
      apply Real.sin_pos_of_pos_of_lt_pi; positivity; linarith [Real.pi_pos]
    linarith
  have h_fact : (colorOmega - 1) * (1 + colorOmega + colorOmega ^ 2) = colorOmega ^ 3 - 1 := by ring
  rw [h_cube, sub_self] at h_fact
  exact (mul_eq_zero.mp h_fact).resolve_left (sub_ne_zero.mpr h_ne_one)

def balancedColorTriplet (R₀ u v p : ℝ) : Fin 3 → ℂ
  | 0 => ((effectiveR R₀ u p / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (canonicalPhi u v p : ℂ))
  | 1 => ((effectiveR R₀ u p / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((canonicalPhi u v p + 2 * Real.pi / 3 : ℝ) : ℂ))
  | 2 => ((effectiveZ R₀ u p : ℝ) : ℂ) * Complex.exp (Complex.I * ((canonicalPhi u v p + 4 * Real.pi / 3 : ℝ) : ℂ))

def tripletNormSq (Ψ : Fin 3 → ℂ) : ℝ := Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1) + Complex.normSq (Ψ 2)

theorem balanced_triplet_normSq_eq_radiusSq (R₀ u v p : ℝ) :
    tripletNormSq (balancedColorTriplet R₀ u v p) = (effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2 := by
  unfold tripletNormSq balancedColorTriplet; simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  have h0 : Complex.normSq (Complex.exp (Complex.I * (canonicalPhi u v p : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h1 : Complex.normSq (Complex.exp (Complex.I * ((canonicalPhi u v p + 2 * Real.pi / 3 : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h2 : Complex.normSq (Complex.exp (Complex.I * ((canonicalPhi u v p + 4 * Real.pi / 3 : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [h0, h1, h2]; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc effectiveR R₀ u p / Real.sqrt 2 * (effectiveR R₀ u p / Real.sqrt 2) * 1 +
      effectiveR R₀ u p / Real.sqrt 2 * (effectiveR R₀ u p / Real.sqrt 2) * 1 +
      effectiveZ R₀ u p * effectiveZ R₀ u p * 1
      = (2 * (effectiveR R₀ u p) ^ 2) / (Real.sqrt 2 ^ 2) + (effectiveZ R₀ u p) ^ 2 := by ring
    _ = (2 * (effectiveR R₀ u p) ^ 2) / 2 + (effectiveZ R₀ u p) ^ 2 := by rw [hsq]
    _ = (effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2 := by ring

def gellMann1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def gellMann2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
def gellMann3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def gellMann4 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
def gellMann5 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
def gellMann6 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
def gellMann7 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
def gellMann8 : Matrix (Fin 3) (Fin 3) ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]

theorem gellMann_traceless :
    Matrix.trace gellMann1 = 0 ∧ Matrix.trace gellMann2 = 0 ∧
    Matrix.trace gellMann3 = 0 ∧ Matrix.trace gellMann4 = 0 ∧
    Matrix.trace gellMann5 = 0 ∧ Matrix.trace gellMann6 = 0 ∧
    Matrix.trace gellMann7 = 0 ∧ Matrix.trace gellMann8 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gellMann1, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann2, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann3, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann4, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann5, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann6, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann7, Matrix.trace, Fin.sum_univ_three]
  · simp [gellMann8, Matrix.trace, Fin.sum_univ_three]; ring

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem su3_commutators :
    (gellMann1 * gellMann2 - gellMann2 * gellMann1 = (2 * Complex.I) • gellMann3) ∧
    (gellMann2 * gellMann3 - gellMann3 * gellMann2 = (2 * Complex.I) • gellMann1) ∧
    (gellMann3 * gellMann1 - gellMann1 * gellMann3 = (2 * Complex.I) • gellMann2) ∧
    (gellMann4 * gellMann5 - gellMann5 * gellMann4 =
      Complex.I • (gellMann3 + ((Real.sqrt 3 : ℝ) : ℂ) • gellMann8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann1, gellMann2, gellMann3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann1, gellMann2, gellMann3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp [gellMann1, gellMann2, gellMann3]
        try linear_combination 2 * Complex.I_mul_I
        try linear_combination -2 * Complex.I_mul_I
  · ext i j; fin_cases i <;> fin_cases j <;> · simp [gellMann3, gellMann4, gellMann5, gellMann8]; try ring

def colorCovDeriv (G : Matrix (Fin 3) (Fin 3) ℂ) (Ψ dΨ : Fin 3 → ℂ) : Fin 3 → ℂ := dΨ + Complex.I • G.mulVec Ψ
def colorGaugeConn (U dU U_inv G : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  U * G * U_inv + Complex.I • (dU * U_inv)

theorem su3_covDeriv_equivariance
    (U dU U_inv G : Matrix (Fin 3) (Fin 3) ℂ) (Ψ dΨ : Fin 3 → ℂ) (h_inv : U_inv * U = 1) :
    colorCovDeriv (colorGaugeConn U dU U_inv G)
      (U.mulVec Ψ) (dU.mulVec Ψ + U.mulVec dΨ) = U.mulVec (colorCovDeriv G Ψ dΨ) := by
  unfold colorCovDeriv colorGaugeConn; ext i
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h1 : U * G * U_inv * U = U * G := by rw [Matrix.mul_assoc (U * G), h_inv, Matrix.mul_one]
  have h2 : dU * U_inv * U = dU := by rw [Matrix.mul_assoc dU, h_inv, Matrix.mul_one]
  rw [h1, h2]; simp only [smul_eq_mul]; rw [mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  ring_nf; rw [Matrix.mulVec_mulVec]

end CyclicalGeometricStrongColor
