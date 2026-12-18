import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic

noncomputable section
open Complex Real Matrix
namespace CyclicalGeometricDiracSpinor

def envelopeA (p : ℝ) : ℝ := (Real.cos (Real.pi * p / 4)) ^ 2
def envelopeB (p : ℝ) : ℝ := (Real.sin (Real.pi * p / 4)) ^ 2
def phaseAlpha (p : ℝ) : ℝ := (Real.pi / 2) * Real.sin (Real.pi * p / 2)
def effectiveR (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.sin u + envelopeB p * (u / Real.pi) * Real.sin (phaseAlpha p))
def effectiveZ (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.cos u + envelopeB p * (1 - 2 * u / Real.pi) * Real.cos (phaseAlpha p))
def canonicalPhi (u v p : ℝ) : ℝ := v + u * Real.sin (Real.pi * p)

def diracBispinor (R₀ u v p : ℝ) : Fin 4 → ℂ
  | 0 => ((effectiveR R₀ u p / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ))
  | 1 => ((effectiveZ R₀ u p / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ))
  | 2 => ((effectiveR R₀ u p / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ))
  | 3 => ((effectiveZ R₀ u p / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ))

def bispinorNormSq (Ψ : Fin 4 → ℂ) : ℝ :=
  Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1) + Complex.normSq (Ψ 2) + Complex.normSq (Ψ 3)

theorem bispinor_normSq_eq_radiusSq (R₀ u v p : ℝ) :
    bispinorNormSq (diracBispinor R₀ u v p) = (effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2 := by
  unfold bispinorNormSq diracBispinor; simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  have h1 : Complex.normSq (Complex.exp (Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h2 : Complex.normSq (Complex.exp (-Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ))) = 1 := by
    have heq : -Complex.I * ((canonicalPhi u v p / 2 : ℝ) : ℂ) =
        ((-(canonicalPhi u v p / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [h1, h2]; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc effectiveR R₀ u p / Real.sqrt 2 * (effectiveR R₀ u p / Real.sqrt 2) * 1 +
      effectiveZ R₀ u p / Real.sqrt 2 * (effectiveZ R₀ u p / Real.sqrt 2) * 1 +
      effectiveR R₀ u p / Real.sqrt 2 * (effectiveR R₀ u p / Real.sqrt 2) * 1 +
      effectiveZ R₀ u p / Real.sqrt 2 * (effectiveZ R₀ u p / Real.sqrt 2) * 1
      = 2 * ((effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2) / (Real.sqrt 2 ^ 2) := by ring
    _ = 2 * ((effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2) / 2 := by rw [hsq]
    _ = (effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2 := by ring

lemma exp_neg_pi_mul_I : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem spinor_two_pi_sign_flip (R₀ u v p : ℝ) :
    diracBispinor R₀ u (v + 2 * Real.pi) p = -diracBispinor R₀ u v p := by
  ext i; fin_cases i
  · simp only [diracBispinor, canonicalPhi, Pi.neg_apply]
    have h_pos : Complex.I * ((((v + 2 * Real.pi) + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) =
        Complex.I * (((v + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h_pos, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · simp only [diracBispinor, canonicalPhi, Pi.neg_apply]
    have h_neg : -Complex.I * ((((v + 2 * Real.pi) + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) =
        -Complex.I * (((v + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) + -(Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h_neg, Complex.exp_add, exp_neg_pi_mul_I]; ring
  · simp only [diracBispinor, canonicalPhi, Pi.neg_apply]
    have h_pos : Complex.I * ((((v + 2 * Real.pi) + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) =
        Complex.I * (((v + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h_pos, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · simp only [diracBispinor, canonicalPhi, Pi.neg_apply]
    have h_neg : -Complex.I * ((((v + 2 * Real.pi) + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) =
        -Complex.I * (((v + u * Real.sin (Real.pi * p)) / 2 : ℝ) : ℂ) + -(Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h_neg, Complex.exp_add, exp_neg_pi_mul_I]; ring

theorem spinor_four_pi_periodic (R₀ u v p : ℝ) :
    diracBispinor R₀ u (v + 4 * Real.pi) p = diracBispinor R₀ u v p := by
  have h_split : v + 4 * Real.pi = (v + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [h_split, spinor_two_pi_sign_flip, spinor_two_pi_sign_flip, neg_neg]

def gamma0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
def gamma1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def gamma2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
def gamma3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

def gammaMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ | 0 => gamma0 | 1 => gamma1 | 2 => gamma2 | 3 => gamma3
def minkowskiEta : Fin 4 → Fin 4 → ℂ | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | 3, 3 => -1 | _, _ => 0

lemma gamma0_sq : gamma0 * gamma0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0]
lemma gamma1_sq : gamma1 * gamma1 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma1]
lemma gamma2_sq : gamma2 * gamma2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma2, Complex.I_mul_I]
lemma gamma3_sq : gamma3 * gamma3 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma3]
lemma gamma01_anti : gamma0 * gamma1 + gamma1 * gamma0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0, gamma1]
lemma gamma02_anti : gamma0 * gamma2 + gamma2 * gamma0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0, gamma2]
lemma gamma03_anti : gamma0 * gamma3 + gamma3 * gamma0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0, gamma3]
lemma gamma12_anti : gamma1 * gamma2 + gamma2 * gamma1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma1, gamma2]
lemma gamma13_anti : gamma1 * gamma3 + gamma3 * gamma1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma1, gamma3]
lemma gamma23_anti : gamma2 * gamma3 + gamma3 * gamma2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma2, gamma3]

theorem clifford_anticommutator (μ ν : Fin 4) :
    gammaMat μ * gammaMat ν + gammaMat ν * gammaMat μ =
      (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν
  · simp [gammaMat, minkowskiEta, gamma0_sq, two_smul]
  · simp [gammaMat, minkowskiEta, gamma01_anti]
  · simp [gammaMat, minkowskiEta, gamma02_anti]
  · simp [gammaMat, minkowskiEta, gamma03_anti]
  · rw [add_comm]; simp [gammaMat, minkowskiEta, gamma01_anti]
  · simp [gammaMat, minkowskiEta, gamma1_sq, two_smul]
  · simp [gammaMat, minkowskiEta, gamma12_anti]
  · simp [gammaMat, minkowskiEta, gamma13_anti]
  · rw [add_comm]; simp [gammaMat, minkowskiEta, gamma02_anti]
  · rw [add_comm]; simp [gammaMat, minkowskiEta, gamma12_anti]
  · simp [gammaMat, minkowskiEta, gamma2_sq, two_smul]
  · simp [gammaMat, minkowskiEta, gamma23_anti]
  · rw [add_comm]; simp [gammaMat, minkowskiEta, gamma03_anti]
  · rw [add_comm]; simp [gammaMat, minkowskiEta, gamma13_anti]
  · rw [add_comm]; simp [gammaMat, minkowskiEta, gamma23_anti]
  · simp [gammaMat, minkowskiEta, gamma3_sq, two_smul]

def slaterAntisym (Ψ₁ Ψ₂ : Fin 4 → ℂ) (i j : Fin 4) : ℂ := Ψ₁ i * Ψ₂ j - Ψ₁ j * Ψ₂ i
theorem slater_exchange_antisym (Ψ₁ Ψ₂ : Fin 4 → ℂ) (i j : Fin 4) :
    slaterAntisym Ψ₂ Ψ₁ i j = -slaterAntisym Ψ₁ Ψ₂ i j := by unfold slaterAntisym; ring
theorem pauli_exclusion_vanishes (Ψ : Fin 4 → ℂ) (i j : Fin 4) :
    slaterAntisym Ψ Ψ i j = 0 := by unfold slaterAntisym; ring

end CyclicalGeometricDiracSpinor
