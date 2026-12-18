import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic

noncomputable section

open Complex Real Matrix

namespace CyclicalGeometricElectroweak

def envelopeA (p : ℝ) : ℝ :=
  (Real.cos (Real.pi * p / 4)) ^ 2

def envelopeB (p : ℝ) : ℝ :=
  (Real.sin (Real.pi * p / 4)) ^ 2

def phaseAlpha (p : ℝ) : ℝ :=
  (Real.pi / 2) * Real.sin (Real.pi * p / 2)

def effectiveR (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.sin u + envelopeB p * (u / Real.pi) * Real.sin (phaseAlpha p))

def effectiveZ (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.cos u + envelopeB p * (1 - 2 * u / Real.pi) * Real.cos (phaseAlpha p))

def canonicalPhi (u v p : ℝ) : ℝ :=
  v + u * Real.sin (Real.pi * p)

structure SpinorDoublet where
  ψ₁ : ℂ
  ψ₂ : ℂ

def manifoldDoublet (R₀ u v p : ℝ) : SpinorDoublet :=
  { ψ₁ := (effectiveR R₀ u p : ℂ) * Complex.exp (Complex.I * (canonicalPhi u v p : ℂ))
    ψ₂ := (effectiveZ R₀ u p : ℂ) * Complex.exp (-Complex.I * (canonicalPhi u v p : ℂ)) }

def doubletNormSq (Ψ : SpinorDoublet) : ℝ :=
  Complex.normSq Ψ.ψ₁ + Complex.normSq Ψ.ψ₂

theorem doublet_normSq_eq_radiusSq (R₀ u v p : ℝ) :
    doubletNormSq (manifoldDoublet R₀ u v p) =
      (effectiveR R₀ u p) ^ 2 + (effectiveZ R₀ u p) ^ 2 := by
  unfold doubletNormSq manifoldDoublet
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have h1 : Complex.normSq (Complex.exp (Complex.I * (canonicalPhi u v p : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h2 : Complex.normSq (Complex.exp (-Complex.I * (canonicalPhi u v p : ℂ))) = 1 := by
    have heq : -Complex.I * (canonicalPhi u v p : ℂ) = ((-canonicalPhi u v p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [h1, h2]
  ring

def su2Act (α β : ℂ) (Ψ : SpinorDoublet) : SpinorDoublet :=
  { ψ₁ := α * Ψ.ψ₁ - star β * Ψ.ψ₂
    ψ₂ := β * Ψ.ψ₁ + star α * Ψ.ψ₂ }

theorem su2_doublet_norm_preserved (α β : ℂ)
    (h_unit : Complex.normSq α + Complex.normSq β = 1) (Ψ : SpinorDoublet) :
    doubletNormSq (su2Act α β Ψ) = doubletNormSq Ψ := by
  unfold doubletNormSq su2Act
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at h_unit ⊢
  linear_combination (Ψ.ψ₁.re * Ψ.ψ₁.re + Ψ.ψ₁.im * Ψ.ψ₁.im +
    Ψ.ψ₂.re * Ψ.ψ₂.re + Ψ.ψ₂.im * Ψ.ψ₂.im) * h_unit

def nonAbelianCovDeriv (W : Matrix (Fin 2) (Fin 2) ℂ) (Ψ dΨ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  dΨ + Complex.I • W.mulVec Ψ

def nonAbelianGaugeConn (U dU U_inv W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U * W * U_inv + Complex.I • (dU * U_inv)

theorem nonAbelian_covDeriv_equivariance
    (U dU U_inv W : Matrix (Fin 2) (Fin 2) ℂ) (Ψ dΨ : Fin 2 → ℂ)
    (h_inv : U_inv * U = 1) :
    nonAbelianCovDeriv (nonAbelianGaugeConn U dU U_inv W)
      (U.mulVec Ψ) (dU.mulVec Ψ + U.mulVec dΨ) =
      U.mulVec (nonAbelianCovDeriv W Ψ dΨ) := by
  unfold nonAbelianCovDeriv nonAbelianGaugeConn
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h1 : U * W * U_inv * U = U * W := by
    rw [Matrix.mul_assoc (U * W), h_inv, Matrix.mul_one]
  have h2 : dU * U_inv * U = dU := by
    rw [Matrix.mul_assoc dU, h_inv, Matrix.mul_one]
  rw [h1, h2]
  simp only [smul_eq_mul]
  rw [mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  ring_nf
  rw [Matrix.mulVec_mulVec]

theorem spherical_milestones_chiral_symmetric :
    (envelopeB 0 = 0 ∧ Real.sin (Real.pi * 0) = 0) ∧
    (envelopeB 4 = 0 ∧ Real.sin (Real.pi * 4) = 0) ∧
    (envelopeB 8 = 0 ∧ Real.sin (Real.pi * 8) = 0) := by
  unfold envelopeB
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp
  · simp
  · have h : Real.pi * 4 / 4 = Real.pi := by ring
    rw [h, Real.sin_pi]; norm_num
  · have h : Real.pi * 4 = 2 * (2 * Real.pi) := by ring
    rw [h, Real.sin_two_mul, Real.sin_two_pi]; ring
  · have h : Real.pi * 8 / 4 = 2 * Real.pi := by ring
    rw [h, Real.sin_two_pi]; norm_num
  · have h : Real.pi * 8 = 2 * (4 * Real.pi) := by ring
    rw [h, Real.sin_two_mul]
    have h4 : 4 * Real.pi = 2 * (2 * Real.pi) := by ring
    rw [h4, Real.sin_two_mul, Real.sin_two_pi]; ring

theorem helical_milestones_break_symmetry :
    envelopeB 1 = 1 / 2 ∧ envelopeB 3 = 1 / 2 := by
  unfold envelopeB
  constructor
  · have h : Real.pi * 1 / 4 = Real.pi / 4 := by ring
    rw [h, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · have h : Real.pi * 3 / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

end CyclicalGeometricElectroweak
