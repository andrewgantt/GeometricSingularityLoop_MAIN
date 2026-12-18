import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Complex.Basic

noncomputable section

open Complex Real

namespace CyclicalGeometricQED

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

def zxy (R₀ u v p : ℝ) : ℂ :=
  (effectiveR R₀ u p : ℂ) * Complex.exp (Complex.I * (canonicalPhi u v p : ℂ))

def gaugeTransform (χ : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.I * (χ : ℂ))

def gaugeFieldTransform (A : ℝ → ℂ) (χ : ℝ → ℝ) (x : ℝ) : ℂ :=
  A x - deriv (fun t : ℝ => (χ t : ℂ)) x

def covDeriv (A ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv ψ x + Complex.I * A x * ψ x

theorem gauge_norm_invariant (χ : ℝ) (z : ℂ) :
    ‖gaugeTransform χ z‖ = ‖z‖ := by
  rw [gaugeTransform, norm_mul, mul_comm Complex.I (χ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

theorem gauge_phase_shift (R₀ u v p χ : ℝ) :
    gaugeTransform χ (zxy R₀ u v p) =
      (effectiveR R₀ u p : ℂ) * Complex.exp (Complex.I * ((canonicalPhi u v p + χ : ℝ) : ℂ)) := by
  unfold gaugeTransform zxy
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem covariant_deriv_equivariance
    (A ψ : ℝ → ℂ) (χ : ℝ → ℝ) (x : ℝ) {dψ dχ : ℂ}
    (hψ : HasDerivAt ψ dψ x)
    (hχ : HasDerivAt (fun t : ℝ => (χ t : ℂ)) dχ x) :
    covDeriv (gaugeFieldTransform A χ) (fun t => gaugeTransform (χ t) (ψ t)) x =
      gaugeTransform (χ x) (covDeriv A ψ x) := by
  have h_mulI : HasDerivAt (fun t : ℝ => Complex.I * (χ t : ℂ)) (Complex.I * dχ) x :=
    hχ.const_mul Complex.I
  have h_exp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (χ t : ℂ)))
      (Complex.exp (Complex.I * (χ x : ℂ)) * (Complex.I * dχ)) x :=
    HasDerivAt.cexp h_mulI
  have h_prod : HasDerivAt (fun t : ℝ => ψ t * Complex.exp (Complex.I * (χ t : ℂ)))
      (dψ * Complex.exp (Complex.I * (χ x : ℂ)) +
        ψ x * (Complex.exp (Complex.I * (χ x : ℂ)) * (Complex.I * dχ))) x :=
    hψ.mul h_exp
  unfold covDeriv gaugeTransform gaugeFieldTransform
  rw [h_prod.deriv, hψ.deriv, hχ.deriv]
  ring

def energyRest (p : ℝ) : ℝ :=
  (Real.cos (Real.pi * p / 4)) ^ 2

def energyKinZ (p : ℝ) : ℝ :=
  (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.cos (phaseAlpha p)) ^ 2

def energyRot (p : ℝ) : ℝ :=
  (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.sin (phaseAlpha p)) ^ 2

theorem energy_partition_conserved (p : ℝ) :
    energyRest p + energyKinZ p + energyRot p = 1 := by
  unfold energyRest energyKinZ energyRot
  have h1 : (Real.cos (phaseAlpha p)) ^ 2 + (Real.sin (phaseAlpha p)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (phaseAlpha p)
  have h2 : (Real.cos (Real.pi * p / 4)) ^ 2 + (Real.sin (Real.pi * p / 4)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi * p / 4)
  calc
    (Real.cos (Real.pi * p / 4)) ^ 2 +
        (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.cos (phaseAlpha p)) ^ 2 +
        (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.sin (phaseAlpha p)) ^ 2
      = (Real.cos (Real.pi * p / 4)) ^ 2 +
          (Real.sin (Real.pi * p / 4)) ^ 2 *
            ((Real.cos (phaseAlpha p)) ^ 2 + (Real.sin (phaseAlpha p)) ^ 2) := by ring
    _ = (Real.cos (Real.pi * p / 4)) ^ 2 + (Real.sin (Real.pi * p / 4)) ^ 2 * 1 := by rw [h1]
    _ = 1 := by linarith

theorem helical_rotational_baseline :
    energyRot 1 = 1 / 2 := by
  unfold energyRot phaseAlpha
  have hsin1 : Real.sin (Real.pi * 1 / 4) = Real.sqrt 2 / 2 := by
    have : Real.pi * 1 / 4 = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four]
  have hsin2 : Real.sin (Real.pi * 1 / 2) = 1 := by
    have : Real.pi * 1 / 2 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  rw [hsin1, hsin2]
  have hsin3 : Real.sin (Real.pi / 2 * 1) = 1 := by
    have : Real.pi / 2 * 1 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  rw [hsin3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def maxwellSourceLagrangian (μ₀ J F A : ℝ) : ℝ :=
  -(1 / (4 * μ₀)) * F ^ 2 - J * A

theorem maxwell_euler_lagrange_derivatives (μ₀ J F A : ℝ) (hμ : μ₀ ≠ 0) :
    HasDerivAt (fun f => maxwellSourceLagrangian μ₀ J f A) (-(1 / (2 * μ₀)) * F) F ∧
    HasDerivAt (fun a => maxwellSourceLagrangian μ₀ J F a) (-J) A := by
  unfold maxwellSourceLagrangian
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun f : ℝ => f ^ 2) ((2 : ℕ) * F ^ (2 - 1)) F := hasDerivAt_pow 2 F
    have h2 : HasDerivAt (fun f : ℝ => -(1 / (4 * μ₀)) * f ^ 2 - J * A)
        (-(1 / (4 * μ₀)) * ((2 : ℕ) * F ^ (2 - 1))) F :=
      (h1.const_mul (-(1 / (4 * μ₀)))).sub_const (J * A)
    convert h2 using 1
    norm_num
    field_simp [hμ]
    ring
  · have h1 : HasDerivAt (fun a : ℝ => J * a) (J * 1) A := (hasDerivAt_id A).const_mul J
    have h2 : HasDerivAt (fun a : ℝ => -(1 / (4 * μ₀)) * F ^ 2 - J * a) (-(J * 1)) A :=
      h1.const_sub (-(1 / (4 * μ₀)) * F ^ 2)
    convert h2 using 1
    ring

def phaseDriverLagrangian (Ip : ℝ) (Veff Wem : ℝ → ℝ) (p p_dot : ℝ) : ℝ :=
  (1 / 2) * Ip * p_dot ^ 2 - Veff p + Wem p

theorem phase_driver_euler_lagrange
    (Ip p_ddot dV dW : ℝ)
    (h_el : Ip * p_ddot - (-dV + dW) = 0) :
    Ip * p_ddot + dV = dW := by
  linarith

end CyclicalGeometricQED
