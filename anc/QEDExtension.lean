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

/-!
# Cyclical Geometric Quantum Electrodynamics (CG-QED) — Unified Lean 4 Extension
- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-02 (extending PREPRINT-2026-GSL-01)
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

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

lemma sin_add_pi_div_four_custom (x : ℝ) :
    Real.sin (x + Real.pi / 4) = (Real.sin x + Real.cos x) / Real.sqrt 2 := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
  calc
    (Real.sin x * (Real.sqrt 2 / 2) + Real.cos x * (Real.sqrt 2 / 2)) * Real.sqrt 2
      = (Real.sin x + Real.cos x) * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
    _ = (Real.sin x + Real.cos x) * 2 / 2 := by rw [hsq]
    _ = Real.sin x + Real.cos x := by ring

lemma mod_factor_shifted (δp : ℝ) :
    (Real.sin (Real.pi * (1 + δp) / 4)) ^ 2 = (1 + Real.sin (Real.pi * δp / 2)) / 2 := by
  have h_split : Real.pi * (1 + δp) / 4 = Real.pi * δp / 4 + Real.pi / 4 := by ring
  rw [h_split, sin_add_pi_div_four_custom]
  have h_sq : ((Real.sin (Real.pi * δp / 4) + Real.cos (Real.pi * δp / 4)) / Real.sqrt 2) ^ 2 =
      ((Real.sin (Real.pi * δp / 4)) ^ 2 + (Real.cos (Real.pi * δp / 4)) ^ 2 +
        2 * Real.sin (Real.pi * δp / 4) * Real.cos (Real.pi * δp / 4)) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h_sq, Real.sin_sq_add_cos_sq]
  have h_double : Real.pi * δp / 2 = 2 * (Real.pi * δp / 4) := by ring
  rw [h_double, Real.sin_two_mul]

lemma alpha_shifted (δp : ℝ) :
    phaseAlpha (1 + δp) = (Real.pi / 2) * Real.cos (Real.pi * δp / 2) := by
  unfold phaseAlpha
  have h_split : Real.pi * (1 + δp) / 2 = Real.pi * δp / 2 + Real.pi / 2 := by ring
  rw [h_split, Real.sin_add_pi_div_two]

theorem energyRot_shifted_exact (δp : ℝ) :
    energyRot (1 + δp) =
      (1 / 2) * (1 + Real.sin (Real.pi * δp / 2)) *
        (Real.sin ((Real.pi / 2) * Real.cos (Real.pi * δp / 2))) ^ 2 := by
  unfold energyRot
  rw [mod_factor_shifted, alpha_shifted]
  ring

lemma one_sub_cos_le_half_sq (θ : ℝ) :
    1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

theorem angular_factor_fourth_order_bound (δp : ℝ) :
    1 - (Real.pi ^ 6 / 256) * δp ^ 4 ≤ (Real.sin (phaseAlpha (1 + δp))) ^ 2 ∧
      (Real.sin (phaseAlpha (1 + δp))) ^ 2 ≤ 1 := by
  rw [alpha_shifted]
  refine ⟨?_, Real.sin_sq_le_one _⟩
  set θ := Real.pi * δp / 2
  set φ := (Real.pi / 2) * (1 - Real.cos θ)
  have h_shift : (Real.pi / 2) * Real.cos θ = Real.pi / 2 - φ := by
    dsimp [φ]; ring
  rw [h_shift, Real.sin_pi_div_two_sub]
  have h_pyth : (Real.cos φ) ^ 2 = 1 - (Real.sin φ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [h_pyth]
  have h_φ_nonneg : 0 ≤ φ := by
    dsimp [φ]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  have h_φ_upper : φ ≤ (Real.pi / 2) * (θ ^ 2 / 2) := by
    dsimp [φ]
    exact mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq θ) (by positivity)
  have h_sin_φ : (Real.sin φ) ^ 2 ≤ φ ^ 2 := Real.sin_sq_le_sq
  have h_φ_sq : φ ^ 2 ≤ ((Real.pi / 2) * (θ ^ 2 / 2)) ^ 2 := by
    nlinarith
  have h_expand : ((Real.pi / 2) * (θ ^ 2 / 2)) ^ 2 = (Real.pi ^ 6 / 256) * δp ^ 4 := by
    dsimp [θ]; ring
  linarith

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
