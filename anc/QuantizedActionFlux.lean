import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Basic.Complex.Basic

noncomputable section
open Complex Real
namespace CyclicalGeometricQuantization

def envelopeA (p : ℝ) : ℝ := (Real.cos (Real.pi * p / 4)) ^ 2
def envelopeB (p : ℝ) : ℝ := (Real.sin (Real.pi * p / 4)) ^ 2
def phaseAlpha (p : ℝ) : ℝ := (Real.pi / 2) * Real.sin (Real.pi * p / 2)
def effectiveR (R₀ u p : ℝ) : ℝ :=
  R₀ * (envelopeA p * Real.sin u + envelopeB p * (u / Real.pi) * Real.sin (phaseAlpha p))
def canonicalPhi (u v p : ℝ) : ℝ := v + u * Real.sin (Real.pi * p)
def zxy (R₀ u v p : ℝ) : ℂ :=
  (effectiveR R₀ u p : ℂ) * Complex.exp (Complex.I * (canonicalPhi u v p : ℂ))

theorem zxy_periodic_two_pi (R₀ u v p : ℝ) : zxy R₀ u (v + 2 * Real.pi) p = zxy R₀ u v p := by
  unfold zxy canonicalPhi
  have h_split : Complex.I * (((v + 2 * Real.pi) + u * Real.sin (Real.pi * p) : ℝ) : ℂ) =
      Complex.I * ((v + u * Real.sin (Real.pi * p) : ℝ) : ℂ) + (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h_split, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem integer_winding_quantization (ΔΦ : ℝ) :
    Complex.exp (Complex.I * (ΔΦ : ℂ)) = 1 ↔ ∃ n : ℤ, ΔΦ = 2 * Real.pi * (n : ℝ) := by
  rw [mul_comm Complex.I (ΔΦ : ℂ), Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    have h_re : ((ΔΦ : ℂ) * Complex.I).im = ((n : ℂ) * (2 * Real.pi * Complex.I)).im := congrArg Complex.im hn
    have h_lhs : ((ΔΦ : ℂ) * Complex.I).im = ΔΦ := by simp
    have h_rhs : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (n : ℝ) := by
      have : (n : ℂ) * (2 * Real.pi * Complex.I) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    linarith
  · rintro ⟨n, rfl⟩; refine ⟨n, ?_⟩; push_cast; ring

def planckH (ℏ : ℝ) : ℝ := 2 * Real.pi * ℏ
def fluxQuantum (ℏ e : ℝ) : ℝ := planckH ℏ / (2 * e)

theorem bohr_sommerfeld_action_quantized (ℏ ΔΦ : ℝ)
    (h_single : Complex.exp (Complex.I * (ΔΦ : ℂ)) = 1) :
    ∃ n : ℤ, ℏ * ΔΦ = (n : ℝ) * planckH ℏ := by
  obtain ⟨n, hn⟩ := (integer_winding_quantization ΔΦ).mp h_single
  refine ⟨n, ?_⟩; unfold planckH; rw [hn]; ring

theorem magnetic_flux_quantized (ℏ e Φ_B : ℝ) (m : ℤ) (hℏ : ℏ ≠ 0) (he : e ≠ 0)
    (h_gauge_single : Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) + (2 * e / ℏ) * Φ_B : ℝ) : ℂ)) = 1) :
    ∃ k : ℤ, Φ_B = (k : ℝ) * fluxQuantum ℏ e := by
  obtain ⟨n, hn⟩ := (integer_winding_quantization _).mp h_gauge_single
  refine ⟨n - m, ?_⟩; unfold fluxQuantum planckH
  have h_diff : (2 * e / ℏ) * Φ_B = 2 * Real.pi * ((n - m : ℤ) : ℝ) := by push_cast; linarith
  have h2e : 2 * e ≠ 0 := mul_ne_zero (by norm_num) he
  calc Φ_B = ((2 * e / ℏ) * Φ_B) * (ℏ / (2 * e)) := by field_simp [hℏ, h2e]
    _ = (2 * Real.pi * ((n - m : ℤ) : ℝ)) * (ℏ / (2 * e)) := by rw [h_diff]
    _ = ((n - m : ℤ) : ℝ) * (2 * Real.pi * ℏ / (2 * e)) := by ring

def symplecticForm (v₁ v₂ : ℝ × ℝ) : ℝ := v₁.1 * v₂.2 - v₁.2 * v₂.1
def canonicalMap (a b c d : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (a * v.1 + b * v.2, c * v.1 + d * v.2)

theorem symplectic_form_invariant (a b c d : ℝ) (h_det : a * d - b * c = 1) (v₁ v₂ : ℝ × ℝ) :
    symplecticForm (canonicalMap a b c d v₁) (canonicalMap a b c d v₂) = symplecticForm v₁ v₂ := by
  unfold symplecticForm canonicalMap; dsimp only
  linear_combination (v₁.1 * v₂.2 - v₁.2 * v₂.1) * h_det

end CyclicalGeometricQuantization
