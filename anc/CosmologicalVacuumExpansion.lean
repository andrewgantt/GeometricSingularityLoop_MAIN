import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Real
namespace CyclicalGeometricCosmology

def oddHarmonicDriver (ω t : ℝ) : ℝ :=
  (900 / 259) * ((1 - Real.cos (ω * t)) +
    (1 / 9) * (1 - Real.cos (3 * ω * t)) +
    (1 / 25) * (1 - Real.cos (5 * ω * t)))

theorem driver_initial_rest (ω : ℝ) : oddHarmonicDriver ω 0 = 0 := by
  unfold oddHarmonicDriver; simp only [mul_zero, Real.cos_zero, sub_self, add_zero]

theorem driver_midpoint_four (ω : ℝ) (hω : ω ≠ 0) : oddHarmonicDriver ω (Real.pi / (2 * ω)) = 4 := by
  unfold oddHarmonicDriver
  have h1 : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω]
  have h3 : 3 * ω * (Real.pi / (2 * ω)) = Real.pi + Real.pi / 2 := by
    calc 3 * ω * (Real.pi / (2 * ω)) = 3 * (Real.pi / 2) := by field_simp [hω]
      _ = Real.pi + Real.pi / 2 := by ring
  have h5 : 5 * ω * (Real.pi / (2 * ω)) = (Real.pi / 2) + 2 * Real.pi := by
    calc 5 * ω * (Real.pi / (2 * ω)) = 5 * (Real.pi / 2) := by field_simp [hω]
      _ = (Real.pi / 2) + 2 * Real.pi := by ring
  rw [h1, h3, h5, Real.cos_add_pi_div_two, Real.cos_add_two_pi, Real.cos_pi_div_two, Real.sin_pi]; norm_num

theorem driver_full_cycle_eight (ω : ℝ) (hω : ω ≠ 0) : oddHarmonicDriver ω (Real.pi / ω) = 8 := by
  unfold oddHarmonicDriver
  have h1 : ω * (Real.pi / ω) = Real.pi := by field_simp [hω]
  have h3 : 3 * ω * (Real.pi / ω) = Real.pi + 2 * Real.pi := by
    calc 3 * ω * (Real.pi / ω) = 3 * Real.pi := by field_simp [hω]
      _ = Real.pi + 2 * Real.pi := by ring
  have h5 : 5 * ω * (Real.pi / ω) = Real.pi + 4 * Real.pi := by
    calc 5 * ω * (Real.pi / ω) = 5 * Real.pi := by field_simp [hω]
      _ = Real.pi + 4 * Real.pi := by ring
  have hcos5 : Real.cos (Real.pi + 4 * Real.pi) = -1 := by
    have : Real.pi + 4 * Real.pi = (Real.pi + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_pi]
  rw [h1, h3, h5, hcos5, Real.cos_add_two_pi, Real.cos_pi]; norm_num

def friedmannAcceleration (G_newton c ρ P Λ_cosmo : ℝ) : ℝ :=
  -(4 * Real.pi * G_newton / 3) * (ρ + 3 * P / c ^ 2) + Λ_cosmo * c ^ 2 / 3

theorem cosmic_acceleration_iff_eos (G_newton c ρ P : ℝ)
    (hG : 0 < G_newton) (hc : 0 < c) (hρ : 0 < ρ) :
    0 < friedmannAcceleration G_newton c ρ P 0 ↔ P / (ρ * c ^ 2) < -(1 / 3) := by
  unfold friedmannAcceleration
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc; have hρc2 : 0 < ρ * c ^ 2 := mul_pos hρ hc2
  have h_pref : 0 < 4 * Real.pi * G_newton / 3 := by have := Real.pi_pos; positivity
  have h_eq : -(4 * Real.pi * G_newton / 3) * (ρ + 3 * P / c ^ 2) + 0 * c ^ 2 / 3 =
      -(4 * Real.pi * G_newton / 3) * ρ * (1 + 3 * (P / (ρ * c ^ 2))) := by
    field_simp [ne_of_gt hc, ne_of_gt hρ]; ring
  rw [h_eq]; have h_neg_factor : -(4 * Real.pi * G_newton / 3) * ρ < 0 := by nlinarith
  constructor
  · intro h_acc; have h_inner : 1 + 3 * (P / (ρ * c ^ 2)) < 0 := by by_contra h_ge; push Not at h_ge; nlinarith
    linarith
  · intro h_eos; have h_inner : 1 + 3 * (P / (ρ * c ^ 2)) < 0 := by linarith; nlinarith

theorem de_sitter_vacuum_acceleration (G_newton c ρ : ℝ) (hc : c ≠ 0) :
    friedmannAcceleration G_newton c ρ (-ρ * c ^ 2) 0 = (8 * Real.pi * G_newton / 3) * ρ := by
  unfold friedmannAcceleration; field_simp [hc]; ring

def comptonVacuumDensity (hbar c R₀ : ℝ) : ℝ := hbar * c / (16 * Real.pi ^ 2 * R₀ ^ 4)

theorem vacuum_energy_strictly_positive_finite (hbar c R₀ : ℝ)
    (hh : 0 < hbar) (hc : 0 < c) (hR₀ : 0 < R₀) :
    0 < comptonVacuumDensity hbar c R₀ := by
  unfold comptonVacuumDensity; have := Real.pi_pos; positivity

end CyclicalGeometricCosmology
