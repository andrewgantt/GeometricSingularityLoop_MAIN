import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Basic

noncomputable section
open Real Matrix
namespace CyclicalGeometricGravity

def phaseAlpha (p : ℝ) : ℝ := (Real.pi / 2) * Real.sin (Real.pi * p / 2)
def energyRest (p : ℝ) : ℝ := (Real.cos (Real.pi * p / 4)) ^ 2
def energyKinZ (p : ℝ) : ℝ := (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.cos (phaseAlpha p)) ^ 2
def energyRot (p : ℝ) : ℝ := (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.sin (phaseAlpha p)) ^ 2

theorem energy_partition_unity (p : ℝ) : energyRest p + energyKinZ p + energyRot p = 1 := by
  unfold energyRest energyKinZ energyRot
  have h1 := Real.cos_sq_add_sin_sq (phaseAlpha p)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * p / 4)
  linear_combination (Real.sin (Real.pi * p / 4)) ^ 2 * h1 + h2

def manifoldStressEnergy (ρ₀ p : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => ρ₀ * (energyRest p + energyKinZ p + energyRot p)
  | 1, 1 => ρ₀ * (energyRot p / 2)
  | 2, 2 => ρ₀ * (energyRot p / 2)
  | 3, 3 => ρ₀ * energyKinZ p
  | _, _ => 0

theorem stress_energy_density_invariant (ρ₀ p : ℝ) : manifoldStressEnergy ρ₀ p 0 0 = ρ₀ := by
  simp only [manifoldStressEnergy]; rw [energy_partition_unity, mul_one]

theorem dominant_energy_condition (ρ₀ p : ℝ) (hρ : 0 ≤ ρ₀) :
    0 ≤ manifoldStressEnergy ρ₀ p 0 0 ∧
    0 ≤ manifoldStressEnergy ρ₀ p 1 1 ∧ manifoldStressEnergy ρ₀ p 1 1 ≤ manifoldStressEnergy ρ₀ p 0 0 ∧
    0 ≤ manifoldStressEnergy ρ₀ p 2 2 ∧ manifoldStressEnergy ρ₀ p 2 2 ≤ manifoldStressEnergy ρ₀ p 0 0 ∧
    0 ≤ manifoldStressEnergy ρ₀ p 3 3 ∧ manifoldStressEnergy ρ₀ p 3 3 ≤ manifoldStressEnergy ρ₀ p 0 0 := by
  rw [stress_energy_density_invariant]; simp only [manifoldStressEnergy]
  have h_part := energy_partition_unity p
  have h_rest_nn : 0 ≤ energyRest p := sq_nonneg _
  have h_kin_nn : 0 ≤ energyKinZ p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h_rot_nn : 0 ≤ energyRot p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h_rot_le : energyRot p / 2 ≤ 1 := by linarith
  have h_kin_le : energyKinZ p ≤ 1 := by linarith
  refine ⟨hρ, mul_nonneg hρ (by linarith), by nlinarith, mul_nonneg hρ (by linarith), by nlinarith,
    mul_nonneg hρ h_kin_nn, by nlinarith⟩

def einsteinTensor (R_ricci g_metric : Fin 4 → Fin 4 → ℝ) (R_scalar : ℝ) (μ ν : Fin 4) : ℝ :=
  R_ricci μ ν - (1 / 2) * R_scalar * g_metric μ ν

theorem einstein_trace_reversal_4d
    (g_inv R_ricci g_metric : Fin 4 → Fin 4 → ℝ) (R_scalar : ℝ)
    (h_R : ∑ μ : Fin 4, ∑ ν : Fin 4, g_inv μ ν * R_ricci μ ν = R_scalar)
    (h_dim : ∑ μ : Fin 4, ∑ ν : Fin 4, g_inv μ ν * g_metric μ ν = 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, g_inv μ ν * einsteinTensor R_ricci g_metric R_scalar μ ν = -R_scalar := by
  unfold einsteinTensor
  have h_split : (∑ μ : Fin 4, ∑ ν : Fin 4, g_inv μ ν * (R_ricci μ ν - (1 / 2) * R_scalar * g_metric μ ν)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, g_inv μ ν * R_ricci μ ν) -
      (1 / 2) * R_scalar * (∑ μ : Fin 4, ∑ ν : Fin 4, g_inv μ ν * g_metric μ ν) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; congr 1; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [h_split, h_R, h_dim]; ring

def regularizedGravPotential (G_newton M R₀ r : ℝ) : ℝ := -G_newton * M / Real.sqrt (r ^ 2 + R₀ ^ 2)
def regularizedKretschmann (G_newton M R₀ r : ℝ) : ℝ := 48 * G_newton ^ 2 * M ^ 2 / (r ^ 2 + R₀ ^ 2) ^ 3

theorem core_potential_finite_at_origin (G_newton M R₀ : ℝ) (hR₀ : 0 < R₀) :
    regularizedGravPotential G_newton M R₀ 0 = -G_newton * M / R₀ := by
  unfold regularizedGravPotential; have h_rad : (0 : ℝ) ^ 2 + R₀ ^ 2 = R₀ ^ 2 := by ring
  rw [h_rad, Real.sqrt_sq (le_of_lt hR₀)]

theorem kretschmann_curvature_bounded (G_newton M R₀ r : ℝ) (hR₀ : 0 < R₀) :
    0 ≤ regularizedKretschmann G_newton M R₀ r ∧
    regularizedKretschmann G_newton M R₀ r ≤ 48 * G_newton ^ 2 * M ^ 2 / R₀ ^ 6 := by
  unfold regularizedKretschmann
  have hR₀_sq : 0 < R₀ ^ 2 := sq_pos_of_pos hR₀
  have h_denom_le : R₀ ^ 2 ≤ r ^ 2 + R₀ ^ 2 := le_add_of_nonneg_left (sq_nonneg r)
  have h_pow_le : (R₀ ^ 2) ^ 3 ≤ (r ^ 2 + R₀ ^ 2) ^ 3 := pow_le_pow_left₀ (le_of_lt hR₀_sq) h_denom_le 3
  have h_R06_eq : (R₀ ^ 2) ^ 3 = R₀ ^ 6 := by ring
  rw [h_R06_eq] at h_pow_le
  refine ⟨div_nonneg (by positivity) (by positivity), div_le_div_of_nonneg_left (by positivity) (pow_pos hR₀ 6) h_pow_le⟩

end CyclicalGeometricGravity
