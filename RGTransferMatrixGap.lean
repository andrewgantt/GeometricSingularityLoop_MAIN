import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# RG Transfer-Matrix Spectral Gap Stability & Multi-Scale Lower Bound (`RGTransferMatrixGap.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (15th Lean 4 Module — Transfer Matrix RG Stability)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Real BigOperators Finset

namespace CyclicalGeometricRGTransferGap

/-- First excited transfer-matrix eigenvalue `λ₁(a, Δ) = exp(-a * Δ)` (with vacuum `λ₀ = 1`) -/
def transferEigenvalue (a Δ : ℝ) : ℝ :=
  Real.exp (-a * Δ)

/-- Spectral mass gap recovered from sub-leading transfer eigenvalue `λ₁ ∈ (0, 1)`:
    `Δ(a, λ₁) = -(1 / a) * log(λ₁)` -/
def gapFromTransferEigenvalue (a lam1 : ℝ) : ℝ :=
  -(1 / a) * Real.log lam1

/-- Theorem 1.1 (Strict Contraction Rate `0 < λ₁ < 1` from Positive Mass Gap):
    For any lattice spacing `a > 0` and spectral mass gap `Δ > 0`, the sub-leading
    transfer-matrix eigenvalue satisfies `0 < λ₁ < 1`, and `gapFromTransferEigenvalue`
    recovers `Δ` identically. -/
theorem transfer_contraction_iff_pos_gap (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    0 < transferEigenvalue a Δ ∧
    transferEigenvalue a Δ < 1 ∧
    gapFromTransferEigenvalue a (transferEigenvalue a Δ) = Δ := by
  unfold transferEigenvalue gapFromTransferEigenvalue
  have haΔ : 0 < a * Δ := mul_pos ha hΔ
  refine ⟨Real.exp_pos (-a * Δ), ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    linarith
  · rw [Real.log_exp]
    field_simp [ne_of_gt ha]

/-- Theorem 2.1 (Kato–Weyl Perturbative Stability of the Mass Gap):
    If the unperturbed Hamiltonian has spectral gap `Δ₀ = E₁ - E₀ > 0` and an RG blocking step
    perturbs the lowest two energy levels within `|E₀' - E₀| ≤ ε` and `|E₁' - E₁| ≤ ε`,
    then the perturbed spectral gap satisfies `E₁' - E₀' ≥ Δ₀ - 2 ε > 0` whenever `2 ε < Δ₀`. -/
theorem rg_perturbation_gap_stability (E₀ E₁ E₀' E₁' eps : ℝ)
    (hE₀ : |E₀' - E₀| ≤ eps) (hE₁ : |E₁' - E₁| ≤ eps)
    (h_small : 2 * eps < E₁ - E₀) :
    (E₁ - E₀) - 2 * eps ≤ E₁' - E₀' ∧
    0 < E₁' - E₀' := by
  have h0_upper : E₀' - E₀ ≤ eps := (abs_le.mp hE₀).2
  have h1_lower : -eps ≤ E₁' - E₁ := (abs_le.mp hE₁).1
  refine ⟨by linarith, by linarith⟩

/-- Theorem 3.1 (Multi-Scale RG Infrared Lower Bound):
    Suppose a sequence of RG scale mass gaps `Δ : ℕ → ℝ` satisfies the single-step stability
    bound `Δ (k + 1) ≥ Δ k - eps k` at every RG scale `k : ℕ`. Then after `N` RG blocking steps,
    `Δ N ≥ Δ 0 - ∑ k ∈ Finset.range N, eps k`. -/
theorem multiscale_rg_gap_lower_bound (Δ eps : ℕ → ℝ)
    (h_step : ∀ k : ℕ, Δ k - eps k ≤ Δ (k + 1)) (N : ℕ) :
    Δ 0 - ∑ k ∈ Finset.range N, eps k ≤ Δ N := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h_n := h_step n
    linarith

/-- Corollary 3.2 (Uniform Positive Infrared Mass Gap Across Arbitrarily Many RG Scales):
    Under the multi-scale stability bound of Theorem 3.1, if cumulative irrelevant operator
    perturbations are bounded by `∑ k ∈ Finset.range N, eps k ≤ eps_tot` with `eps_tot < Δ 0`,
    then `0 < Δ 0 - eps_tot ≤ Δ N` for every scale `N`. -/
theorem uniform_ir_mass_gap_preserved (Δ eps : ℕ → ℝ) (eps_tot : ℝ)
    (h_step : ∀ k : ℕ, Δ k - eps k ≤ Δ (k + 1))
    (h_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, eps k ≤ eps_tot)
    (h_thresh : eps_tot < Δ 0) (N : ℕ) :
    0 < Δ 0 - eps_tot ∧ Δ 0 - eps_tot ≤ Δ N := by
  have h_lb := multiscale_rg_gap_lower_bound Δ eps h_step N
  have h_s := h_sum_le N
  refine ⟨by linarith, by linarith⟩

end CyclicalGeometricRGTransferGap
