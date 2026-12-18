import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Non-Linear RG Remainder Contraction & Geometric Summability (`RGRemainderContraction.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (16th Lean 4 Module — RG Contraction & Summability)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open BigOperators Finset

namespace CyclicalGeometricRGContraction

theorem rg_remainder_geometric_decay (eps : ℕ → ℝ) (q : ℝ)
    (hq_nonneg : 0 ≤ q)
    (h_contract : ∀ k : ℕ, eps (k + 1) ≤ q * eps k) (k : ℕ) :
    eps k ≤ eps 0 * q ^ k := by
  induction k with
  | zero =>
    simp
  | succ n ih =>
    have h_step := h_contract n
    have h_mul : q * eps n ≤ q * (eps 0 * q ^ n) :=
      mul_le_mul_of_nonneg_left ih hq_nonneg
    have h_pow : q * (eps 0 * q ^ n) = eps 0 * q ^ (n + 1) := by
      rw [pow_succ]
      ring
    linarith

lemma geom_sum_mul_one_sub (q : ℝ) (N : ℕ) :
    (1 - q) * ∑ k ∈ Finset.range N, q ^ k = 1 - q ^ N := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma geom_sum_le_inv_one_sub (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have h_id := geom_sum_mul_one_sub q N
  have h_qn_nonneg : 0 ≤ q ^ N := pow_nonneg hq_nonneg N
  have h_le_one : (1 - q) * ∑ k ∈ Finset.range N, q ^ k ≤ 1 := by linarith
  rw [le_div_iff₀ h1q_pos]
  linarith

theorem rg_partial_sum_uniform_bound (eps : ℕ → ℝ) (q : ℝ)
    (heps0 : 0 ≤ eps 0) (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1)
    (h_contract : ∀ k : ℕ, eps (k + 1) ≤ q * eps k) (N : ℕ) :
    ∑ k ∈ Finset.range N, eps k ≤ eps 0 / (1 - q) := by
  have h_term : ∀ M : ℕ, ∑ k ∈ Finset.range M, eps k ≤ ∑ k ∈ Finset.range M, eps 0 * q ^ k := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hm := rg_remainder_geometric_decay eps q hq_nonneg h_contract m
      linarith
  have h_factor : ∀ M : ℕ, ∑ k ∈ Finset.range M, eps 0 * q ^ k =
      eps 0 * ∑ k ∈ Finset.range M, q ^ k := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have h_tN := h_term N
  have h_fN := h_factor N
  have h_geom := geom_sum_le_inv_one_sub q hq_nonneg hq_lt_one N
  have h_mul : eps 0 * ∑ k ∈ Finset.range N, q ^ k ≤ eps 0 * (1 / (1 - q)) :=
    mul_le_mul_of_nonneg_left h_geom heps0
  have h_div : eps 0 * (1 / (1 - q)) = eps 0 / (1 - q) := by ring
  linarith

theorem rg_contraction_preserves_mass_gap (Δ eps : ℕ → ℝ) (q : ℝ)
    (heps0 : 0 ≤ eps 0) (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1)
    (h_step : ∀ k : ℕ, Δ k - eps k ≤ Δ (k + 1))
    (h_contract : ∀ k : ℕ, eps (k + 1) ≤ q * eps k)
    (h_small_init : eps 0 < (1 - q) * Δ 0) (N : ℕ) :
    eps 0 / (1 - q) < Δ 0 ∧
    0 < Δ 0 - eps 0 / (1 - q) ∧
    Δ 0 - eps 0 / (1 - q) ≤ Δ N := by
  have h1q_pos : 0 < 1 - q := by linarith
  have h_eps_lt : eps 0 / (1 - q) < Δ 0 := (div_lt_iff₀ h1q_pos).mpr (by linarith)
  have h_sum_bound := rg_partial_sum_uniform_bound eps q heps0 hq_nonneg hq_lt_one h_contract N
  have h_gap_lb : ∀ M : ℕ, Δ 0 - ∑ k ∈ Finset.range M, eps k ≤ Δ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm := h_step m
      linarith
  have h_lbN := h_gap_lb N
  refine ⟨h_eps_lt, by linarith, by linarith⟩

end CyclicalGeometricRGContraction
