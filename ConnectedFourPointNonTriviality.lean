import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Connected 4-Point Cumulant (S₄ᶜ ≠ 0) & Interacting Non-Triviality Bound (`ConnectedFourPointNonTriviality.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (20th Lean 4 Module — Connected 4-Point Cumulant Non-Triviality)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

namespace CyclicalGeometricFourPointCumulant

def ursellFourPoint (S₄ S₁₂ S₃₄ S₁₃ S₂₄ S₁₄ S₂₃ : ℝ) : ℝ :=
  S₄ - (S₁₂ * S₃₄ + S₁₃ * S₂₄ + S₁₄ * S₂₃)

def coincidentCumulant (S₄ S₂ : ℝ) : ℝ :=
  S₄ - 3 * S₂ ^ 2

theorem ursell_coincident_eq (S₄ S₂ : ℝ) :
    ursellFourPoint S₄ S₂ S₂ S₂ S₂ S₂ S₂ = coincidentCumulant S₄ S₂ := by
  unfold ursellFourPoint coincidentCumulant
  ring

theorem compact_observable_cumulant_strictly_neg (S₄ S₂ : ℝ)
    (h_bounded : S₄ ≤ S₂) (h_var_gt : 1 / 3 < S₂) :
    coincidentCumulant S₄ S₂ ≤ S₂ * (1 - 3 * S₂) ∧
    coincidentCumulant S₄ S₂ < 0 ∧
    coincidentCumulant S₄ S₂ ≠ 0 := by
  unfold coincidentCumulant
  have hS₂_pos : 0 < S₂ := by linarith
  have h_one_sub_neg : 1 - 3 * S₂ < 0 := by linarith
  have h_prod_neg : S₂ * (1 - 3 * S₂) < 0 := mul_neg_of_pos_of_neg hS₂_pos h_one_sub_neg
  have h_alg : S₂ - 3 * S₂ ^ 2 = S₂ * (1 - 3 * S₂) := by ring
  have h_le : S₄ - 3 * S₂ ^ 2 ≤ S₂ * (1 - 3 * S₂) := by linarith
  refine ⟨h_le, by linarith, ne_of_lt (by linarith)⟩

def dyadicSpacing (a₀ : ℝ) (k : ℕ) : ℝ :=
  a₀ / (2 : ℝ) ^ k

lemma exists_dyadic_scale_lt (C a₀ eps : ℝ) (heps : 0 < eps) :
    ∃ K : ℕ, C * dyadicSpacing a₀ K < eps := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C * a₀ / eps)
  refine ⟨K, ?_⟩
  unfold dyadicSpacing
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
  have hK_lt_pow : (K : ℝ) < (2 : ℝ) ^ K := by
    have h_nat : K < 2 ^ K := Nat.lt_two_pow_self
    exact_mod_cast h_nat
  have h_ca_lt : C * a₀ < eps * (2 : ℝ) ^ K := by
    have h1 : C * a₀ < eps * (K : ℝ) := by linarith [(div_lt_iff₀ heps).mp hK]
    have h2 : eps * (K : ℝ) < eps * (2 : ℝ) ^ K := mul_lt_mul_of_pos_left hK_lt_pow heps
    linarith
  have h_eq : C * (a₀ / (2 : ℝ) ^ K) = (C * a₀) / (2 : ℝ) ^ K := by ring
  rw [h_eq, div_lt_iff₀ h2K_pos]
  linarith

theorem continuum_cumulant_nontrivial_preserved
    (S4c_lat : ℕ → ℝ) (S4c_cont c_int C a₀ : ℝ)
    (hc_pos : 0 < c_int)
    (h_uniform : ∀ k : ℕ, c_int ≤ |S4c_lat k|)
    (h_conv : ∀ k : ℕ, |S4c_lat k - S4c_cont| ≤ C * dyadicSpacing a₀ k) :
    c_int ≤ |S4c_cont| ∧ S4c_cont ≠ 0 := by
  have h_ge : c_int ≤ |S4c_cont| := by
    by_contra h_lt
    push Not at h_lt
    have h_gap_pos : 0 < c_int - |S4c_cont| := by linarith
    obtain ⟨N, hN⟩ := exists_dyadic_scale_lt C a₀ (c_int - |S4c_cont|) h_gap_pos
    have h_uN := h_uniform N
    have h_cN := h_conv N
    have h_tri : |S4c_lat N| ≤ |S4c_lat N - S4c_cont| + |S4c_cont| := by
      have h_id : S4c_lat N = (S4c_lat N - S4c_cont) + S4c_cont := by ring
      calc |S4c_lat N| = |(S4c_lat N - S4c_cont) + S4c_cont| := by rw [← h_id]
        _ ≤ |S4c_lat N - S4c_cont| + |S4c_cont| := abs_add_le _ _
    linarith
  refine ⟨h_ge, ?_⟩
  intro h0
  rw [h0, abs_zero] at h_ge
  linarith

end CyclicalGeometricFourPointCumulant
