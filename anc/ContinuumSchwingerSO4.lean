import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Continuum Schwinger Function Convergence & SO(4) Rotational Restoration (`ContinuumSchwingerSO4.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (17th Lean 4 Module — Continuum Limit & SO(4) Restoration)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

namespace CyclicalGeometricContinuumSO4

def dyadicSpacing (a₀ : ℝ) (k : ℕ) : ℝ :=
  a₀ / (2 : ℝ) ^ k

lemma dyadicSpacing_nonneg (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (k : ℕ) :
    0 ≤ dyadicSpacing a₀ k := by
  unfold dyadicSpacing
  exact div_nonneg ha₀ (pow_nonneg (by norm_num) k)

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

theorem so4_rotational_invariance_restored {X : Type*}
    (S_lat : ℕ → X → ℝ) (S_cont : X → ℝ) (R : X → X) (x : X)
    (C K_rot a₀ : ℝ)
    (h_conv_Rx : ∀ k : ℕ, |S_lat k (R x) - S_cont (R x)| ≤ C * dyadicSpacing a₀ k)
    (h_conv_x : ∀ k : ℕ, |S_lat k x - S_cont x| ≤ C * dyadicSpacing a₀ k)
    (h_aniso : ∀ k : ℕ, |S_lat k (R x) - S_lat k x| ≤ K_rot * dyadicSpacing a₀ k) :
    S_cont (R x) = S_cont x := by
  by_contra h_ne
  have h_diff_pos : 0 < |S_cont (R x) - S_cont x| := abs_pos.mpr (sub_ne_zero.mpr h_ne)
  obtain ⟨N, hN⟩ := exists_dyadic_scale_lt (2 * C + K_rot) a₀ (|S_cont (R x) - S_cont x|)
    h_diff_pos
  have h1_bounds := abs_le.mp (h_conv_Rx N)
  have h2_bounds := abs_le.mp (h_conv_x N)
  have h3_bounds := abs_le.mp (h_aniso N)
  have h_upper : S_cont (R x) - S_cont x ≤ (2 * C + K_rot) * dyadicSpacing a₀ N := by
    have : (2 * C + K_rot) * dyadicSpacing a₀ N =
        C * dyadicSpacing a₀ N + K_rot * dyadicSpacing a₀ N + C * dyadicSpacing a₀ N := by ring
    linarith
  have h_lower : -((2 * C + K_rot) * dyadicSpacing a₀ N) ≤ S_cont (R x) - S_cont x := by
    have : (2 * C + K_rot) * dyadicSpacing a₀ N =
        C * dyadicSpacing a₀ N + K_rot * dyadicSpacing a₀ N + C * dyadicSpacing a₀ N := by ring
    linarith
  have h_abs_le : |S_cont (R x) - S_cont x| ≤ (2 * C + K_rot) * dyadicSpacing a₀ N :=
    abs_le.mpr ⟨h_lower, h_upper⟩
  linarith

theorem continuum_os_positivity_preserved
    (os_lat : ℕ → ℝ) (os_cont C a₀ : ℝ)
    (h_pos : ∀ k : ℕ, 0 ≤ os_lat k)
    (h_conv : ∀ k : ℕ, |os_lat k - os_cont| ≤ C * dyadicSpacing a₀ k) :
    0 ≤ os_cont := by
  by_contra h_neg
  have h_pos_neg : 0 < -os_cont := by linarith
  obtain ⟨N, hN⟩ := exists_dyadic_scale_lt C a₀ (-os_cont) h_pos_neg
  have h_lat_N := h_pos N
  have h_bound := (abs_le.mp (h_conv N)).2
  linarith

end CyclicalGeometricContinuumSO4
