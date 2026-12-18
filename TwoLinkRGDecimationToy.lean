import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Discrete 2-Link / 1-Plaquette RG Decimation Toy Model (`TwoLinkRGDecimationToy.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (21st Lean 4 Module — 2-Link Migdal–Kadanoff RG Decimation)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open BigOperators Finset

namespace CyclicalGeometricRGDecimationToy

def decimateStep (c : ℝ) : ℝ :=
  c ^ 2

def decimateFlow (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => decimateStep (decimateFlow c₀ k)

lemma decimate_contracts_on_interval (c q : ℝ)
    (hc_nonneg : 0 ≤ c) (hc_le_q : c ≤ q) (hq_le_one : q ≤ 1) :
    0 ≤ decimateStep c ∧
    decimateStep c ≤ q * c ∧
    decimateStep c ≤ q := by
  unfold decimateStep
  have hq_nonneg : 0 ≤ q := le_trans hc_nonneg hc_le_q
  have hc2_nonneg : 0 ≤ c ^ 2 := sq_nonneg c
  have hc2_le_qc : c ^ 2 ≤ q * c := by
    have : c ^ 2 = c * c := sq c
    rw [this]
    exact mul_le_mul_of_nonneg_right hc_le_q hc_nonneg
  have hqc_le_q : q * c ≤ q := by
    calc q * c ≤ q * q := mul_le_mul_of_nonneg_left hc_le_q hq_nonneg
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hq_le_one hq_nonneg
      _ = q := mul_one q
  refine ⟨hc2_nonneg, hc2_le_qc, le_trans hc2_le_qc hqc_le_q⟩

theorem decimateFlow_contracts_all_scales (c₀ q : ℝ)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_le_q : c₀ ≤ q) (hq_le_one : q ≤ 1) :
    ∀ k : ℕ,
      0 ≤ decimateFlow c₀ k ∧
      decimateFlow c₀ k ≤ q ∧
      decimateFlow c₀ (k + 1) ≤ q * decimateFlow c₀ k := by
  intro k
  induction k with
  | zero =>
    dsimp [decimateFlow]
    have h0 := decimate_contracts_on_interval c₀ q hc₀_nonneg hc₀_le_q hq_le_one
    exact ⟨hc₀_nonneg, hc₀_le_q, h0.2.1⟩
  | succ n ih =>
    dsimp [decimateFlow]
    have hn := decimate_contracts_on_interval (decimateFlow c₀ n) q ih.1 ih.2.1 hq_le_one
    have hn1 := decimate_contracts_on_interval (decimateStep (decimateFlow c₀ n)) q hn.1 hn.2.2 hq_le_one
    exact ⟨hn.1, hn.2.2, hn1.2.1⟩

theorem crossover_numerical_benchmark :
    let c₀ : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let Δ₀ : ℝ := 1 / 2
    (∀ k : ℕ, decimateFlow c₀ (k + 1) ≤ q * decimateFlow c₀ k) ∧
    c₀ / (1 - q) = 1 / 3 ∧
    0 < Δ₀ - c₀ / (1 - q) := by
  intro c₀ q Δ₀
  have h_all := decimateFlow_contracts_all_scales c₀ q (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun k => (h_all k).2.2, ?_, ?_⟩
  · dsimp [c₀, q]
    norm_num
  · dsimp [c₀, q, Δ₀]
    norm_num

end CyclicalGeometricRGDecimationToy
