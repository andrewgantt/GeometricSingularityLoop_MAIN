import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 4D 6-Plaquette Link-Sharing Coupling & Bianchi Perturbation Toy (`FourDPlaquetteBianchiToy.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (22nd Lean 4 Module — 4D Plaquette-Sharing Bianchi Toy)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

namespace CyclicalGeometricFourDBianchi

def plaquettesPerLink (D : ℕ) : ℕ :=
  2 * (D - 1)

def transversePlaquettes (D : ℕ) : ℕ :=
  plaquettesPerLink D - 2

theorem plaquette_incidence_2d_vs_4d :
    plaquettesPerLink 2 = 2 ∧
    transversePlaquettes 2 = 0 ∧
    plaquettesPerLink 4 = 6 ∧
    transversePlaquettes 4 = 4 := by
  unfold transversePlaquettes plaquettesPerLink
  norm_num

def decimateStep4D (c δ_4D : ℝ) : ℝ :=
  c ^ 2 + δ_4D

theorem fourD_bianchi_contraction_bound (c δ_4D q₀ η_Bianchi q : ℝ)
    (hc_nonneg : 0 ≤ c) (hc_le : c ≤ q₀)
    (hδ_nonneg : 0 ≤ δ_4D) (hδ_le : δ_4D ≤ η_Bianchi * c)
    (hη_nonneg : 0 ≤ η_Bianchi)
    (hq_sum : q₀ + η_Bianchi ≤ q) (hq_lt_one : q < 1) :
    0 ≤ decimateStep4D c δ_4D ∧
    decimateStep4D c δ_4D ≤ q * c ∧
    decimateStep4D c δ_4D ≤ q := by
  unfold decimateStep4D
  have hq₀_nonneg : 0 ≤ q₀ := le_trans hc_nonneg hc_le
  have hq_nonneg : 0 ≤ q := by linarith
  have hc2_le : c ^ 2 ≤ q₀ * c := by
    have : c ^ 2 = c * c := sq c
    rw [this]
    exact mul_le_mul_of_nonneg_right hc_le hc_nonneg
  have h_sum_le : c ^ 2 + δ_4D ≤ (q₀ + η_Bianchi) * c := by
    have : (q₀ + η_Bianchi) * c = q₀ * c + η_Bianchi * c := by ring
    linarith
  have h_qc_le : (q₀ + η_Bianchi) * c ≤ q * c :=
    mul_le_mul_of_nonneg_right hq_sum hc_nonneg
  have h_le_qc : c ^ 2 + δ_4D ≤ q * c := le_trans h_sum_le h_qc_le
  have h_qc_le_q : q * c ≤ q := by
    have hc_le_one : c ≤ 1 := by linarith
    calc q * c ≤ q * 1 := mul_le_mul_of_nonneg_left hc_le_one hq_nonneg
      _ = q := mul_one q
  refine ⟨by positivity, h_le_qc, le_trans h_le_qc h_qc_le_q⟩

theorem fourD_numerical_benchmark :
    let c : ℝ := 1 / 4
    let δ_4D : ℝ := 1 / 8
    let q : ℝ := 3 / 4
    decimateStep4D c δ_4D = 3 / 16 ∧
    decimateStep4D c δ_4D ≤ q * c ∧
    q < 1 := by
  intro c δ_4D q
  unfold decimateStep4D
  dsimp [c, δ_4D, q]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end CyclicalGeometricFourDBianchi
