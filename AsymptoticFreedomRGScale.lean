import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Perturbative SU(3) Asymptotic Freedom & Dimensional Transmutation (`AsymptoticFreedomRGScale.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (13th Lean 4 Module — Perturbative RG Scaling)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
- **Scope Note:** Formalizes exact one-loop perturbative RG scaling and dimensional transmutation
  for pure-glue SU(3); does not claim a non-perturbative proof of the Clay Millennium Problem.
-/

noncomputable section

open Real

namespace CyclicalGeometricRGScale

def su3BetaZero : ℝ :=
  11 / (16 * Real.pi ^ 2)

theorem su3_b0_pos : 0 < su3BetaZero := by
  unfold su3BetaZero
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

def rgInvariantLambda (a g_s : ℝ) : ℝ :=
  (1 / a) * Real.exp (-(1 / (2 * su3BetaZero * g_s ^ 2)))

def runningCouplingSq (a Λ_qcd : ℝ) : ℝ :=
  1 / (2 * su3BetaZero * Real.log (1 / (a * Λ_qcd)))

theorem rg_lambda_pos (a g_s : ℝ) (ha : 0 < a) :
    0 < rgInvariantLambda a g_s := by
  unfold rgInvariantLambda
  exact mul_pos (one_div_pos.mpr ha) (Real.exp_pos _)

theorem asymptotic_freedom_monotone (a₁ a₂ Λ_qcd : ℝ)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (hΛ : 0 < Λ_qcd) (ha₂Λ : a₂ * Λ_qcd < 1) :
    0 < runningCouplingSq a₁ Λ_qcd ∧
    runningCouplingSq a₁ Λ_qcd < runningCouplingSq a₂ Λ_qcd := by
  unfold runningCouplingSq
  have hb₀ : 0 < su3BetaZero := su3_b0_pos
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha₁₂
  have h_prod1_pos : 0 < a₁ * Λ_qcd := mul_pos ha₁ hΛ
  have h_prod2_pos : 0 < a₂ * Λ_qcd := mul_pos ha₂ hΛ
  have h_prod_lt : a₁ * Λ_qcd < a₂ * Λ_qcd := mul_lt_mul_of_pos_right ha₁₂ hΛ
  have h_inv2_gt_one : 1 < 1 / (a₂ * Λ_qcd) := one_lt_one_div h_prod2_pos ha₂Λ
  have h_inv_lt : 1 / (a₂ * Λ_qcd) < 1 / (a₁ * Λ_qcd) :=
    one_div_lt_one_div_of_lt h_prod1_pos h_prod_lt
  have h_log2_pos : 0 < Real.log (1 / (a₂ * Λ_qcd)) := Real.log_pos h_inv2_gt_one
  have h_log_lt : Real.log (1 / (a₂ * Λ_qcd)) < Real.log (1 / (a₁ * Λ_qcd)) :=
    Real.log_lt_log (by linarith) h_inv_lt
  have h_den2_pos : 0 < 2 * su3BetaZero * Real.log (1 / (a₂ * Λ_qcd)) := by positivity
  have h_den_lt : 2 * su3BetaZero * Real.log (1 / (a₂ * Λ_qcd)) <
      2 * su3BetaZero * Real.log (1 / (a₁ * Λ_qcd)) :=
    mul_lt_mul_of_pos_left h_log_lt (by positivity)
  have h_den1_pos : 0 < 2 * su3BetaZero * Real.log (1 / (a₁ * Λ_qcd)) :=
    lt_trans h_den2_pos h_den_lt
  refine ⟨one_div_pos.mpr h_den1_pos, ?_⟩
  exact one_div_lt_one_div_of_lt h_den2_pos h_den_lt

def latticeMassGapRG (c_gap g_s : ℝ) : ℝ :=
  c_gap * Real.exp (-(1 / (2 * su3BetaZero * g_s ^ 2)))

theorem physical_mass_gap_scale_invariant (c_gap a g_s : ℝ) (hc : 0 < c_gap) (ha : 0 < a) :
    latticeMassGapRG c_gap g_s / a = c_gap * rgInvariantLambda a g_s ∧
    0 < latticeMassGapRG c_gap g_s / a := by
  unfold latticeMassGapRG rgInvariantLambda
  have h_eq : c_gap * Real.exp (-(1 / (2 * su3BetaZero * g_s ^ 2))) / a =
      c_gap * ((1 / a) * Real.exp (-(1 / (2 * su3BetaZero * g_s ^ 2)))) := by
    ring
  rw [h_eq]
  refine ⟨rfl, ?_⟩
  exact mul_pos hc (mul_pos (one_div_pos.mpr ha) (Real.exp_pos _))

end CyclicalGeometricRGScale
