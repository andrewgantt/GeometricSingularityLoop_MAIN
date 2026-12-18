import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic

noncomputable section
open Complex Real
namespace CyclicalGeometricMultiBody

structure SingleManifoldState where u_comp : ℂ; d_comp : ℂ
def singleNormSq (Ψ : SingleManifoldState) : ℝ := Complex.normSq Ψ.u_comp + Complex.normSq Ψ.d_comp

structure TwoManifoldState where uu : ℂ; ud : ℂ; du : ℂ; dd : ℂ
def twoNormSq (Φ : TwoManifoldState) : ℝ := Complex.normSq Φ.uu + Complex.normSq Φ.ud + Complex.normSq Φ.du + Complex.normSq Φ.dd

def tensorProd (Ψ₁ Ψ₂ : SingleManifoldState) : TwoManifoldState :=
  { uu := Ψ₁.u_comp * Ψ₂.u_comp, ud := Ψ₁.u_comp * Ψ₂.d_comp, du := Ψ₁.d_comp * Ψ₂.u_comp, dd := Ψ₁.d_comp * Ψ₂.d_comp }

theorem tensor_prod_normSq (Ψ₁ Ψ₂ : SingleManifoldState) :
    twoNormSq (tensorProd Ψ₁ Ψ₂) = singleNormSq Ψ₁ * singleNormSq Ψ₂ := by
  unfold twoNormSq singleNormSq tensorProd; simp only [Complex.normSq_mul]; ring

def entangledSinglet (Ψ₁ Ψ₂ : SingleManifoldState) : TwoManifoldState :=
  let s := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  { uu := s * (Ψ₁.u_comp * Ψ₂.u_comp - Ψ₂.u_comp * Ψ₁.u_comp)
    ud := s * (Ψ₁.u_comp * Ψ₂.d_comp - Ψ₂.u_comp * Ψ₁.d_comp)
    du := s * (Ψ₁.d_comp * Ψ₂.u_comp - Ψ₂.d_comp * Ψ₁.u_comp)
    dd := s * (Ψ₁.d_comp * Ψ₂.d_comp - Ψ₂.d_comp * Ψ₁.d_comp) }

def entanglementDet (Φ : TwoManifoldState) : ℂ := Φ.uu * Φ.dd - Φ.ud * Φ.du

theorem separable_state_det_zero (Φ_A Φ_B : SingleManifoldState) : entanglementDet (tensorProd Φ_A Φ_B) = 0 := by
  unfold entanglementDet tensorProd; ring

theorem bell_singlet_non_separable :
    let Ψ₁ : SingleManifoldState := ⟨1, 0⟩
    let Ψ₂ : SingleManifoldState := ⟨0, 1⟩
    (entanglementDet (entangledSinglet Ψ₁ Ψ₂) = 1 / 2 ∧
      ∀ Φ_A Φ_B : SingleManifoldState, entangledSinglet Ψ₁ Ψ₂ ≠ tensorProd Φ_A Φ_B) := by
  intro Ψ₁ Ψ₂
  have h_det : entanglementDet (entangledSinglet Ψ₁ Ψ₂) = 1 / 2 := by
    unfold entanglementDet entangledSinglet; dsimp [Ψ₁, Ψ₂]; simp only [mul_one, mul_zero, sub_zero, zero_sub]
    have h_alg : -(((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -1)) =
        (((1 / Real.sqrt 2) * (1 / Real.sqrt 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h_alg]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 1 / 2 := by rw [h2]
    rw [hsq]; push_cast; ring
  refine ⟨h_det, fun Φ_A Φ_B h_eq => ?_⟩
  have h0 := congrArg entanglementDet h_eq
  rw [h_det, separable_state_det_zero] at h0; norm_num at h0

def comptonShift (h m c θ : ℝ) : ℝ := (h / (m * c)) * (1 - Real.cos θ)
theorem compton_shift_nonneg (h m c θ : ℝ) (h_pos : 0 < h / (m * c)) : 0 ≤ comptonShift h m c θ := by
  unfold comptonShift; exact mul_nonneg (le_of_lt h_pos) (by linarith [Real.cos_le_one θ])
theorem compton_shift_le_two_lambda (h m c θ : ℝ) (h_pos : 0 < h / (m * c)) : comptonShift h m c θ ≤ 2 * (h / (m * c)) := by
  unfold comptonShift; have := Real.neg_one_le_cos θ; nlinarith
theorem compton_shift_zero (h m c : ℝ) : comptonShift h m c 0 = 0 := by unfold comptonShift; rw [Real.cos_zero]; ring
theorem compton_shift_pi (h m c : ℝ) : comptonShift h m c Real.pi = 2 * (h / (m * c)) := by
  unfold comptonShift; rw [Real.cos_pi]; ring

end CyclicalGeometricMultiBody
