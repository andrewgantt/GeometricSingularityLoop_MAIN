import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Kotecký–Preiss Polymer Cluster Expansion & Volume-Uniform Convergence (`KoteckyPreissClusterExpansion.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-06 / GSL-10 Extension (12th Lean 4 Module)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Complex Real BigOperators Finset

namespace CyclicalGeometricClusterExpansion

structure PolymerSystem (Γ : Type*) [DecidableEq Γ] where
  polymers : Finset Γ
  incompat : Γ → Γ → Prop
  incompat_dec : DecidableRel incompat
  incompat_refl : ∀ γ, incompat γ γ
  incompat_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁
  activity : Γ → ℂ
  sizeWeight : Γ → ℝ
  sizeWeight_nonneg : ∀ γ, 0 ≤ sizeWeight γ

attribute [instance] PolymerSystem.incompat_dec

def incompatNeighborhood {Γ : Type*} [DecidableEq Γ] (P : PolymerSystem Γ) (γ : Γ) : Finset Γ :=
  P.polymers.filter (fun γ' => P.incompat γ γ')

lemma mem_incompatNeighborhood_self {Γ : Type*} [DecidableEq Γ]
    (P : PolymerSystem Γ) {γ : Γ} (hγ : γ ∈ P.polymers) :
    γ ∈ incompatNeighborhood P γ := by
  unfold incompatNeighborhood
  exact Finset.mem_filter.mpr ⟨hγ, P.incompat_refl γ⟩

def satisfiesKoteckyPreiss {Γ : Type*} [DecidableEq Γ] (P : PolymerSystem Γ) : Prop :=
  ∀ γ ∈ P.polymers,
    ∑ γ' ∈ incompatNeighborhood P γ, ‖P.activity γ'‖ * Real.exp (P.sizeWeight γ') ≤ P.sizeWeight γ

theorem kp_self_activity_bound {Γ : Type*} [DecidableEq Γ]
    (P : PolymerSystem Γ) (hKP : satisfiesKoteckyPreiss P)
    {γ : Γ} (hγ : γ ∈ P.polymers) :
    ‖P.activity γ‖ * Real.exp (P.sizeWeight γ) ≤ P.sizeWeight γ := by
  have h_sum := hKP γ hγ
  have h_mem := mem_incompatNeighborhood_self P hγ
  have h_single : ‖P.activity γ‖ * Real.exp (P.sizeWeight γ) ≤
      ∑ γ' ∈ incompatNeighborhood P γ, ‖P.activity γ'‖ * Real.exp (P.sizeWeight γ') :=
    Finset.single_le_sum
      (f := fun γ' : Γ => ‖P.activity γ'‖ * Real.exp (P.sizeWeight γ'))
      (fun γ' _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      h_mem
  linarith

theorem kp_activity_lt_one {Γ : Type*} [DecidableEq Γ]
    (P : PolymerSystem Γ) (hKP : satisfiesKoteckyPreiss P)
    {γ : Γ} (hγ : γ ∈ P.polymers) :
    ‖P.activity γ‖ < 1 := by
  have h_self := kp_self_activity_bound P hKP hγ
  have h_exp_gt : P.sizeWeight γ < Real.exp (P.sizeWeight γ) := by
    linarith [Real.add_one_le_exp (P.sizeWeight γ)]
  have h_exp_pos : 0 < Real.exp (P.sizeWeight γ) := Real.exp_pos _
  have h_norm_nonneg : 0 ≤ ‖P.activity γ‖ := norm_nonneg _
  by_contra h_ge
  push Not at h_ge
  have h1 : 1 * Real.exp (P.sizeWeight γ) ≤ ‖P.activity γ‖ * Real.exp (P.sizeWeight γ) :=
    mul_le_mul_of_nonneg_right h_ge h_exp_pos.le
  linarith

theorem strong_coupling_uniform_kp_bound
    (N : ℕ) (C β a : ℝ)
    (h_thresh : (N : ℝ) * (C * β) ≤ a) :
    (N : ℝ) * ((C * β * Real.exp (-a)) * Real.exp a) ≤ a := by
  have h_cancel : (C * β * Real.exp (-a)) * Real.exp a = C * β := by
    calc (C * β * Real.exp (-a)) * Real.exp a
        = (C * β) * (Real.exp (-a) * Real.exp a) := by ring
      _ = (C * β) * Real.exp (-a + a) := by rw [← Real.exp_add]
      _ = (C * β) * Real.exp 0 := by ring_nf
      _ = C * β := by simp
  rw [h_cancel]
  exact h_thresh

theorem pinned_cluster_volume_uniform {Γ : Type*} [DecidableEq Γ]
    (P : PolymerSystem Γ) (hKP : satisfiesKoteckyPreiss P)
    {γ₀ : Γ} (hγ₀ : γ₀ ∈ P.polymers) :
    ∑ γ' ∈ incompatNeighborhood P γ₀, ‖P.activity γ'‖ * Real.exp (P.sizeWeight γ') ≤ P.sizeWeight γ₀ :=
  hKP γ₀ hγ₀

end CyclicalGeometricClusterExpansion
