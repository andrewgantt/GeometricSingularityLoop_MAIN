import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Haar-Measure Plaquette Expectation & O(a_k) Rotational Anisotropy Bound (`HaarPlaquetteAnisotropyBound.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (19th Lean 4 Module — Haar Plaquette Anisotropy Bound)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open BigOperators Finset

namespace CyclicalGeometricHaarAnisotropy

structure NormalizedHaarExpectation (G : Type*) where
  expect : (G → ℝ) → ℝ
  expect_sub : ∀ f g : G → ℝ, expect (fun U => f U - g U) = expect f - expect g
  expect_const : ∀ c : ℝ, expect (fun _ => c) = c
  expect_mono : ∀ f g : G → ℝ, (∀ U, f U ≤ g U) → expect f ≤ expect g

lemma haar_abs_expect_le {G : Type*} (H : NormalizedHaarExpectation G)
    (f : G → ℝ) (M : ℝ) (h_bound : ∀ U : G, |f U| ≤ M) :

    |H.expect f| ≤ M := by
  have h_lower : ∀ U : G, -M ≤ f U := fun U => (abs_le.mp (h_bound U)).1
  have h_upper : ∀ U : G, f U ≤ M := fun U => (abs_le.mp (h_bound U)).2
  have h_el := H.expect_mono (fun _ => -M) f h_lower
  have h_eu := H.expect_mono f (fun _ => M) h_upper
  rw [H.expect_const (-M)] at h_el
  rw [H.expect_const M] at h_eu
  exact abs_le.mpr ⟨h_el, h_eu⟩

def dyadicSpacing (a₀ : ℝ) (k : ℕ) : ℝ :=
  a₀ / (2 : ℝ) ^ k

theorem quadratic_anisotropy_le_linear (a_k K_aniso K_rot : ℝ)
    (ha_nonneg : 0 ≤ a_k) (ha_le_one : a_k ≤ 1)
    (hK_nonneg : 0 ≤ K_aniso) (hK_le : K_aniso ≤ K_rot) :
    K_aniso * a_k ^ 2 ≤ K_rot * a_k := by
  have ha2_le_a : a_k ^ 2 ≤ a_k := by
    have : a_k ^ 2 = a_k * a_k := sq a_k
    rw [this]
    nlinarith
  have h1 : K_aniso * a_k ^ 2 ≤ K_aniso * a_k :=
    mul_le_mul_of_nonneg_left ha2_le_a hK_nonneg
  have h2 : K_aniso * a_k ≤ K_rot * a_k :=
    mul_le_mul_of_nonneg_right hK_le ha_nonneg
  linarith

theorem haar_schwinger_anisotropy_bound {G X : Type*}
    (H : NormalizedHaarExpectation G)
    (O_lat : ℕ → X → G → ℝ) (R : X → X) (x : X) (K_rot a₀ : ℝ)
    (h_pointwise : ∀ (k : ℕ) (U : G),

      |O_lat k (R x) U - O_lat k x U| ≤ K_rot * dyadicSpacing a₀ k)
    (k : ℕ) :

    |H.expect (O_lat k (R x)) - H.expect (O_lat k x)| ≤ K_rot * dyadicSpacing a₀ k := by
  have h_sub : H.expect (O_lat k (R x)) - H.expect (O_lat k x) =
      H.expect (fun U => O_lat k (R x) U - O_lat k x U) :=
    (H.expect_sub (O_lat k (R x)) (O_lat k x)).symm
  rw [h_sub]
  exact haar_abs_expect_le H (fun U => O_lat k (R x) U - O_lat k x U)
    (K_rot * dyadicSpacing a₀ k) (h_pointwise k)

end CyclicalGeometricHaarAnisotropy
