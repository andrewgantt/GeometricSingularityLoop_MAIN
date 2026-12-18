import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section

open Real

namespace CyclicalGeometricQED_Taylor

def phaseAlpha (p : ℝ) : ℝ :=
  (Real.pi / 2) * Real.sin (Real.pi * p / 2)

def energyRot (p : ℝ) : ℝ :=
  (Real.sin (Real.pi * p / 4)) ^ 2 * (Real.sin (phaseAlpha p)) ^ 2

lemma sin_add_pi_div_four_exact (x : ℝ) :
    Real.sin (x + Real.pi / 4) = (Real.sin x + Real.cos x) / Real.sqrt 2 := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
  calc
    (Real.sin x * (Real.sqrt 2 / 2) + Real.cos x * (Real.sqrt 2 / 2)) * Real.sqrt 2
      = (Real.sin x + Real.cos x) * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
    _ = (Real.sin x + Real.cos x) * 2 / 2 := by rw [hsq]
    _ = Real.sin x + Real.cos x := by ring

lemma mod_factor_shifted (δp : ℝ) :
    (Real.sin (Real.pi * (1 + δp) / 4)) ^ 2 = (1 + Real.sin (Real.pi * δp / 2)) / 2 := by
  have h_split : Real.pi * (1 + δp) / 4 = Real.pi * δp / 4 + Real.pi / 4 := by ring
  rw [h_split, sin_add_pi_div_four_exact]
  have h_sq : ((Real.sin (Real.pi * δp / 4) + Real.cos (Real.pi * δp / 4)) / Real.sqrt 2) ^ 2 =
      ((Real.sin (Real.pi * δp / 4)) ^ 2 + (Real.cos (Real.pi * δp / 4)) ^ 2 +
        2 * Real.sin (Real.pi * δp / 4) * Real.cos (Real.pi * δp / 4)) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h_sq, Real.sin_sq_add_cos_sq]
  have h_double : Real.pi * δp / 2 = 2 * (Real.pi * δp / 4) := by ring
  rw [h_double, Real.sin_two_mul]

lemma alpha_shifted (δp : ℝ) :
    phaseAlpha (1 + δp) = (Real.pi / 2) * Real.cos (Real.pi * δp / 2) := by
  unfold phaseAlpha
  have h_split : Real.pi * (1 + δp) / 2 = Real.pi * δp / 2 + Real.pi / 2 := by ring
  rw [h_split, Real.sin_add_pi_div_two]

theorem energyRot_shifted_exact (δp : ℝ) :
    energyRot (1 + δp) =
      (1 / 2) * (1 + Real.sin (Real.pi * δp / 2)) *
        (Real.sin ((Real.pi / 2) * Real.cos (Real.pi * δp / 2))) ^ 2 := by
  unfold energyRot
  rw [mod_factor_shifted, alpha_shifted]
  ring

lemma sin_le_id_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
    fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
  have hm : MonotoneOn (fun s => s - Real.sin s) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (continuous_id.sub Real.continuous_sin).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hd t).deriv]; linarith [Real.cos_le_one t])
  have h0 := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  norm_num at h0
  linarith

lemma one_sub_sq_div_two_le_cos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 * (1 / 2))) (t - Real.sin t) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    convert (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hp.mul_const (1 / 2 : ℝ))) using 1
    norm_num; ring
  have hc : Continuous (fun s : ℝ => Real.cos s - (1 - s ^ 2 * (1 / 2))) :=
    Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).mul continuous_const))
  have hm : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 * (1 / 2))) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t).deriv]
        linarith [sin_le_id_of_nonneg (le_of_lt ht.1)])
  have h0 := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  norm_num at h0
  linarith

lemma sub_cube_div_six_le_sin_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.sin s - (s - s ^ 3 * (1 / 6)))
      (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub (hp.mul_const (1 / 6 : ℝ))) using 1
    norm_num; ring
  have hc : Continuous (fun s : ℝ => Real.sin s - (s - s ^ 3 * (1 / 6))) :=
    Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).mul continuous_const))
  have hm : MonotoneOn (fun s => Real.sin s - (s - s ^ 3 * (1 / 6))) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t).deriv]
        linarith [one_sub_sq_div_two_le_cos_of_nonneg (le_of_lt ht.1)])
  have h0 := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  norm_num at h0
  linarith

lemma cos_le_one_sub_sq_add_fourth_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => (1 - s ^ 2 * (1 / 2) + s ^ 4 * (1 / 24)) - Real.cos s)
      (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) ((4 : ℕ) * t ^ (4 - 1)) t := hasDerivAt_pow 4 t
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hp2.mul_const (1 / 2 : ℝ))).add
      (hp4.mul_const (1 / 24 : ℝ))).sub (Real.hasDerivAt_cos t) using 1
    norm_num; ring
  have hc : Continuous (fun s : ℝ => (1 - s ^ 2 * (1 / 2) + s ^ 4 * (1 / 24)) - Real.cos s) :=
    ((continuous_const.sub ((continuous_pow 2).mul continuous_const)).add
      ((continuous_pow 4).mul continuous_const)).sub Real.continuous_cos
  have hm : MonotoneOn (fun s => (1 - s ^ 2 * (1 / 2) + s ^ 4 * (1 / 24)) - Real.cos s) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t).deriv]
        linarith [sub_cube_div_six_le_sin_of_nonneg (le_of_lt ht.1)])
  have h0 := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  norm_num at h0
  linarith

lemma sin_le_sub_cube_add_fifth_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => (s - s ^ 3 * (1 / 6) + s ^ 5 * (1 / 120)) - Real.sin s)
      ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5) ((5 : ℕ) * t ^ (5 - 1)) t := hasDerivAt_pow 5 t
    convert (((hasDerivAt_id' t).sub (hp3.mul_const (1 / 6 : ℝ))).add
      (hp5.mul_const (1 / 120 : ℝ))).sub (Real.hasDerivAt_sin t) using 1
    norm_num; ring
  have hc : Continuous (fun s : ℝ => (s - s ^ 3 * (1 / 6) + s ^ 5 * (1 / 120)) - Real.sin s) :=
    ((continuous_id.sub ((continuous_pow 3).mul continuous_const)).add
      ((continuous_pow 5).mul continuous_const)).sub Real.continuous_sin
  have hm : MonotoneOn (fun s => (s - s ^ 3 * (1 / 6) + s ^ 5 * (1 / 120)) - Real.sin s) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t).deriv]
        linarith [cos_le_one_sub_sq_add_fourth_of_nonneg (le_of_lt ht.1)])
  have h0 := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  norm_num at h0
  linarith

lemma cos_fourth_bounds (θ : ℝ) :
    1 - θ ^ 2 / 2 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  rcases le_total 0 θ with hp | hn
  · exact ⟨one_sub_sq_div_two_le_cos_of_nonneg hp, cos_le_one_sub_sq_add_fourth_of_nonneg hp⟩
  · set x := -θ
    have hp : 0 ≤ x := neg_nonneg.mpr hn
    have hθ : θ = -x := by dsimp [x]; ring
    rw [hθ, Real.cos_neg]
    have hsq2 : (-x) ^ 2 = x ^ 2 := by ring
    have hsq4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [hsq2, hsq4]
    exact ⟨one_sub_sq_div_two_le_cos_of_nonneg hp, cos_le_one_sub_sq_add_fourth_of_nonneg hp⟩

lemma abs_sin_sub_cubic_le (θ : ℝ) :

    |Real.sin θ - (θ - θ ^ 3 / 6)| ≤ |θ| ^ 5 / 120 := by
  rcases le_total 0 θ with hpos | hneg
  · rw [abs_of_nonneg hpos, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [sub_cube_div_six_le_sin_of_nonneg hpos, pow_nonneg hpos 5]
    · linarith [sin_le_sub_cube_add_fifth_of_nonneg hpos]
  · set x := -θ
    have hpos : 0 ≤ x := neg_nonneg.mpr hneg
    have hθ : θ = -x := by dsimp [x]; ring
    rw [abs_of_nonpos hneg, hθ, Real.sin_neg]
    have hl := sub_cube_div_six_le_sin_of_nonneg hpos
    have hu := sin_le_sub_cube_add_fifth_of_nonneg hpos
    have hx5 : 0 ≤ x ^ 5 := pow_nonneg hpos 5
    have h_eq1 : -Real.sin x - (-x - (-x) ^ 3 / 6) = -(Real.sin x - (x - x ^ 3 / 6)) := by ring
    have h_eq2 : -(-x) = x := by ring
    rw [h_eq1, h_eq2, abs_neg, abs_le]
    constructor <;> linarith

lemma angular_factor_taylor_fourth (δp : ℝ) :

    |(Real.sin (phaseAlpha (1 + δp))) ^ 2 - (1 - (Real.pi ^ 6 / 256) * δp ^ 4)| ≤
      (Real.pi ^ 12 / 196608) * δp ^ 8 + (Real.pi ^ 8 / 6144) * δp ^ 6 := by
  rw [alpha_shifted]
  set θ := Real.pi * δp / 2
  set φ := (Real.pi / 2) * (1 - Real.cos θ)
  have h_shift : (Real.pi / 2) * Real.cos θ = Real.pi / 2 - φ := by
    dsimp [φ]; ring
  rw [h_shift, Real.sin_pi_div_two_sub]
  have h_pyth : (Real.cos φ) ^ 2 = 1 - (Real.sin φ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [h_pyth]
  have h_φ_nonneg : 0 ≤ φ := by
    dsimp [φ]; exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  have h_cos_upper : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 :=
    (cos_fourth_bounds θ).2
  have h_cos_lower : 1 - θ ^ 2 / 2 ≤ Real.cos θ :=
    (cos_fourth_bounds θ).1
  have h_φ_upper : φ ≤ (Real.pi / 2) * (θ ^ 2 / 2) := by
    dsimp [φ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_φ_lower : (Real.pi / 2) * (θ ^ 2 / 2 - θ ^ 4 / 24) ≤ φ := by
    dsimp [φ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_sin_upper : (Real.sin φ) ^ 2 ≤ φ ^ 2 := Real.sin_sq_le_sq
  have h_sin_lower : φ ^ 2 - φ ^ 4 / 3 ≤ (Real.sin φ) ^ 2 := by
    have h_cube : φ - φ ^ 3 / 6 ≤ Real.sin φ := sub_cube_div_six_le_sin_of_nonneg h_φ_nonneg
    rcases le_total 0 (φ - φ ^ 3 / 6) with hp | hn
    · have h_sq : (φ - φ ^ 3 / 6) ^ 2 ≤ (Real.sin φ) ^ 2 := by nlinarith
      have h_alg : (φ - φ ^ 3 / 6) ^ 2 = φ ^ 2 - φ ^ 4 / 3 + φ ^ 6 / 36 := by ring
      linarith [pow_nonneg h_φ_nonneg 6]
    · by_cases hφ0 : φ = 0
      · rw [hφ0]; simp
      · have hφ_pos : 0 < φ := lt_of_le_of_ne h_φ_nonneg (Ne.symm hφ0)
        have h_fact : φ * (1 - φ ^ 2 / 6) ≤ 0 := by
          linarith [show φ * (1 - φ ^ 2 / 6) = φ - φ ^ 3 / 6 by ring]
        have h_le0 : 1 - φ ^ 2 / 6 ≤ 0 := nonpos_of_mul_nonpos_right h_fact hφ_pos
        have h_φ2 : φ ^ 2 ≤ φ ^ 4 / 3 := by nlinarith [sq_nonneg φ]
        linarith [sq_nonneg (Real.sin φ)]
  have h_φ2_upper : φ ^ 2 ≤ (Real.pi ^ 6 / 256) * δp ^ 4 := by
    have h_sq : φ ^ 2 ≤ ((Real.pi / 2) * (θ ^ 2 / 2)) ^ 2 := by nlinarith
    have h_id : ((Real.pi / 2) * (θ ^ 2 / 2)) ^ 2 = (Real.pi ^ 6 / 256) * δp ^ 4 := by
      dsimp [θ]; ring
    linarith
  have h_φ4_upper : φ ^ 4 ≤ (Real.pi ^ 12 / 65536) * δp ^ 8 := by
    have h1 : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
    have h2 : ((Real.pi ^ 6 / 256) * δp ^ 4) ^ 2 = (Real.pi ^ 12 / 65536) * δp ^ 8 := by ring
    rw [h1, ← h2]
    nlinarith [sq_nonneg φ]
  have h_φ2_lower : (Real.pi ^ 6 / 256) * δp ^ 4 - (Real.pi ^ 8 / 6144) * δp ^ 6 ≤ φ ^ 2 := by
    set b := (Real.pi / 2) * (θ ^ 2 / 2)
    set c := (Real.pi / 2) * (θ ^ 4 / 24)
    have hb_nonneg : 0 ≤ b := by dsimp [b]; positivity
    have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
    have h_bc_le : b - c ≤ φ := by dsimp [b, c]; linarith
    have h_expand : b ^ 2 - 2 * b * c =
        (Real.pi ^ 6 / 256) * δp ^ 4 - (Real.pi ^ 8 / 6144) * δp ^ 6 := by
      dsimp [b, c, θ]; ring
    rw [← h_expand]
    rcases le_total 0 (b - c) with hbc_pos | hbc_neg
    · have h_sq : (b - c) ^ 2 ≤ φ ^ 2 := by nlinarith
      have h_id : (b - c) ^ 2 = b ^ 2 - 2 * b * c + c ^ 2 := by ring
      linarith [sq_nonneg c]
    · have h_b_le_c : b ≤ c := by linarith
      have h_neg : b ^ 2 - 2 * b * c ≤ 0 := by nlinarith
      linarith [sq_nonneg φ]
  rw [abs_le]
  constructor
  · linarith
  · linarith [pow_nonneg h_φ_nonneg 4]

theorem energyRot_fourth_order_taylor_bound {δp : ℝ} (hδ : |δp| ≤ 1 / 2) :
    |energyRot (1 + δp) -
      (1 / 2 + (Real.pi / 4) * δp - (Real.pi ^ 3 / 96) * δp ^ 3 - (Real.pi ^ 6 / 512) * δp ^ 4)| ≤
      (Real.pi ^ 5 / 3840) * |δp| ^ 5 +
      (Real.pi ^ 7 / 512) * |δp| ^ 5 +
      (Real.pi ^ 12 / 196608) * |δp| ^ 8 := by
  rw [energyRot_shifted_exact]
  set θ := Real.pi * δp / 2
  have hθ_bound : |θ| ≤ 1 := by
    dsimp [θ]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    nlinarith [abs_nonneg δp]
  have h_sin_taylor := abs_sin_sub_cubic_le θ
  have h_ang_taylor := angular_factor_taylor_fourth δp
  set S := Real.sin θ
  set P₁ := θ - θ ^ 3 / 6
  set A := (Real.sin ((Real.pi / 2) * Real.cos θ)) ^ 2
  set P₂ := 1 - (Real.pi ^ 6 / 256) * δp ^ 4
  have hA_nonneg : 0 ≤ A := sq_nonneg _
  have hA_le_one : A ≤ 1 := Real.sin_sq_le_one _
  have h_absA : |A| ≤ 1 := by rwa [abs_of_nonneg hA_nonneg]
  have h_decomp :
      (1 / 2) * (1 + S) * A -
        (1 / 2 + (Real.pi / 4) * δp - (Real.pi ^ 3 / 96) * δp ^ 3 - (Real.pi ^ 6 / 512) * δp ^ 4) =
      (1 / 2) * (S - P₁) * A +
        (1 / 2) * (1 + P₁) * (A - P₂) -
        ((Real.pi ^ 6 / 512) * δp ^ 4) * P₁ := by
    dsimp [P₁, P₂, θ]
    ring
  rw [h_decomp]
  have h_tri1 := abs_sub ((1 / 2) * (S - P₁) * A + (1 / 2) * (1 + P₁) * (A - P₂))
    (((Real.pi ^ 6 / 512) * δp ^ 4) * P₁)
  have h_tri2 := abs_add_le ((1 / 2) * (S - P₁) * A) ((1 / 2) * (1 + P₁) * (A - P₂))
  have h_term1 : |(1 / 2) * (S - P₁) * A| ≤ (Real.pi ^ 5 / 3840) * |δp| ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hθ5 : |θ| ^ 5 / 120 = (Real.pi ^ 5 / 3840) * |δp| ^ 5 := by
      dsimp [θ]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    nlinarith [abs_nonneg (S - P₁), abs_nonneg A]
  have h_P1_bound : |P₁| ≤ |θ| := by
    dsimp [P₁]
    rcases le_total 0 θ with hpos | hneg
    · have hθ1 : θ ≤ 1 := by rwa [abs_of_nonneg hpos] at hθ_bound
      rw [abs_of_nonneg hpos, abs_of_nonneg (by nlinarith [sq_nonneg θ])]
      nlinarith [sq_nonneg θ]
    · have hθ1 : -θ ≤ 1 := by rwa [abs_of_nonpos hneg] at hθ_bound
      rw [abs_of_nonpos hneg, abs_of_nonpos (by nlinarith [sq_nonneg θ])]
      nlinarith [sq_nonneg θ]
  have h_1P1_bound : |1 + P₁| ≤ 2 := by
    have := abs_add_le 1 P₁
    rw [abs_one] at this
    linarith
  have h_term2 : |(1 / 2) * (1 + P₁) * (A - P₂)| ≤
      (Real.pi ^ 12 / 196608) * |δp| ^ 8 + (Real.pi ^ 8 / 6144) * |δp| ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hA_eq : A = (Real.sin (phaseAlpha (1 + δp))) ^ 2 := by
      dsimp [A, θ]; rw [alpha_shifted]
    rw [← hA_eq] at h_ang_taylor
    have h_δ6 : δp ^ 6 = |δp| ^ 6 := by
      have : δp ^ 6 = (δp ^ 2) ^ 3 := by ring
      rw [this, ← sq_abs δp]; ring
    have h_δ8 : δp ^ 8 = |δp| ^ 8 := by
      have : δp ^ 8 = (δp ^ 2) ^ 4 := by ring
      rw [this, ← sq_abs δp]; ring
    rw [h_δ6, h_δ8] at h_ang_taylor
    nlinarith [abs_nonneg (1 + P₁), abs_nonneg (A - P₂)]
  have h_term3 : |((Real.pi ^ 6 / 512) * δp ^ 4) * P₁| ≤ (Real.pi ^ 7 / 1024) * |δp| ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.pi ^ 6 / 512) * δp ^ 4)]
    have h_abs4 : δp ^ 4 = |δp| ^ 4 := by
      have : δp ^ 4 = (δp ^ 2) ^ 2 := by ring
      rw [this, ← sq_abs δp]; ring
    have hθ_abs : |θ| = (Real.pi / 2) * |δp| := by
      dsimp [θ]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have h_prod : ((Real.pi ^ 6 / 512) * |δp| ^ 4) * ((Real.pi / 2) * |δp|) =
        (Real.pi ^ 7 / 1024) * |δp| ^ 5 := by ring
    rw [h_abs4]
    calc
      ((Real.pi ^ 6 / 512) * |δp| ^ 4) * |P₁|
        ≤ ((Real.pi ^ 6 / 512) * |δp| ^ 4) * |θ| :=
          mul_le_mul_of_nonneg_left h_P1_bound (by positivity)
      _ = ((Real.pi ^ 6 / 512) * |δp| ^ 4) * ((Real.pi / 2) * |δp|) := by rw [hθ_abs]
      _ = (Real.pi ^ 7 / 1024) * |δp| ^ 5 := h_prod
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_pi_lt : Real.pi < 4 := Real.pi_lt_four
  have h_rem6 : (Real.pi ^ 8 / 6144) * |δp| ^ 6 ≤ (Real.pi ^ 7 / 1024) * |δp| ^ 5 := by
    have h6 : |δp| ^ 6 = |δp| ^ 5 * |δp| := by ring
    rw [h6]
    have h_pi7_nonneg : 0 ≤ Real.pi ^ 7 * |δp| ^ 5 := by positivity
    have h_step1 : (Real.pi ^ 8 / 6144) * (|δp| ^ 5 * |δp|) =
        (Real.pi ^ 7 * |δp| ^ 5) * (Real.pi * |δp| / 6144) := by ring
    have h_step2 : Real.pi * |δp| ≤ 3 := by nlinarith [abs_nonneg δp]
    rw [h_step1]
    nlinarith
  linarith

end CyclicalGeometricQED_Taylor
