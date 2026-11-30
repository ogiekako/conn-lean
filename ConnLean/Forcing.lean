import ConnLean.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace ConnLean.Forcing

/-!
# Section 6: Recovering the Intended Chain (Lemmas 6.1–6.4)

Formalization of:
- Parameter bounds & Eq. (12) tag-gap inequalities
- Key geometric/analytic inequalities from Lemma 5.4 (uniform slab certificate)
  and Lemma 5.8 Step 2 (exterior collar exclusion & contact propagation)
- Assembly, piece/port, and contact-graph model
- Lemma 6.1: One orientation class and one chain
- Lemma 6.2: A cut count forces the two parts
- Lemma 6.3: The terminal is exactly upright
- Lemma 6.4: Realizing the paired data (Soundness & Completeness)
-/

/-! ## Section 1: Chamber Parameters and Eq. (12) Tag-Gap Inequalities -/

/-- Chamber and port-layout constants (Eq. (11)). -/
def x0Val : ℝ := -2000
def DVal : ℝ := 200
def xLVal : ℝ := -3210
def xRVal : ℝ := 3210
def WCh : ℝ := 6420

/-- Return-mode shift `s_i = (-1)^i * D` (Eq. (11)). -/
def sShift (i : ℕ) : ℝ := (-1 : ℝ) ^ i * DVal

lemma sShift_abs (i : ℕ) : |sShift i| = 200 := by
  unfold sShift DVal
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  norm_num

lemma pieceCount_ge_four (W : PairedReturnWord) : 4 ≤ W.pieceCount := by
  unfold PairedReturnWord.pieceCount
  have := W.hn
  omega

lemma pieceCount_pos (W : PairedReturnWord) : (0 : ℝ) < (W.pieceCount : ℝ) := by
  have h := pieceCount_ge_four W
  exact_mod_cast (by omega : 0 < W.pieceCount)

lemma lambda_ge (W : PairedReturnWord) : (4 * 10 ^ 7 : ℝ) ≤ W.Lambda := by
  unfold PairedReturnWord.Lambda
  have h : (4 : ℝ) ≤ (W.pieceCount : ℝ) := by exact_mod_cast pieceCount_ge_four W
  nlinarith

lemma lambda_pos (W : PairedReturnWord) : 0 < W.Lambda := by
  linarith [lambda_ge W]

lemma eps_pos (W : PairedReturnWord) : 0 < W.eps := by
  unfold PairedReturnWord.eps
  exact inv_pos.mpr (lambda_pos W)

lemma eps_le (W : PairedReturnWord) : W.eps ≤ (4 * 10 ^ 7 : ℝ)⁻¹ := by
  unfold PairedReturnWord.eps
  exact inv_anti₀ (by norm_num) (lambda_ge W)

lemma eps_lt_inv_1e7 (W : PairedReturnWord) : W.eps < (10 ^ 7 : ℝ)⁻¹ := by
  have h := eps_le W
  linarith [show (4 * 10 ^ 7 : ℝ)⁻¹ < (10 ^ 7 : ℝ)⁻¹ by norm_num]

lemma height_ge (W : PairedReturnWord) : (4 * 10 ^ 15 : ℝ) ≤ W.height := by
  unfold PairedReturnWord.height
  have h := lambda_ge W
  nlinarith

lemma height_ge_8000 (W : PairedReturnWord) : (8000 : ℝ) ≤ W.height := by
  linarith [height_ge W]

lemma height_pos (W : PairedReturnWord) : 0 < W.height := by
  linarith [height_ge_8000 W]

lemma two_P_eps_eq (W : PairedReturnWord) :
    2 * (W.pieceCount : ℝ) * W.eps = 2 / 10 ^ 7 := by
  unfold PairedReturnWord.eps PairedReturnWord.Lambda
  have hP : (W.pieceCount : ℝ) ≠ 0 := ne_of_gt (pieceCount_pos W)
  field_simp [hP]

lemma eight_WCh_div_height (W : PairedReturnWord) :
    8 * WCh / W.height = (51360 / 10 ^ 8 : ℝ) * W.eps := by
  unfold WCh PairedReturnWord.height PairedReturnWord.eps
  have hL : W.Lambda ≠ 0 := ne_of_gt (lambda_pos W)
  field_simp [hL]
  norm_num

lemma eight_WCh_div_height_lt (W : PairedReturnWord) :
    8 * WCh / W.height < (1 / 1000 : ℝ) * W.eps := by
  rw [eight_WCh_div_height W]
  have heps := eps_pos W
  have hc : (51360 / 10 ^ 8 : ℝ) < 1 / 1000 := by norm_num
  nlinarith

lemma eight_eps_pow4_lt (W : PairedReturnWord) :
    8 * W.eps ^ 4 < (1 / 1000 : ℝ) * W.eps := by
  have heps := eps_pos W
  have hle := eps_le W
  have h3 : W.eps ^ 3 ≤ ((4 * 10 ^ 7 : ℝ)⁻¹) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt heps) hle 3
  have hsmall : 8 * ((4 * 10 ^ 7 : ℝ)⁻¹) ^ 3 < (1 / 1000 : ℝ) := by norm_num
  nlinarith [show W.eps ^ 4 = W.eps * W.eps ^ 3 by ring]

/-- Key inequality of Eq. (12): `100 * (8 * W_ch / H + 8 * ε^4) < ε`. -/
lemma tag_gap_perturbation_lt_eps (W : PairedReturnWord) :
    100 * (8 * WCh / W.height + 8 * W.eps ^ 4) < W.eps := by
  have heps := eps_pos W
  have h1 := eight_WCh_div_height_lt W
  have h2 := eight_eps_pow4_lt W
  linarith

/-- Angle `2 * arctan t` of the Cayley rotation `p(t)`. -/
noncomputable def cayleyAngle (t : ℝ) : ℝ := 2 * Real.arctan t

/-- Mean-value bounds on `cayleyAngle`: for `0 ≤ a < b ≤ 10⁻⁶`,
    `1.9 * (b - a) < cayleyAngle b - cayleyAngle a ≤ 2 * (b - a)`. -/
lemma cayleyAngle_diff_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 10 ^ 6) :
    (19 / 10 : ℝ) * (b - a) < cayleyAngle b - cayleyAngle a ∧
    cayleyAngle b - cayleyAngle a ≤ 2 * (b - a) := by
  have hcont : ContinuousOn cayleyAngle (Set.Icc a b) := by
    unfold cayleyAngle
    exact continuousOn_const.mul Real.continuous_arctan.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt cayleyAngle (2 * (1 / (1 + x ^ 2))) x := by
    intro x _
    unfold cayleyAngle
    exact (Real.hasDerivAt_arctan x).const_mul 2
  obtain ⟨c, ⟨hac, hcb⟩, hc⟩ :=
    exists_hasDerivAt_eq_slope cayleyAngle (fun x => 2 * (1 / (1 + x ^ 2))) hab hcont hdiff
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff_eq : cayleyAngle b - cayleyAngle a = (2 / (1 + c ^ 2)) * (b - a) := by
    have := (eq_div_iff (ne_of_gt hba)).mp hc
    rw [← this]; ring
  have hc0 : 0 ≤ c := le_of_lt (lt_of_le_of_lt ha hac)
  have hc1 : c ≤ 1 / 10 ^ 6 := le_of_lt (lt_of_lt_of_le hcb hb)
  have hc2 : c ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have hderiv_lo : (19 / 10 : ℝ) < 2 / (1 + c ^ 2) := by
    rw [lt_div_iff₀ hden_pos]
    have hc2_small : c ^ 2 ≤ 1 / 100 := by linarith [show (1 / 10 ^ 6 : ℝ) ^ 2 ≤ 1 / 100 by norm_num]
    linarith
  have hderiv_hi : 2 / (1 + c ^ 2) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg c]
  constructor
  · rw [hdiff_eq]; nlinarith
  · rw [hdiff_eq]; nlinarith

/-- Tag angle indexed by `m ∈ {0, 1, ..., 2P}`:
    `m = 0` is frame (`0`), `1 ≤ m ≤ P` are port tags `λ_{m-1}`, `P+1 ≤ m ≤ 2P` are piece tags `γ_{m-P}`. -/
noncomputable def tagAngle (W : PairedReturnWord) (m : ℕ) : ℝ :=
  cayleyAngle ((m : ℝ) * W.eps)

lemma tagAngle_zero (W : PairedReturnWord) : tagAngle W 0 = 0 := by
  simp [tagAngle, cayleyAngle]

/-- Eq. (12): All `2P + 1` tag angles lie in `[0, 4 * 10⁻⁷]` and distinct pairs
    differ by more than `1.9 * ε > ε > 100 * (8 W_ch / H + 8 ε^4)`. -/
theorem eq12_tag_gaps (W : PairedReturnWord) :
    (∀ m ≤ 2 * W.pieceCount, 0 ≤ tagAngle W m ∧ tagAngle W m ≤ 4 / 10 ^ 7) ∧
    (∀ m₁ m₂, m₁ ≤ 2 * W.pieceCount → m₂ ≤ 2 * W.pieceCount → m₁ ≠ m₂ →
      (19 / 10 : ℝ) * W.eps < |tagAngle W m₁ - tagAngle W m₂| ∧
      W.eps < |tagAngle W m₁ - tagAngle W m₂| ∧
      100 * (8 * WCh / W.height + 8 * W.eps ^ 4) < |tagAngle W m₁ - tagAngle W m₂|) := by
  have heps := eps_pos W
  have h2P := two_P_eps_eq W
  have hbound : ∀ m ≤ 2 * W.pieceCount, (m : ℝ) * W.eps ≤ 2 / 10 ^ 7 := by
    intro m hm
    have hm' : (m : ℝ) ≤ 2 * (W.pieceCount : ℝ) := by exact_mod_cast hm
    calc (m : ℝ) * W.eps ≤ (2 * (W.pieceCount : ℝ)) * W.eps :=
          mul_le_mul_of_nonneg_right hm' (le_of_lt heps)
      _ = 2 / 10 ^ 7 := h2P
  constructor
  · intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [tagAngle_zero]; norm_num
    · have hm_pos : (0 : ℝ) < (m : ℝ) * W.eps := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        positivity
      have hb : (m : ℝ) * W.eps ≤ 1 / 10 ^ 6 := by
        linarith [hbound m hm, show (2 / 10 ^ 7 : ℝ) ≤ 1 / 10 ^ 6 by norm_num]
      have ⟨hlo, hhi⟩ := cayleyAngle_diff_bounds le_rfl hm_pos hb
      have h0 : cayleyAngle 0 = 0 := by simp [cayleyAngle]
      rw [h0, sub_zero] at hlo hhi
      unfold tagAngle
      constructor
      · linarith
      · linarith [hbound m hm]
  · intro m₁ m₂ hm₁ hm₂ hne
    have hstep : ∀ a b, a < b → b ≤ 2 * W.pieceCount →
        (19 / 10 : ℝ) * W.eps < tagAngle W b - tagAngle W a := by
      intro a b hab hb
      have ha0 : 0 ≤ (a : ℝ) * W.eps := by positivity
      have hab' : (a : ℝ) * W.eps < (b : ℝ) * W.eps :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hab) heps
      have hb' : (b : ℝ) * W.eps ≤ 1 / 10 ^ 6 := by
        linarith [hbound b hb, show (2 / 10 ^ 7 : ℝ) ≤ 1 / 10 ^ 6 by norm_num]
      have ⟨hlo, _⟩ := cayleyAngle_diff_bounds ha0 hab' hb'
      have hba1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : a + 1 ≤ b := hab
        have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
        linarith
      unfold tagAngle
      nlinarith
    have hgap : (19 / 10 : ℝ) * W.eps < |tagAngle W m₁ - tagAngle W m₂| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := hstep m₁ m₂ hlt hm₂
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        exact h
      · have h := hstep m₂ m₁ hgt hm₁
        rw [abs_of_pos (by linarith)]
        exact h
    refine ⟨hgap, by linarith, by linarith [tag_gap_perturbation_lt_eps W]⟩

/-! ## Section 2: Geometric & Analytic Inequalities of Lemma 5.4 and Lemma 5.8 Step 2 -/

/-- Auxiliary elementary trigonometric inequalities. -/
lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [h1]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt f (t * Real.sin t) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
        have h3 := h1.sub h2
        have hval : Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t := by ring
        rw [hval] at h3
        exact h3
      rw [hd.deriv]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have ht1 : t ≤ Real.pi := by linarith [ht.2, Real.pi_pos]
      exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1)
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

lemma abs_mul_cos_le_abs_sin {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    |θ| * Real.cos θ ≤ |Real.sin θ| := by
  have h1 := mul_cos_le_sin (abs_nonneg θ) hθ
  have hcos : Real.cos |θ| = Real.cos θ := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]
  have hsin : Real.sin |θ| = |Real.sin θ| := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
      exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_of_nonneg h, Real.pi_pos]))).symm
    · rw [abs_of_neg h, Real.sin_neg]
      have hneg : 0 ≤ -θ := by linarith
      have hle : -θ ≤ Real.pi := by
        have := abs_of_neg h; linarith [Real.pi_pos]
      have hsn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle
      rw [Real.sin_neg] at hsn
      rw [abs_of_nonpos (by linarith)]
  rw [hcos, hsin] at h1
  exact h1

/-- Lemma 5.4: Squared diameter bound for slabs and bridges (`6004^2 + 5000^2 < 8000^2`). -/
lemma lemma_5_4_slab_sq_diam : (6004 : ℝ) ^ 2 + 5000 ^ 2 < 8000 ^ 2 := by norm_num

/-- Lemma 5.4: Rotation by `|γ| ≤ 10⁻⁶` moves any point of norm `< 4000` by `< 0.004`. -/
lemma lemma_5_4_rot_disp {γ : ℝ} (hγ : |γ| ≤ 1 / 10 ^ 6)
    {v : ℂ} (hv : ‖v‖ < 4000) :
    ‖(Complex.exp (↑γ * Complex.I) - 1) * v‖ < 4 / 1000 := by
  have hrot : ‖Complex.exp (↑γ * Complex.I) - 1‖ ≤ |γ| := by
    have hre : (Complex.exp (↑γ * Complex.I) - 1).re = Real.cos γ - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (↑γ * Complex.I) - 1).im = Real.sin γ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    have hsq : (Real.cos γ - 1) ^ 2 + Real.sin γ ^ 2 = 2 * (1 - Real.cos γ) := by
      nlinarith [Real.sin_sq_add_cos_sq γ]
    rw [hsq]
    calc Real.sqrt (2 * (1 - Real.cos γ)) ≤ Real.sqrt (γ ^ 2) := by
          apply Real.sqrt_le_sqrt; linarith [one_sub_cos_le_half_sq γ]
      _ = |γ| := Real.sqrt_sq_eq_abs γ
  rw [norm_mul]
  calc ‖Complex.exp (↑γ * Complex.I) - 1‖ * ‖v‖ ≤ |γ| * ‖v‖ :=
        mul_le_mul_of_nonneg_right hrot (norm_nonneg v)
    _ ≤ (1 / 10 ^ 6 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hγ (norm_nonneg v)
    _ < (1 / 10 ^ 6 : ℝ) * 4000 := mul_lt_mul_of_pos_left hv (by norm_num)
    _ = 4 / 1000 := by norm_num

/-- Lemma 5.4: Outer `.02` inset and chamfer margins under `< .004` tag displacement. -/
lemma lemma_5_4_inset_and_chamfer_margins :
    (0.02 : ℝ) - 0.004 = 0.016 ∧ 2 * ((0.04 : ℝ) - 0.004) - 0.042 = 0.03 := by
  norm_num

/-- Lemma 5.4: Slab vertical bounds, adjacency overlap, non-adjacency gap, core cover,
    and bridge-to-slab-0 exclusivity. -/
theorem lemma_5_4_slab_structure {H : ℝ} (_hH : 8000 ≤ H) :
    ((5068 : ℝ) - 0.04) - (68 + 4000 + 0.04) = 999.92 ∧
    (68 + 4000 * (2 : ℝ)) - 5068 = 3000 ∧
    (-3001.96 : ℝ) < -3000 ∧ (3000 : ℝ) < 3001.96 ∧
    (68.04 : ℝ) < 2000 ∧ H - 2000 < H - 22.04 ∧
    (68 : ℝ) < 3000 - 1.5 ∧ (4000 + 1.5 : ℝ) < 4068 ∧
    (3002 - 2995 - 0.08 : ℝ) = 6.92 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
    by norm_num, by norm_num, by norm_num⟩

/-- Lemma 5.8 Step 2: Collar exclusion geometric inequalities. -/
theorem lemma_5_8_step2_collar_exclusion
    {R : ℝ} (hR : 8000 ≤ R)
    {x_re x_im ν_re ν_im t_re t_im τ : ℝ}
    (hx_norm : x_re ^ 2 + x_im ^ 2 ≤ R ^ 2)
    (hν_unit : ν_re ^ 2 + ν_im ^ 2 = 1)
    (ht_unit : t_re ^ 2 + t_im ^ 2 = 1)
    (hνt_orth : ν_re * t_re + ν_im * t_im = 0)
    (hτ : |τ| ≤ 4 / 5 * (1 / 10000 : ℝ))
    (hν_dot : x_re * ν_re + x_im * ν_im ≤ (1 / 50 : ℝ) * Real.sqrt (x_re ^ 2 + x_im ^ 2)) :
    let ρ : ℝ := 1 / 10000
    let d_tooth : ℝ := 2 / 1000000
    let w_slit : ℝ := 1 / 1000000000
    let z_re := x_re + ρ * ν_re + τ * t_re
    let z_im := x_im + ρ * ν_im + τ * t_im
    ((z_re - x_re) ^ 2 + (z_im - x_im) ^ 2 < 2 * ρ ^ 2) ∧
    (x_re * (z_re - x_re) + x_im * (z_im - x_im) ≤
      (41 / 50 : ℝ) * Real.sqrt (x_re ^ 2 + x_im ^ 2) * ρ) ∧
    (Real.sqrt (z_re ^ 2 + z_im ^ 2) < R + 85 / 100 * ρ) ∧
    (95 / 100 * ρ + ρ / 50 < ρ) ∧
    ((R + 85 / 100 * ρ) - 95 / 100 * ρ + ρ / 50 < R - d_tooth) ∧
    (w_slit < ρ / 25) := by
  intro ρ d_tooth w_slit z_re z_im
  have hdx : z_re - x_re = ρ * ν_re + τ * t_re := by ring
  have hdy : z_im - x_im = ρ * ν_im + τ * t_im := by ring
  have hdist_sq : (z_re - x_re) ^ 2 + (z_im - x_im) ^ 2 = ρ ^ 2 + τ ^ 2 := by
    rw [hdx, hdy]
    linear_combination ρ ^ 2 * hν_unit + τ ^ 2 * ht_unit + 2 * ρ * τ * hνt_orth
  have hτ_sq : τ ^ 2 ≤ (4 / 5 * ρ) ^ 2 := by
    rw [← sq_abs τ]
    exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
  have h1 : (z_re - x_re) ^ 2 + (z_im - x_im) ^ 2 < 2 * ρ ^ 2 := by
    rw [hdist_sq]
    have hτ_sq' : τ ^ 2 ≤ 16 / 25 * ρ ^ 2 := by
      have : (4 / 5 * ρ) ^ 2 = 16 / 25 * ρ ^ 2 := by ring
      linarith only [hτ_sq, this]
    calc ρ ^ 2 + τ ^ 2 ≤ ρ ^ 2 + 16 / 25 * ρ ^ 2 := add_le_add_right hτ_sq' _
      _ < 2 * ρ ^ 2 := by dsimp [ρ]; norm_num
  have hxt_cs : (x_re * t_re + x_im * t_im) ^ 2 ≤ x_re ^ 2 + x_im ^ 2 := by
    nlinarith [sq_nonneg (x_re * t_im - x_im * t_re),
      show (x_re * t_re + x_im * t_im) ^ 2 + (x_re * t_im - x_im * t_re) ^ 2 =
        (x_re ^ 2 + x_im ^ 2) * (t_re ^ 2 + t_im ^ 2) by ring, ht_unit]
  have hxt_abs : |x_re * t_re + x_im * t_im| ≤ Real.sqrt (x_re ^ 2 + x_im ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hxt_cs
  have hxt_mul : τ * (x_re * t_re + x_im * t_im) ≤
      (4 / 5 * ρ) * Real.sqrt (x_re ^ 2 + x_im ^ 2) := by
    calc τ * (x_re * t_re + x_im * t_im)
        ≤ |τ * (x_re * t_re + x_im * t_im)| := le_abs_self _
      _ = |τ| * |x_re * t_re + x_im * t_im| := abs_mul _ _
      _ ≤ (4 / 5 * ρ) * Real.sqrt (x_re ^ 2 + x_im ^ 2) :=
        mul_le_mul hτ hxt_abs (abs_nonneg _) (by dsimp [ρ]; norm_num)
  have h2 : x_re * (z_re - x_re) + x_im * (z_im - x_im) ≤
      (41 / 50 : ℝ) * Real.sqrt (x_re ^ 2 + x_im ^ 2) * ρ := by
    rw [hdx, hdy]
    have hexp : x_re * (ρ * ν_re + τ * t_re) + x_im * (ρ * ν_im + τ * t_im) =
        ρ * (x_re * ν_re + x_im * ν_im) + τ * (x_re * t_re + x_im * t_im) := by ring
    rw [hexp]
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; norm_num
    have hmul : ρ * (x_re * ν_re + x_im * ν_im) ≤ ρ * ((1 / 50 : ℝ) * Real.sqrt (x_re ^ 2 + x_im ^ 2)) :=
      mul_le_mul_of_nonneg_left hν_dot hρ_nn
    linarith
  have hx_le_R : Real.sqrt (x_re ^ 2 + x_im ^ 2) ≤ R := by
    calc Real.sqrt (x_re ^ 2 + x_im ^ 2) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hx_norm
      _ = R := Real.sqrt_sq (by linarith)
  have h3 : Real.sqrt (z_re ^ 2 + z_im ^ 2) < R + 85 / 100 * ρ := by
    have h2' : x_re * (z_re - x_re) + x_im * (z_im - x_im) ≤ (41 / 50 : ℝ) * R * ρ := by
      have hρ_nn : 0 ≤ (41 / 50 : ℝ) * ρ := by dsimp [ρ]; norm_num
      have := mul_le_mul_of_nonneg_right hx_le_R hρ_nn
      linarith
    have hid : z_re ^ 2 + z_im ^ 2 =
        (x_re ^ 2 + x_im ^ 2) + 2 * (x_re * (z_re - x_re) + x_im * (z_im - x_im)) +
        ((z_re - x_re) ^ 2 + (z_im - x_im) ^ 2) := by ring
    have hgap : (2 : ℝ) * ρ ^ 2 < (6 / 100 : ℝ) * R * ρ + (85 / 100 * ρ) ^ 2 := by
      dsimp [ρ]; linarith
    have hz_sq : z_re ^ 2 + z_im ^ 2 < (R + 85 / 100 * ρ) ^ 2 := by
      have hexp : (R + 85 / 100 * ρ) ^ 2 =
          R ^ 2 + 2 * ((41 / 50 : ℝ) * R * ρ) + (6 / 100 : ℝ) * R * ρ + (85 / 100 * ρ) ^ 2 := by
        ring
      have hsum1 : (x_re ^ 2 + x_im ^ 2) + 2 * (x_re * (z_re - x_re) + x_im * (z_im - x_im)) ≤
          R ^ 2 + 2 * ((41 / 50 : ℝ) * R * ρ) := add_le_add hx_norm (by linarith only [h2'])
      rw [hid, hexp]
      calc (x_re ^ 2 + x_im ^ 2) + 2 * (x_re * (z_re - x_re) + x_im * (z_im - x_im)) +
            ((z_re - x_re) ^ 2 + (z_im - x_im) ^ 2)
          < (R ^ 2 + 2 * ((41 / 50 : ℝ) * R * ρ)) + 2 * ρ ^ 2 := add_lt_add_of_le_of_lt hsum1 h1
        _ < (R ^ 2 + 2 * ((41 / 50 : ℝ) * R * ρ)) + ((6 / 100 : ℝ) * R * ρ + (85 / 100 * ρ) ^ 2) :=
            add_lt_add_right hgap _
        _ = R ^ 2 + 2 * ((41 / 50 : ℝ) * R * ρ) + (6 / 100 : ℝ) * R * ρ + (85 / 100 * ρ) ^ 2 := by
            ring
    calc Real.sqrt (z_re ^ 2 + z_im ^ 2)
        < Real.sqrt ((R + 85 / 100 * ρ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hz_sq
      _ = R + 85 / 100 * ρ := Real.sqrt_sq (by dsimp [ρ]; linarith)
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · dsimp [ρ]; norm_num
  · dsimp [ρ, d_tooth]; linarith
  · dsimp [ρ, w_slit]; norm_num

/-- Lemma 5.8 Step 2: Propagation along connected contact graph stays strictly inside
    radius `R - 8 H` (where `R = 16 P H`). -/
theorem lemma_5_8_step2_propagation (W : PairedReturnWord) :
    let P : ℝ := W.pieceCount
    let H : ℝ := W.height
    let R : ℝ := 16 * P * H
    (P * H + 3252 < 2 * P * H) ∧
    (2 * P * H + (P - 1) * (8 * H) < R - 8 * H) := by
  intro P H R
  have hP : (4 : ℝ) ≤ P := by dsimp [P]; exact_mod_cast pieceCount_ge_four W
  have hH : (8000 : ℝ) ≤ H := height_ge_8000 W
  constructor
  · nlinarith
  · dsimp [R]; nlinarith

/-! ## Section 3: Rigid Motions, Piece/Port Model, and Feasible Assemblies -/

/-- A planar rigid motion `x ↦ t + r * x` with `‖r‖ = 1`. -/
structure RigidMotion where
  t : ℂ
  r : ℂ
  norm_r : ‖r‖ = 1

/-- Apply a rigid motion to a point `x ∈ ℂ`. -/
def RigidMotion.apply (m : RigidMotion) (x : ℂ) : ℂ :=
  m.t + m.r * x

/-- Rigid motion from translation `(X, Y)` and rotation angle `θ`. -/
noncomputable def RigidMotion.ofAngle (X Y θ : ℝ) : RigidMotion where
  t := ⟨X, Y⟩
  r := Complex.exp (↑θ * Complex.I)
  norm_r := Complex.norm_exp_ofReal_mul_I θ

/-- The `2n + 3` pieces: `frame`, `2n` level cards `(i, a)`, `turn`, and `terminal`. -/
inductive PieceId (W : PairedReturnWord) where
  | frame
  | card (i : Fin W.n) (a : Bool)
  | turn
  | terminal
  deriving DecidableEq

/-- `PieceId W` is finite of cardinality `2 * W.n + 3 = W.pieceCount + 1`. -/
def PieceId.equivSum (W : PairedReturnWord) :
    PieceId W ≃ Option (Option (Option (Fin W.n × Bool))) where
  toFun
    | .frame => none
    | .turn => some none
    | .terminal => some (some none)
    | .card i a => some (some (some (i, a)))
  invFun
    | none => .frame
    | some none => .turn
    | some (some none) => .terminal
    | some (some (some (i, a))) => .card i a
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with _ | _ | _ | ⟨i, a⟩ <;> rfl

instance (W : PairedReturnWord) : Fintype (PieceId W) :=
  Fintype.ofEquiv _ (PieceId.equivSum W).symm

lemma PieceId.card_eq (W : PairedReturnWord) :
    Fintype.card (PieceId W) = 2 * W.n + 3 := by
  rw [Fintype.card_congr (PieceId.equivSum W)]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

lemma PieceId.card_eq_pieceCount_add_one (W : PairedReturnWord) :
    Fintype.card (PieceId W) = W.pieceCount + 1 := by
  rw [PieceId.card_eq]
  unfold PairedReturnWord.pieceCount
  omega

/-- The `P = 2n + 2` port labels `A_0, ..., A_n` and `B_0, ..., B_n`. -/
inductive PortLabel (W : PairedReturnWord) where
  | A (i : Fin (W.n + 1))
  | B (i : Fin (W.n + 1))
  deriving DecidableEq

/-- Level `i ∈ {0, ..., n}` of a port label `A_i` or `B_i`. -/
def PortLabel.level {W : PairedReturnWord} : PortLabel W → ℕ
  | .A i => i.1
  | .B i => i.1

/-- Tag index `0 ≤ ℓ < P = 2n + 2` of a port label (Section 5.1). -/
def PortLabel.tagIdx {W : PairedReturnWord} : PortLabel W → Fin W.pieceCount
  | .A i => ⟨i.1, by unfold PairedReturnWord.pieceCount; omega⟩
  | .B i => ⟨W.n + 1 + i.1, by unfold PairedReturnWord.pieceCount; omega⟩

/-- Flank of a V-port (`+π/4` or `-π/4`). -/
inductive Flank where
  | upper
  | lower
  deriving DecidableEq

/-- Input ports carried by each piece (Constructions 5.5 and 5.7). -/
def PieceId.hasInputPort {W : PairedReturnWord} : PieceId W → PortLabel W → Prop
  | .frame, _ => False
  | .card i _, .A j => j.1 = i.1
  | .card i _, .B j => j.1 = i.1 + 1
  | .turn, .A j => j.1 = W.n
  | .turn, .B _ => False
  | .terminal, .B j => j.1 = 0
  | .terminal, .A _ => False

/-- Output ports carried by each piece (Constructions 5.5 and 5.7). -/
def PieceId.hasOutputPort {W : PairedReturnWord} : PieceId W → PortLabel W → Prop
  | .frame, .A j => j.1 = 0
  | .frame, .B _ => False
  | .card i _, .A j => j.1 = i.1 + 1
  | .card i _, .B j => j.1 = i.1
  | .turn, .B j => j.1 = W.n
  | .turn, .A _ => False
  | .terminal, _ => False

/-- Orientation class of a movable piece (Lemma 6.1 Step 1). -/
inductive OrientationClass where
  | upright
  | halfTurned
  deriving DecidableEq

/-- Core-normalized placement parameters `(X, Y, θ)` together with orientation class.
    In the upright class, `(x', y') = (x, y)`; in the half-turned class, `(x', y') = (-x, H - y)`. -/
structure CoreNormalizedPlacement where
  cls : OrientationClass
  X : ℝ
  Y : ℝ
  θ : ℝ

/-- Map a core-normalized point `(x', y')` to chamber coordinates. -/
noncomputable def CoreNormalizedPlacement.mapCore (p : CoreNormalizedPlacement) (x' y' : ℝ) : ℝ × ℝ :=
  (p.X + x' * Real.cos p.θ - y' * Real.sin p.θ,
   p.Y + x' * Real.sin p.θ + y' * Real.cos p.θ)

/-- Map a piece-local point `(x, y)` to chamber coordinates under height `H`. -/
noncomputable def CoreNormalizedPlacement.mapLocal (H : ℝ) (p : CoreNormalizedPlacement)
    (x y : ℝ) : ℝ × ℝ :=
  match p.cls with
  | .upright => p.mapCore x y
  | .halfTurned => p.mapCore (-x) (H - y)

/-! ## Section 4: Lemma 6.1 (One Orientation Class and One Chain) -/

/-- Lemma 6.1 Step 1 (a): Center segment `(0, y)` (`3000 ≤ y ≤ H - 3000`) in `[x_L, x_R]`
    forces `|θ| ≤ 4 * W_ch / H`. -/
theorem lemma_6_1_step1_tilt_bound {H θ : ℝ} (hH : 12000 ≤ H)
    (hθ_range : |θ| ≤ Real.pi / 2)
    (hspan : (H - 6000) * |Real.sin θ| ≤ WCh) :
    |θ| ≤ 4 * WCh / H := by
  have hH_pos : 0 < H := by linarith
  have hsin_ge : (2 / Real.pi) * |θ| ≤ |Real.sin θ| := by
    have h1 := Real.mul_le_sin (abs_nonneg θ) hθ_range
    have hsin_eq : Real.sin |θ| = |Real.sin θ| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
        exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h, Real.pi_pos]))).symm
      · rw [abs_of_neg h, Real.sin_neg]
        have hneg : 0 ≤ -θ := by linarith
        have hle : -θ ≤ Real.pi := by
          have := abs_of_neg h; linarith [Real.pi_pos]
        have hsn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle
        rw [Real.sin_neg] at hsn
        rw [abs_of_nonpos (by linarith)]
    linarith
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_le_2sin : |θ| ≤ 2 * |Real.sin θ| := by
    have hmul : 2 * |θ| ≤ Real.pi * |Real.sin θ| := by
      have := mul_le_mul_of_nonneg_left hsin_ge (le_of_lt hpi_pos)
      have hsimp : Real.pi * (2 / Real.pi * |θ|) = 2 * |θ| := by field_simp [ne_of_gt hpi_pos]
      linarith
    nlinarith [abs_nonneg (Real.sin θ)]
  have hH2 : H / 2 ≤ H - 6000 := by linarith
  have hsin_bound : (H / 2) * |Real.sin θ| ≤ WCh := by
    nlinarith [abs_nonneg (Real.sin θ)]
  rw [le_div_iff₀ hH_pos]
  nlinarith

/-- Lemma 6.1 Step 1 (b): A point at local height `0` with `|x'| ≤ 3000` lying above
    the chamber floor `-21` forces `Y > -22`, and every core corner `(±3000, y')`
    with `y' ≥ 2000` lies strictly above `1900` (above the slit). -/
theorem lemma_6_1_step1_Y_and_core_above_slit {H Y θ x_low x_c y_c : ℝ}
    (hH : 4 * 10 ^ 15 ≤ H)
    (hθ : |θ| ≤ 4 * WCh / H)
    (hx_low : |x_low| ≤ 3000)
    (hfloor : -21 ≤ Y + x_low * Real.sin θ)
    (hx_c : |x_c| ≤ 3000)
    (hy_c : 2000 ≤ y_c) :
    -22 < Y ∧ 1900 < Y + x_c * Real.sin θ + y_c * Real.cos θ := by
  have hH_pos : 0 < H := by linarith
  have hθ_small : |θ| < 1 / 10 ^ 10 := by
    have h1 : 4 * WCh / H < 1 / 10 ^ 10 := by
      unfold WCh
      rw [div_lt_iff₀ hH_pos]
      linarith
    linarith
  have hsin : |Real.sin θ| < 1 / 10 ^ 10 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_small
  have h1 : |x_low * Real.sin θ| < 1 := by
    rw [abs_mul]
    have : |x_low| * |Real.sin θ| ≤ 3000 * (1 / 10 ^ 10) :=
      mul_le_mul hx_low (le_of_lt hsin) (abs_nonneg _) (by norm_num)
    linarith [show (3000 : ℝ) * (1 / 10 ^ 10) < 1 by norm_num]
  have hY : -22 < Y := by
    have := abs_lt.mp h1
    linarith
  have hcos : 99 / 100 < Real.cos θ := by
    have hc := one_sub_cos_le_half_sq θ
    have hsq : θ ^ 2 < (1 / 10 ^ 10 : ℝ) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
    linarith [show (1 / 10 ^ 10 : ℝ) ^ 2 / 2 < 1 / 100 by norm_num]
  have h2 : |x_c * Real.sin θ| < 1 := by
    rw [abs_mul]
    have : |x_c| * |Real.sin θ| ≤ 3000 * (1 / 10 ^ 10) :=
      mul_le_mul hx_c (le_of_lt hsin) (abs_nonneg _) (by norm_num)
    linarith [show (3000 : ℝ) * (1 / 10 ^ 10) < 1 by norm_num]
  have h2' := abs_lt.mp h2
  have hy_cos : 2000 * (99 / 100) < y_c * Real.cos θ := by nlinarith
  exact ⟨hY, by linarith⟩

/-- Lemma 6.1 Step 2: Direction tag separation modulo `π`.
    If two edges have tag angles `α, β ∈ {tagAngle W m | m ≤ 2P}`, base alphabet angles
    `d₁, d₂` (either equal or differing by `> 0.32`), and perturbations `|δ₁|, |δ₂| ≤ 4 W_ch / H + 4 ε^4`,
    and their global directions match modulo `π` (`|α + d₁ + δ₁ - (β + d₂ + δ₂) - k * π| = 0`),
    then `α = β` and `d₁ = d₂` (so contacting edges between distinct pieces must be matched V-ports
    of the same label and flank). -/
theorem lemma_6_1_step2_tag_separation (W : PairedReturnWord)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 2 * W.pieceCount) (hm₂ : m₂ ≤ 2 * W.pieceCount)
    {d₁ d₂ δ₁ δ₂ : ℝ}
    (hd_range : |d₁ - d₂| ≤ Real.pi / 2)
    (hd_sep : d₁ = d₂ ∨ (32 / 100 : ℝ) < |d₁ - d₂|)
    (hδ₁ : |δ₁| ≤ 4 * WCh / W.height + 4 * W.eps ^ 4)
    (hδ₂ : |δ₂| ≤ 4 * WCh / W.height + 4 * W.eps ^ 4)
    (hparallel : ∃ k : ℤ, tagAngle W m₁ + d₁ + δ₁ - (tagAngle W m₂ + d₂ + δ₂) = (k : ℝ) * Real.pi) :
    m₁ = m₂ ∧ d₁ = d₂ := by
  obtain ⟨htag_range, htag_sep⟩ := eq12_tag_gaps W
  obtain ⟨hα0, hα1⟩ := htag_range m₁ hm₁
  obtain ⟨hβ0, hβ1⟩ := htag_range m₂ hm₂
  have hpert : |δ₁ - δ₂| ≤ 8 * WCh / W.height + 8 * W.eps ^ 4 := by
    have hsum : 4 * WCh / W.height + 4 * W.eps ^ 4 + (4 * WCh / W.height + 4 * W.eps ^ 4) =
        8 * WCh / W.height + 8 * W.eps ^ 4 := by ring
    calc |δ₁ - δ₂| ≤ |δ₁| + |δ₂| := abs_sub δ₁ δ₂
      _ ≤ 8 * WCh / W.height + 8 * W.eps ^ 4 := by linarith
  have hpert_lt_eps : |δ₁ - δ₂| < W.eps := by
    have h100 := tag_gap_perturbation_lt_eps W
    have heps := eps_pos W
    linarith
  have hpert_small : |δ₁ - δ₂| < 1 / 10 ^ 6 := by
    linarith [eps_lt_inv_1e7 W, show ((10 ^ 7 : ℝ)⁻¹) < 1 / 10 ^ 6 by norm_num]
  have hαβ_small : |tagAngle W m₁ - tagAngle W m₂| ≤ 4 / 10 ^ 7 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨k, hk⟩ := hparallel
  -- First show `k = 0`, because `|LHS| < π`.
  have hlhs_lt_pi : |tagAngle W m₁ + d₁ + δ₁ - (tagAngle W m₂ + d₂ + δ₂)| < Real.pi := by
    have hrew : tagAngle W m₁ + d₁ + δ₁ - (tagAngle W m₂ + d₂ + δ₂) =
        (tagAngle W m₁ - tagAngle W m₂) + (d₁ - d₂) + (δ₁ - δ₂) := by ring
    rw [hrew]
    have htri : |(tagAngle W m₁ - tagAngle W m₂) + (d₁ - d₂) + (δ₁ - δ₂)| ≤
        |tagAngle W m₁ - tagAngle W m₂| + |d₁ - d₂| + |δ₁ - δ₂| := by
      calc |(tagAngle W m₁ - tagAngle W m₂) + (d₁ - d₂) + (δ₁ - δ₂)|
          ≤ |(tagAngle W m₁ - tagAngle W m₂) + (d₁ - d₂)| + |δ₁ - δ₂| := abs_add_le _ _
        _ ≤ |tagAngle W m₁ - tagAngle W m₂| + |d₁ - d₂| + |δ₁ - δ₂| := by
            linarith [abs_add_le (tagAngle W m₁ - tagAngle W m₂) (d₁ - d₂)]
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have habsk : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have hkpi : Real.pi ≤ |(k : ℝ) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    rw [← hk] at hkpi
    linarith
  rw [hk0, Int.cast_zero, zero_mul] at hk
  -- Next show `d₁ = d₂`.
  have hd_eq : d₁ = d₂ := by
    rcases hd_sep with heq | hgt
    · exact heq
    · exfalso
      have hsub : d₁ - d₂ = -((tagAngle W m₁ - tagAngle W m₂) + (δ₁ - δ₂)) := by linarith
      rw [hsub, abs_neg] at hgt
      have := abs_add_le (tagAngle W m₁ - tagAngle W m₂) (δ₁ - δ₂)
      linarith
  -- Finally show `m₁ = m₂`.
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have ⟨_, hgap, _⟩ := htag_sep m₁ m₂ hm₁ hm₂ hne
    have hsub : tagAngle W m₁ - tagAngle W m₂ = -(δ₁ - δ₂) := by linarith
    rw [hsub, abs_neg] at hgap
    linarith
  exact ⟨hm_eq, hd_eq⟩

/-- Lemma 6.1 Step 3 (a): Refined tilt bound `|θ| < 422 / H` from core containment
    `6000 cos θ + (H - 4000) |sin θ| ≤ 6420`. -/
theorem lemma_6_1_step3_refined_tilt {H θ : ℝ}
    (hH : 4 * 10 ^ 15 ≤ H)
    (hθ : |θ| ≤ 4 * WCh / H)
    (hcore : 6000 * Real.cos θ + (H - 4000) * |Real.sin θ| ≤ WCh) :
    |θ| < 422 / H := by
  have hH_pos : 0 < H := by linarith
  have hθ_small : |θ| < 1 / 10 ^ 10 := by
    have h1 : 4 * WCh / H < 1 / 10 ^ 10 := by
      unfold WCh; rw [div_lt_iff₀ hH_pos]; linarith
    linarith
  have hθ_pi : |θ| ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by linarith [one_sub_cos_le_half_sq θ]
  have hsq : θ ^ 2 < 1 / 10 ^ 20 := by
    rw [← sq_abs θ]
    calc |θ| ^ 2 < (1 / 10 ^ 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
      _ = 1 / 10 ^ 20 := by norm_num
  have hcos_num : (1 - 1 / 10 ^ 10 : ℝ) ≤ Real.cos θ := by linarith
  have hsin_ge : |θ| * (1 - 1 / 10 ^ 10) ≤ |Real.sin θ| := by
    have h1 := abs_mul_cos_le_abs_sin hθ_pi
    have h2 : |θ| * (1 - 1 / 10 ^ 10) ≤ |θ| * Real.cos θ :=
      mul_le_mul_of_nonneg_left hcos_num (abs_nonneg θ)
    linarith
  have hH4000_nn : 0 ≤ H - 4000 := by linarith
  have hmul : (H - 4000) * (|θ| * (1 - 1 / 10 ^ 10)) ≤ (H - 4000) * |Real.sin θ| :=
    mul_le_mul_of_nonneg_left hsin_ge hH4000_nn
  have h6000 : 6000 * (1 - θ ^ 2 / 2) ≤ 6000 * Real.cos θ := by linarith
  have hrhs : (H - 4000) * (|θ| * (1 - 1 / 10 ^ 10)) ≤ 421 := by
    unfold WCh at hcore
    linarith
  rw [lt_div_iff₀ hH_pos]
  -- `(H - 4000) * (1 - 10⁻¹⁰) > (421 / 422) * H`, so `|θ| * H < 422`.
  have hcoeff : (421 / 422 : ℝ) * H < (H - 4000) * (1 - 1 / 10 ^ 10) := by linarith
  have hlt : |θ| * ((421 / 422 : ℝ) * H) ≤ |θ| * ((H - 4000) * (1 - 1 / 10 ^ 10)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hcoeff) (abs_nonneg θ)
  have hcomm : |θ| * ((H - 4000) * (1 - 1 / 10 ^ 10)) =
      (H - 4000) * (|θ| * (1 - 1 / 10 ^ 10)) := by ring
  linarith

/-- Lemma 6.1 Step 3 (b): Horizontal shift bound `|X - h * sin θ| < 212` for all `0 ≤ h ≤ H`. -/
theorem lemma_6_1_step3_horizontal_shift {H X θ h : ℝ}
    (hH : 4 * 10 ^ 15 ≤ H)
    (hθ : |θ| < 422 / H)
    (hh0 : 0 ≤ h) (hhH : h ≤ H)
    (hc1 : -3210 ≤ X - 3000 * Real.cos θ - 2000 * Real.sin θ)
    (hc2 : X + 3000 * Real.cos θ - 2000 * Real.sin θ ≤ 3210)
    (hc3 : -3210 ≤ X - 3000 * Real.cos θ - (H - 2000) * Real.sin θ)
    (hc4 : X + 3000 * Real.cos θ - (H - 2000) * Real.sin θ ≤ 3210) :
    |X - h * Real.sin θ| < 212 := by
  have hH_pos : 0 < H := by linarith
  have hθ_small : |θ| < 1 / 10 ^ 12 := by
    have : 422 / H < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith
    linarith
  have hsin_small : |Real.sin θ| < 1 / 10 ^ 12 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_small
  have hcos_ge : 1 - 1 / 10 ^ 10 < Real.cos θ := by
    have hc := one_sub_cos_le_half_sq θ
    have hsq : θ ^ 2 < (1 / 10 ^ 12 : ℝ) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
    linarith [show (1 / 10 ^ 12 : ℝ) ^ 2 / 2 < 1 / 10 ^ 10 by norm_num]
  have h3000 : 2999 < 3000 * Real.cos θ := by linarith
  have h2000 : |2000 * Real.sin θ| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2000)]
    linarith
  -- Bound `|X - h * sin θ|` by comparing `h` to `2000` and `H - 2000`.
  have hlo2000 : -211 < X - 2000 * Real.sin θ := by linarith
  have hhi2000 : X - 2000 * Real.sin θ < 211 := by linarith
  have hloH2000 : -211 < X - (H - 2000) * Real.sin θ := by linarith
  have hhiH2000 : X - (H - 2000) * Real.sin θ < 211 := by linarith
  rw [abs_lt]
  by_cases h1 : h ≤ 2000
  · have hdiff : |(h - 2000) * Real.sin θ| < 1 := by
      rw [abs_mul]
      have ha : |h - 2000| ≤ 2000 := by rw [abs_le]; constructor <;> linarith
      calc |h - 2000| * |Real.sin θ| ≤ 2000 * (1 / 10 ^ 12) :=
            mul_le_mul ha (le_of_lt hsin_small) (abs_nonneg _) (by norm_num)
        _ < 1 := by norm_num
    have hd := abs_lt.mp hdiff
    constructor <;> linarith
  · by_cases h2 : H - 2000 ≤ h
    · have hdiff : |(h - (H - 2000)) * Real.sin θ| < 1 := by
        rw [abs_mul]
        have ha : |h - (H - 2000)| ≤ 2000 := by rw [abs_le]; constructor <;> linarith
        calc |h - (H - 2000)| * |Real.sin θ| ≤ 2000 * (1 / 10 ^ 12) :=
              mul_le_mul ha (le_of_lt hsin_small) (abs_nonneg _) (by norm_num)
          _ < 1 := by norm_num
      have hd := abs_lt.mp hdiff
      constructor <;> linarith
    · -- `2000 < h < H - 2000`: `X - h * sin θ` lies between the two endpoints.
      rcases le_or_gt 0 (Real.sin θ) with hs | hs
      · constructor <;> nlinarith
      · constructor <;> nlinarith

/-- Lemma 6.1 Step 3 (c): Horizontal port bands separate upright (`[-2460, -1540]`)
    from half-turned (`[1540, 2460]`). -/
theorem lemma_6_1_step3_port_bands {H X θ x y h : ℝ}
    (hH : 4 * 10 ^ 15 ≤ H)
    (hθ : |θ| < 422 / H)
    (hshift : |X - h * Real.sin θ| < 212)
    (hx : -2241 ≤ x ∧ x ≤ -1759)
    (hyh : |y - h| ≤ 41) :
    -- Upright x-coordinate lies in `[-2460, -1540] ⊂ (-∞, 0)`
    (-2460 < X + x * Real.cos θ - y * Real.sin θ ∧
     X + x * Real.cos θ - y * Real.sin θ < -1540) ∧
    -- Half-turned x-coordinate (under `x' = -x`, `y' = H - y`, with `h' = H - h`)
    -- lies in `[1540, 2460] ⊂ (0, ∞)` whenever `|X - (H - h) * sin θ| < 212`
    (|X - (H - h) * Real.sin θ| < 212 →
      1540 < X + (-x) * Real.cos θ - (H - y) * Real.sin θ ∧
      X + (-x) * Real.cos θ - (H - y) * Real.sin θ < 2460) := by
  have hH_pos : 0 < H := by linarith
  have hθ_small : |θ| < 1 / 10 ^ 12 := by
    have : 422 / H < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith
    linarith
  have hsin_small : |Real.sin θ| < 1 / 10 ^ 12 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_small
  have hcos_diff : |Real.cos θ - 1| < 1 / 10 ^ 10 := by
    have hc := one_sub_cos_le_half_sq θ
    have hsq : θ ^ 2 < (1 / 10 ^ 12 : ℝ) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
    have hle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    rw [abs_lt]; constructor <;> linarith [show (1 / 10 ^ 12 : ℝ) ^ 2 / 2 < 1 / 10 ^ 10 by norm_num]
  have hx_abs : |x| ≤ 2241 := by rw [abs_le]; constructor <;> linarith
  have hx_cos : |x * (Real.cos θ - 1)| < 1 := by
    rw [abs_mul]
    calc |x| * |Real.cos θ - 1| ≤ 2241 * (1 / 10 ^ 10) :=
          mul_le_mul hx_abs (le_of_lt hcos_diff) (abs_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  have hy_sin : |(y - h) * Real.sin θ| < 1 := by
    rw [abs_mul]
    calc |y - h| * |Real.sin θ| ≤ 41 * (1 / 10 ^ 12) :=
          mul_le_mul hyh (le_of_lt hsin_small) (abs_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  have hshift' := abs_lt.mp hshift
  have hx_cos' := abs_lt.mp hx_cos
  have hy_sin' := abs_lt.mp hy_sin
  constructor
  · have hrew : X + x * Real.cos θ - y * Real.sin θ =
        (X - h * Real.sin θ) + x + x * (Real.cos θ - 1) - (y - h) * Real.sin θ := by ring
    rw [hrew]; constructor <;> linarith
  · intro hshift_ht
    have hsh := abs_lt.mp hshift_ht
    have hrew : X + (-x) * Real.cos θ - (H - y) * Real.sin θ =
        (X - (H - h) * Real.sin θ) - x - x * (Real.cos θ - 1) + (y - h) * Real.sin θ := by ring
    rw [hrew]; constructor <;> linarith

/-- Lemma 6.1 Step 3 (d): Connectedness from `frame` forces every piece into the upright class
    when no edge can connect an upright piece (port band `x < 0`) to a half-turned piece (`x > 0`). -/
theorem lemma_6_1_step3_all_upright {V : Type*} (E : V → V → Prop)
    (cls : V → OrientationClass) (root : V)
    (hroot : cls root = .upright)
    (hconn : ∀ v, Relation.ReflTransGen (fun a b => E a b ∨ E b a) root v)
    (hcompat : ∀ u v, (E u v ∨ E v u) → cls u = cls v) :
    ∀ v, cls v = .upright := by
  intro v
  induction hconn v with
  | refl => exact hroot
  | tail _ hstep ih => rw [← hcompat _ _ hstep, ih]

/-- Lemma 6.1 Step 4 (a): Core width `6000` vs chamber width `6420` excludes two distinct
    upright pieces with `|Y₁ - Y₂| < 166`.
    Specifically, at height `h = (Y₁ + Y₂)/2 + H/2`, each piece's core produces an open
    horizontal slice `(L_k, R_k) ⊆ [-3210, 3210]` of length `6000 / cos θ_k ≥ 6000`;
    disjointness of the two open intervals is impossible since `12000 > 6420`. -/
theorem lemma_6_1_step4_no_branching {H X₁ Y₁ θ₁ X₂ Y₂ θ₂ : ℝ}
    (hH : 4 * 10 ^ 15 ≤ H)
    (hθ₁ : |θ₁| < 422 / H) (hθ₂ : |θ₂| < 422 / H)
    (hY : |Y₁ - Y₂| < 166)
    -- Every point `(x, y)` in the open core `(-3000, 3000) × (2000, H - 2000)` of piece `k`
    -- maps into `[-3210, 3210]` horizontally, and the two mapped open cores are disjoint:
    (hcore₁ : ∀ x y, -3000 < x → x < 3000 → 2000 < y → y < H - 2000 →
      -3210 ≤ X₁ + x * Real.cos θ₁ - y * Real.sin θ₁ ∧
      X₁ + x * Real.cos θ₁ - y * Real.sin θ₁ ≤ 3210)
    (hcore₂ : ∀ x y, -3000 < x → x < 3000 → 2000 < y → y < H - 2000 →
      -3210 ≤ X₂ + x * Real.cos θ₂ - y * Real.sin θ₂ ∧
      X₂ + x * Real.cos θ₂ - y * Real.sin θ₂ ≤ 3210)
    (hdisj : ∀ x₁ y₁ x₂ y₂,
      -3000 < x₁ → x₁ < 3000 → 2000 < y₁ → y₁ < H - 2000 →
      -3000 < x₂ → x₂ < 3000 → 2000 < y₂ → y₂ < H - 2000 →
      X₁ + x₁ * Real.cos θ₁ - y₁ * Real.sin θ₁ = X₂ + x₂ * Real.cos θ₂ - y₂ * Real.sin θ₂ →
      Y₁ + x₁ * Real.sin θ₁ + y₁ * Real.cos θ₁ = Y₂ + x₂ * Real.sin θ₂ + y₂ * Real.cos θ₂ →
      False) :
    False := by
  have hH_pos : 0 < H := by linarith
  -- Helper: for either piece `k`, at `h = (Y₁ + Y₂)/2 + H/2`, the slice
  -- `y_k(x) = (h - Y_k - x sin θ_k) / cos θ_k` lies in `(2000, H - 2000)` for all `x ∈ (-3000, 3000)`,
  -- and its mapped x-coordinate `g_k(x) = X_k - (h - Y_k) * tan θ_k + x / cos θ_k`
  -- spans an open interval of length `6000 / cos θ_k ≥ 6000` inside `[-3210, 3210]`.
  let h : ℝ := (Y₁ + Y₂) / 2 + H / 2
  have hslice : ∀ (X Y θ : ℝ), |θ| < 422 / H → |h - Y - H / 2| < 83 →
      0 < Real.cos θ ∧ Real.cos θ ≤ 1 ∧
      ∀ x, -3000 < x → x < 3000 →
        let y := (h - Y - x * Real.sin θ) / Real.cos θ
        2000 < y ∧ y < H - 2000 ∧
        Y + x * Real.sin θ + y * Real.cos θ = h ∧
        X + x * Real.cos θ - y * Real.sin θ =
          X - (h - Y) * (Real.sin θ / Real.cos θ) + x / Real.cos θ := by
    intro X Y θ hθ hYh
    have hθ_small : |θ| < 1 / 10 ^ 12 := by
      have : 422 / H < 1 / 10 ^ 12 := by rw [div_lt_iff₀ hH_pos]; linarith
      linarith
    have hsin_small : |Real.sin θ| < 1 / 10 ^ 12 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_small
    have hcos_gt : 99 / 100 < Real.cos θ := by
      have hc := one_sub_cos_le_half_sq θ
      have hsq : θ ^ 2 < (1 / 10 ^ 12 : ℝ) ^ 2 := by
        rw [← sq_abs θ]
        exact pow_lt_pow_left₀ hθ_small (abs_nonneg θ) (by norm_num)
      linarith [show (1 / 10 ^ 12 : ℝ) ^ 2 / 2 < 1 / 100 by norm_num]
    have hcos_pos : 0 < Real.cos θ := by linarith
    have hcos_ne : Real.cos θ ≠ 0 := ne_of_gt hcos_pos
    refine ⟨hcos_pos, Real.cos_le_one θ, ?_⟩
    intro x hx1 hx2
    dsimp only
    have hx_abs : |x| ≤ 3000 := by rw [abs_le]; constructor <;> linarith
    have hxsin : |x * Real.sin θ| < 1 := by
      rw [abs_mul]
      calc |x| * |Real.sin θ| ≤ 3000 * (1 / 10 ^ 12) :=
            mul_le_mul hx_abs (le_of_lt hsin_small) (abs_nonneg _) (by norm_num)
        _ < 1 := by norm_num
    have hHcos : (H / 2) * (1 - Real.cos θ) < 1 := by
      have hc := one_sub_cos_le_half_sq θ
      have hθ2 : θ ^ 2 ≤ (422 / H) ^ 2 := by
        rw [← sq_abs θ]
        exact pow_le_pow_left₀ (abs_nonneg θ) (le_of_lt hθ) 2
      have hcalc : (H / 2) * (θ ^ 2 / 2) ≤ 422 ^ 2 / (4 * H) := by
        have : (H / 2) * ((422 / H) ^ 2 / 2) = 422 ^ 2 / (4 * H) := by field_simp [ne_of_gt hH_pos]; ring
        nlinarith
      have hsmall : 422 ^ 2 / (4 * H) < 1 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      nlinarith
    have hYh' := abs_lt.mp hYh
    have hxsin' := abs_lt.mp hxsin
    -- `y - H/2 = ((h - Y - H/2) - x sin θ + (H/2)(1 - cos θ)) / cos θ`
    have hnum_hi : h - Y - x * Real.sin θ - (H / 2) * Real.cos θ < 85 := by linarith
    have hnum_lo : -85 < h - Y - x * Real.sin θ - (H / 2) * Real.cos θ := by
      have : 0 ≤ (H / 2) * (1 - Real.cos θ) := by nlinarith [Real.cos_le_one θ]
      linarith
    have hy_lo : 2000 < (h - Y - x * Real.sin θ) / Real.cos θ := by
      rw [lt_div_iff₀ hcos_pos]; nlinarith
    have hy_hi : (h - Y - x * Real.sin θ) / Real.cos θ < H - 2000 := by
      rw [div_lt_iff₀ hcos_pos]; nlinarith
    refine ⟨hy_lo, hy_hi, ?_, ?_⟩
    · field_simp [hcos_ne]; ring
    · field_simp [hcos_ne]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination x * hsc
  have hY₁ : |h - Y₁ - H / 2| < 83 := by
    have : h - Y₁ - H / 2 = (Y₂ - Y₁) / 2 := by dsimp [h]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    linarith
  have hY₂ : |h - Y₂ - H / 2| < 83 := by
    have : h - Y₂ - H / 2 = (Y₁ - Y₂) / 2 := by dsimp [h]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨hc1_pos, hc1_le, hs1⟩ := hslice X₁ Y₁ θ₁ hθ₁ hY₁
  obtain ⟨hc2_pos, hc2_le, hs2⟩ := hslice X₂ Y₂ θ₂ hθ₂ hY₂
  let c₁ := X₁ - (h - Y₁) * (Real.sin θ₁ / Real.cos θ₁)
  let c₂ := X₂ - (h - Y₂) * (Real.sin θ₂ / Real.cos θ₂)
  let L₁ := c₁ - 3000 / Real.cos θ₁
  let R₁ := c₁ + 3000 / Real.cos θ₁
  let L₂ := c₂ - 3000 / Real.cos θ₂
  let R₂ := c₂ + 3000 / Real.cos θ₂
  -- Lengths are `≥ 6000`:
  have hlen₁ : 6000 ≤ R₁ - L₁ := by
    dsimp [L₁, R₁]
    have : (3000 : ℝ) ≤ 3000 / Real.cos θ₁ := by rw [le_div_iff₀ hc1_pos]; nlinarith
    linarith
  have hlen₂ : 6000 ≤ R₂ - L₂ := by
    dsimp [L₂, R₂]
    have : (3000 : ℝ) ≤ 3000 / Real.cos θ₂ := by rw [le_div_iff₀ hc2_pos]; nlinarith
    linarith
  -- Endpoints lie in `[-3210, 3210]` (via interior points at `±2999`):
  have hbounds : ∀ (c cosθ : ℝ), 0 < cosθ →
      (∀ x, -3000 < x → x < 3000 → -3210 ≤ c + x / cosθ ∧ c + x / cosθ ≤ 3210) →
      -3210 ≤ c - 3000 / cosθ ∧ c + 3000 / cosθ ≤ 3210 := by
    intro c cosθ hcp hmem
    constructor
    · by_contra hlt
      have hlt' : c - 3000 / cosθ < -3210 := lt_of_not_ge hlt
      let δ := (-3210 - (c - 3000 / cosθ)) / 2
      have hδ_def : δ = (-3210 - (c - 3000 / cosθ)) / 2 := rfl
      have hδ : 0 < δ := by linarith only [hδ_def, hlt']
      let eps := min 1 (δ * cosθ)
      have heps_pos : 0 < eps := lt_min (by norm_num) (mul_pos hδ hcp)
      have heps_le1 : eps ≤ 1 := min_le_left _ _
      have heps_le2 : eps ≤ δ * cosθ := min_le_right _ _
      have hm := (hmem (-3000 + eps) (by linarith) (by linarith)).1
      have hdiv : (-3000 + eps) / cosθ ≤ -3000 / cosθ + δ := by
        rw [add_div, add_le_add_iff_left, div_le_iff₀ hcp]; exact heps_le2
      have hneg : (-3000 : ℝ) / cosθ = -(3000 / cosθ) := neg_div cosθ 3000
      linarith only [hm, hdiv, hneg, hδ_def, hlt']
    · by_contra hgt
      have hgt' : 3210 < c + 3000 / cosθ := lt_of_not_ge hgt
      let δ := ((c + 3000 / cosθ) - 3210) / 2
      have hδ_def : δ = ((c + 3000 / cosθ) - 3210) / 2 := rfl
      have hδ : 0 < δ := by linarith only [hδ_def, hgt']
      let eps := min 1 (δ * cosθ)
      have heps_pos : 0 < eps := lt_min (by norm_num) (mul_pos hδ hcp)
      have heps_le1 : eps ≤ 1 := min_le_left _ _
      have heps_le2 : eps ≤ δ * cosθ := min_le_right _ _
      have hm := (hmem (3000 - eps) (by linarith) (by linarith)).2
      have hdiv : 3000 / cosθ - δ ≤ (3000 - eps) / cosθ := by
        rw [sub_div, sub_le_sub_iff_left, div_le_iff₀ hcp]; exact heps_le2
      linarith only [hm, hdiv, hδ_def, hgt']
  have hB₁ : -3210 ≤ L₁ ∧ R₁ ≤ 3210 := by
    apply hbounds c₁ (Real.cos θ₁) hc1_pos
    intro x hx1 hx2
    obtain ⟨hy1, hy2, _, hgx⟩ := hs1 x hx1 hx2
    have hm := hcore₁ x ((h - Y₁ - x * Real.sin θ₁) / Real.cos θ₁) hx1 hx2 hy1 hy2
    rw [hgx] at hm
    exact hm
  have hB₂ : -3210 ≤ L₂ ∧ R₂ ≤ 3210 := by
    apply hbounds c₂ (Real.cos θ₂) hc2_pos
    intro x hx1 hx2
    obtain ⟨hy1, hy2, _, hgx⟩ := hs2 x hx1 hx2
    have hm := hcore₂ x ((h - Y₂ - x * Real.sin θ₂) / Real.cos θ₂) hx1 hx2 hy1 hy2
    rw [hgx] at hm
    exact hm
  -- The open intervals `(L₁, R₁)` and `(L₂, R₂)` are disjoint:
  have hinter : ∀ u, L₁ < u → u < R₁ → L₂ < u → u < R₂ → False := by
    intro u hu1 hu2 hu3 hu4
    let x₁ := (u - c₁) * Real.cos θ₁
    let x₂ := (u - c₂) * Real.cos θ₂
    have hx₁_lo : -3000 < x₁ := by
      dsimp [x₁, L₁] at hu1 ⊢
      have := mul_lt_mul_of_pos_right hu1 hc1_pos
      have : (c₁ - 3000 / Real.cos θ₁) * Real.cos θ₁ = c₁ * Real.cos θ₁ - 3000 := by
        field_simp [ne_of_gt hc1_pos]
      linarith
    have hx₁_hi : x₁ < 3000 := by
      dsimp [x₁, R₁] at hu2 ⊢
      have := mul_lt_mul_of_pos_right hu2 hc1_pos
      have : (c₁ + 3000 / Real.cos θ₁) * Real.cos θ₁ = c₁ * Real.cos θ₁ + 3000 := by
        field_simp [ne_of_gt hc1_pos]
      linarith
    have hx₂_lo : -3000 < x₂ := by
      dsimp [x₂, L₂] at hu3 ⊢
      have := mul_lt_mul_of_pos_right hu3 hc2_pos
      have : (c₂ - 3000 / Real.cos θ₂) * Real.cos θ₂ = c₂ * Real.cos θ₂ - 3000 := by
        field_simp [ne_of_gt hc2_pos]
      linarith
    have hx₂_hi : x₂ < 3000 := by
      dsimp [x₂, R₂] at hu4 ⊢
      have := mul_lt_mul_of_pos_right hu4 hc2_pos
      have : (c₂ + 3000 / Real.cos θ₂) * Real.cos θ₂ = c₂ * Real.cos θ₂ + 3000 := by
        field_simp [ne_of_gt hc2_pos]
      linarith
    obtain ⟨hy1a, hy1b, hmapy1, hmapx1⟩ := hs1 x₁ hx₁_lo hx₁_hi
    obtain ⟨hy2a, hy2b, hmapy2, hmapx2⟩ := hs2 x₂ hx₂_lo hx₂_hi
    have hxeq1 : c₁ + x₁ / Real.cos θ₁ = u := by
      dsimp [x₁]; field_simp [ne_of_gt hc1_pos]; ring
    have hxeq2 : c₂ + x₂ / Real.cos θ₂ = u := by
      dsimp [x₂]; field_simp [ne_of_gt hc2_pos]; ring
    exact hdisj x₁ _ x₂ _ hx₁_lo hx₁_hi hy1a hy1b hx₂_lo hx₂_hi hy2a hy2b
      (by rw [hmapx1, hmapx2, hxeq1, hxeq2]) (by rw [hmapy1, hmapy2])
  -- Two disjoint open intervals in `[-3210, 3210]` have total length `≤ 6420`, contradicting `≥ 12000`.
  have hsep : R₁ ≤ L₂ ∨ R₂ ≤ L₁ := by
    by_contra h
    have h1 : L₂ < R₁ := lt_of_not_ge (fun hle => h (Or.inl hle))
    have h2 : L₁ < R₂ := lt_of_not_ge (fun hle => h (Or.inr hle))
    let u := (max L₁ L₂ + min R₁ R₂) / 2
    have hu_def : u = (max L₁ L₂ + min R₁ R₂) / 2 := rfl
    have hlt : max L₁ L₂ < min R₁ R₂ :=
      lt_min (max_lt (by linarith) h1) (max_lt h2 (by linarith))
    exact hinter u
      (lt_of_le_of_lt (le_max_left _ _) (by linarith only [hu_def, hlt]))
      (lt_of_lt_of_le (by linarith only [hu_def, hlt]) (min_le_left _ _))
      (lt_of_le_of_lt (le_max_right _ _) (by linarith only [hu_def, hlt]))
      (lt_of_lt_of_le (by linarith only [hu_def, hlt]) (min_le_right _ _))
  rcases hsep with h12 | h21 <;> linarith

/-- Lemma 6.1 Step 4 (b): General finite directed graph Hamiltonian path theorem.
    A connected finite directed graph with `indegree ≤ 1`, `outdegree ≤ 1`, a strict
    height potential (`E u v → pot u < pot v`), `indegree root = 0`, and `outdegree sink = 0`
    is a single directed Hamiltonian path from `root` to `sink`. -/
theorem directed_chain_from_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (root sink : V) (pot : V → ℝ)
    (hpot : ∀ u v, E u v → pot u < pot v)
    (hout : ∀ u v₁ v₂, E u v₁ → E u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, E u₁ v → E u₂ v → u₁ = u₂)
    (hroot : ∀ u, ¬ E u root)
    (hsink : ∀ v, ¬ E sink v)
    (hconn : ∀ v, Relation.ReflTransGen (fun a b => E a b ∨ E b a) root v) :
    ∃ (chain : Fin (Fintype.card V) ≃ V),
      chain ⟨0, Fintype.card_pos_iff.mpr ⟨root⟩⟩ = root ∧
      chain ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨root⟩) Nat.one_pos⟩ = sink ∧
      ∀ (k : ℕ) (hk : k + 1 < Fintype.card V),
        E (chain ⟨k, by omega⟩) (chain ⟨k + 1, hk⟩) := by
  classical
  let next : V → Option V := fun u =>
    if h : ∃ v, E u v then some (Classical.choose h) else none
  have hnext_iff : ∀ u v, next u = some v ↔ E u v := by
    intro u v
    dsimp only [next]
    split_ifs with h
    · constructor
      · intro heq
        have hv : v = Classical.choose h := (Option.some.inj heq).symm
        rw [hv]; exact Classical.choose_spec h
      · intro huv
        congr 1; exact hout u _ _ (Classical.choose_spec h) huv
    · constructor
      · intro heq; cases heq
      · intro huv; exact absurd ⟨v, huv⟩ h
  let walk : ℕ → Option V := fun k => Nat.rec (some root) (fun _ acc => acc.bind next) k
  have hwalk_zero : walk 0 = some root := rfl
  have hwalk_succ : ∀ k, walk (k + 1) = (walk k).bind next := fun _ => rfl
  have hwalk_edge : ∀ k u v, walk k = some u → walk (k + 1) = some v → E u v := by
    intro k u v hu hv
    rw [hwalk_succ, hu] at hv
    exact (hnext_iff u v).mp hv
  have hwalk_none_mono : ∀ k₁ k₂, k₁ ≤ k₂ → walk k₁ = none → walk k₂ = none := by
    intro k₁ k₂ hle h1
    induction hle with
    | refl => exact h1
    | step _ ih => rw [hwalk_succ, ih]; rfl
  have hwalk_pot_mono : ∀ k₁ k₂ u v, k₁ < k₂ → walk k₁ = some u → walk k₂ = some v →
      pot u < pot v := by
    intro k₁ k₂ u v hlt hu hv
    induction k₂ generalizing v with
    | zero => omega
    | succ m ih =>
      have hm : walk m ≠ none := by
        intro hn; rw [hwalk_succ, hn] at hv; cases hv
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hm
      have he : E w v := hwalk_edge m w v hw hv
      have hpwv : pot w < pot v := hpot w v he
      by_cases hkm : k₁ = m
      · subst hkm; rw [hu] at hw; cases hw; exact hpwv
      · have hlt' : k₁ < m := by omega
        exact lt_trans (ih w hlt' hw) hpwv
  have hwalk_inj : ∀ k₁ k₂ u, walk k₁ = some u → walk k₂ = some u → k₁ = k₂ := by
    intro k₁ k₂ u h1 h2
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact absurd (hwalk_pot_mono k₁ k₂ u u hlt h1 h2) (lt_irrefl _)
    · exact heq
    · exact absurd (hwalk_pot_mono k₂ k₁ u u hgt h2 h1) (lt_irrefl _)
  -- Every vertex is reached by `walk`:
  have hreach : ∀ v, ∃ k, walk k = some v := by
    intro v
    induction hconn v with
    | refl => exact ⟨0, hwalk_zero⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hstep with hfwd | hbwd
      · exact ⟨k + 1, by rw [hwalk_succ, hk]; exact (hnext_iff _ _).mpr hfwd⟩
      · cases k with
        | zero =>
          rw [hwalk_zero] at hk
          cases hk
          exact absurd hbwd (hroot _)
        | succ m =>
          have hm : walk m ≠ none := by
            intro hn; rw [hwalk_succ, hn] at hk; cases hk
          obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hm
          have he : E u' _ := hwalk_edge m u' _ hu' hk
          have heq : _ = u' := hin _ u' _ hbwd he
          exact ⟨m, heq ▸ hu'⟩
  -- `walk (Fintype.card V) = none` by pigeonhole:
  have hwalk_card_none : walk (Fintype.card V) = none := by
    by_contra hne
    have hall : ∀ k ≤ Fintype.card V, walk k ≠ none := by
      intro k hk hn
      exact hne (hwalk_none_mono k (Fintype.card V) hk hn)
    let f : Fin (Fintype.card V + 1) → V := fun i =>
      Option.get (walk i.1) (Option.isSome_iff_ne_none.mpr (hall i.1 (by omega)))
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hi : walk i.1 = some (f i) := (Option.some_get _).symm
      have hj : walk j.1 = some (f j) := (Option.some_get _).symm
      rw [hij] at hi
      exact Fin.ext (hwalk_inj i.1 j.1 (f j) hi hj)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega
  -- Let `L` be the least `k` with `walk k = none`.
  have hex_none : ∃ k, walk k = none := ⟨Fintype.card V, hwalk_card_none⟩
  let L := @Nat.find (fun k => walk k = none) (Classical.decPred _) hex_none
  have hL_none : walk L = none := @Nat.find_spec (fun k => walk k = none) (Classical.decPred _) hex_none
  have hL_lt : ∀ k < L, walk k ≠ none :=
    fun k hk => @Nat.find_min (fun k => walk k = none) (Classical.decPred _) hex_none k hk
  let f : Fin L → V := fun i =>
    Option.get (walk i.1) (Option.isSome_iff_ne_none.mpr (hL_lt i.1 i.2))
  have hf_walk : ∀ i : Fin L, walk i.1 = some (f i) := fun i => (Option.some_get _).symm
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi := hf_walk i
    have hj := hf_walk j
    rw [hij] at hi
    exact Fin.ext (hwalk_inj i.1 j.1 (f j) hi hj)
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨k, hk⟩ := hreach v
    have hkL : k < L := by
      by_contra hge
      have hge' : L ≤ k := le_of_not_gt hge
      rw [hwalk_none_mono L k hge' hL_none] at hk
      cases hk
    refine ⟨⟨k, hkL⟩, ?_⟩
    have := hf_walk ⟨k, hkL⟩
    rw [hk] at this
    exact (Option.some.inj this).symm
  have hf_bij : Function.Bijective f := ⟨hf_inj, hf_surj⟩
  let eL : Fin L ≃ V := Equiv.ofBijective f hf_bij
  have hL_eq : L = Fintype.card V := by
    have := Fintype.card_congr eL
    simpa only [Fintype.card_fin] using this
  let chain : Fin (Fintype.card V) ≃ V := (finCongr hL_eq.symm).trans eL
  have hchain_walk : ∀ (k : ℕ) (hk : k < Fintype.card V), walk k = some (chain ⟨k, hk⟩) := by
    intro k hk
    exact hf_walk ⟨k, hL_eq.symm ▸ hk⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  refine ⟨chain, ?_, ?_, ?_⟩
  · have h0 := hchain_walk 0 hpos
    rw [hwalk_zero] at h0
    exact (Option.some.inj h0).symm
  · obtain ⟨j, hj⟩ := chain.surjective sink
    have hj_last : j.1 = Fintype.card V - 1 := by
      by_contra hne
      have hlt : j.1 + 1 < Fintype.card V := by omega
      have he : E (chain j) (chain ⟨j.1 + 1, hlt⟩) :=
        hwalk_edge j.1 _ _ (hchain_walk j.1 j.2) (hchain_walk (j.1 + 1) hlt)
      rw [hj] at he
      exact hsink _ he
    have : (⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin (Fintype.card V)) = j :=
      Fin.ext hj_last.symm
    rw [this, hj]
  · intro k hk
    exact hwalk_edge k _ _ (hchain_walk k (by omega)) (hchain_walk (k + 1) hk)

/-- Lemma 6.1 combined: Under the geometric invariants of a feasible assembly,
    the directed segment-contact graph is a single Hamiltonian path from `frame` to `terminal`
    visiting all `2n + 3` pieces, with every movable piece upright and every edge joining
    an output port to a matching input port. -/
theorem lemma_6_1_one_chain (W : PairedReturnWord)
    (E : PieceId W → PieceId W → Prop)
    (cls : PieceId W → OrientationClass)
    (Y : PieceId W → ℝ)
    (hframe_upright : cls .frame = .upright)
    (hconn : ∀ p, Relation.ReflTransGen (fun a b => E a b ∨ E b a) .frame p)
    (hband_compat : ∀ u v, (E u v ∨ E v u) → cls u = cls v)
    (hheight_step : ∀ u v, E u v → Y u < Y v)
    (hno_out_branch : ∀ u v₁ v₂, E u v₁ → E u v₂ → v₁ = v₂)
    (hno_in_branch : ∀ u₁ u₂ v, E u₁ v → E u₂ v → u₁ = u₂)
    (hframe_indeg : ∀ u, ¬ E u .frame)
    (hterm_outdeg : ∀ v, ¬ E .terminal v) :
    (∀ p, cls p = .upright) ∧
    ∃ (chain : Fin (2 * W.n + 3) ≃ PieceId W),
      chain ⟨0, by omega⟩ = .frame ∧
      chain ⟨2 * W.n + 2, by omega⟩ = .terminal ∧
      ∀ (k : ℕ) (hk : k + 1 < 2 * W.n + 3),
        E (chain ⟨k, by omega⟩) (chain ⟨k + 1, hk⟩) := by
  have hall_up := lemma_6_1_step3_all_upright E cls .frame hframe_upright hconn hband_compat
  obtain ⟨ch, h0, hlast, hedge⟩ :=
    directed_chain_from_deg_le_one E .frame .terminal Y
      hheight_step hno_out_branch hno_in_branch hframe_indeg hterm_outdeg hconn
  have hcard : Fintype.card (PieceId W) = 2 * W.n + 3 := PieceId.card_eq W
  let chain : Fin (2 * W.n + 3) ≃ PieceId W := (finCongr hcard.symm).trans ch
  refine ⟨hall_up, chain, ?_, ?_, ?_⟩
  · have hidx0 : finCongr hcard.symm ⟨0, by omega⟩ =
        ⟨0, Fintype.card_pos_iff.mpr ⟨.frame⟩⟩ := by ext; simp
    change ch (finCongr hcard.symm ⟨0, by omega⟩) = .frame
    rw [hidx0]; exact h0
  · have hidx : finCongr hcard.symm ⟨2 * W.n + 2, by omega⟩ =
        ⟨Fintype.card (PieceId W) - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨.frame⟩) Nat.one_pos⟩ := by
      ext; simp [hcard]
    change ch (finCongr hcard.symm ⟨2 * W.n + 2, by omega⟩) = .terminal
    rw [hidx]; exact hlast
  · intro k hk
    have hk' : k + 1 < Fintype.card (PieceId W) := by omega
    simpa [chain] using hedge k hk'

/-! ## Section 5: Lemma 6.2 (A Cut Count Forces the Two Parts) -/

/-- Discrete intermediate value theorem (upward): if `f a ≤ t` and `t + 1 ≤ f b` with `a ≤ b`,
    there exists `k` with `a ≤ k < b`, `f k ≤ t`, and `t + 1 ≤ f (k + 1)`. -/
private lemma discrete_ivt_up (f : ℕ → ℕ) (t : ℕ) :
    ∀ a b, a ≤ b → f a ≤ t → t + 1 ≤ f b →
      ∃ k, a ≤ k ∧ k < b ∧ f k ≤ t ∧ t + 1 ≤ f (k + 1) := by
  intro a b hab
  induction hab with
  | refl => intro h1 h2; omega
  | @step m hle ih =>
    intro ha hm1
    by_cases hm : f m ≤ t
    · exact ⟨m, hle, Nat.lt_succ_self m, hm, hm1⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih ha (by omega)
      exact ⟨k, h1, Nat.lt_trans h2 (Nat.lt_succ_self m), h3, h4⟩

/-- Discrete intermediate value theorem (downward): if `t + 1 ≤ f a` and `f b ≤ t` with `a ≤ b`,
    there exists `k` with `a ≤ k < b`, `t + 1 ≤ f k`, and `f (k + 1) ≤ t`. -/
private lemma discrete_ivt_down (f : ℕ → ℕ) (t : ℕ) :
    ∀ a b, a ≤ b → t + 1 ≤ f a → f b ≤ t →
      ∃ k, a ≤ k ∧ k < b ∧ t + 1 ≤ f k ∧ f (k + 1) ≤ t := by
  intro a b hab
  induction hab with
  | refl => intro h1 h2; omega
  | @step m hle ih =>
    intro ha hm1
    by_cases hm : t + 1 ≤ f m
    · exact ⟨m, hle, Nat.lt_succ_self m, hm, hm1⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih ha (by omega)
      exact ⟨k, h1, Nat.lt_trans h2 (Nat.lt_succ_self m), h3, h4⟩

/-- Lemma 6.2 (A cut count forces the two parts):
    Any Hamiltonian chain `chain : Fin (2n + 3) ≃ PieceId W` from `frame` to `terminal`
    where each consecutive pair `chain k → chain (k+1)` shares a matching `PortLabel W`
    MUST traverse:
    - one card of each level `0, 1, ..., n-1` in forward mode (`A_i → A_{i+1}`),
    - then `turn` at index `n + 1` (`A_n → B_n`),
    - then the remaining card of each level `n-1, ..., 0` in return mode (`B_{i+1} → B_i`),
    - and finally `terminal` at index `2n + 2` (input `B_0`). -/
theorem lemma_6_2_cut_count (W : PairedReturnWord)
    (chain : Fin (2 * W.n + 3) ≃ PieceId W)
    (hstart : chain ⟨0, by omega⟩ = .frame)
    (hend : chain ⟨2 * W.n + 2, by omega⟩ = .terminal)
    (lbl : Fin (2 * W.n + 2) → PortLabel W)
    (hout : ∀ k : Fin (2 * W.n + 2),
      (chain ⟨k.1, by omega⟩).hasOutputPort (lbl k))
    (hin : ∀ k : Fin (2 * W.n + 2),
      (chain ⟨k.1 + 1, by omega⟩).hasInputPort (lbl k)) :
    chain ⟨W.n + 1, by omega⟩ = .turn ∧
    (∃ b : Fin W.n → Bool,
      (∀ i : Fin W.n, chain ⟨i.1 + 1, by omega⟩ = .card i (b i)) ∧
      (∀ i : Fin W.n, chain ⟨2 * W.n + 1 - i.1, by omega⟩ = .card i (!(b i))) ∧
      (∀ j : Fin (W.n + 1), lbl ⟨j.1, by omega⟩ = .A j) ∧
      (∀ j : Fin (W.n + 1), lbl ⟨2 * W.n + 1 - j.1, by omega⟩ = .B j)) := by
  -- Locate the unique index `t_idx` of `turn`:
  let tIdx : Fin (2 * W.n + 3) := chain.symm .turn
  have ht_isLt : tIdx.1 < 2 * W.n + 3 := tIdx.2
  have ht_eq : chain tIdx = .turn := chain.apply_symm_apply .turn
  have ht_pos : 0 < tIdx.1 := by
    by_contra h0
    have heq : tIdx = ⟨0, by omega⟩ := Fin.ext (show tIdx.1 = 0 by omega)
    rw [heq, hstart] at ht_eq
    cases ht_eq
  have ht_lt : tIdx.1 < 2 * W.n + 2 := by
    by_contra hge
    have heq : tIdx = ⟨2 * W.n + 2, by omega⟩ := Fin.ext (show tIdx.1 = 2 * W.n + 2 by omega)
    rw [heq, hend] at ht_eq
    cases ht_eq
  -- Level sequence `L(k) = (lbl k).level` for `0 ≤ k < 2n + 2` (extended by `0` outside):
  let L : ℕ → ℕ := fun k =>
    if hk : k < 2 * W.n + 2 then (lbl ⟨k, hk⟩).level else 0
  -- Boundary values of `lbl` and `L`:
  have hlbl_0 : lbl ⟨0, by omega⟩ = .A ⟨0, by omega⟩ := by
    have h := hout ⟨0, by omega⟩
    rw [hstart] at h
    cases hlbl : lbl ⟨0, by omega⟩ with
    | A j => rw [hlbl] at h; simp [PieceId.hasOutputPort] at h; exact congrArg PortLabel.A h
    | B j => rw [hlbl] at h; simp [PieceId.hasOutputPort] at h
  have hL_0 : L 0 = 0 := by
    have h0 : 0 < 2 * W.n + 2 := by omega
    simp only [L, dif_pos h0, hlbl_0, PortLabel.level]
  have hlbl_t_in : lbl ⟨tIdx.1 - 1, by omega⟩ = .A ⟨W.n, by omega⟩ := by
    have h := hin ⟨tIdx.1 - 1, by omega⟩
    have hidx : (⟨tIdx.1 - 1 + 1, by omega⟩ : Fin (2 * W.n + 3)) = tIdx :=
      Fin.ext (show tIdx.1 - 1 + 1 = tIdx.1 by omega)
    rw [hidx, ht_eq] at h
    cases hlbl : lbl ⟨tIdx.1 - 1, by omega⟩ with
    | A j => rw [hlbl] at h; simp [PieceId.hasInputPort] at h; exact congrArg PortLabel.A (Fin.ext h)
    | B j => rw [hlbl] at h; simp [PieceId.hasInputPort] at h
  have hL_t_in : L (tIdx.1 - 1) = W.n := by
    have hk : tIdx.1 - 1 < 2 * W.n + 2 := by omega
    simp only [L, dif_pos hk, hlbl_t_in, PortLabel.level]
  have hlbl_t_out : lbl ⟨tIdx.1, by omega⟩ = .B ⟨W.n, by omega⟩ := by
    have h := hout ⟨tIdx.1, by omega⟩
    have hidx : (⟨tIdx.1, by omega⟩ : Fin (2 * W.n + 3)) = tIdx := Fin.ext rfl
    rw [hidx, ht_eq] at h
    cases hlbl : lbl ⟨tIdx.1, by omega⟩ with
    | A j => rw [hlbl] at h; simp [PieceId.hasOutputPort] at h
    | B j => rw [hlbl] at h; simp [PieceId.hasOutputPort] at h; exact congrArg PortLabel.B (Fin.ext h)
  have hL_t_out : L tIdx.1 = W.n := by
    have hk : tIdx.1 < 2 * W.n + 2 := by omega
    simp only [L, dif_pos hk, hlbl_t_out, PortLabel.level]
  have hlbl_end : lbl ⟨2 * W.n + 1, by omega⟩ = .B ⟨0, by omega⟩ := by
    have h := hin ⟨2 * W.n + 1, by omega⟩
    have hidx : (⟨2 * W.n + 1 + 1, by omega⟩ : Fin (2 * W.n + 3)) = ⟨2 * W.n + 2, by omega⟩ :=
      Fin.ext (show 2 * W.n + 1 + 1 = 2 * W.n + 2 by omega)
    rw [hidx, hend] at h
    cases hlbl : lbl ⟨2 * W.n + 1, by omega⟩ with
    | A j => rw [hlbl] at h; simp [PieceId.hasInputPort] at h
    | B j => rw [hlbl] at h; simp [PieceId.hasInputPort] at h; exact congrArg PortLabel.B h
  have hL_end : L (2 * W.n + 1) = 0 := by
    have hk : 2 * W.n + 1 < 2 * W.n + 2 := by omega
    simp only [L, dif_pos hk, hlbl_end, PortLabel.level]
  -- Helper: any index `m` strictly between `0` and `2n+2` and `≠ tIdx` is a card!
  have his_card : ∀ (m : Fin (2 * W.n + 3)), 0 < m.1 → m.1 < 2 * W.n + 2 → m ≠ tIdx →
      ∃ (j : Fin W.n) (a : Bool), chain m = .card j a := by
    intro m hm0 hm2 hmt
    cases hc : chain m with
    | frame =>
      have : m = ⟨0, by omega⟩ := chain.injective (hc.trans hstart.symm)
      rw [this] at hm0; simp at hm0
    | terminal =>
      have : m = ⟨2 * W.n + 2, by omega⟩ := chain.injective (hc.trans hend.symm)
      rw [this] at hm2; simp at hm2
    | turn =>
      exact absurd (chain.injective (hc.trans ht_eq.symm)) hmt
    | card j a => exact ⟨j, a, rfl⟩
  -- Helper: level constraints on a card at position `k + 1` (with `k + 1 ≠ tIdx`).
  have hcard_levels : ∀ (k : ℕ) (hk : k + 1 < 2 * W.n + 2) (j : Fin W.n) (a : Bool),
      chain ⟨k + 1, by omega⟩ = .card j a →
      (L k = j.1 ∨ L k = j.1 + 1) ∧ (L (k + 1) = j.1 ∨ L (k + 1) = j.1 + 1) ∧
      (L k = j.1 → lbl ⟨k, by omega⟩ = .A ⟨j.1, by omega⟩) ∧
      (L k = j.1 + 1 → lbl ⟨k, by omega⟩ = .B ⟨j.1 + 1, by omega⟩) ∧
      (L (k + 1) = j.1 + 1 → lbl ⟨k + 1, hk⟩ = .A ⟨j.1 + 1, by omega⟩) ∧
      (L (k + 1) = j.1 → lbl ⟨k + 1, hk⟩ = .B ⟨j.1, by omega⟩) := by
    intro k hk j a hck
    have h_in := hin ⟨k, by omega⟩
    have h_out := hout ⟨k + 1, hk⟩
    rw [hck] at h_in h_out
    have hk1 : k < 2 * W.n + 2 := by omega
    have hL_k : L k = (lbl ⟨k, hk1⟩).level := by simp [L, hk1]
    have hL_k1 : L (k + 1) = (lbl ⟨k + 1, hk⟩).level := by simp [L, hk]
    cases hl1 : lbl ⟨k, hk1⟩ with
    | A p =>
      rw [hl1] at h_in hL_k; simp [PieceId.hasInputPort] at h_in
      cases hl2 : lbl ⟨k + 1, hk⟩ with
      | A q =>
        rw [hl2] at h_out hL_k1; simp [PieceId.hasOutputPort] at h_out
        simp [PortLabel.level] at hL_k hL_k1
        refine ⟨Or.inl (by omega), Or.inr (by omega),
          fun _ => by congr 1; exact Fin.ext (by omega), fun h => by omega,
          fun _ => by congr 1; exact Fin.ext (by omega), fun h => by omega⟩
      | B q =>
        rw [hl2] at h_out hL_k1; simp [PieceId.hasOutputPort] at h_out
        simp [PortLabel.level] at hL_k hL_k1
        refine ⟨Or.inl (by omega), Or.inl (by omega),
          fun _ => by congr 1; exact Fin.ext (by omega), fun h => by omega,
          fun h => by omega, fun _ => by congr 1; exact Fin.ext (by omega)⟩
    | B p =>
      rw [hl1] at h_in hL_k; simp [PieceId.hasInputPort] at h_in
      cases hl2 : lbl ⟨k + 1, hk⟩ with
      | A q =>
        rw [hl2] at h_out hL_k1; simp [PieceId.hasOutputPort] at h_out
        simp [PortLabel.level] at hL_k hL_k1
        refine ⟨Or.inr (by omega), Or.inr (by omega),
          fun h => by omega, fun _ => by congr 1; exact Fin.ext (by omega),
          fun _ => by congr 1; exact Fin.ext (by omega), fun h => by omega⟩
      | B q =>
        rw [hl2] at h_out hL_k1; simp [PieceId.hasOutputPort] at h_out
        simp [PortLabel.level] at hL_k hL_k1
        refine ⟨Or.inr (by omega), Or.inl (by omega),
          fun h => by omega, fun _ => by congr 1; exact Fin.ext (by omega),
          fun h => by omega, fun _ => by congr 1; exact Fin.ext (by omega)⟩
  -- For every level `i : Fin W.n`, there is a forward-crossing index `k_up(i) + 1 ∈ [1, tIdx - 1]`
  -- with `chain (k_up(i) + 1) = .card i _` and a downward-crossing index `k_dn(i) + 1 ∈ [tIdx + 1, 2n + 1]`
  -- with `chain (k_dn(i) + 1) = .card i _`.
  have hup_exists : ∀ i : Fin W.n, ∃ k : ℕ, ∃ _ : k + 1 < tIdx.1,
      (∃ a : Bool, chain ⟨k + 1, by omega⟩ = .card i a) ∧
      L k = i.1 ∧ L (k + 1) = i.1 + 1 := by
    intro i
    have hi_lt : i.1 < W.n := i.2
    obtain ⟨k, _, hk_lt, hle, hge⟩ :=
      discrete_ivt_up L i.1 0 (tIdx.1 - 1) (Nat.zero_le _) (by omega) (by omega)
    have hk_lt_t : k + 1 < tIdx.1 := by omega
    have hmt : (⟨k + 1, by omega⟩ : Fin (2 * W.n + 3)) ≠ tIdx := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨j, a, hcj⟩ := his_card ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hmt
    have ⟨hLk, hLk1, _, _, _, _⟩ := hcard_levels k (by omega) j a hcj
    have hvals : j.1 = i.1 ∧ L k = i.1 ∧ L (k + 1) = i.1 + 1 := by
      rcases hLk with hLk | hLk <;> rcases hLk1 with hLk1 | hLk1 <;> omega
    have hji : j = i := Fin.ext hvals.1
    subst hji
    exact ⟨k, hk_lt_t, ⟨a, hcj⟩, hvals.2.1, hvals.2.2⟩
  have hdn_exists : ∀ i : Fin W.n, ∃ k : ℕ, tIdx.1 ≤ k ∧ ∃ _ : k + 1 < 2 * W.n + 2,
      (∃ a : Bool, chain ⟨k + 1, by omega⟩ = .card i a) ∧
      L k = i.1 + 1 ∧ L (k + 1) = i.1 := by
    intro i
    have hi_lt : i.1 < W.n := i.2
    obtain ⟨k, hge_t, hk_lt, hge, hle⟩ :=
      discrete_ivt_down L i.1 tIdx.1 (2 * W.n + 1) (by omega) (by omega) (by omega)
    have hk_lt2 : k + 1 < 2 * W.n + 2 := by omega
    have hmt : (⟨k + 1, by omega⟩ : Fin (2 * W.n + 3)) ≠ tIdx := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨j, a, hcj⟩ := his_card ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hmt
    have ⟨hLk, hLk1, _, _, _, _⟩ := hcard_levels k hk_lt2 j a hcj
    have hvals : j.1 = i.1 ∧ L k = i.1 + 1 ∧ L (k + 1) = i.1 := by
      rcases hLk with hLk | hLk <;> rcases hLk1 with hLk1 | hLk1 <;> omega
    have hji : j = i := Fin.ext hvals.1
    subst hji
    exact ⟨k, hge_t, hk_lt2, ⟨a, hcj⟩, hvals.2.1, hvals.2.2⟩
  -- Choose `k_up : Fin W.n → Fin (tIdx.1 - 1)` and `k_dn : Fin W.n → Fin (2 * W.n + 1 - tIdx.1)`
  -- and prove both are injective, forcing `tIdx.1 = W.n + 1`!
  let kUp : Fin W.n → Fin (tIdx.1 - 1) := fun i =>
    ⟨(Classical.choose (hup_exists i)), by
      have ⟨hk, _⟩ := Classical.choose_spec (hup_exists i); omega⟩
  have hkUp_inj : Function.Injective kUp := by
    intro i₁ i₂ heq
    have ⟨_, h1, _, _⟩ := Classical.choose_spec (hup_exists i₁)
    have ⟨_, h2, _, _⟩ := Classical.choose_spec (hup_exists i₂)
    have hval : Classical.choose (hup_exists i₁) = Classical.choose (hup_exists i₂) :=
      congrArg Fin.val heq
    obtain ⟨a₁, ha₁⟩ := h1
    obtain ⟨a₂, ha₂⟩ := h2
    have hidx : (⟨Classical.choose (hup_exists i₁) + 1, by omega⟩ : Fin (2 * W.n + 3)) =
        ⟨Classical.choose (hup_exists i₂) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, ha₂] at ha₁
    cases ha₁; rfl
  let kDn : Fin W.n → Fin (2 * W.n + 1 - tIdx.1) := fun i =>
    ⟨(Classical.choose (hdn_exists i)) - tIdx.1, by
      have ⟨h1, h2, _⟩ := Classical.choose_spec (hdn_exists i)
      omega⟩
  have hkDn_inj : Function.Injective kDn := by
    intro i₁ i₂ heq
    have ⟨_, _, h1, _, _⟩ := Classical.choose_spec (hdn_exists i₁)
    have ⟨_, _, h2, _, _⟩ := Classical.choose_spec (hdn_exists i₂)
    have hval : Classical.choose (hdn_exists i₁) = Classical.choose (hdn_exists i₂) := by
      have := congrArg Fin.val heq; dsimp [kDn] at this; omega
    obtain ⟨a₁, ha₁⟩ := h1
    obtain ⟨a₂, ha₂⟩ := h2
    have hidx : (⟨Classical.choose (hdn_exists i₁) + 1, by omega⟩ : Fin (2 * W.n + 3)) =
        ⟨Classical.choose (hdn_exists i₂) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, ha₂] at ha₁
    cases ha₁; rfl
  have hcard_up : W.n ≤ tIdx.1 - 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective kUp hkUp_inj
  have hcard_dn : W.n ≤ 2 * W.n + 1 - tIdx.1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective kDn hkDn_inj
  have ht_val : tIdx.1 = W.n + 1 := by omega
  have hturn_pos : chain ⟨W.n + 1, by omega⟩ = .turn := by
    have : (⟨W.n + 1, by omega⟩ : Fin (2 * W.n + 3)) = tIdx := Fin.ext ht_val.symm
    rw [this, ht_eq]
  -- Since `tIdx.1 - 1 = W.n` and `2 * W.n + 1 - tIdx.1 = W.n`, both `kUp` and `kDn` are bijections!
  have hkUp_surj : Function.Surjective kUp :=
    (Finite.injective_iff_surjective_of_equiv (finCongr (by omega : W.n = tIdx.1 - 1))).mp hkUp_inj
  have hkDn_surj : Function.Surjective kDn :=
    (Finite.injective_iff_surjective_of_equiv
      (finCongr (by omega : W.n = 2 * W.n + 1 - tIdx.1))).mp hkDn_inj
  -- Every step `k < W.n` is a forward step `L (k + 1) = L k + 1`:
  have hL_step_up : ∀ k < W.n, L (k + 1) = L k + 1 := by
    intro k hk
    obtain ⟨i, hi⟩ := hkUp_surj ⟨k, by omega⟩
    have hval : Classical.choose (hup_exists i) = k := congrArg Fin.val hi
    have ⟨_, _, hLk, hLk1⟩ := Classical.choose_spec (hup_exists i)
    rw [hval] at hLk hLk1
    omega
  have hL_up : ∀ k ≤ W.n, L k = k := by
    intro k hk
    induction k with
    | zero => exact hL_0
    | succ m ih => rw [hL_step_up m (by omega), ih (by omega)]
  -- Every step `k` with `W.n + 1 ≤ k < 2 * W.n + 1` is a return step `L k = L (k + 1) + 1`:
  have hL_step_dn : ∀ k, W.n + 1 ≤ k → k < 2 * W.n + 1 → L k = L (k + 1) + 1 := by
    intro k hk1 hk2
    obtain ⟨i, hi⟩ := hkDn_surj ⟨k - tIdx.1, by omega⟩
    have ⟨_, _, _, hLk, hLk1⟩ := Classical.choose_spec (hdn_exists i)
    have hval : Classical.choose (hdn_exists i) = k := by
      have := congrArg Fin.val hi; dsimp [kDn] at this; omega
    rw [hval] at hLk hLk1
    omega
  have hL_dn : ∀ d ≤ W.n, L (W.n + 1 + d) = W.n - d := by
    intro d hd
    induction d with
    | zero => simpa [ht_val] using hL_t_out
    | succ m ih =>
      have hstep := hL_step_dn (W.n + 1 + m) (by omega) (by omega)
      have ihm := ih (by omega)
      have hrew : W.n + 1 + (m + 1) = W.n + 1 + m + 1 := by omega
      rw [hrew]; omega
  -- Identify `chain (i + 1)` and `chain (2n + 1 - i)` for every `i : Fin W.n`:
  have hfwd_card : ∀ i : Fin W.n, ∃ a : Bool, chain ⟨i.1 + 1, by omega⟩ = .card i a := by
    intro i
    obtain ⟨i', hi'⟩ := hkUp_surj ⟨i.1, by omega⟩
    have hval : Classical.choose (hup_exists i') = i.1 := congrArg Fin.val hi'
    have ⟨_, hcard, hLk, _⟩ := Classical.choose_spec (hup_exists i')
    rw [hval] at hLk
    have hii' : i' = i := Fin.ext (by have := hL_up i.1 (by omega); omega)
    obtain ⟨a, ha⟩ := hcard
    have hidx : (⟨Classical.choose (hup_exists i') + 1, by omega⟩ : Fin (2 * W.n + 3)) =
        ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at ha
    exact ⟨a, ha.trans (congrArg (fun x => PieceId.card x a) hii')⟩
  have hret_card : ∀ i : Fin W.n, ∃ a : Bool, chain ⟨2 * W.n + 1 - i.1, by omega⟩ = .card i a := by
    intro i
    obtain ⟨i', hi'⟩ := hkDn_surj ⟨W.n - 1 - i.1, by omega⟩
    have ⟨_, _, hcard, hLk, _⟩ := Classical.choose_spec (hdn_exists i')
    have hval : Classical.choose (hdn_exists i') = 2 * W.n - i.1 := by
      have := congrArg Fin.val hi'; dsimp [kDn] at this; omega
    rw [hval] at hLk
    have hLval : L (2 * W.n - i.1) = i.1 + 1 := by
      have h := hL_dn (W.n - 1 - i.1) (by omega)
      have hidx : W.n + 1 + (W.n - 1 - i.1) = 2 * W.n - i.1 := by omega
      rw [hidx] at h; omega
    have hii' : i' = i := Fin.ext (by omega)
    obtain ⟨a, ha⟩ := hcard
    have hidx : (⟨Classical.choose (hdn_exists i') + 1, by omega⟩ : Fin (2 * W.n + 3)) =
        ⟨2 * W.n + 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at ha
    exact ⟨a, ha.trans (congrArg (fun x => PieceId.card x a) hii')⟩
  -- Define `b i` from `hfwd_card i`:
  let b : Fin W.n → Bool := fun i => Classical.choose (hfwd_card i)
  have hb_fwd : ∀ i : Fin W.n, chain ⟨i.1 + 1, by omega⟩ = .card i (b i) :=
    fun i => Classical.choose_spec (hfwd_card i)
  have hb_ret : ∀ i : Fin W.n, chain ⟨2 * W.n + 1 - i.1, by omega⟩ = .card i (!(b i)) := by
    intro i
    obtain ⟨a', ha'⟩ := hret_card i
    have hne : a' ≠ b i := by
      intro heq
      rw [heq, ← hb_fwd i] at ha'
      have := congrArg Fin.val (chain.injective ha')
      dsimp at this; omega
    have hbool : a' = !(b i) := by
      cases ha'' : a' <;> cases hb'' : b i
      · rw [ha'', hb''] at hne; exact absurd rfl hne
      · rfl
      · rfl
      · rw [ha'', hb''] at hne; exact absurd rfl hne
    rwa [← hbool]
  -- Finally identify all `lbl` values:
  have hlbl_A : ∀ j : Fin (W.n + 1), lbl ⟨j.1, by omega⟩ = .A j := by
    intro j
    have hj_lt : j.1 < W.n + 1 := j.2
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0]; exact hlbl_0
    · let i : Fin W.n := ⟨j.1 - 1, by omega⟩
      have hcl := hcard_levels i.1 (by omega) i (b i) (hb_fwd i)
      have hL1 : L (i.1 + 1) = i.1 + 1 := hL_up (i.1 + 1) (by omega)
      have h := hcl.2.2.2.2.1 hL1
      have hidx : (⟨i.1 + 1, by omega⟩ : Fin (2 * W.n + 2)) = ⟨j.1, by omega⟩ :=
        Fin.ext (by dsimp [i]; omega)
      have hj' : (⟨i.1 + 1, by omega⟩ : Fin (W.n + 1)) = j :=
        Fin.ext (by dsimp [i]; omega)
      rw [hidx, hj'] at h
      exact h
  have hlbl_B : ∀ j : Fin (W.n + 1), lbl ⟨2 * W.n + 1 - j.1, by omega⟩ = .B j := by
    intro j
    have hj_lt : j.1 < W.n + 1 := j.2
    by_cases hj : j.1 = W.n
    · have hjn : j = ⟨W.n, by omega⟩ := Fin.ext hj
      rw [hjn]
      have hidx : (⟨2 * W.n + 1 - W.n, by omega⟩ : Fin (2 * W.n + 2)) =
          ⟨tIdx.1, by omega⟩ := Fin.ext (show 2 * W.n + 1 - W.n = tIdx.1 by omega)
      rw [hidx]; exact hlbl_t_out
    · let i : Fin W.n := ⟨j.1, by omega⟩
      have hcl := hcard_levels (2 * W.n - i.1) (by omega) i (!(b i)) (by
        have hidx : (⟨2 * W.n - i.1 + 1, by omega⟩ : Fin (2 * W.n + 3)) =
            ⟨2 * W.n + 1 - i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hidx]; exact hb_ret i)
      have hL1 : L (2 * W.n - i.1 + 1) = i.1 := by
        have h := hL_dn (W.n - i.1) (by omega)
        have hidx : W.n + 1 + (W.n - i.1) = 2 * W.n - i.1 + 1 := by omega
        rw [hidx] at h; omega
      have h := hcl.2.2.2.2.2 hL1
      have hidx : (⟨2 * W.n - i.1 + 1, by omega⟩ : Fin (2 * W.n + 2)) =
          ⟨2 * W.n + 1 - j.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hj' : (⟨i.1, by omega⟩ : Fin (W.n + 1)) = j := Fin.ext rfl
      rw [hidx, hj'] at h
      exact h
  exact ⟨hturn_pos, b, hb_fwd, hb_ret, hlbl_A, hlbl_B⟩

/-! ## Section 6: Lemma 6.3 (The Terminal is Exactly Upright) -/

/-- Lemma 6.3 (The terminal is exactly upright):
    If the terminal `Z` is in the upright class with `|θ| < 422 / H`, `Y > -22` (`H ≥ 8000`),
    and its four probe tips `(-3211, 3000), (3209, 3000), (-3211, 4000), (3209, 4000)`
    lie horizontally in `[-3210, 3210]`, then:
    (1) all four tips lie strictly above height `2900` (above the slit),
    (2) `θ = 0` (hence orientation `r = e^{i θ} = 1`), and
    (3) `X = 1`. -/
theorem lemma_6_3_terminal_upright {H X Y θ : ℝ}
    (hH : 8000 ≤ H)
    (hθ : |θ| < 422 / H)
    (hY : -22 < Y)
    -- Horizontal containment of the four probe tips in `[-3210, 3210]`:
    (hBL_lo : -3210 ≤ X + (-3211) * Real.cos θ - 3000 * Real.sin θ)
    (hBR_hi : X + 3209 * Real.cos θ - 3000 * Real.sin θ ≤ 3210)
    (hTL_lo : -3210 ≤ X + (-3211) * Real.cos θ - 4000 * Real.sin θ)
    (hTR_hi : X + 3209 * Real.cos θ - 4000 * Real.sin θ ≤ 3210) :
    -- (1) Heights of all four tips exceed `2900`:
    (2900 < Y + (-3211) * Real.sin θ + 3000 * Real.cos θ ∧
     2900 < Y + 3209 * Real.sin θ + 3000 * Real.cos θ ∧
     2900 < Y + (-3211) * Real.sin θ + 4000 * Real.cos θ ∧
     2900 < Y + 3209 * Real.sin θ + 4000 * Real.cos θ) ∧
    -- (2) `θ = 0` (orientation `1`):
    θ = 0 ∧
    -- (3) `X = 1`:
    X = 1 := by
  have hH_pos : 0 < H := by linarith
  have hθ_lt : |θ| < 422 / 8000 := by
    have : 422 / H ≤ 422 / 8000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH
    linarith
  have hθ_pi : |θ| ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  -- (1) Height bound `> 2900`:
  have hcos_gt : 998 / 1000 < Real.cos θ := by
    have hc := one_sub_cos_le_half_sq θ
    have hsq : θ ^ 2 < (422 / 8000 : ℝ) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_lt_pow_left₀ hθ_lt (abs_nonneg θ) (by norm_num)
    linarith [show (422 / 8000 : ℝ) ^ 2 / 2 < 2 / 1000 by norm_num]
  have hsin_lt : |Real.sin θ| < 422 / 8000 := lt_of_le_of_lt Real.abs_sin_le_abs hθ_lt
  have hsin_b := abs_lt.mp hsin_lt
  have hheights :
      2900 < Y + (-3211) * Real.sin θ + 3000 * Real.cos θ ∧
      2900 < Y + 3209 * Real.sin θ + 3000 * Real.cos θ ∧
      2900 < Y + (-3211) * Real.sin θ + 4000 * Real.cos θ ∧
      2900 < Y + 3209 * Real.sin θ + 4000 * Real.cos θ := by
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- (2) Horizontal span `6420 cos θ + 1000 |sin θ| ≤ 6420` forces `θ = 0`:
  have hspan : 6420 * Real.cos θ + 1000 * |Real.sin θ| ≤ 6420 := by
    rcases le_or_gt 0 (Real.sin θ) with hs | hs
    · rw [abs_of_nonneg hs]
      -- Use `hBR_hi - hTL_lo`? Wait:
      -- `hBR_hi`: `X + 3209 cos θ - 3000 sin θ ≤ 3210`
      -- `hTL_lo`: `-3210 ≤ X - 3211 cos θ - 4000 sin θ`
      -- Subtracting: `6420 cos θ + 1000 sin θ ≤ 6420`!
      linarith
    · rw [abs_of_neg hs]
      -- Use `hTR_hi - hBL_lo`:
      -- `hTR_hi`: `X + 3209 cos θ - 4000 sin θ ≤ 3210`
      -- `hBL_lo`: `-3210 ≤ X - 3211 cos θ - 3000 sin θ`
      -- Subtracting: `6420 cos θ - 1000 sin θ ≤ 6420`!
      linarith
  have hθ0 : θ = 0 := by
    by_contra hne
    have hpos : 0 < |θ| := abs_pos.mpr hne
    -- `6420 * (1 - cos θ) ≤ 6420 * (θ^2 / 2) = 3210 * |θ|^2`
    -- `1000 * |sin θ| ≥ 1000 * |θ| * cos θ > 1000 * |θ| * 0.998 = 998 * |θ|`
    -- Since `|θ| < 422 / 8000 < 998 / 3210`, we get `3210 * |θ|^2 < 998 * |θ|`, contradiction!
    have h1 : 6420 * (1 - Real.cos θ) ≤ 3210 * |θ| ^ 2 := by
      have := one_sub_cos_le_half_sq θ
      rw [sq_abs]
      linarith
    have h2 : 998 * |θ| < 1000 * |Real.sin θ| := by
      have hs := abs_mul_cos_le_abs_sin hθ_pi
      nlinarith
    have h3 : 3210 * |θ| ^ 2 < 998 * |θ| := by nlinarith
    linarith
  -- (3) `X = 1`:
  have hX1 : X = 1 := by
    rw [hθ0, Real.cos_zero, Real.sin_zero] at hBL_lo hBR_hi
    linarith
  exact ⟨hheights, hθ0, hX1⟩

/-! ## Section 7: Lemma 6.4 (Soundness & Completeness of Paired-Data Realization) -/

/-- Lemma 6.4 Step 1 (a): Cone sliding with global port angle `|φ| < 1/16` has
    nonnegative horizontal component: `Re (e^{i φ} (δ_x + i δ_y)) = δ_x cos φ - δ_y sin φ ≥ 0`. -/
theorem cone_slide_re_nonneg {φ δ_x δ_y : ℝ}
    (hφ : |φ| < 1 / 16)
    (hcone : |δ_y| ≤ δ_x) :
    0 ≤ δ_x * Real.cos φ - δ_y * Real.sin φ := by
  have hδx : 0 ≤ δ_x := le_trans (abs_nonneg δ_y) hcone
  have hcos : 1 - 1 / 512 < Real.cos φ := by
    have hc := one_sub_cos_le_half_sq φ
    have hsq : φ ^ 2 < (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs φ]
      exact pow_lt_pow_left₀ hφ (abs_nonneg φ) (by norm_num)
    linarith [show (1 / 16 : ℝ) ^ 2 / 2 = 1 / 512 by norm_num]
  have hsin : |Real.sin φ| < 1 / 16 := lt_of_le_of_lt Real.abs_sin_le_abs hφ
  have hprod : δ_y * Real.sin φ ≤ δ_x * |Real.sin φ| := by
    calc δ_y * Real.sin φ ≤ |δ_y * Real.sin φ| := le_abs_self _
      _ = |δ_y| * |Real.sin φ| := abs_mul _ _
      _ ≤ δ_x * |Real.sin φ| := mul_le_mul_of_nonneg_right hcone (abs_nonneg _)
  have hcos_ge_sin : |Real.sin φ| ≤ Real.cos φ := by linarith
  nlinarith

/-- Complex form of `cone_slide_re_nonneg`: for `u = e^{i φ}` (`|φ| < 1/16`) and
    `δ = (δ_x, δ_y)` in the cone `|δ_y| ≤ δ_x`, `0 ≤ (u * δ).re`. -/
theorem cone_slide_complex_re_nonneg {φ : ℝ} {δ : ℂ}
    (hφ : |φ| < 1 / 16) (hcone : |δ.im| ≤ δ.re) :
    0 ≤ (Complex.exp (↑φ * Complex.I) * δ).re := by
  have hre : (Complex.exp (↑φ * Complex.I) * δ).re =
      δ.re * Real.cos φ - δ.im * Real.sin φ := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre]
  exact cone_slide_re_nonneg hφ hcone

/-- Lemma 6.4 Step 1 (b): Telescoping identity for the chain reference positions
    `z_{j+1} = z_j + step_j + e_j` vs ideal `z^{ideal}_{j+1} = z^{ideal}_j + step_j`. -/
theorem chain_telescoping (step e z z_ideal : ℕ → ℂ)
    (hz0 : z 0 = e 0) (hi0 : z_ideal 0 = 0)
    (hz_step : ∀ j, z (j + 1) = z j + step j + e (j + 1))
    (hi_step : ∀ j, z_ideal (j + 1) = z_ideal j + step j) :
    ∀ j, z j = z_ideal j + ∑ ℓ ∈ Finset.range (j + 1), e ℓ := by
  intro j
  induction j with
  | zero => simp [hz0, hi0]
  | succ m ih =>
    rw [hz_step m, hi_step m, ih, Finset.sum_range_succ (n := m + 1)]
    ring

/-- Monotonicity corollary: if `(e ℓ).re ≥ 0` for all `ℓ`, then `(z_ideal j).re ≤ (z j).re`. -/
theorem chain_re_ge_ideal (step e z z_ideal : ℕ → ℂ)
    (hz0 : z 0 = e 0) (hi0 : z_ideal 0 = 0)
    (hz_step : ∀ j, z (j + 1) = z j + step j + e (j + 1))
    (hi_step : ∀ j, z_ideal (j + 1) = z_ideal j + step j)
    (he_nonneg : ∀ ℓ, 0 ≤ (e ℓ).re) :
    ∀ j, (z_ideal j).re ≤ (z j).re := by
  intro j
  rw [chain_telescoping step e z z_ideal hz0 hi0 hz_step hi_step j]
  simp only [Complex.add_re, Complex.re_sum]
  have hsum : 0 ≤ ∑ ℓ ∈ Finset.range (j + 1), (e ℓ).re :=
    Finset.sum_nonneg (fun ℓ _ => he_nonneg ℓ)
  linarith

/-- Global port angle bound in Lemma 6.4 Step 1:
    `4 * P * ε^4 + 10⁻⁶ < 1 / 16`. -/
lemma global_port_angle_lt_inv16 (W : PairedReturnWord) :
    4 * (W.pieceCount : ℝ) * W.eps ^ 4 + 1 / 10 ^ 6 < 1 / 16 := by
  have h2P := two_P_eps_eq W
  have heps := eps_pos W
  have hle := eps_le W
  have h3 : W.eps ^ 3 ≤ ((4 * 10 ^ 7 : ℝ)⁻¹) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt heps) hle 3
  have hterm : 4 * (W.pieceCount : ℝ) * W.eps ^ 4 =
      2 * (2 * (W.pieceCount : ℝ) * W.eps) * W.eps ^ 3 := by ring
  rw [hterm, h2P]
  have hsmall : 2 * (2 / 10 ^ 7 : ℝ) * ((4 * 10 ^ 7 : ℝ)⁻¹) ^ 3 < 1 / 10 ^ 6 := by norm_num
  nlinarith

/-- Lemma 6.4 Step 1 (Soundness):
    Given a `PairedDataSetting W`, a choice `b : Fin W.n → Bool` (extracted via Lemmas 6.1–6.2),
    word-exact terminal orientation `(W.terminalState W.height b).2 = 1` (from Lemma 6.3),
    cone-bounded joint errors `e ℓ` (`0 ≤ (e ℓ).re`), and right probe tip containment
    `Re z_j + 3210 ≤ 3210` at every marked forward card `(i, 0)` (`i ∈ W.marked`) and at `turn`,
    the choice `b` is accepted: `W.AcceptsChoice W.height b`. -/
theorem lemma_6_4_soundness (W : PairedReturnWord) (_hset : PairedDataSetting W)
    (b : Fin W.n → Bool)
    (hterm_r : (W.terminalState W.height b).2 = 1)
    (step e z z_ideal : ℕ → ℂ)
    (hz0 : z 0 = e 0) (hi0 : z_ideal 0 = 0)
    (hz_step : ∀ j, z (j + 1) = z j + step j + e (j + 1))
    (hi_step : ∀ j, z_ideal (j + 1) = z_ideal j + step j)
    (hideal_fwd : ∀ k (hk : k ≤ W.n), z_ideal k = (W.fwdState W.height b k hk).1)
    (he_cone : ∀ ℓ, ∃ (φ : ℝ) (δ : ℂ), |φ| < 1 / 16 ∧ |δ.im| ≤ δ.re ∧
      e ℓ = Complex.exp (↑φ * Complex.I) * δ)
    (hprobe_marked : ∀ i ∈ W.marked, (z i.1).re + 3210 ≤ 3210)
    (hprobe_turn : (z W.n).re + 3210 ≤ 3210) :
    W.AcceptsChoice W.height b := by
  have he_nonneg : ∀ ℓ, 0 ≤ (e ℓ).re := by
    intro ℓ
    obtain ⟨φ, δ, hφ, hcone, hEq⟩ := he_cone ℓ
    rw [hEq]
    exact cone_slide_complex_re_nonneg hφ hcone
  have hge := chain_re_ge_ideal step e z z_ideal hz0 hi0 hz_step hi_step he_nonneg
  refine ⟨?_, ?_, hterm_r⟩
  · intro i hi
    have h1 := hge i.1
    rw [hideal_fwd i.1 (Nat.le_of_lt i.2)] at h1
    have h2 := hprobe_marked i hi
    linarith
  · have h1 := hge W.n
    rw [hideal_fwd W.n le_rfl] at h1
    linarith

/-- Terminal slide parameter `t = (1 - x_*) / (cos λ - sin λ)` (Eq. (17)). -/
noncomputable def terminalSlideParam (lam_B0 x_star : ℝ) : ℝ :=
  (1 - x_star) / (Real.cos lam_B0 - Real.sin lam_B0)

/-- Terminal slide vector `e = e^{i λ} * (t + i t)` (Eq. (17)). -/
noncomputable def terminalSlideVec (lam_B0 x_star : ℝ) : ℂ :=
  let t := terminalSlideParam lam_B0 x_star
  Complex.exp (↑lam_B0 * Complex.I) * ⟨t, t⟩

/-- Lemma 6.4 Step 2 (a): Exact algebraic and numerical properties of the terminal slide
    `e = u_{B_0} * (t + i t)` (Eq. (17)). -/
theorem lemma_6_4_completeness_slide_bounds
    {lam_B0 x_star : ℝ}
    (hlam0 : 0 < lam_B0) (hlam1 : lam_B0 ≤ 4 / 10 ^ 7)
    (hx : |x_star| < 1 / 10 ^ 6) :
    let t := terminalSlideParam lam_B0 x_star
    let e := terminalSlideVec lam_B0 x_star
    -- Denominator positivity:
    (99999 / 100000 < Real.cos lam_B0 - Real.sin lam_B0) ∧
    -- Exact horizontal absorption: `Re e = 1 - x_*`, so `x_* + Re e = 1`:
    (e.re = 1 - x_star) ∧
    -- Parameter bounds `0 < t < 1.01`:
    (0 < t ∧ t < 101 / 100) ∧
    -- Vertical slide bounds `0 < Im e < 1.1`:
    (0 < e.im ∧ e.im < 11 / 10) ∧
    -- Norm bound `‖e‖ < 1.5`:
    (‖e‖ < 3 / 2) := by
  intro t e
  have hcos_gt : 1 - 1 / 10 ^ 12 < Real.cos lam_B0 := by
    have hc := one_sub_cos_le_half_sq lam_B0
    have hsq : lam_B0 ^ 2 ≤ (4 / 10 ^ 7 : ℝ) ^ 2 := by nlinarith
    linarith [show (4 / 10 ^ 7 : ℝ) ^ 2 / 2 < 1 / 10 ^ 12 by norm_num]
  have hcos_le : Real.cos lam_B0 ≤ 1 := Real.cos_le_one lam_B0
  have hsin_le : Real.sin lam_B0 ≤ 4 / 10 ^ 7 := by
    have := Real.sin_le (le_of_lt hlam0)
    linarith
  have hsin_pos : 0 < Real.sin lam_B0 :=
    Real.sin_pos_of_pos_of_lt_pi hlam0 (by linarith [Real.pi_gt_three])
  have hden_gt : 99999 / 100000 < Real.cos lam_B0 - Real.sin lam_B0 := by linarith
  have hden_pos : 0 < Real.cos lam_B0 - Real.sin lam_B0 := by linarith
  have hden_ne : Real.cos lam_B0 - Real.sin lam_B0 ≠ 0 := ne_of_gt hden_pos
  have hx' := abs_lt.mp hx
  have hre : e.re = 1 - x_star := by
    dsimp only [e, terminalSlideVec, t, terminalSlideParam]
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    field_simp [hden_ne]
  have ht_pos : 0 < t := div_pos (by linarith) hden_pos
  have ht_lt : t < 101 / 100 := by
    dsimp only [t, terminalSlideParam]
    rw [div_lt_iff₀ hden_pos]
    linarith
  have him_eq : e.im = t * (Real.cos lam_B0 + Real.sin lam_B0) := by
    dsimp only [e, terminalSlideVec]
    simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have him_pos : 0 < e.im := by
    rw [him_eq]
    exact mul_pos ht_pos (by linarith)
  have him_lt : e.im < 11 / 10 := by
    rw [him_eq]
    have hsum_le : Real.cos lam_B0 + Real.sin lam_B0 ≤ 1 + 4 / 10 ^ 7 := by linarith
    nlinarith
  have hnorm : ‖e‖ < 3 / 2 := by
    dsimp only [e, terminalSlideVec]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
    have hsq : t ^ 2 + t ^ 2 < (3 / 2 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (t ^ 2 + t ^ 2) < Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  exact ⟨hden_gt, hre, ⟨ht_pos, ht_lt⟩, ⟨him_pos, him_lt⟩, hnorm⟩

/-- Lemma 6.4 Step 2 (b) / Lemma 5.9: For `0 ≤ t ≤ 1.01`, the shifted lower input facet
    `[-8.5 + t, -3.5 + t]` overlaps the lower output facet `[-7, -3]` in a positive-length
    segment of length at least `2.49 > 0`. -/
theorem lemma_6_4_completeness_final_joint_overlap {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 101 / 100) :
    let lo := max (-7 : ℝ) (-85 / 10 + t)
    let hi := min (-3 : ℝ) (-35 / 10 + t)
    (249 / 100 : ℝ) ≤ hi - lo ∧ 0 < hi - lo := by
  intro lo hi
  have hlo : lo = -7 := max_eq_left (by linarith)
  have hhi_ge : -35 / 10 ≤ hi := le_min (by norm_num) (by linarith)
  have hdiff : (249 / 100 : ℝ) ≤ hi - lo := by rw [hlo]; linarith
  exact ⟨hdiff, by linarith⟩

/-- Lemma 6.4 Step 2 (c) (Completeness):
    Given an accepting choice `b` (`W.AcceptsChoice W.height b`) with `PairedDataSetting W`
    and terminal drift `|Re z_*| < 5 * W.eps`, the exact zero-error placements plus
    terminal slide `e = terminalSlideVec λ_{B_0} (Re z_*)` satisfy:
    (1) Terminal `Z` is upright (`r_Z = 1`) at `t_Z = z_* + e` with `Re t_Z = 1`,
        so its four probe tips `(-3211, 3000), (3209, 3000), (-3211, 4000), (3209, 4000)`
        touch `x_L = -3210` and `x_R = 3210` exactly without crossing;
    (2) Every marked forward card `(i, 0)` (`i ∈ W.marked`) and `turn` is upright (`r_j = 1`)
        with `b i = false` and right probe tip `Re z_j + 3210 ≤ 3210`;
    (3) Chamber vertical bounds: first input stem stays above `-21` (`-20 - 5 ε > -21`)
        and terminal top stays below `P * H + 21` (`P * H + 19.11 < P * H + 21`);
    (4) Final joint slide satisfies `0 < t < 1.01`, `0 < Im e < 1.1`, `‖e‖ < 1.5`,
        and preserves positive-length lower-flank contact (`≥ 2.49`). -/
theorem lemma_6_4_completeness (W : PairedReturnWord) (hset : PairedDataSetting W)
    (b : Fin W.n → Bool) (hacc : W.AcceptsChoice W.height b)
    (hdrift : |(W.terminalState W.height b).1.re| < 5 * W.eps) :
    let lam_B0 := tagAngle W (W.n + 2)
    let z_star := (W.terminalState W.height b).1
    let t := terminalSlideParam lam_B0 z_star.re
    let e := terminalSlideVec lam_B0 z_star.re
    let t_Z := z_star + e
    -- (1) Terminal `Z` is upright at `Re t_Z = 1`, aligning all four probe tips with `±3210`:
    (t_Z.re = 1 ∧
     t_Z.re + (-3211) = xLVal ∧ t_Z.re + 3209 = xRVal) ∧
    -- (2) Marked cards have `b i = false`, upright orientation, and right probe tip `≤ 3210`:
    ((∀ i ∈ W.marked, b i = false ∧
        (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).2 = 1 ∧
        (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re + 3210 ≤ xRVal) ∧
     ((W.fwdState W.height b W.n le_rfl).2 = 1 ∧
        (W.fwdState W.height b W.n le_rfl).1.re + 3210 ≤ xRVal)) ∧
    -- (3) Chamber vertical margins:
    ((-21 : ℝ) < -20 - 5 * W.eps ∧
     (W.pieceCount : ℝ) * W.height + 1911 / 100 < (W.pieceCount : ℝ) * W.height + 21) ∧
    -- (4) Slide bounds and final-joint facet overlap:
    (0 < t ∧ t < 101 / 100 ∧ 0 < e.im ∧ e.im < 11 / 10 ∧ ‖e‖ < 3 / 2 ∧
     0 < min (-3 : ℝ) (-35 / 10 + t) - max (-7 : ℝ) (-85 / 10 + t)) := by
  intro lam_B0 z_star t e t_Z
  have hB0_le : W.n + 2 ≤ 2 * W.pieceCount := by
    unfold PairedReturnWord.pieceCount; omega
  have hlam_pos : 0 < lam_B0 := by
    have ⟨_, hsep⟩ := eq12_tag_gaps W
    have h0 := hsep (W.n + 2) 0 hB0_le (Nat.zero_le _) (by omega)
    have hrange := (eq12_tag_gaps W).1 (W.n + 2) hB0_le
    rw [tagAngle_zero, sub_zero, abs_of_nonneg hrange.1] at h0
    linarith [eps_pos W]
  have hlam_le : lam_B0 ≤ 4 / 10 ^ 7 := ((eq12_tag_gaps W).1 (W.n + 2) hB0_le).2
  have hx_lt : |z_star.re| < 1 / 10 ^ 6 := by
    have h1 := eps_lt_inv_1e7 W
    linarith [show (5 : ℝ) * (10 ^ 7 : ℝ)⁻¹ < 1 / 10 ^ 6 by norm_num]
  obtain ⟨_, he_re, ⟨ht0, ht1⟩, ⟨him0, him1⟩, hnorm⟩ :=
    lemma_6_4_completeness_slide_bounds hlam_pos hlam_le hx_lt
  obtain ⟨hmark_acc, hturn_acc, hterm_r⟩ := hacc
  obtain ⟨hmark_up, hturn_up⟩ := hset.marked_upright b hterm_r
  have hover := lemma_6_4_completeness_final_joint_overlap (le_of_lt ht0) (le_of_lt ht1)
  have htZ_re : t_Z.re = 1 := by
    dsimp only [t_Z]; simp only [Complex.add_re]; linarith
  refine ⟨⟨htZ_re, by unfold xLVal; linarith, by unfold xRVal; linarith⟩,
    ⟨?_, ?_⟩, ⟨?_, by linarith⟩, ⟨ht0, ht1, him0, him1, hnorm, hover.2⟩⟩
  · intro i hi
    obtain ⟨hbi, hup⟩ := hmark_up i hi
    have hle := hmark_acc i hi
    exact ⟨hbi, hup, by unfold xRVal; linarith⟩
  · exact ⟨hturn_up, by unfold xRVal; linarith⟩
  · have h1 := eps_lt_inv_1e7 W
    linarith [show (5 : ℝ) * (10 ^ 7 : ℝ)⁻¹ < 1 by norm_num]

end ConnLean.Forcing
