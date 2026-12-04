import ConnLean.PairedWord
import ConnLean.Forcing
import ConnLean.UpperBound
import ConnLean.FramePoly

namespace ConnLean

/-! ## 1. Clearing denominators of a `GaussianRat` to `GaussianInt` and L1 norm bound -/

/-- Clear denominators of a `GaussianRat` to obtain a `GaussianInt`. -/
def clearGaussianRat (q : GaussianRat) : GaussianInt :=
  ⟨q.re.num * (q.im.den : ℤ), q.im.num * (q.re.den : ℤ)⟩

lemma clearGaussianRat_toComplex (q : GaussianRat) :
    (clearGaussianRat q).toComplex = ((q.re.den * q.im.den : ℕ) : ℝ) * q.toComplex := by
  have hre : (q.re : ℝ) * (q.re.den : ℝ) = (q.re.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q.re
  have him : (q.im : ℝ) * (q.im.den : ℝ) = (q.im.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q.im
  apply Complex.ext
  · simp only [clearGaussianRat, GaussianInt.toComplex_re, GaussianRat.toComplex,
      Complex.re_ofReal_mul]
    push_cast
    calc ((q.re.num : ℝ) * (q.im.den : ℝ))
      _ = ((q.re : ℝ) * (q.re.den : ℝ)) * (q.im.den : ℝ) := by rw [hre]
      _ = (q.re.den : ℝ) * (q.im.den : ℝ) * (q.re : ℝ) := by ring
  · simp only [clearGaussianRat, GaussianInt.toComplex_im, GaussianRat.toComplex,
      Complex.im_ofReal_mul]
    push_cast
    calc ((q.im.num : ℝ) * (q.re.den : ℝ))
      _ = ((q.im : ℝ) * (q.im.den : ℝ)) * (q.re.den : ℝ) := by rw [him]
      _ = (q.re.den : ℝ) * (q.im.den : ℝ) * (q.im : ℝ) := by ring

lemma clearGaussianRat_ne_zero (q : GaussianRat) (hq : q ≠ 0) : clearGaussianRat q ≠ 0 := by
  intro h0
  have htc : (clearGaussianRat q).toComplex = 0 := by rw [h0, GaussianInt.toComplex_zero]
  rw [clearGaussianRat_toComplex] at htc
  have hden_pos : (0 : ℝ) < ((q.re.den * q.im.den : ℕ) : ℝ) := by
    have : 0 < q.re.den * q.im.den := Nat.mul_pos q.re.pos q.im.pos
    exact_mod_cast this
  have hden_ne : (((q.re.den * q.im.den : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  have hq_zero : q.toComplex = 0 := (mul_eq_zero.mp htc).resolve_left hden_ne
  exact (GaussianRat.toComplex_ne_zero_iff q).mpr hq hq_zero

lemma clearGaussianRat_dir (q : GaussianRat) (_hq : q ≠ 0) :
    (clearGaussianRat q).toComplex / ‖(clearGaussianRat q).toComplex‖ = q.toComplex / ‖q.toComplex‖ := by
  rw [clearGaussianRat_toComplex, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hden_pos : (0 : ℝ) < ((q.re.den * q.im.den : ℕ) : ℝ) := by
    have : 0 < q.re.den * q.im.den := Nat.mul_pos q.re.pos q.im.pos
    exact_mod_cast this
  have hden_ne : (((q.re.den * q.im.den : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  rw [Complex.ofReal_mul, mul_div_mul_left _ _ hden_ne]

/-- L1 bound plus 1 for a `GaussianInt`, always at least `1`. -/
def gaussianIntL1 (g : GaussianInt) : ℕ := g.re.natAbs + g.im.natAbs + 1

lemma one_le_gaussianIntL1 (g : GaussianInt) : 1 ≤ gaussianIntL1 g := by
  dsimp [gaussianIntL1]; omega

lemma norm_toComplex_le_gaussianIntL1 (g : GaussianInt) :
    ‖g.toComplex‖ ≤ (gaussianIntL1 g : ℝ) := by
  have hle := Complex.norm_le_abs_re_add_abs_im g.toComplex
  have hre : |g.toComplex.re| = (g.re.natAbs : ℝ) := by
    rw [GaussianInt.toComplex_re, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have him : |g.toComplex.im| = (g.im.natAbs : ℝ) := by
    rw [GaussianInt.toComplex_im, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hre, him] at hle
  have hcast : (gaussianIntL1 g : ℝ) = (g.re.natAbs : ℝ) + (g.im.natAbs : ℝ) + 1 := by
    dsimp [gaussianIntL1]; push_cast; ring
  linarith

/-! ## 2. Uniform polynomial-bit upper bound `wordGaussianBound` -/

def motionBound (m : RatMotion) : ℕ := gaussianIntL1 (clearGaussianRat m.v)

def wordGaussianBound (W : PairedReturnWord) : ℕ :=
  motionBound W.turnMotion *
    ∏ i : Fin W.n,
      (max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
       max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true)))

lemma one_le_wordGaussianBound (W : PairedReturnWord) : 1 ≤ wordGaussianBound W := by
  dsimp [wordGaussianBound]
  have h1 : 1 ≤ motionBound W.turnMotion := one_le_gaussianIntL1 _
  have hprod : 1 ≤ ∏ i : Fin W.n,
      (max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
       max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true))) := by
    apply Finset.one_le_prod'
    intro i _
    have hf : 1 ≤ max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) :=
      le_trans (one_le_gaussianIntL1 _) (le_max_left _ _)
    have hr : 1 ≤ max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true)) :=
      le_trans (one_le_gaussianIntL1 _) (le_max_left _ _)
    exact Nat.mul_pos hf hr
  exact Nat.mul_pos h1 hprod

private def listGaussianProd : List RatMotion → GaussianInt
  | [] => 1
  | m :: ms => clearGaussianRat m.v * listGaussianProd ms

private lemma listGaussianProd_ne_zero (ms : List RatMotion) :
    listGaussianProd ms ≠ 0 := by
  induction ms with
  | nil =>
    intro h
    have hre := congrArg GaussianInt.re h
    simp [listGaussianProd] at hre
  | cons m ms ih =>
    simp only [listGaussianProd]
    have hm : clearGaussianRat m.v ≠ 0 := clearGaussianRat_ne_zero m.v m.v_ne_zero
    intro h0
    have hns : (clearGaussianRat m.v * listGaussianProd ms).normSq = 0 := by
      rw [h0]; rfl
    rw [GaussianInt.normSq_mul, mul_eq_zero] at hns
    rcases hns with h1 | h2
    · have : 0 < (clearGaussianRat m.v).normSq := (GaussianInt.normSq_pos_iff _).mpr hm
      omega
    · have : 0 < (listGaussianProd ms).normSq := (GaussianInt.normSq_pos_iff _).mpr ih
      omega

private lemma listGaussianProd_dir (ms : List RatMotion) :
    (ms.map fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ)).prod =
      (listGaussianProd ms).toComplex / (‖(listGaussianProd ms).toComplex‖ : ℂ) := by
  induction ms with
  | nil =>
    simp [listGaussianProd, GaussianInt.toComplex_one]
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons, listGaussianProd,
      GaussianInt.toComplex_mul, norm_mul, Complex.ofReal_mul]
    rw [← clearGaussianRat_dir m.v m.v_ne_zero, ih]
    ring

private lemma norm_listGaussianProd_le (ms : List RatMotion) :
    ‖(listGaussianProd ms).toComplex‖ ≤ ((ms.map motionBound).prod : ℝ) := by
  induction ms with
  | nil =>
    simp [listGaussianProd, GaussianInt.toComplex_one]
  | cons m ms ih =>
    simp only [listGaussianProd, GaussianInt.toComplex_mul, norm_mul,
      List.map_cons, List.prod_cons, Nat.cast_mul]
    have hm : ‖(clearGaussianRat m.v).toComplex‖ ≤ (motionBound m : ℝ) :=
      norm_toComplex_le_gaussianIntL1 _
    exact mul_le_mul hm ih (norm_nonneg _) (Nat.cast_nonneg _)

lemma exists_gaussianInt_terminal (W : PairedReturnWord) (b : Fin W.n → Bool) :
    ∃ G : GaussianInt, G ≠ 0 ∧ ‖G.toComplex‖ ≤ (wordGaussianBound W : ℝ) ∧
      (W.terminalState W.height b).2 = G.toComplex / ‖G.toComplex‖ := by
  refine ⟨listGaussianProd (W.fullSeq b), listGaussianProd_ne_zero _, ?_, ?_⟩
  · have hnorm := norm_listGaussianProd_le (W.fullSeq b)
    have hprod_le : ((W.fullSeq b).map motionBound).prod ≤ wordGaussianBound W := by
      unfold PairedReturnWord.fullSeq wordGaussianBound
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.map_reverse, List.prod_reverse, List.map_map]
      have hlist_prod : ∀ f : Fin W.n → ℕ, ((List.finRange W.n).map f).prod = ∏ i : Fin W.n, f i :=
        fun f => Fin.prod_univ_def f
      rw [hlist_prod, hlist_prod]
      dsimp only [Function.comp_def]
      have hreorder :
          (∏ i : Fin W.n, motionBound (W.fwd i (b i))) * motionBound W.turnMotion *
            (∏ i : Fin W.n, motionBound (W.retMotion i (!(b i)))) =
          motionBound W.turnMotion *
            ∏ i : Fin W.n, (motionBound (W.fwd i (b i)) * motionBound (W.retMotion i (!(b i)))) := by
        rw [Finset.prod_mul_distrib]
        ring
      rw [hreorder]
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod'
      intro i _
      apply Nat.mul_le_mul
      · cases b i <;> [exact le_max_left _ _; exact le_max_right _ _]
      · cases !(b i) <;> [exact le_max_left _ _; exact le_max_right _ _]
    exact le_trans hnorm (by exact_mod_cast hprod_le)
  · unfold PairedReturnWord.terminalState
    rw [execMotions_snd, one_mul]
    exact listGaussianProd_dir (W.fullSeq b)

lemma terminal_sin_lower_bound {W : PairedReturnWord} {b : Fin W.n → Bool} {θ : ℝ}
    (hterm : (W.terminalState W.height b).2 = Complex.exp (↑θ * Complex.I))
    (hθ_pi : |θ| < Real.pi / 2) (hθ_ne : θ ≠ 0) :
    1 / (wordGaussianBound W : ℝ) ≤ |Real.sin θ| := by
  rcases exists_gaussianInt_terminal W b with ⟨G, hG_ne, hG_norm, hG_eq⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ_pi)
  have hsin_pos : 0 < |Real.sin θ| := by
    have h1 := Forcing.abs_mul_cos_le_abs_sin (le_of_lt hθ_pi)
    have h2 : 0 < |θ| * Real.cos θ := mul_pos (abs_pos.mpr hθ_ne) hcos_pos
    linarith
  have hG_norm_pos : 0 < ‖G.toComplex‖ := GaussianInt.norm_toComplex_pos G hG_ne
  have him_eq : Real.sin θ = (G.im : ℝ) / ‖G.toComplex‖ := by
    have hce : Complex.exp (↑θ * Complex.I) = G.toComplex / (‖G.toComplex‖ : ℂ) :=
      hterm.symm.trans hG_eq
    have him := congrArg Complex.im hce
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add] at him
    have hrhs : (G.toComplex / (‖G.toComplex‖ : ℂ)).im = (G.im : ℝ) / ‖G.toComplex‖ := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, GaussianInt.toComplex_im, div_eq_mul_inv]
    rw [him, hrhs]
  have hGim_ne : G.im ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div] at him_eq
    rw [him_eq, abs_zero] at hsin_pos
    exact lt_irrefl _ hsin_pos
  have hGim_ge : (1 : ℝ) ≤ |(G.im : ℝ)| := by
    have h1 : 1 ≤ G.im.natAbs := Int.natAbs_pos.mpr hGim_ne
    have h2 : (1 : ℝ) ≤ (G.im.natAbs : ℝ) := by exact_mod_cast h1
    have h3 : (G.im.natAbs : ℝ) = |(G.im : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    linarith
  have hwb_pos : (0 : ℝ) < (wordGaussianBound W : ℝ) := by
    have := one_le_wordGaussianBound W
    exact_mod_cast (by omega : 0 < wordGaussianBound W)
  calc 1 / (wordGaussianBound W : ℝ)
      ≤ 1 / ‖G.toComplex‖ := one_div_le_one_div_of_le hG_norm_pos hG_norm
    _ ≤ |(G.im : ℝ)| / ‖G.toComplex‖ := div_le_div_of_nonneg_right hGim_ge hG_norm_pos.le
    _ = |Real.sin θ| := by
        rw [him_eq, abs_div, abs_of_pos hG_norm_pos]

/-! ## 3. Perturbed right probe coordinate `termRightProbeX`, terminal uprightness, and bit size -/

def etaQ (W : PairedReturnWord) : ℚ := 1 / (10 ^ 7 * (wordGaussianBound W : ℚ))

def termRightProbeX (W : PairedReturnWord) : ℚ := 3209 - 2 * etaQ W

lemma etaQ_pos (W : PairedReturnWord) : 0 < etaQ W := by
  dsimp [etaQ]
  have hwb : 1 ≤ wordGaussianBound W := one_le_wordGaussianBound W
  have hwbq : (1 : ℚ) ≤ (wordGaussianBound W : ℚ) := by exact_mod_cast hwb
  positivity

lemma etaQ_le (W : PairedReturnWord) : etaQ W ≤ 1 / 10 ^ 7 := by
  dsimp [etaQ]
  have hwb : 1 ≤ wordGaussianBound W := one_le_wordGaussianBound W
  have hwbq : (1 : ℚ) ≤ (wordGaussianBound W : ℚ) := by exact_mod_cast hwb
  rw [one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

lemma termRightProbeX_bounds (W : PairedReturnWord) :
    320899 / 100 ≤ termRightProbeX W ∧ termRightProbeX W < 3209 ∧ termRightProbeX W ≤ 3210 := by
  have hpos := etaQ_pos W
  have hle := etaQ_le W
  dsimp [termRightProbeX]
  refine ⟨by linarith, by linarith, by linarith⟩

theorem lemma_terminal_upright_eta
    (W : PairedReturnWord) (b : Fin W.n → Bool) (θ X : ℝ)
    (hθ : |θ| < 422 / W.height)
    (hterm : Complex.exp (↑θ * Complex.I) = (W.terminalState W.height b).2)
    (_hBR_lo : -3210 ≤ X + (termRightProbeX W : ℝ) * Real.cos θ - 3000 * Real.sin θ)
    (hBR_hi : X + (termRightProbeX W : ℝ) * Real.cos θ - 3000 * Real.sin θ ≤ 3210)
    (_hTR_lo : -3210 ≤ X + (termRightProbeX W : ℝ) * Real.cos θ - 4000 * Real.sin θ)
    (hTR_hi : X + (termRightProbeX W : ℝ) * Real.cos θ - 4000 * Real.sin θ ≤ 3210)
    (hBL_lo : -3210 ≤ X + (-3211 : ℝ) * Real.cos θ - 3000 * Real.sin θ)
    (_hBL_hi : X + (-3211 : ℝ) * Real.cos θ - 3000 * Real.sin θ ≤ 3210)
    (hTL_lo : -3210 ≤ X + (-3211 : ℝ) * Real.cos θ - 4000 * Real.sin θ)
    (_hTL_hi : X + (-3211 : ℝ) * Real.cos θ - 4000 * Real.sin θ ≤ 3210) :
    θ = 0 ∧ (W.terminalState W.height b).2 = 1 := by
  have hH_ge : (8000 : ℝ) ≤ W.height := by
    unfold PairedReturnWord.height
    have hL := W.Lambda_ge
    linarith
  have hθ_lt : |θ| < 422 / 8000 := by
    have : 422 / W.height ≤ 422 / 8000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH_ge
    linarith
  have hθ_pi : |θ| < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_gt : 998 / 1000 < Real.cos θ := by
    have hc := Forcing.one_sub_cos_le_half_sq θ
    have hsq : θ ^ 2 < (422 / 8000 : ℝ) ^ 2 := by
      rw [← sq_abs θ]
      exact pow_lt_pow_left₀ hθ_lt (abs_nonneg θ) (by norm_num)
    linarith [show (422 / 8000 : ℝ) ^ 2 / 2 < 2 / 1000 by norm_num]
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have heta_pos : (0 : ℝ) < (etaQ W : ℝ) := by exact_mod_cast etaQ_pos W
  have hrpx_cast : (termRightProbeX W : ℝ) = 3209 - 2 * (etaQ W : ℝ) := by
    dsimp [termRightProbeX]; push_cast; ring
  have hspan : (6420 - 2 * (etaQ W : ℝ)) * Real.cos θ + 1000 * |Real.sin θ| ≤ 6420 := by
    rw [hrpx_cast] at hBR_hi hTR_hi
    rcases le_or_gt 0 (Real.sin θ) with hs | hs
    · rw [abs_of_nonneg hs]
      linarith
    · rw [abs_of_neg hs]
      linarith
  have hθ0 : θ = 0 := by
    by_contra hne
    have hpos : 0 < |θ| := abs_pos.mpr hne
    have h1 : 6420 * (1 - Real.cos θ) ≤ 3210 * |θ| ^ 2 := by
      have := Forcing.one_sub_cos_le_half_sq θ
      rw [sq_abs]
      linarith
    have hsin_theta : 998 / 1000 * |θ| < |Real.sin θ| := by
      have hs := Forcing.abs_mul_cos_le_abs_sin (le_of_lt hθ_pi)
      nlinarith
    have hsq_lt : 3210 * |θ| ^ 2 < 200 * |Real.sin θ| := by
      have h3 : 3210 * |θ| ^ 2 < 3210 * (422 / 8000) * |θ| := by nlinarith
      linarith
    have hsin_lb : 1 / (wordGaussianBound W : ℝ) ≤ |Real.sin θ| :=
      terminal_sin_lower_bound hterm.symm hθ_pi hne
    have heta_cast : (etaQ W : ℝ) = 1 / (10 ^ 7 * (wordGaussianBound W : ℝ)) := by
      dsimp [etaQ]; push_cast; ring
    have heta_sin : 2 * (etaQ W : ℝ) * Real.cos θ ≤ (2 / 10 ^ 7) * |Real.sin θ| := by
      calc 2 * (etaQ W : ℝ) * Real.cos θ
          ≤ 2 * (etaQ W : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left hcos_le (by positivity)
        _ = (2 / 10 ^ 7) * (1 / (wordGaussianBound W : ℝ)) := by
            rw [heta_cast]; ring
        _ ≤ (2 / 10 ^ 7) * |Real.sin θ| := by
            apply mul_le_mul_of_nonneg_left hsin_lb (by norm_num)
    have hcomb : 1000 * |Real.sin θ| ≤ 6420 * (1 - Real.cos θ) + 2 * (etaQ W : ℝ) * Real.cos θ := by
      linarith
    linarith
  refine ⟨hθ0, ?_⟩
  rw [← hterm, hθ0]
  simp

private lemma natBitLen_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    natBitLen (∏ i ∈ s, f i) ≤ (∑ i ∈ s, natBitLen (f i)) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [natBitLen]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hm := natBitLen_mul_le (f a) (∏ i ∈ s, f i)
    omega

private lemma natBitLen_clearGaussianRat_L1 (q : GaussianRat) :
    natBitLen (gaussianIntL1 (clearGaussianRat q)) ≤ 2 * gaussianRatBitLen q + 1 := by
  dsimp [gaussianIntL1, clearGaussianRat]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have ha1 := natBitLen_add_le (q.re.num.natAbs * q.im.den + q.im.num.natAbs * q.re.den) 1
  have ha2 := natBitLen_add_le (q.re.num.natAbs * q.im.den) (q.im.num.natAbs * q.re.den)
  have hm1 := natBitLen_mul_le q.re.num.natAbs q.im.den
  have hm2 := natBitLen_mul_le q.im.num.natAbs q.re.den
  have h1 : natBitLen 1 = 1 := by decide
  have hre : natBitLen q.re.num.natAbs ≤ intBitLen q.re.num := by
    unfold intBitLen; omega
  have him : natBitLen q.im.num.natAbs ≤ intBitLen q.im.num := by
    unfold intBitLen; omega
  unfold gaussianRatBitLen ratBitLen
  omega

private lemma gaussianRatBitLen_retMotion_le (W : PairedReturnWord) (i : Fin W.n) (a : Bool) :
    gaussianRatBitLen (W.retMotion i a).v ≤
      4 * (gaussianRatBitLen (W.fwd i (!a)).v + gaussianRatBitLen (W.tau i)) := by
  dsimp [PairedReturnWord.retMotion]
  have hconj : gaussianRatBitLen ((W.fwd i (!a)).v.conj) = gaussianRatBitLen (W.fwd i (!a)).v := by
    unfold GaussianRat.conj gaussianRatBitLen
    dsimp only
    rw [ratBitLen_neg]
  split_ifs
  · calc gaussianRatBitLen ((W.fwd i (!a)).v.conj * W.tau i)
        ≤ 4 * (gaussianRatBitLen ((W.fwd i (!a)).v.conj) + gaussianRatBitLen (W.tau i)) :=
          gaussianRatBitLen_mul_le _ _
      _ = 4 * (gaussianRatBitLen (W.fwd i (!a)).v + gaussianRatBitLen (W.tau i)) := by rw [hconj]
  · rw [hconj]; omega

private lemma natBitLen_max_le (a b : ℕ) : natBitLen (max a b) ≤ natBitLen a + natBitLen b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

lemma natBitLen_wordGaussianBound_le (W : PairedReturnWord) :
    natBitLen (wordGaussianBound W) ≤ 20 * (Sized.bitSize W + 1) := by
  dsimp [wordGaussianBound]
  have hm := natBitLen_mul_le (motionBound W.turnMotion)
    (∏ i : Fin W.n,
      (max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
       max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true))))
  have hturn : natBitLen (motionBound W.turnMotion) ≤ 2 * gaussianRatBitLen W.tau0 + 1 := by
    simpa [motionBound, PairedReturnWord.turnMotion] using natBitLen_clearGaussianRat_L1 W.tau0
  have hprod := natBitLen_prod_le Finset.univ (fun i : Fin W.n =>
    max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
    max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true)))
  have hsum : (∑ i : Fin W.n,
      natBitLen (max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)) *
        max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true)))) ≤
      ∑ i : Fin W.n,
        (20 * (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
               gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
               gaussianRatBitLen (W.tau i)) + 4) := by
    apply Finset.sum_le_sum
    intro i _
    have hmul := natBitLen_mul_le
      (max (motionBound (W.fwd i false)) (motionBound (W.fwd i true)))
      (max (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true)))
    have hf := natBitLen_max_le (motionBound (W.fwd i false)) (motionBound (W.fwd i true))
    have hr := natBitLen_max_le (motionBound (W.retMotion i false)) (motionBound (W.retMotion i true))
    have hf0 := natBitLen_clearGaussianRat_L1 (W.fwd i false).v
    have hf1 := natBitLen_clearGaussianRat_L1 (W.fwd i true).v
    have hr0 := natBitLen_clearGaussianRat_L1 (W.retMotion i false).v
    have hr1 := natBitLen_clearGaussianRat_L1 (W.retMotion i true).v
    have hrm0 := gaussianRatBitLen_retMotion_le W i false
    have hrm1 := gaussianRatBitLen_retMotion_le W i true
    change natBitLen (motionBound (W.fwd i false)) ≤ _ at hf0
    change natBitLen (motionBound (W.fwd i true)) ≤ _ at hf1
    change natBitLen (motionBound (W.retMotion i false)) ≤ _ at hr0
    change natBitLen (motionBound (W.retMotion i true)) ≤ _ at hr1
    simp only [Bool.not_false, Bool.not_true] at hrm0 hrm1
    omega
  have hsum_split :
      (∑ i : Fin W.n,
        (20 * (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
               gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
               gaussianRatBitLen (W.tau i)) + 4)) =
      20 * (∑ i : Fin W.n,
        (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
         gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
         gaussianRatBitLen (W.tau i))) + 4 * W.n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsz : Sized.bitSize W =
      1 + W.n + gaussianRatBitLen W.tau0 +
      ∑ i : Fin W.n,
        (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
         gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
         gaussianRatBitLen (W.tau i)) := rfl
  omega

theorem termRightProbeX_ratBitLen_poly :
    ∃ C d : ℕ, ∀ W : PairedReturnWord, ratBitLen (termRightProbeX W) ≤ C * (Sized.bitSize W + 1) ^ d := by
  refine ⟨200, 1, fun W => ?_⟩
  dsimp [termRightProbeX, etaQ]
  have h1 := ratBitLen_sub_le 3209 (2 * (1 / (10 ^ 7 * (wordGaussianBound W : ℚ))))
  have h2 := ratBitLen_mul_le 2 (1 / (10 ^ 7 * (wordGaussianBound W : ℚ)))
  have h3 := ratBitLen_div_le 1 (10 ^ 7 * (wordGaussianBound W : ℚ))
  have h4 := ratBitLen_mul_le (10 ^ 7 : ℚ) (wordGaussianBound W : ℚ)
  have h5 := ratBitLen_natCast_le (wordGaussianBound W)
  have hc1 : ratBitLen (3209 : ℚ) ≤ 20 := by decide
  have hc2 : ratBitLen (2 : ℚ) ≤ 4 := by decide
  have hc3 : ratBitLen (1 : ℚ) ≤ 3 := by decide
  have hc4 : ratBitLen (10 ^ 7 : ℚ) ≤ 30 := by decide
  have hwb := natBitLen_wordGaussianBound_le W
  have hpow : (Sized.bitSize W + 1) ^ 1 = Sized.bitSize W + 1 := pow_one _
  rw [hpow]
  omega

end ConnLean
