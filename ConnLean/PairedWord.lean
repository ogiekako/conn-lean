import ConnLean.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

namespace ConnLean

/-!
# Paired Return Words, Uniform Drift Bounds, and Compilation (Sections 4.2 & 4.3)

Formalization of:
- Cayley angle and `RatMotion` / `execMotions` composition lemmas
- Lemma 4.5 (`pairedWord_drift_bounds`): Uniform motion bounds under `PairedDataSetting`
- Lemma 4.6 (`rational_angle_adjust`): Rational angle adjustment
- Lemma 4.7 (`rotation_code_circuit`): Base-16 rotation code for Boolean circuits
- Lemma 4.8 (`compileWeakRowSystem`, `pairedWord_setting`, `pairedWord_accepted_iff`):
  Compilation from `WeakRowSystem` to `PairedDataSetting`
-/

/-! ## Section 1: Basic `GaussianRat`, Cayley Angle, and `execMotions` Lemmas -/

namespace GaussianRat

lemma norm_toComplex_sq (x : GaussianRat) : ‖x.toComplex‖ ^ 2 = (x.normSq : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [toComplex, normSq]
  push_cast
  ring

lemma norm_toComplex_eq_sqrt (x : GaussianRat) : ‖x.toComplex‖ = Real.sqrt (x.normSq : ℝ) := by
  have hsq : 0 ≤ (x.normSq : ℝ) := by
    have : (0 : ℚ) ≤ x.normSq := by unfold normSq; positivity
    exact_mod_cast this
  rw [← Real.sqrt_sq (norm_nonneg x.toComplex), norm_toComplex_sq]

lemma norm_toComplex_eq_one_of_normSq_eq_one {x : GaussianRat} (h : x.normSq = 1) :
    ‖x.toComplex‖ = 1 := by
  rw [norm_toComplex_eq_sqrt, h]
  simp

lemma toComplex_ne_zero_iff (x : GaussianRat) : x.toComplex ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, toComplex_zero])
  · intro h hx
    have h0 : ‖x.toComplex‖ ^ 2 = 0 := by rw [hx, norm_zero, zero_pow two_ne_zero]
    rw [norm_toComplex_sq] at h0
    have hq : x.normSq = 0 := by exact_mod_cast h0
    exact h ((normSq_eq_zero_iff x).mp hq)

lemma norm_toComplex_pos {x : GaussianRat} (hx : x ≠ 0) : 0 < ‖x.toComplex‖ :=
  norm_pos_iff.mpr ((toComplex_ne_zero_iff x).mpr hx)

lemma norm_toComplex_conj (x : GaussianRat) : ‖x.conj.toComplex‖ = ‖x.toComplex‖ := by
  rw [toComplex_conj, Complex.norm_conj]

/-- Integer power of a unit Gaussian rational, using `conj` for negative exponents. -/
def npow (g : GaussianRat) : ℕ → GaussianRat
  | 0 => 1
  | n + 1 => g.npow n * g

def zpowUnit (g : GaussianRat) : ℤ → GaussianRat
  | Int.ofNat n => g.npow n
  | Int.negSucc n => g.conj.npow (n + 1)

lemma normSq_npow (g : GaussianRat) (n : ℕ) : (g.npow n).normSq = g.normSq ^ n := by
  induction n with
  | zero => simp [npow, normSq]
  | succ n ih => simp [npow, normSq_mul, ih, pow_succ]

lemma normSq_zpowUnit {g : GaussianRat} (hg : g.normSq = 1) (k : ℤ) :
    (g.zpowUnit k).normSq = 1 := by
  cases k with
  | ofNat n => simp [zpowUnit, normSq_npow, hg]
  | negSucc n => simp [zpowUnit, normSq_npow, normSq_conj, hg]

lemma toComplex_npow (g : GaussianRat) (n : ℕ) :
    (g.npow n).toComplex = g.toComplex ^ n := by
  induction n with
  | zero => simp [npow, toComplex_one]
  | succ n ih => simp [npow, toComplex_mul, ih, pow_succ]

lemma toComplex_mul_conj_of_normSq_eq_one {g : GaussianRat} (hg : g.normSq = 1) :
    g.toComplex * g.conj.toComplex = 1 := by
  rw [toComplex_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_toComplex_sq, hg]
  simp

lemma toComplex_zpowUnit {g : GaussianRat} (hg : g.normSq = 1) (k : ℤ) :
    (g.zpowUnit k).toComplex = g.toComplex ^ k := by
  cases k with
  | ofNat n =>
    simp [zpowUnit, toComplex_npow]
  | negSucc n =>
    simp only [zpowUnit, toComplex_npow, zpow_negSucc]
    have hinv : g.conj.toComplex = g.toComplex⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      exact toComplex_mul_conj_of_normSq_eq_one hg
    rw [hinv, inv_pow]

lemma toComplex_cayley_eq_exp (s : ℚ) :
    (cayley s).toComplex = Complex.exp (↑(2 * Real.arctan (s : ℝ)) * Complex.I) := by
  rw [Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.arctan (s : ℝ)) = (1 - (s : ℝ) ^ 2) / (1 + (s : ℝ) ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hpos : (0 : ℝ) < 1 + (s : ℝ) ^ 2 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  have hsin : Real.sin (2 * Real.arctan (s : ℝ)) = (2 * (s : ℝ)) / (1 + (s : ℝ) ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : (0 : ℝ) < 1 + (s : ℝ) ^ 2 := by positivity
    have hsq : Real.sqrt (1 + (s : ℝ) ^ 2) * Real.sqrt (1 + (s : ℝ) ^ 2) = 1 + (s : ℝ) ^ 2 :=
      Real.mul_self_sqrt hpos.le
    calc
      2 * ((s : ℝ) / Real.sqrt (1 + (s : ℝ) ^ 2)) * (1 / Real.sqrt (1 + (s : ℝ) ^ 2))
          = (2 * (s : ℝ)) / (Real.sqrt (1 + (s : ℝ) ^ 2) * Real.sqrt (1 + (s : ℝ) ^ 2)) := by ring
      _ = (2 * (s : ℝ)) / (1 + (s : ℝ) ^ 2) := by rw [hsq]
  apply Complex.ext
  · simp only [toComplex, cayley, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, hcos]
    push_cast; rfl
  · simp only [toComplex, cayley, Complex.add_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_add, hsin]
    push_cast; rfl

end GaussianRat

theorem arg_cayley_uncond (s : ℚ) :
    Complex.arg (GaussianRat.cayley s).toComplex = 2 * Real.arctan (s : ℝ) := by
  rw [GaussianRat.toComplex_cayley_eq_exp]
  rw [Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan (s : ℝ)]
  · linarith [Real.arctan_lt_pi_div_two (s : ℝ)]

theorem arg_cayley (s : ℚ) (_hs : |s| < 1) :
    Complex.arg (GaussianRat.cayley s).toComplex = 2 * Real.arctan (s : ℝ) :=
  arg_cayley_uncond s

lemma arctan_sub_le_sub {a b : ℝ} (hab : a ≤ b) : Real.arctan b - Real.arctan a ≤ b - a := by
  have hmono : Monotone (fun x : ℝ => x - Real.arctan x) := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_id.sub Real.differentiable_arctan
    · intro x
      have h : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      rw [h.deriv]
      have hle : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
      linarith
  have := hmono hab
  linarith

lemma abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 := arctan_sub_le_sub hx
    have h2 : 0 ≤ Real.arctan x := by
      rw [← Real.arctan_zero]
      exact Real.arctan_mono hx
    rw [Real.arctan_zero, sub_zero, sub_zero] at h1
    rw [abs_of_nonneg h2, abs_of_nonneg hx]
    exact h1
  · have h1 := arctan_sub_le_sub hx
    have h2 : Real.arctan x ≤ 0 := by
      rw [← Real.arctan_zero]
      exact Real.arctan_mono hx
    rw [Real.arctan_zero, zero_sub, zero_sub] at h1
    rw [abs_of_nonpos h2, abs_of_nonpos hx]
    exact h1

lemma abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact arctan_sub_le_sub h
  · rw [abs_sub_comm, abs_sub_comm x y]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact arctan_sub_le_sub h

lemma half_le_arctan_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  have hmono : MonotoneOn (fun y : ℝ => Real.arctan y - y / 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Real.continuous_arctan.sub (continuous_id.div_const 2)).continuousOn
    · exact (Real.differentiable_arctan.sub (differentiable_id.div_const 2)).differentiableOn
    · intro y hy
      rw [interior_Icc] at hy
      have h : HasDerivAt (fun z : ℝ => Real.arctan z - z / 2) (1 / (1 + y ^ 2) - 1 / 2) y :=
        (Real.hasDerivAt_arctan y).sub ((hasDerivAt_id y).div_const 2)
      rw [h.deriv]
      have hge : (1 : ℝ) / 2 ≤ 1 / (1 + y ^ 2) := by
        rw [one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith [hy.1, hy.2]
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have := hmono h0 hx hx0
  simp only [Real.arctan_zero, zero_div, sub_self] at this
  linarith

theorem abs_arg_cayley_le (s : ℚ) :
    |Complex.arg (GaussianRat.cayley s).toComplex| ≤ 2 * |(s : ℝ)| := by
  rw [arg_cayley_uncond, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_arctan_le (s : ℝ)]

/-! ### Complex argument helpers for products and conjugates -/

lemma unit_eq_exp_arg {z : ℂ} (hz : z ≠ 0) :
    z / ‖z‖ = Complex.exp (↑(Complex.arg z) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp [hn]
  exact h.symm

lemma abs_arg_exp_mul_I_le {θ : ℝ} (hθ : |θ| < Real.pi) :
    Complex.arg (Complex.exp (↑θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [(abs_lt.mp hθ).1, (abs_lt.mp hθ).2]

lemma arg_mul_of_sum_lt_pi {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hsum : |Complex.arg z| + |Complex.arg w| < Real.pi) :
    Complex.arg (z * w) = Complex.arg z + Complex.arg w := by
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  have h2 := Complex.norm_mul_exp_arg_mul_I w
  have hzw : z * w = ↑(‖z‖ * ‖w‖) * Complex.exp (↑(Complex.arg z + Complex.arg w) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add]
    calc
      z * w = (↑‖z‖ * Complex.exp (↑(Complex.arg z) * Complex.I)) *
              (↑‖w‖ * Complex.exp (↑(Complex.arg w) * Complex.I)) := by rw [h1, h2]
      _ = ↑‖z‖ * ↑‖w‖ * (Complex.exp (↑(Complex.arg z) * Complex.I) *
          Complex.exp (↑(Complex.arg w) * Complex.I)) := by ring
  rw [hzw, Complex.arg_real_mul _ (mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw))]
  apply abs_arg_exp_mul_I_le
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

lemma abs_arg_mul_le {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hsum : |Complex.arg z| + |Complex.arg w| < Real.pi) :
    |Complex.arg (z * w)| ≤ |Complex.arg z| + |Complex.arg w| := by
  rw [arg_mul_of_sum_lt_pi hz hw hsum]
  exact abs_add_le _ _

lemma abs_arg_conj_eq {z : ℂ} (h : |Complex.arg z| < Real.pi) :
    |Complex.arg (starRingEnd ℂ z)| = |Complex.arg z| := by
  rw [Complex.arg_conj]
  split_ifs with hpi
  · exfalso; linarith [(abs_lt.mp h).2]
  · exact abs_neg _

/-! ### `execMotions` composition lemmas -/

lemma execMotions_nil (H : ℝ) (st : ℂ × ℂ) : execMotions H [] st = st := rfl

lemma execMotions_cons (H : ℝ) (m : RatMotion) (ms : List RatMotion) (st : ℂ × ℂ) :
    execMotions H (m :: ms) st = execMotions H ms (m.act H st) := rfl

lemma execMotions_append (H : ℝ) (ms₁ ms₂ : List RatMotion) (st : ℂ × ℂ) :
    execMotions H (ms₁ ++ ms₂) st = execMotions H ms₂ (execMotions H ms₁ st) := by
  simp [execMotions, List.foldl_append]

theorem execMotions_snd (H : ℝ) (ms : List RatMotion) (st : ℂ × ℂ) :
    (execMotions H ms st).2 =
      st.2 * (ms.map fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ)).prod := by
  induction ms generalizing st with
  | nil => simp [execMotions]
  | cons m ms ih =>
    rw [execMotions_cons, ih]
    simp only [RatMotion.act, List.map_cons, List.prod_cons, mul_assoc]

theorem norm_execMotions_snd (H : ℝ) (ms : List RatMotion) (st : ℂ × ℂ) :
    ‖(execMotions H ms st).2‖ = ‖st.2‖ := by
  rw [execMotions_snd, norm_mul]
  have hprod : ‖(ms.map fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ)).prod‖ = 1 := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul, ih, mul_one]
      have hne : ‖m.v.toComplex‖ ≠ 0 :=
        ne_of_gt (GaussianRat.norm_toComplex_pos m.v_ne_zero)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hne]
  rw [hprod, mul_one]

lemma execMotions_fst_shift (H : ℝ) (ms : List RatMotion) (z₀ z r : ℂ) :
    execMotions H ms (z₀ + z, r) =
      (z₀ + (execMotions H ms (z, r)).1, (execMotions H ms (z, r)).2) := by
  induction ms generalizing z r with
  | nil => simp [execMotions]
  | cons m ms ih =>
    simp only [execMotions_cons, RatMotion.act]
    rw [add_assoc, ih]

lemma execMotions_rotate (H : ℝ) (ms : List RatMotion) (u r : ℂ) :
    execMotions H ms (0, u * r) =
      (u * (execMotions H ms (0, r)).1, u * (execMotions H ms (0, r)).2) := by
  induction ms generalizing r with
  | nil => simp [execMotions]
  | cons m ms ih =>
    simp only [execMotions_cons, RatMotion.act, zero_add]
    have h1 : u * r * (Complex.I * ↑H + m.d.toComplex) =
        u * (r * (Complex.I * ↑H + m.d.toComplex)) + 0 := by ring
    have h2 : u * r * (m.v.toComplex / ↑‖m.v.toComplex‖) =
        u * (r * (m.v.toComplex / ↑‖m.v.toComplex‖)) := by ring
    rw [h1, h2, execMotions_fst_shift, ih]
    have h3 : r * (Complex.I * ↑H + m.d.toComplex) =
        r * (Complex.I * ↑H + m.d.toComplex) + 0 := by ring
    conv_rhs => rw [h3, execMotions_fst_shift]
    ext <;> ring

lemma div_norm_mul_conj_div_norm {v : GaussianRat} (hv : v ≠ 0) :
    (v.toComplex / ‖v.toComplex‖) * (v.conj.toComplex / ‖v.conj.toComplex‖) = 1 := by
  rw [GaussianRat.norm_toComplex_conj, GaussianRat.toComplex_conj]
  have hn : (‖v.toComplex‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (GaussianRat.norm_toComplex_pos hv))
  field_simp [hn]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem PairedReturnWord.terminalState_snd (W : PairedReturnWord) (H : ℝ)
    (b : Fin W.n → Bool) :
    (W.terminalState H b).2 =
      W.tau0.toComplex * ∏ i : Fin W.n, if b i then (W.tau i).toComplex else 1 := by
  unfold PairedReturnWord.terminalState PairedReturnWord.fullSeq
  rw [execMotions_snd, one_mul]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.map_reverse, List.prod_reverse]
  have hturn : W.turnMotion.v.toComplex / ↑‖W.turnMotion.v.toComplex‖ = W.tau0.toComplex := by
    simp only [PairedReturnWord.turnMotion]
    rw [GaussianRat.norm_toComplex_eq_one_of_normSq_eq_one W.tau0_unit]
    simp
  rw [hturn]
  -- Convert List.map on List.finRange to Finset.prod
  have hlist_prod : ∀ f : Fin W.n → ℂ, ((List.finRange W.n).map f).prod = ∏ i : Fin W.n, f i := by
    intro f
    rw [Fin.prod_univ_def]
  rw [List.map_map, List.map_map, hlist_prod, hlist_prod]
  rw [mul_comm _ W.tau0.toComplex, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, PairedReturnWord.retMotion, Bool.not_not]
  cases hb : b i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact div_norm_mul_conj_div_norm (W.fwd i false).v_ne_zero
  · simp only [↓reduceIte, GaussianRat.toComplex_mul, norm_mul,
      GaussianRat.norm_toComplex_eq_one_of_normSq_eq_one (W.tau_unit i), mul_one]
    calc
      (W.fwd i true).v.toComplex / ↑‖(W.fwd i true).v.toComplex‖ *
          ((W.fwd i true).v.conj.toComplex * (W.tau i).toComplex / ↑‖(W.fwd i true).v.conj.toComplex‖)
          = ((W.fwd i true).v.toComplex / ↑‖(W.fwd i true).v.toComplex‖ *
              ((W.fwd i true).v.conj.toComplex / ↑‖(W.fwd i true).v.conj.toComplex‖)) *
              (W.tau i).toComplex := by ring
      _ = 1 * (W.tau i).toComplex := by rw [div_norm_mul_conj_div_norm (W.fwd i true).v_ne_zero]
      _ = (W.tau i).toComplex := one_mul _

/-! ## Section 2: Lemma 4.5 — Uniform Motion Bounds -/

lemma PairedReturnWord.pieceCount_ge_four (W : PairedReturnWord) : 4 ≤ W.pieceCount := by
  unfold PairedReturnWord.pieceCount
  have := W.hn
  omega

lemma PairedReturnWord.pieceCount_pos (W : PairedReturnWord) : (0 : ℝ) < (W.pieceCount : ℝ) := by
  have h := W.pieceCount_ge_four
  exact_mod_cast (by omega : 0 < W.pieceCount)

lemma PairedReturnWord.Lambda_ge (W : PairedReturnWord) : 4 * (10 : ℝ) ^ 7 ≤ W.Lambda := by
  unfold PairedReturnWord.Lambda
  have h : (4 : ℝ) ≤ (W.pieceCount : ℝ) := by exact_mod_cast W.pieceCount_ge_four
  linarith

lemma PairedReturnWord.Lambda_pos (W : PairedReturnWord) : 0 < W.Lambda := by
  linarith [W.Lambda_ge]

lemma PairedReturnWord.eps_pos (W : PairedReturnWord) : 0 < W.eps :=
  inv_pos.mpr W.Lambda_pos

lemma PairedReturnWord.eps_le (W : PairedReturnWord) : W.eps ≤ 1 / (4 * (10 : ℝ) ^ 7) := by
  unfold PairedReturnWord.eps
  rw [one_div]
  exact inv_anti₀ (by norm_num) W.Lambda_ge

lemma PairedReturnWord.height_pos (W : PairedReturnWord) : 0 < W.height := by
  unfold PairedReturnWord.height
  have := W.Lambda_pos
  positivity

lemma PairedReturnWord.fullSeq_length (W : PairedReturnWord) (b : Fin W.n → Bool) :
    (W.fullSeq b).length = 2 * W.n + 1 := by
  unfold PairedReturnWord.fullSeq
  simp [List.length_finRange]
  omega

lemma PairedDataSetting.motion_angle_le {W : PairedReturnWord} (hS : PairedDataSetting W)
    (b : Fin W.n → Bool) {m : RatMotion} (hm : m ∈ W.fullSeq b) :
    |Complex.arg m.v.toComplex| ≤ 4 * W.eps ^ 4 := by
  unfold PairedReturnWord.fullSeq at hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_reverse, List.mem_finRange, true_and] at hm
  rcases hm with (⟨i, rfl⟩ | rfl) | ⟨i, rfl⟩
  · exact hS.fwd_angle i (b i)
  · exact hS.turn_angle
  · exact hS.ret_angle i (!(b i))

lemma PairedDataSetting.offset_sum_fullSeq_lt {W : PairedReturnWord} (hS : PairedDataSetting W)
    (b : Fin W.n → Bool) :
    ((W.fullSeq b).map fun m => ‖m.d.toComplex‖).sum < W.eps := by
  unfold PairedReturnWord.fullSeq
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hturn : ‖W.turnMotion.d.toComplex‖ = 0 := by
    simp [PairedReturnWord.turnMotion, GaussianRat.toComplex_zero]
  have hrets : (List.map (fun m => ‖m.d.toComplex‖)
      (List.map (fun i => W.retMotion i (!(b i))) (List.finRange W.n).reverse)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨m, ⟨i, _, rfl⟩, rfl⟩
    simp [PairedReturnWord.retMotion, GaussianRat.toComplex_zero]
  rw [hturn, hrets, add_zero, add_zero, List.map_map]
  have hsum_eq :
      (List.map ((fun m => ‖m.d.toComplex‖) ∘ fun i => W.fwd i (b i)) (List.finRange W.n)).sum =
      ∑ i : Fin W.n, ‖(W.fwd i (b i)).d.toComplex‖ := by
    rw [Fin.sum_univ_def]
    rfl
  rw [hsum_eq]
  calc
    ∑ i : Fin W.n, ‖(W.fwd i (b i)).d.toComplex‖
        ≤ ∑ i : Fin W.n, max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ := by
          apply Finset.sum_le_sum
          intro i _
          cases b i
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ < W.eps := hS.offset_sum

lemma PairedDataSetting.offset_sum_take_lt {W : PairedReturnWord} (hS : PairedDataSetting W)
    (b : Fin W.n → Bool) (k : ℕ) :
    (((W.fullSeq b).take k).map fun m => ‖m.d.toComplex‖).sum < W.eps := by
  have hle : (((W.fullSeq b).take k).map fun m => ‖m.d.toComplex‖).sum ≤
      ((W.fullSeq b).map fun m => ‖m.d.toComplex‖).sum := by
    have hsplit := List.take_append_drop k (W.fullSeq b)
    have hsum : ((W.fullSeq b).map fun m => ‖m.d.toComplex‖).sum =
        (((W.fullSeq b).take k).map fun m => ‖m.d.toComplex‖).sum +
        (((W.fullSeq b).drop k).map fun m => ‖m.d.toComplex‖).sum := by
      conv_lhs => rw [← hsplit]
      rw [List.map_append, List.sum_append]
    have hnn : 0 ≤ (((W.fullSeq b).drop k).map fun m => ‖m.d.toComplex‖).sum :=
      List.sum_nonneg (fun x hx => by
        simp only [List.mem_map] at hx
        rcases hx with ⟨m, _, rfl⟩
        exact norm_nonneg _)
    linarith
  exact lt_of_le_of_lt hle (hS.offset_sum_fullSeq_lt b)

lemma one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hsin
    simpa [sq, sq_abs] using this
  linarith

/-- Generic prefix drift estimate for `execMotions`. -/
lemma execMotions_drift_aux (H : ℝ) (hH : 0 ≤ H) (δ : ℝ) (hδ : 0 ≤ δ) (ms : List RatMotion)
    (hm_ang : ∀ m ∈ ms, |Complex.arg m.v.toComplex| ≤ δ)
    (hsum_pi : (ms.length : ℝ) * δ < Real.pi) :
    ∃ θ : ℝ,
      (execMotions H ms (0, 1)).2 = Complex.exp (↑θ * Complex.I) ∧
      |θ| ≤ (ms.length : ℝ) * δ ∧
      |(execMotions H ms (0, 1)).1.re| ≤
        (ms.length : ℝ) * H * ((ms.length : ℝ) * δ) + (ms.map fun m => ‖m.d.toComplex‖).sum ∧
      |(execMotions H ms (0, 1)).1.im - (ms.length : ℝ) * H| ≤
        (ms.length : ℝ) * H * (((ms.length : ℝ) * δ) ^ 2 / 2) +
          (ms.map fun m => ‖m.d.toComplex‖).sum := by
  induction ms using List.reverseRecOn with
  | nil =>
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [execMotions]
  | append_singleton ms m ih =>
    have hm_ang_ms : ∀ m' ∈ ms, |Complex.arg m'.v.toComplex| ≤ δ :=
      fun m' hm' => hm_ang m' (List.mem_append_left _ hm')
    have hm_m : |Complex.arg m.v.toComplex| ≤ δ :=
      hm_ang m (List.mem_append_right _ (List.mem_singleton_self m))
    have hlen : ((ms ++ [m]).length : ℝ) = (ms.length : ℝ) + 1 := by
      simp [Nat.cast_add]
    have hsum_pi_ms : (ms.length : ℝ) * δ < Real.pi := by
      rw [hlen] at hsum_pi; nlinarith
    rcases ih hm_ang_ms hsum_pi_ms with ⟨θ, hr, hθ, hre, him⟩
    set st := execMotions H ms (0, 1)
    have hstep : execMotions H (ms ++ [m]) (0, 1) = m.act H st := by
      rw [execMotions_append, execMotions_cons, execMotions_nil]
    have hact_snd : (m.act H st).2 = Complex.exp (↑(θ + Complex.arg m.v.toComplex) * Complex.I) := by
      simp only [RatMotion.act, hr]
      rw [unit_eq_exp_arg ((GaussianRat.toComplex_ne_zero_iff _).mpr m.v_ne_zero)]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    refine ⟨θ + Complex.arg m.v.toComplex, ?_, ?_, ?_, ?_⟩
    · rw [hstep, hact_snd]
    · rw [hlen]
      calc
        |θ + Complex.arg m.v.toComplex| ≤ |θ| + |Complex.arg m.v.toComplex| := abs_add_le _ _
        _ ≤ (ms.length : ℝ) * δ + δ := add_le_add hθ hm_m
        _ = ((ms.length : ℝ) + 1) * δ := by ring
    · rw [hstep, hlen]
      simp only [RatMotion.act, Complex.add_re, mul_add, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hst_re : (st.2 * (Complex.I * ↑H)).re = -H * Real.sin θ := by
        rw [hr, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      have hsin_le : |-(H * Real.sin θ)| ≤ H * ((ms.length : ℝ) * δ) := by
        rw [abs_neg, abs_mul, abs_of_nonneg hH]
        exact mul_le_mul_of_nonneg_left (le_trans Real.abs_sin_le_abs hθ) hH
      have hd_re : |(st.2 * m.d.toComplex).re| ≤ ‖m.d.toComplex‖ := by
        calc
          |(st.2 * m.d.toComplex).re| ≤ ‖st.2 * m.d.toComplex‖ := Complex.abs_re_le_norm _
          _ = ‖st.2‖ * ‖m.d.toComplex‖ := norm_mul _ _
          _ = 1 * ‖m.d.toComplex‖ := by rw [hr, Complex.norm_exp_ofReal_mul_I]
          _ = ‖m.d.toComplex‖ := one_mul _
      have htri : |st.1.re + ((st.2 * (Complex.I * ↑H)).re + (st.2 * m.d.toComplex).re)| ≤
          |st.1.re| + |(st.2 * (Complex.I * ↑H)).re| + |(st.2 * m.d.toComplex).re| := by
        calc
          |st.1.re + ((st.2 * (Complex.I * ↑H)).re + (st.2 * m.d.toComplex).re)|
              ≤ |st.1.re| + |(st.2 * (Complex.I * ↑H)).re + (st.2 * m.d.toComplex).re| := abs_add_le _ _
          _ ≤ |st.1.re| + (|(st.2 * (Complex.I * ↑H)).re| + |(st.2 * m.d.toComplex).re|) := by
                linarith [abs_add_le (st.2 * (Complex.I * ↑H)).re (st.2 * m.d.toComplex).re]
          _ = |st.1.re| + |(st.2 * (Complex.I * ↑H)).re| + |(st.2 * m.d.toComplex).re| := by ring
      rw [hst_re] at htri ⊢
      have hnn_len : (0 : ℝ) ≤ (ms.length : ℝ) := Nat.cast_nonneg _
      have hsin_le' : |-H * Real.sin θ| ≤ H * ((ms.length : ℝ) * δ) := by
        simpa [neg_mul] using hsin_le
      have hstep_re : (ms.length : ℝ) * H * ((ms.length : ℝ) * δ) + H * ((ms.length : ℝ) * δ) ≤
          ((ms.length : ℝ) + 1) * H * (((ms.length : ℝ) + 1) * δ) := by
        nlinarith [mul_nonneg hH hδ, mul_nonneg hnn_len (mul_nonneg hH hδ)]
      linarith
    · rw [hstep, hlen]
      simp only [RatMotion.act, Complex.add_im, mul_add, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hst_im : (st.2 * (Complex.I * ↑H)).im = H * Real.cos θ := by
        rw [hr, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      have hcos_le : |H * Real.cos θ - H| ≤ H * (((ms.length : ℝ) * δ) ^ 2 / 2) := by
        have h1 : H * Real.cos θ - H = -(H * (1 - Real.cos θ)) := by ring
        rw [h1, abs_neg, abs_mul, abs_of_nonneg hH, abs_of_nonneg (by linarith [Real.cos_le_one θ])]
        apply mul_le_mul_of_nonneg_left _ hH
        have hsq : θ ^ 2 ≤ ((ms.length : ℝ) * δ) ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg θ) hθ
          simpa [sq, sq_abs] using this
        linarith [one_sub_cos_le_sq_div_two θ]
      have hd_im : |(st.2 * m.d.toComplex).im| ≤ ‖m.d.toComplex‖ := by
        calc
          |(st.2 * m.d.toComplex).im| ≤ ‖st.2 * m.d.toComplex‖ := Complex.abs_im_le_norm _
          _ = ‖st.2‖ * ‖m.d.toComplex‖ := norm_mul _ _
          _ = 1 * ‖m.d.toComplex‖ := by rw [hr, Complex.norm_exp_ofReal_mul_I]
          _ = ‖m.d.toComplex‖ := one_mul _
      have hsplit : st.1.im + ((st.2 * (Complex.I * ↑H)).im + (st.2 * m.d.toComplex).im) -
          ((ms.length : ℝ) + 1) * H =
          (st.1.im - (ms.length : ℝ) * H) + ((st.2 * (Complex.I * ↑H)).im - H) +
          (st.2 * m.d.toComplex).im := by ring
      rw [hsplit]
      have htri : |(st.1.im - (ms.length : ℝ) * H) + ((st.2 * (Complex.I * ↑H)).im - H) +
            (st.2 * m.d.toComplex).im| ≤
          |st.1.im - (ms.length : ℝ) * H| + |(st.2 * (Complex.I * ↑H)).im - H| +
            |(st.2 * m.d.toComplex).im| := by
        calc
          |(st.1.im - (ms.length : ℝ) * H) + ((st.2 * (Complex.I * ↑H)).im - H) +
              (st.2 * m.d.toComplex).im|
              ≤ |(st.1.im - (ms.length : ℝ) * H) + ((st.2 * (Complex.I * ↑H)).im - H)| +
                |(st.2 * m.d.toComplex).im| := abs_add_le _ _
          _ ≤ |st.1.im - (ms.length : ℝ) * H| + |(st.2 * (Complex.I * ↑H)).im - H| +
                |(st.2 * m.d.toComplex).im| := by
                linarith [abs_add_le (st.1.im - (ms.length : ℝ) * H) ((st.2 * (Complex.I * ↑H)).im - H)]
      rw [hst_im] at htri ⊢
      have hnn_len : (0 : ℝ) ≤ (ms.length : ℝ) := Nat.cast_nonneg _
      have hsq_mono : ((ms.length : ℝ) * δ) ^ 2 ≤ (((ms.length : ℝ) + 1) * δ) ^ 2 := by
        nlinarith [mul_nonneg hnn_len hδ]
      have h1 : (ms.length : ℝ) * H * (((ms.length : ℝ) * δ) ^ 2 / 2) +
          H * (((ms.length : ℝ) * δ) ^ 2 / 2) =
          ((ms.length : ℝ) + 1) * H * (((ms.length : ℝ) * δ) ^ 2 / 2) := by ring
      have h2 : ((ms.length : ℝ) + 1) * H * (((ms.length : ℝ) * δ) ^ 2 / 2) ≤
          ((ms.length : ℝ) + 1) * H * ((((ms.length : ℝ) + 1) * δ) ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith

/-- Lemma 4.5 (Uniform motion bounds). -/
theorem pairedWord_drift_bounds {W : PairedReturnWord} (hS : PairedDataSetting W)
    (b : Fin W.n → Bool) (k : ℕ) (hk : k ≤ (W.fullSeq b).length) :
    let st := execMotions W.height ((W.fullSeq b).take k) (0, 1)
    |Complex.arg st.2| ≤ 4 * (W.pieceCount : ℝ) * W.eps ^ 4 ∧
    4 * (W.pieceCount : ℝ) * W.eps ^ 4 < 4 * W.eps ^ 3 ∧
    |st.1.re| < 5 * W.eps ∧
    |st.1.im - (k : ℝ) * W.height| < 2 * W.eps := by
  set ms := (W.fullSeq b).take k
  have hms_len : ms.length = k := List.length_take_of_le hk
  have hk_lt_P : (k : ℝ) < (W.pieceCount : ℝ) := by
    have h1 : k ≤ 2 * W.n + 1 := by rwa [W.fullSeq_length b] at hk
    have h2 : k < W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    exact_mod_cast h2
  have hP_pos : (0 : ℝ) < (W.pieceCount : ℝ) := W.pieceCount_pos
  have hL_pos : 0 < W.Lambda := W.Lambda_pos
  have hL_ge : 4 * (10 : ℝ) ^ 7 ≤ W.Lambda := W.Lambda_ge
  have heps_pos : 0 < W.eps := W.eps_pos
  have heps_mul : W.eps * W.Lambda = 1 := inv_mul_cancel₀ hL_pos.ne'
  have hP_eq : (W.pieceCount : ℝ) = (10 : ℝ) ^ (-7 : ℤ) * W.Lambda := by
    unfold PairedReturnWord.Lambda; norm_num; ring
  have hP_eps : (W.pieceCount : ℝ) * W.eps = (10 : ℝ) ^ (-7 : ℤ) := by
    rw [hP_eq, mul_assoc, mul_comm W.Lambda W.eps, heps_mul, mul_one]
  have h4Peps : 4 * (W.pieceCount : ℝ) * W.eps ^ 4 < 4 * W.eps ^ 3 := by
    have h : 4 * (W.pieceCount : ℝ) * W.eps ^ 4 = 4 * ((W.pieceCount : ℝ) * W.eps) * W.eps ^ 3 := by
      ring
    rw [h, hP_eps]
    have hlt : (10 : ℝ) ^ (-7 : ℤ) < 1 := by norm_num
    nlinarith [pow_pos heps_pos 3]
  have h4Peps_pi : 4 * (W.pieceCount : ℝ) * W.eps ^ 4 < Real.pi := by
    have he1 : W.eps ≤ 1 / (4 * (10 : ℝ) ^ 7) := W.eps_le
    have he2 : W.eps ^ 3 ≤ 1 := by
      have : W.eps ≤ 1 := by linarith
      nlinarith [sq_nonneg W.eps]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have he3 : 4 * W.eps ^ 3 < 1 := by
      have : W.eps < 1 / 10 := by linarith
      nlinarith [sq_nonneg W.eps]
    linarith
  have hm_ang : ∀ m ∈ ms, |Complex.arg m.v.toComplex| ≤ 4 * W.eps ^ 4 :=
    fun m hm => hS.motion_angle_le b (List.mem_of_mem_take hm)
  have hsum_pi : (ms.length : ℝ) * (4 * W.eps ^ 4) < Real.pi := by
    rw [hms_len]
    have h1 : (k : ℝ) * (4 * W.eps ^ 4) ≤ (W.pieceCount : ℝ) * (4 * W.eps ^ 4) :=
      mul_le_mul_of_nonneg_right hk_lt_P.le (by positivity)
    linarith
  rcases execMotions_drift_aux W.height W.height_pos.le (4 * W.eps ^ 4) (by positivity) ms
    hm_ang hsum_pi with ⟨θ, hr, hθ, hre, him⟩
  have hθ_lt_pi : |θ| < Real.pi := lt_of_le_of_lt hθ hsum_pi
  have harg : Complex.arg (execMotions W.height ms (0, 1)).2 = θ := by
    rw [hr]; exact abs_arg_exp_mul_I_le hθ_lt_pi
  have hoff : (ms.map fun m => ‖m.d.toComplex‖).sum < W.eps := hS.offset_sum_take_lt b k
  refine ⟨?_, h4Peps, ?_, ?_⟩
  · rw [harg]
    calc
      |θ| ≤ (ms.length : ℝ) * (4 * W.eps ^ 4) := hθ
      _ = (k : ℝ) * (4 * W.eps ^ 4) := by rw [hms_len]
      _ ≤ (W.pieceCount : ℝ) * (4 * W.eps ^ 4) :=
          mul_le_mul_of_nonneg_right hk_lt_P.le (by positivity)
      _ = 4 * (W.pieceCount : ℝ) * W.eps ^ 4 := by ring
  · -- Horizontal bound: k * H * (k * 4 ε^4) + off < 4 ε + ε = 5 ε
    have hbase : (ms.length : ℝ) * W.height * ((ms.length : ℝ) * (4 * W.eps ^ 4)) < 4 * W.eps := by
      rw [hms_len]
      have h1 : (k : ℝ) * W.height * ((k : ℝ) * (4 * W.eps ^ 4)) ≤
          (W.pieceCount : ℝ) * W.height * ((W.pieceCount : ℝ) * (4 * W.eps ^ 4)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hH_nn : 0 ≤ W.height := W.height_pos.le
        have h4_nn : 0 ≤ 4 * W.eps ^ 4 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hk_lt_P.le hH_nn)
          (mul_le_mul_of_nonneg_right hk_lt_P.le h4_nn) (by positivity) (by positivity)
      have h2 : (W.pieceCount : ℝ) * W.height * ((W.pieceCount : ℝ) * (4 * W.eps ^ 4)) =
          4 * ((W.pieceCount : ℝ) * W.eps) ^ 2 * (10 : ℝ) ^ 8 * (W.Lambda * W.eps) * W.eps := by
        unfold PairedReturnWord.height; ring
      rw [h2, hP_eps, mul_comm W.Lambda W.eps, heps_mul] at h1
      have hnum : 4 * ((10 : ℝ) ^ (-7 : ℤ)) ^ 2 * (10 : ℝ) ^ 8 * 1 < 4 := by norm_num
      nlinarith
    linarith
  · -- Vertical bound: k * H * ((k * 4 ε^4)^2 / 2) + off < ε + ε = 2 ε
    rw [← hms_len]
    have hbase : (ms.length : ℝ) * W.height * (((ms.length : ℝ) * (4 * W.eps ^ 4)) ^ 2 / 2) < W.eps := by
      rw [hms_len]
      have h1 : (k : ℝ) * W.height * (((k : ℝ) * (4 * W.eps ^ 4)) ^ 2 / 2) ≤
          (W.pieceCount : ℝ) * W.height * (((W.pieceCount : ℝ) * (4 * W.eps ^ 4)) ^ 2 / 2) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsq : ((k : ℝ) * (4 * W.eps ^ 4)) ^ 2 ≤ ((W.pieceCount : ℝ) * (4 * W.eps ^ 4)) ^ 2 := by
          have : (k : ℝ) * (4 * W.eps ^ 4) ≤ (W.pieceCount : ℝ) * (4 * W.eps ^ 4) :=
            mul_le_mul_of_nonneg_right hk_lt_P.le (by positivity)
          nlinarith [mul_nonneg hk_nn (show 0 ≤ 4 * W.eps ^ 4 by positivity)]
        have hH_nn : 0 ≤ W.height := W.height_pos.le
        have hstep1 : (k : ℝ) * W.height ≤ (W.pieceCount : ℝ) * W.height :=
          mul_le_mul_of_nonneg_right hk_lt_P.le hH_nn
        exact mul_le_mul hstep1 (by linarith) (by positivity) (by positivity)
      have h2 : (W.pieceCount : ℝ) * W.height * (((W.pieceCount : ℝ) * (4 * W.eps ^ 4)) ^ 2 / 2) =
          8 * ((W.pieceCount : ℝ) * W.eps) ^ 3 * (10 : ℝ) ^ 8 * (W.Lambda * W.eps) * W.eps ^ 3 * W.eps := by
        unfold PairedReturnWord.height; ring
      rw [h2, hP_eps, mul_comm W.Lambda W.eps, heps_mul] at h1
      have he1 : W.eps ≤ 1 := le_trans W.eps_le (by norm_num)
      have he3 : W.eps ^ 3 ≤ 1 := by nlinarith [sq_nonneg W.eps]
      have hnum : 8 * ((10 : ℝ) ^ (-7 : ℤ)) ^ 3 * (10 : ℝ) ^ 8 * 1 * W.eps ^ 3 < 1 := by
        have hc : (8 : ℝ) * ((10 : ℝ) ^ (-7 : ℤ)) ^ 3 * (10 : ℝ) ^ 8 * 1 ≤ 1 / 10 := by norm_num
        have hc_nn : (0 : ℝ) ≤ 8 * ((10 : ℝ) ^ (-7 : ℤ)) ^ 3 * (10 : ℝ) ^ 8 * 1 := by norm_num
        calc
          8 * ((10 : ℝ) ^ (-7 : ℤ)) ^ 3 * (10 : ℝ) ^ 8 * 1 * W.eps ^ 3
              ≤ 8 * ((10 : ℝ) ^ (-7 : ℤ)) ^ 3 * (10 : ℝ) ^ 8 * 1 * 1 :=
                mul_le_mul_of_nonneg_left he3 hc_nn
          _ = 8 * ((10 : ℝ) ^ (-7 : ℤ)) ^ 3 * (10 : ℝ) ^ 8 * 1 := mul_one _
          _ < 1 := by norm_num
      nlinarith
    linarith

/-! ## Section 3: Lemma 4.6 — Rational Angle Adjustment -/

def IntVec2.toGaussianRat (u : IntVec2) : GaussianRat := ⟨u.a, u.b⟩

lemma IntVec2.toGaussianRat_normSq (u : IntVec2) :
    u.toGaussianRat.normSq = (u.normSq : ℚ) := by
  simp only [toGaussianRat, GaussianRat.normSq, IntVec2.normSq]
  push_cast
  simp [sq_abs]

/-- Quarter-turn `G ∈ {1, -1, I, -I}` sending `u` into the wedge `a' > 0, |b'| ≤ a'`. -/
def IntVec2.quarterTurn (u : IntVec2) : GaussianRat :=
  if u.a.natAbs ≥ u.b.natAbs then
    if u.a ≥ 0 then 1 else -1
  else
    if u.b ≥ 0 then -GaussianRat.I else GaussianRat.I

lemma IntVec2.quarterTurn_normSq (u : IntVec2) : u.quarterTurn.normSq = 1 := by
  unfold quarterTurn
  split_ifs <;> simp [GaussianRat.normSq, GaussianRat.I]

/-- Rotated integer coordinates `(a', b') = G * u`. -/
def IntVec2.rotatedCoords (u : IntVec2) : ℤ × ℤ :=
  if u.a.natAbs ≥ u.b.natAbs then
    if u.a ≥ 0 then (u.a, u.b) else (-u.a, -u.b)
  else
    if u.b ≥ 0 then (u.b, -u.a) else (-u.b, u.a)

lemma IntVec2.quarterTurn_mul_eq (u : IntVec2) :
    u.quarterTurn * u.toGaussianRat = GaussianRat.ofIntPair u.rotatedCoords := by
  unfold quarterTurn rotatedCoords toGaussianRat GaussianRat.ofIntPair
  split_ifs <;> ext <;> simp [GaussianRat.I]

lemma IntVec2.rotatedCoords_spec (u : IntVec2) :
    let (a', b') := u.rotatedCoords
    1 ≤ a' ∧ |b'| ≤ a' ∧ a' ^ 2 + b' ^ 2 = (u.normSq : ℤ) := by
  unfold rotatedCoords IntVec2.normSq
  have hnz := u.nonzero
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, ?_⟩
    · rcases hnz with ha | hb <;> omega
    · rw [abs_le]; omega
    · push_cast; simp [sq_abs]
  · refine ⟨?_, ?_, ?_⟩
    · rcases hnz with ha | hb <;> omega
    · rw [abs_le]; omega
    · push_cast; simp [sq_abs]
  · refine ⟨?_, ?_, ?_⟩
    · rcases hnz with ha | hb <;> omega
    · rw [abs_le]; omega
    · push_cast; simp [sq_abs]; ring
  · refine ⟨?_, ?_, ?_⟩
    · rcases hnz with ha | hb <;> omega
    · rw [abs_le]; omega
    · push_cast; simp [sq_abs]; ring

/-- Cayley parameter `t = -b' / (isqrt(M^2 d) / M + a')` from Eq. (8). -/
def IntVec2.adjustParam (u : IntVec2) (M : ℕ) : ℚ :=
  let (a', b') := u.rotatedCoords
  let r : ℚ := (Nat.sqrt (M ^ 2 * u.normSq) : ℚ) / (M : ℚ)
  (-(b' : ℚ)) / (r + (a' : ℚ))

/-- Rational unit rotation `χ₀ = p(t) * G` of Lemma 4.6. -/
def IntVec2.angleAdjustRot (u : IntVec2) (M : ℕ) : GaussianRat :=
  GaussianRat.cayley (u.adjustParam M) * u.quarterTurn

/-- Adjusted vector `v = χ₀ * u` of Lemma 4.6. -/
def IntVec2.angleAdjustVec (u : IntVec2) (M : ℕ) : GaussianRat :=
  u.angleAdjustRot M * u.toGaussianRat

theorem IntVec2.angleAdjustRot_normSq (u : IntVec2) (M : ℕ) :
    (u.angleAdjustRot M).normSq = 1 := by
  unfold angleAdjustRot
  rw [GaussianRat.normSq_mul, GaussianRat.normSq_cayley, u.quarterTurn_normSq, mul_one]

theorem IntVec2.angleAdjustVec_normSq (u : IntVec2) (M : ℕ) :
    (u.angleAdjustVec M).normSq = (u.normSq : ℚ) := by
  unfold angleAdjustVec
  rw [GaussianRat.normSq_mul, u.angleAdjustRot_normSq, one_mul, u.toGaussianRat_normSq]

theorem IntVec2.angleAdjustVec_ne_zero (u : IntVec2) (M : ℕ) :
    u.angleAdjustVec M ≠ 0 := by
  intro h
  have h1 := u.angleAdjustVec_normSq M
  rw [h, GaussianRat.normSq_zero] at h1
  have hpos : (0 : ℚ) < (u.normSq : ℚ) := by exact_mod_cast u.normSq_pos
  linarith

theorem IntVec2.norm_angleAdjustVec (u : IntVec2) (M : ℕ) :
    ‖(u.angleAdjustVec M).toComplex‖ = u.len := by
  rw [GaussianRat.norm_toComplex_eq_sqrt, u.angleAdjustVec_normSq, u.len_eq_sqrt_normSq]
  norm_cast

/-- Lemma 4.6 (Rational angle adjustment): `|arg (χ₀ * u)| ≤ 4 / M` (in fact `≤ 1 / M`). -/
theorem IntVec2.abs_arg_angleAdjustVec (u : IntVec2) {M : ℕ} (hM : 4 ≤ M) :
    |Complex.arg (u.angleAdjustVec M).toComplex| ≤ 4 / (M : ℝ) := by
  set a' : ℤ := u.rotatedCoords.1
  set b' : ℤ := u.rotatedCoords.2
  have hspec := u.rotatedCoords_spec
  change 1 ≤ a' ∧ |b'| ≤ a' ∧ a' ^ 2 + b' ^ 2 = (u.normSq : ℤ) at hspec
  rcases hspec with ⟨ha1, hba, hsq⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hd_pos : (0 : ℝ) < (u.normSq : ℝ) := by exact_mod_cast u.normSq_pos
  have ha'_real : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha1
  have hba_real : |(b' : ℝ)| ≤ (a' : ℝ) := by exact_mod_cast hba
  have hsq_real : (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 = (u.normSq : ℝ) := by exact_mod_cast hsq
  set sqd : ℝ := Real.sqrt (u.normSq : ℝ)
  have hsqd_pos : 0 < sqd := Real.sqrt_pos.mpr hd_pos
  have hsqd_sq : sqd ^ 2 = (u.normSq : ℝ) := Real.sq_sqrt hd_pos.le
  set r : ℝ := (Nat.sqrt (M ^ 2 * u.normSq) : ℝ) / (M : ℝ)
  have hr_le : r ≤ sqd := by
    have h1 : (Nat.sqrt (M ^ 2 * u.normSq) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (u.normSq : ℝ) := by
      have hnat : Nat.sqrt (M ^ 2 * u.normSq) ^ 2 ≤ M ^ 2 * u.normSq := by
        rw [sq]; exact Nat.sqrt_le (M ^ 2 * u.normSq)
      exact_mod_cast hnat
    have h2 : r ^ 2 ≤ (u.normSq : ℝ) := by
      simp only [r, div_pow]
      rw [div_le_iff₀ (pow_pos hM_pos 2)]
      linarith
    have hr_nn : 0 ≤ r := by positivity
    rw [← Real.sqrt_sq hr_nn]
    exact Real.sqrt_le_sqrt h2
  have hr_ge_one : 1 ≤ r := by
    have h1 : M ≤ Nat.sqrt (M ^ 2 * u.normSq) := by
      rw [Nat.le_sqrt]
      have hd1 : 1 ≤ u.normSq := u.normSq_pos
      nlinarith
    have h2 : (M : ℝ) ≤ (Nat.sqrt (M ^ 2 * u.normSq) : ℝ) := by exact_mod_cast h1
    simp only [r]
    rwa [le_div_iff₀ hM_pos, one_mul]
  have hr_gt : sqd - 1 / (M : ℝ) < r := by
    have h1 : (M : ℝ) ^ 2 * (u.normSq : ℝ) < ((Nat.sqrt (M ^ 2 * u.normSq) : ℝ) + 1) ^ 2 := by
      have hnat : M ^ 2 * u.normSq < (Nat.sqrt (M ^ 2 * u.normSq) + 1) ^ 2 := by
        rw [pow_two (Nat.sqrt (M ^ 2 * u.normSq) + 1)]
        exact Nat.lt_succ_sqrt (M ^ 2 * u.normSq)
      exact_mod_cast hnat
    have h2 : (u.normSq : ℝ) < (r + 1 / (M : ℝ)) ^ 2 := by
      have hrew : r + 1 / (M : ℝ) = ((Nat.sqrt (M ^ 2 * u.normSq) : ℝ) + 1) / (M : ℝ) := by
        simp only [r]; ring
      rw [hrew, div_pow, lt_div_iff₀ (pow_pos hM_pos 2)]
      linarith
    have hr1_pos : 0 < r + 1 / (M : ℝ) := by positivity
    have h3 : sqd < r + 1 / (M : ℝ) := by
      rw [← Real.sqrt_sq hr1_pos.le]
      exact Real.sqrt_lt_sqrt hd_pos.le h2
    linarith
  set t : ℝ := -(b' : ℝ) / (r + (a' : ℝ))
  set t_star : ℝ := -(b' : ℝ) / (sqd + (a' : ℝ))
  have ht_cast : (u.adjustParam M : ℝ) = t := by
    simp only [IntVec2.adjustParam, t, r, a', b']
    push_cast; rfl
  -- Show (a' + i b') = sqd * exp (-2 * arctan t_star * I)
  have hu'_eq : (GaussianRat.ofIntPair u.rotatedCoords).toComplex =
      (sqd : ℂ) * Complex.exp (↑(-2 * Real.arctan t_star) * Complex.I) := by
    have hden_pos : 0 < sqd + (a' : ℝ) := by linarith
    have h1t : 1 + t_star ^ 2 = 2 * sqd / (sqd + (a' : ℝ)) := by
      simp only [t_star]
      field_simp [hden_pos.ne']
      nlinarith [hsqd_sq, hsq_real]
    have hcos : Real.cos (-2 * Real.arctan t_star) = (a' : ℝ) / sqd := by
      have hneg : -2 * Real.arctan t_star = -(2 * Real.arctan t_star) := by ring
      rw [hneg, Real.cos_neg, Real.cos_two_mul, Real.cos_arctan]
      have hpos : 0 < 1 + t_star ^ 2 := by positivity
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
      have hnum : 2 - (1 + t_star ^ 2) = 2 * (a' : ℝ) / (sqd + (a' : ℝ)) := by
        rw [h1t]; field_simp [hden_pos.ne']; ring
      have : 2 * (1 / (1 + t_star ^ 2)) - 1 = (2 - (1 + t_star ^ 2)) / (1 + t_star ^ 2) := by
        field_simp [hpos.ne']
      rw [this, hnum, h1t]
      field_simp [hden_pos.ne', hsqd_pos.ne']
    have hsin : Real.sin (-2 * Real.arctan t_star) = (b' : ℝ) / sqd := by
      have hneg : -2 * Real.arctan t_star = -(2 * Real.arctan t_star) := by ring
      rw [hneg, Real.sin_neg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hpos : 0 < 1 + t_star ^ 2 := by positivity
      have hsq' : Real.sqrt (1 + t_star ^ 2) * Real.sqrt (1 + t_star ^ 2) = 1 + t_star ^ 2 :=
        Real.mul_self_sqrt hpos.le
      have hrew : -(2 * (t_star / Real.sqrt (1 + t_star ^ 2)) * (1 / Real.sqrt (1 + t_star ^ 2))) =
          (-2 * t_star) / (1 + t_star ^ 2) := by
        calc
          -(2 * (t_star / Real.sqrt (1 + t_star ^ 2)) * (1 / Real.sqrt (1 + t_star ^ 2)))
              = (-2 * t_star) / (Real.sqrt (1 + t_star ^ 2) * Real.sqrt (1 + t_star ^ 2)) := by ring
          _ = (-2 * t_star) / (1 + t_star ^ 2) := by rw [hsq']
      rw [hrew, h1t]
      simp only [t_star]
      field_simp [hden_pos.ne', hsqd_pos.ne']
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [GaussianRat.ofIntPair, GaussianRat.toComplex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_zero, zero_mul, mul_one, sub_zero, add_zero, hcos]
      change (a' : ℝ) = sqd * ((a' : ℝ) / sqd)
      field_simp [hsqd_pos.ne']
    · simp only [GaussianRat.ofIntPair, GaussianRat.toComplex, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_zero, zero_mul, mul_one, add_zero, zero_add, hsin]
      change (b' : ℝ) = sqd * ((b' : ℝ) / sqd)
      field_simp [hsqd_pos.ne']
  -- Combine with cayley(t)
  have hv_eq : (u.angleAdjustVec M).toComplex =
      (sqd : ℂ) * Complex.exp (↑(2 * Real.arctan t - 2 * Real.arctan t_star) * Complex.I) := by
    have hmul : u.angleAdjustVec M =
        GaussianRat.cayley (u.adjustParam M) * GaussianRat.ofIntPair u.rotatedCoords := by
      unfold angleAdjustVec angleAdjustRot
      rw [← u.quarterTurn_mul_eq]
      ext <;> simp <;> ring
    rw [hmul, GaussianRat.toComplex_mul, GaussianRat.toComplex_cayley_eq_exp, ht_cast, hu'_eq]
    calc
      Complex.exp (↑(2 * Real.arctan t) * Complex.I) *
          (↑sqd * Complex.exp (↑(-2 * Real.arctan t_star) * Complex.I))
          = ↑sqd * (Complex.exp (↑(2 * Real.arctan t) * Complex.I) *
              Complex.exp (↑(-2 * Real.arctan t_star) * Complex.I)) := by ring
      _ = ↑sqd * Complex.exp (↑(2 * Real.arctan t - 2 * Real.arctan t_star) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  -- Bound |2 * arctan t - 2 * arctan t_star| ≤ 1 / M ≤ 4 / M < π
  have hdiff : |t - t_star| ≤ 1 / (2 * (M : ℝ)) := by
    have hra_pos : 0 < r + (a' : ℝ) := by linarith
    have hda_pos : 0 < sqd + (a' : ℝ) := by linarith
    have hrew : t - t_star = -(b' : ℝ) * (sqd - r) / ((r + (a' : ℝ)) * (sqd + (a' : ℝ))) := by
      simp only [t, t_star]
      field_simp [hra_pos.ne', hda_pos.ne']
      ring
    rw [hrew, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos hra_pos hda_pos)]
    have h1 : |sqd - r| ≤ 1 / (M : ℝ) := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : |(b' : ℝ)| ≤ sqd + (a' : ℝ) := by linarith
    have h3 : 2 ≤ r + (a' : ℝ) := by linarith
    have h4 : |(b' : ℝ)| * |sqd - r| ≤ (sqd + (a' : ℝ)) * (1 / (M : ℝ)) :=
      mul_le_mul h2 h1 (abs_nonneg _) hda_pos.le
    rw [div_le_iff₀ (mul_pos hra_pos hda_pos)]
    have h5 : (sqd + (a' : ℝ)) * (1 / (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) * ((r + (a' : ℝ)) * (sqd + (a' : ℝ))) := by
      have : 1 / (M : ℝ) ≤ 1 / (2 * (M : ℝ)) * (r + (a' : ℝ)) := by
        rw [one_div, one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        field_simp [hM_pos.ne']
        linarith
      nlinarith
    linarith
  have hang_le : |2 * Real.arctan t - 2 * Real.arctan t_star| ≤ 1 / (M : ℝ) := by
    have h1 : 2 * Real.arctan t - 2 * Real.arctan t_star = 2 * (Real.arctan t - Real.arctan t_star) := by
      ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := abs_arctan_sub_le t t_star
    have h3 : 2 * |t - t_star| ≤ 1 / (M : ℝ) := by
      have : 2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by field_simp [hM_pos.ne']
      linarith
    linarith
  have hlt_pi : |2 * Real.arctan t - 2 * Real.arctan t_star| < Real.pi := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1M : 1 / (M : ℝ) ≤ 1 / 4 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hM4
    linarith [Real.two_le_pi]
  rw [hv_eq, Complex.arg_real_mul _ hsqd_pos, abs_arg_exp_mul_I_le hlt_pi]
  have h14 : 1 / (M : ℝ) ≤ 4 / (M : ℝ) := by
    apply div_le_div_of_nonneg_right (by norm_num) hM_pos.le
  linarith

/-- Lemma 4.6 (Rational tolerance form). -/
theorem rational_angle_adjust_rat (u : IntVec2) {δ : ℚ} (hδ : 0 < δ) :
    ∃ g : GaussianRat,
      g.normSq = 1 ∧
      ‖(g * u.toGaussianRat).toComplex‖ = u.len ∧
      |Complex.arg (g * u.toGaussianRat).toComplex| ≤ (δ : ℝ) := by
  let M : ℕ := max 4 (Nat.ceil (4 / δ))
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM_ge : (4 / δ : ℚ) ≤ (M : ℚ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 4 _)
  refine ⟨u.angleAdjustRot M, u.angleAdjustRot_normSq M, u.norm_angleAdjustVec M, ?_⟩
  have h := u.abs_arg_angleAdjustVec hM4
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hM_ge_r : 4 / (δ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hle : 4 / (M : ℝ) ≤ (δ : ℝ) := by
    rw [div_le_iff₀ hM_pos]
    rw [div_le_iff₀ hδ_pos] at hM_ge_r
    linarith
  exact le_trans h hle

/-- Denominator bound on `angleAdjustVec u M` for Lemma 4.8 bit-width estimation. -/
lemma IntVec2.angleAdjustVec_den_le (u : IntVec2) {M : ℕ} (hM : 4 ≤ M) :
    (u.angleAdjustVec M).re.den ≤ 8 * M ^ 2 * (u.normSq + 1) ^ 2 ∧
    (u.angleAdjustVec M).im.den ≤ 8 * M ^ 2 * (u.normSq + 1) ^ 2 := by
  set a' : ℤ := u.rotatedCoords.1
  set b' : ℤ := u.rotatedCoords.2
  have hspec := u.rotatedCoords_spec
  change 1 ≤ a' ∧ |b'| ≤ a' ∧ a' ^ 2 + b' ^ 2 = (u.normSq : ℤ) at hspec
  rcases hspec with ⟨ha1, hba, hsq⟩
  set t : ℚ := u.adjustParam M
  -- Express t as integer numerator / positive natural denominator D_t
  set D_t : ℕ := Nat.sqrt (M ^ 2 * u.normSq) + M * a'.natAbs
  have hM_pos : 0 < M := by omega
  have hDt_pos : 0 < D_t := by
    have : 1 ≤ a'.natAbs := by omega
    have : 1 ≤ M * a'.natAbs := Nat.mul_pos hM_pos this
    omega
  have ha'_eq : (a' : ℚ) = (a'.natAbs : ℚ) := by
    have h1 : (a'.natAbs : ℤ) = a' := Int.natAbs_of_nonneg (by omega)
    rw [← h1]
    simp
  have ht_eq : t = ((-(M : ℤ) * b' : ℤ) : ℚ) / (D_t : ℚ) := by
    have ht_def : t = (-(b' : ℚ)) / ((Nat.sqrt (M ^ 2 * u.normSq) : ℚ) / (M : ℚ) + (a' : ℚ)) := rfl
    rw [ht_def, ha'_eq]
    have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hD_ne : (Nat.sqrt (M ^ 2 * u.normSq) : ℚ) + (M : ℚ) * (a'.natAbs : ℚ) ≠ 0 := by
      exact_mod_cast hDt_pos.ne'
    simp only [D_t]
    push_cast
    field_simp [hM_ne, hD_ne]
  have rat_den_le_of_mul_int : ∀ (q : ℚ) (N : ℕ), 0 < N → (∃ z : ℤ, q * (N : ℚ) = (z : ℚ)) → q.den ≤ N := by
    intro q N hN ⟨z, hz⟩
    have h1 : (q.num : ℚ) * (N : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      rw [← q.num_div_den] at hz
      have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      field_simp [hqd] at hz
      linarith
    have h2 : q.num * (N : ℤ) = z * (q.den : ℤ) := by exact_mod_cast h1
    have h3 : q.num.natAbs * N = z.natAbs * q.den := by
      have := congrArg Int.natAbs h2
      simpa [Int.natAbs_mul] using this
    have hdvd : q.den ∣ q.num.natAbs * N := ⟨z.natAbs, by linarith⟩
    have hdvd' : q.den ∣ N := q.reduced.symm.dvd_of_dvd_mul_left hdvd
    exact Nat.le_of_dvd hN hdvd'
  have ht_den_le : t.den ≤ D_t := by
    apply rat_den_le_of_mul_int t D_t hDt_pos
    refine ⟨-(M : ℤ) * b', ?_⟩
    rw [ht_eq]
    have hD_ne : (D_t : ℚ) ≠ 0 := by exact_mod_cast hDt_pos.ne'
    field_simp [hD_ne]
  have ht_abs_le : |t| ≤ 1 := by
    rw [ht_eq, abs_div, abs_of_pos (by exact_mod_cast hDt_pos : (0 : ℚ) < (D_t : ℚ))]
    rw [div_le_one (by exact_mod_cast hDt_pos)]
    have hb_le : |b'| ≤ a' := hba
    have h1 : |((-(M : ℤ) * b' : ℤ) : ℚ)| ≤ (M : ℚ) * (a'.natAbs : ℚ) := by
      rw [← ha'_eq]
      have hM_nn : (0 : ℚ) ≤ (M : ℚ) := by positivity
      have hb_q : |(b' : ℚ)| ≤ (a' : ℚ) := by exact_mod_cast hb_le
      calc
        |((-(M : ℤ) * b' : ℤ) : ℚ)| = (M : ℚ) * |(b' : ℚ)| := by
          push_cast; rw [abs_mul, abs_neg, abs_of_nonneg hM_nn]
        _ ≤ (M : ℚ) * (a' : ℚ) := mul_le_mul_of_nonneg_left hb_q hM_nn
    have h2 : (M : ℚ) * (a'.natAbs : ℚ) ≤ (D_t : ℚ) := by
      simp only [D_t]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) (Nat.sqrt (M ^ 2 * u.normSq))]
    exact le_trans h1 h2
  have ht_num_le : t.num.natAbs ≤ t.den := by
    have h1 : (t.num.natAbs : ℚ) / (t.den : ℚ) ≤ 1 := by
      have h2 : |t| = (t.num.natAbs : ℚ) / (t.den : ℚ) := by
        conv_lhs => rw [← t.num_div_den]
        rw [abs_div, abs_of_pos (by exact_mod_cast t.den_pos : (0 : ℚ) < (t.den : ℚ))]
        congr 1
        have h3 : (t.num.natAbs : ℤ) = |t.num| := (Int.abs_eq_natAbs t.num).symm
        calc
          |(t.num : ℚ)| = ((|t.num| : ℤ) : ℚ) := by push_cast; rfl
          _ = ((t.num.natAbs : ℤ) : ℚ) := by rw [← h3]
          _ = (t.num.natAbs : ℚ) := by simp
      rwa [← h2]
    have htd : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
    rw [div_le_one htd] at h1
    exact_mod_cast h1
  -- Bound D_t ≤ 2 * M * (u.normSq + 1)
  have hDt_le : D_t ≤ 2 * M * (u.normSq + 1) := by
    have hsq_le : Nat.sqrt (M ^ 2 * u.normSq) ≤ M * (u.normSq + 1) := by
      by_contra h
      push Not at h
      have hle := Nat.sqrt_le (M ^ 2 * u.normSq)
      have hmul := Nat.mul_lt_mul_of_lt_of_lt h h
      have hsq1 : (M * (u.normSq + 1)) * (M * (u.normSq + 1)) = M ^ 2 * (u.normSq + 1) ^ 2 := by ring
      have hsq2 : u.normSq ≤ (u.normSq + 1) ^ 2 := by nlinarith
      have hsq3 : M ^ 2 * u.normSq ≤ M ^ 2 * (u.normSq + 1) ^ 2 := Nat.mul_le_mul_left _ hsq2
      omega
    have ha_le : a'.natAbs ≤ u.normSq + 1 := by
      have : (a'.natAbs : ℤ) ^ 2 ≤ (u.normSq : ℤ) := by
        have : a' ^ 2 = (a'.natAbs : ℤ) ^ 2 := by simp [sq_abs]
        nlinarith [sq_nonneg b']
      have : a'.natAbs ^ 2 ≤ u.normSq := by exact_mod_cast this
      nlinarith
    have hma_le : M * a'.natAbs ≤ M * (u.normSq + 1) := Nat.mul_le_mul_left M ha_le
    have h2 : 2 * M * (u.normSq + 1) = M * (u.normSq + 1) + M * (u.normSq + 1) := by ring
    omega
  -- Common integer denominator K = t.den^2 + t.num.natAbs^2 for cayley t and hence for v
  set K : ℕ := t.den ^ 2 + t.num.natAbs ^ 2
  have hK_pos : 0 < K := by positivity
  have hK_le : K ≤ 8 * M ^ 2 * (u.normSq + 1) ^ 2 := by
    have hnum_Dt : t.num.natAbs ≤ D_t := le_trans ht_num_le ht_den_le
    have hsq1 : t.den ^ 2 ≤ D_t ^ 2 := Nat.pow_le_pow_left ht_den_le 2
    have hsq2 : t.num.natAbs ^ 2 ≤ D_t ^ 2 := Nat.pow_le_pow_left hnum_Dt 2
    have h1 : K ≤ 2 * D_t ^ 2 := by omega
    have h2 : D_t ^ 2 ≤ (2 * M * (u.normSq + 1)) ^ 2 := Nat.pow_le_pow_left hDt_le 2
    nlinarith
  -- Show K * v.re and K * v.im are integers
  have hv_eq : u.angleAdjustVec M =
      GaussianRat.cayley t * GaussianRat.ofIntPair u.rotatedCoords := by
    unfold IntVec2.angleAdjustVec IntVec2.angleAdjustRot
    rw [← u.quarterTurn_mul_eq]
    ext <;> simp <;> ring
  have hK_eq_q : (K : ℚ) = (t.den : ℚ) ^ 2 * (1 + t ^ 2) := by
    have htd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hnum_sq : (t.num.natAbs : ℚ) ^ 2 = (t.num : ℚ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    have hsub : (t.den : ℚ) ^ 2 * (1 + t ^ 2) =
        (t.den : ℚ) ^ 2 * (1 + ((t.num : ℚ) / (t.den : ℚ)) ^ 2) := by
      rw [t.num_div_den]
    rw [hsub]
    simp only [K]; push_cast; rw [hnum_sq]
    field_simp [htd]
  have hcre : (GaussianRat.cayley t).re * (K : ℚ) = ((t.den : ℤ) ^ 2 - t.num ^ 2 : ℤ) := by
    rw [hK_eq_q]
    simp only [GaussianRat.cayley]
    have h1 : (1 : ℚ) + t ^ 2 ≠ 0 := by positivity
    have htd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have ht_nd : t = (t.num : ℚ) / (t.den : ℚ) := t.num_div_den.symm
    calc
      (1 - t ^ 2) / (1 + t ^ 2) * ((t.den : ℚ) ^ 2 * (1 + t ^ 2))
          = (1 - t ^ 2) * (t.den : ℚ) ^ 2 := by field_simp [h1]
      _ = (1 - ((t.num : ℚ) / (t.den : ℚ)) ^ 2) * (t.den : ℚ) ^ 2 := by rw [← ht_nd]
      _ = ((t.den : ℤ) ^ 2 - t.num ^ 2 : ℤ) := by push_cast; field_simp [htd]
  have hcim : (GaussianRat.cayley t).im * (K : ℚ) = (2 * t.num * (t.den : ℤ) : ℤ) := by
    rw [hK_eq_q]
    simp only [GaussianRat.cayley]
    have h1 : (1 : ℚ) + t ^ 2 ≠ 0 := by positivity
    have htd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have ht_nd : t = (t.num : ℚ) / (t.den : ℚ) := t.num_div_den.symm
    calc
      2 * t / (1 + t ^ 2) * ((t.den : ℚ) ^ 2 * (1 + t ^ 2))
          = 2 * t * (t.den : ℚ) ^ 2 := by field_simp [h1]
      _ = 2 * ((t.num : ℚ) / (t.den : ℚ)) * (t.den : ℚ) ^ 2 := by rw [← ht_nd]
      _ = (2 * t.num * (t.den : ℤ) : ℤ) := by push_cast; field_simp [htd]
  constructor
  · apply le_trans _ hK_le
    apply rat_den_le_of_mul_int _ K hK_pos
    refine ⟨((t.den : ℤ) ^ 2 - t.num ^ 2) * a' - (2 * t.num * (t.den : ℤ)) * b', ?_⟩
    rw [hv_eq]
    simp only [GaussianRat.mul_re, GaussianRat.ofIntPair]
    change ((GaussianRat.cayley t).re * (a' : ℚ) - (GaussianRat.cayley t).im * (b' : ℚ)) * (K : ℚ) = _
    calc
      ((GaussianRat.cayley t).re * (a' : ℚ) - (GaussianRat.cayley t).im * (b' : ℚ)) * (K : ℚ)
          = ((GaussianRat.cayley t).re * (K : ℚ)) * (a' : ℚ) -
            ((GaussianRat.cayley t).im * (K : ℚ)) * (b' : ℚ) := by ring
      _ = _ := by rw [hcre, hcim]; push_cast; ring
  · apply le_trans _ hK_le
    apply rat_den_le_of_mul_int _ K hK_pos
    refine ⟨((t.den : ℤ) ^ 2 - t.num ^ 2) * b' + (2 * t.num * (t.den : ℤ)) * a', ?_⟩
    rw [hv_eq]
    simp only [GaussianRat.mul_im, GaussianRat.ofIntPair]
    change ((GaussianRat.cayley t).re * (b' : ℚ) + (GaussianRat.cayley t).im * (a' : ℚ)) * (K : ℚ) = _
    calc
      ((GaussianRat.cayley t).re * (b' : ℚ) + (GaussianRat.cayley t).im * (a' : ℚ)) * (K : ℚ)
          = ((GaussianRat.cayley t).re * (K : ℚ)) * (b' : ℚ) +
            ((GaussianRat.cayley t).im * (K : ℚ)) * (a' : ℚ) := by ring
      _ = _ := by rw [hcre, hcim]; push_cast; ring

/-! ## Section 4: Lemma 4.7 — Base-16 Rotation Code for Boolean Circuits -/

/-- Assignment of an original level index in Lemma 4.7. -/
inductive WireAssign (numWires : ℕ) where
  | unassigned
  | fixedZero
  | wire (idx : Fin numWires)
  deriving DecidableEq

/-- A sparse affine integer equation `const + ∑ (i, a) ∈ coeffs, a * b_i = 0`. -/
structure AffineEq (n : ℕ) where
  const : ℤ
  coeffs : List (Fin n × ℤ)

def AffineEq.eval {n : ℕ} (eq : AffineEq n) (b : Fin n → Bool) : ℤ :=
  eq.const + (eq.coeffs.map fun p => if b p.1 then p.2 else 0).sum

def AffineEq.coeffOf {n : ℕ} (eq : AffineEq n) (i : Fin n) : ℤ :=
  ((eq.coeffs.filter fun p => p.1 == i).map Prod.snd).sum

def AffineEq.l1Norm {n : ℕ} (eq : AffineEq n) : ℕ :=
  eq.const.natAbs + (eq.coeffs.map fun p => p.2.natAbs).sum

lemma AffineEq.eval_eq_sum_coeffOf {n : ℕ} (eq : AffineEq n) (b : Fin n → Bool) :
    eq.eval b = eq.const + ∑ i : Fin n, if b i then eq.coeffOf i else 0 := by
  unfold AffineEq.eval AffineEq.coeffOf
  congr 1
  induction eq.coeffs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have hsplit : ∀ i : Fin n,
        (if b i then
          ((if p.1 == i then p :: List.filter (fun q => q.1 == i) ps
            else List.filter (fun q => q.1 == i) ps).map Prod.snd).sum
         else 0) =
        (if p.1 = i then (if b i then p.2 else 0) else 0) +
        (if b i then ((List.filter (fun q => q.1 == i) ps).map Prod.snd).sum else 0) := by
      intro i
      by_cases hpi : p.1 = i
      · subst hpi
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        cases b p.1 <;> simp
      · have hbeq : (p.1 == i) = false := beq_false_of_ne hpi
        simp [hpi, hbeq]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_ite_eq]

lemma AffineEq.abs_coeffOf_le {n : ℕ} (eq : AffineEq n) (i : Fin n) :
    (eq.coeffOf i).natAbs ≤ (eq.coeffs.map fun p => p.2.natAbs).sum := by
  unfold AffineEq.coeffOf
  induction eq.coeffs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      have htri := Int.natAbs_add_le p.2 ((List.filter (fun q => q.1 == i) ps).map Prod.snd).sum
      omega
    · omega

lemma AffineEq.abs_eval_le_l1Norm {n : ℕ} (eq : AffineEq n) (b : Fin n → Bool) :
    (eq.eval b).natAbs ≤ eq.l1Norm := by
  unfold AffineEq.eval AffineEq.l1Norm
  have h1 := Int.natAbs_add_le eq.const (eq.coeffs.map fun p => if b p.1 then p.2 else 0).sum
  have h2 : ∀ l : List (Fin n × ℤ),
      (l.map fun (p : Fin n × ℤ) => if b p.1 then p.2 else 0).sum.natAbs ≤
      (l.map fun (p : Fin n × ℤ) => p.2.natAbs).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have htri := Int.natAbs_add_le (if b p.1 then p.2 else 0)
        (ps.map fun (q : Fin n × ℤ) => if b q.1 then q.2 else 0).sum
      have hp : (if b p.1 then p.2 else 0).natAbs ≤ p.2.natAbs := by
        cases b p.1 <;> simp
      omega
  have := h2 eq.coeffs
  omega

/-- Product of a list of `GaussianRat`s. -/
def GaussianRat.listProd : List GaussianRat → GaussianRat
  | [] => 1
  | g :: gs => g * GaussianRat.listProd gs

lemma GaussianRat.listProd_normSq {gs : List GaussianRat} (h : ∀ g ∈ gs, g.normSq = 1) :
    (GaussianRat.listProd gs).normSq = 1 := by
  induction gs with
  | nil => simp [listProd, normSq]
  | cons g gs ih =>
    simp only [listProd, normSq_mul]
    rw [h g (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), mul_one]

lemma GaussianRat.listProd_toComplex (gs : List GaussianRat) :
    (GaussianRat.listProd gs).toComplex = (gs.map GaussianRat.toComplex).prod := by
  induction gs with
  | nil => simp [listProd, toComplex_one]
  | cons g gs ih => simp [listProd, toComplex_mul, ih]

lemma GaussianRat.listProd_eq_one_of_forall_eq_one {gs : List GaussianRat}
    (h : ∀ g ∈ gs, g = 1) : GaussianRat.listProd gs = 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [listProd, h g (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    ext <;> simp

/-- Base-16 rotation encoding of a list of affine integer equations `eqs`. -/
def affineEqsScale {n : ℕ} (eqs : List (AffineEq n)) : ℕ :=
  1 + (eqs.map AffineEq.l1Norm).sum

def affineEqsDelta {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) : ℚ :=
  1 / (4 * (M : ℚ) * (affineEqsScale eqs : ℚ))

def affineEqsTau0 {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) : GaussianRat :=
  let δ := affineEqsDelta eqs M
  GaussianRat.listProd <|
    eqs.zipIdx.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit eq.const

def affineEqsTau {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) (i : Fin n) : GaussianRat :=
  let δ := affineEqsDelta eqs M
  GaussianRat.listProd <|
    eqs.zipIdx.map fun (eq, h) =>
      (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (eq.coeffOf i)

lemma affineEqsTau0_normSq {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) :
    (affineEqsTau0 eqs M).normSq = 1 := by
  apply GaussianRat.listProd_normSq
  intro g hg
  simp only [List.mem_map] at hg
  rcases hg with ⟨⟨eq, h⟩, _, rfl⟩
  exact GaussianRat.normSq_zpowUnit (GaussianRat.normSq_cayley _) _

lemma affineEqsTau_normSq {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) (i : Fin n) :
    (affineEqsTau eqs M i).normSq = 1 := by
  apply GaussianRat.listProd_normSq
  intro g hg
  simp only [List.mem_map] at hg
  rcases hg with ⟨⟨eq, h⟩, _, rfl⟩
  exact GaussianRat.normSq_zpowUnit (GaussianRat.normSq_cayley _) _

lemma mem_of_mem_zipIdx {α : Type*} {l : List α} {a : α} {k : ℕ}
    (h : (a, k) ∈ l.zipIdx) : a ∈ l := by
  rcases List.mem_iff_getElem.mp h with ⟨i, hi, heq⟩
  simp only [List.length_zipIdx] at hi
  simp only [List.getElem_zipIdx] at heq
  have ha : l[i] = a := congrArg Prod.fst heq
  rw [← ha]
  exact List.getElem_mem hi

lemma list_abs_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    linarith [abs_add_le x xs.sum]

lemma abs_intCast_real (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

lemma list_sum_le_sum {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma list_map_fst_zipIdx {α : Type*} (l : List α) : l.zipIdx.map Prod.fst = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

lemma list_sum_natCast_real (l : List ℕ) : (l.sum : ℝ) = (l.map (Nat.cast : ℕ → ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma affineEqsTau_eq_one_of_zero {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) (i : Fin n)
    (h0 : ∀ eq ∈ eqs, eq.coeffOf i = 0) :
    affineEqsTau eqs M i = 1 := by
  apply GaussianRat.listProd_eq_one_of_forall_eq_one
  intro g hg
  simp only [List.mem_map] at hg
  rcases hg with ⟨⟨eq, h⟩, hmem, rfl⟩
  have hzero : eq.coeffOf i = 0 := h0 eq (mem_of_mem_zipIdx hmem)
  rw [hzero]
  rfl

lemma exp_mul_I_zpow (θ : ℝ) (k : ℤ) :
    Complex.exp (↑θ * Complex.I) ^ k = Complex.exp (↑((k : ℝ) * θ) * Complex.I) := by
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma list_prod_exp_mul_I (xs : List ℝ) :
    (xs.map fun θ => Complex.exp (↑θ * Complex.I)).prod = Complex.exp (↑xs.sum * Complex.I) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← Complex.exp_add]
    congr 1; push_cast; ring

lemma affineEqs_prod_eq_exp {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) (f : AffineEq n → ℤ) :
    let δ := affineEqsDelta eqs M
    (GaussianRat.listProd <|
      eqs.zipIdx.map fun (eq, h) =>
        (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (f eq)).toComplex =
    Complex.exp
      ((((eqs.zipIdx.map fun (eq, h) =>
        (f eq : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum : ℝ) : ℂ) * Complex.I) := by
  intro δ
  rw [GaussianRat.listProd_toComplex, List.map_map]
  have hrew : (List.map (GaussianRat.toComplex ∘ fun x : AffineEq n × ℕ =>
      (GaussianRat.cayley (δ / (16 : ℚ) ^ x.2)).zpowUnit (f x.1)) eqs.zipIdx) =
      (eqs.zipIdx.map fun (eq, h) =>
        (f eq : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).map
        fun (θ : ℝ) => Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨eq, h⟩ _
    simp only [Function.comp_apply]
    rw [GaussianRat.toComplex_zpowUnit (GaussianRat.normSq_cayley _),
      GaussianRat.toComplex_cayley_eq_exp, exp_mul_I_zpow]
  rw [hrew, list_prod_exp_mul_I]

lemma affineEqs_angle_bound_generic {n : ℕ} (eqs : List (AffineEq n)) {M : ℕ} (hM : 4 ≤ M)
    (f : AffineEq n → ℤ)
    (hf : ∀ eq ∈ eqs, (f eq).natAbs ≤ eq.l1Norm) :
    let δ := affineEqsDelta eqs M
    |Complex.arg (GaussianRat.listProd <|
      eqs.zipIdx.map fun (eq, h) =>
        (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (f eq)).toComplex| ≤ 1 / (M : ℝ) := by
  intro δ
  rw [affineEqs_prod_eq_exp]
  set Φ : ℝ := (eqs.zipIdx.map fun (eq, h) =>
    (f eq : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hS_pos : (0 : ℝ) < (affineEqsScale eqs : ℝ) := by
    unfold affineEqsScale; positivity
  have hδ_pos : 0 < (δ : ℝ) := by
    simp only [δ, affineEqsDelta]; push_cast; positivity
  have hΦ_le : |Φ| ≤ 2 * (δ : ℝ) * (affineEqsScale eqs : ℝ) := by
    have htri : |Φ| ≤ (eqs.zipIdx.map fun (eq, h) =>
        |(f eq : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))|).sum := by
      have h := list_abs_sum_le (eqs.zipIdx.map fun (eq, h) =>
        (f eq : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)))
      rwa [List.map_map] at h
    have hterm : (eqs.zipIdx.map fun (eq, h) =>
        |(f eq : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))|).sum ≤
        (eqs.zipIdx.map fun (eq, _h) => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))).sum := by
      apply list_sum_le_sum eqs.zipIdx
      intro ⟨eq, h⟩ hmem
      have heq_mem : eq ∈ eqs := mem_of_mem_zipIdx hmem
      have h1 : |(f eq : ℝ)| ≤ (eq.l1Norm : ℝ) := by
        rw [abs_intCast_real]
        exact_mod_cast hf eq heq_mem
      have h2 : |2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)| ≤ 2 * (δ : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ha := abs_arctan_le ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)
        have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ h := one_le_pow₀ (by norm_num)
        have hq : |((δ / (16 : ℚ) ^ h : ℚ) : ℝ)| ≤ (δ : ℝ) := by
          push_cast
          rw [abs_div, abs_of_pos hδ_pos, abs_of_pos (by positivity)]
          exact div_le_self hδ_pos.le h16
        linarith
      dsimp only
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsum_eq : (eqs.zipIdx.map fun (eq, _h) => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))).sum =
        (eqs.map fun eq => (eq.l1Norm : ℝ)).sum * (2 * (δ : ℝ)) := by
      have hmap : (eqs.zipIdx.map fun (eq, _h) => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))) =
          (eqs.map fun eq => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))) := by
        have hfst : eqs.zipIdx.map Prod.fst = eqs := list_map_fst_zipIdx eqs
        conv_rhs => rw [← hfst]
        rw [List.map_map]
        rfl
      rw [hmap, ← List.sum_map_mul_right]
    have hle_scale : (eqs.map fun eq => (eq.l1Norm : ℝ)).sum ≤ (affineEqsScale eqs : ℝ) := by
      unfold affineEqsScale
      rw [Nat.cast_add, Nat.cast_one, list_sum_natCast_real, List.map_map]
      have : (eqs.map (Nat.cast ∘ AffineEq.l1Norm)).sum = (eqs.map fun eq => (eq.l1Norm : ℝ)).sum := rfl
      linarith
    have hmul : (eqs.map fun eq => (eq.l1Norm : ℝ)).sum * (2 * (δ : ℝ)) ≤
        (affineEqsScale eqs : ℝ) * (2 * (δ : ℝ)) :=
      mul_le_mul_of_nonneg_right hle_scale (by positivity)
    linarith
  have h2δS : 2 * (δ : ℝ) * (affineEqsScale eqs : ℝ) = 1 / (2 * (M : ℝ)) := by
    simp only [δ, affineEqsDelta]
    push_cast
    field_simp [hM_pos.ne', hS_pos.ne']
    ring
  have hΦ_M : |Φ| ≤ 1 / (2 * (M : ℝ)) := by linarith
  have hΦ_pi : |Φ| < Real.pi := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : 1 / (2 * (M : ℝ)) ≤ 1 / 8 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith [Real.two_le_pi]
  rw [abs_arg_exp_mul_I_le hΦ_pi]
  have hhalf : 1 / (2 * (M : ℝ)) ≤ 1 / (M : ℝ) := by
    rw [one_div, one_div]; exact inv_anti₀ hM_pos (by linarith)
  linarith

lemma affineEqsTau0_angle_le {n : ℕ} (eqs : List (AffineEq n)) {M : ℕ} (hM : 4 ≤ M) :
    |Complex.arg (affineEqsTau0 eqs M).toComplex| ≤ 1 / (M : ℝ) := by
  apply affineEqs_angle_bound_generic eqs hM (fun eq => eq.const)
  intro eq _; unfold AffineEq.l1Norm; omega

lemma affineEqsTau_angle_le {n : ℕ} (eqs : List (AffineEq n)) {M : ℕ} (hM : 4 ≤ M) (i : Fin n) :
    |Complex.arg (affineEqsTau eqs M i).toComplex| ≤ 1 / (M : ℝ) := by
  apply affineEqs_angle_bound_generic eqs hM (fun eq => eq.coeffOf i)
  intro eq _
  have := eq.abs_coeffOf_le i
  unfold AffineEq.l1Norm
  omega

/-- Key base-16 separation lemma: if `|r_h| ≤ 3` and `∑ r_h * θ_h = 0` with `θ_h ∈ [t_h, 2 t_h]`
and `t_h = δ / 16^h`, then every `r_h = 0`. -/
lemma base16_separation {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (rs : List ℤ) (θs : List ℝ),
      rs.length = θs.length →
      (∀ r ∈ rs, r.natAbs ≤ 3) →
      (∀ (j : ℕ) (hj : j < θs.length),
        δ / (16 : ℝ) ^ (k + j) ≤ θs[j] ∧ θs[j] ≤ 2 * (δ / (16 : ℝ) ^ (k + j))) →
      (List.zipWith (fun (r : ℤ) (θ : ℝ) => (r : ℝ) * θ) rs θs).sum = 0 →
      ∀ r ∈ rs, r = 0 := by
  intro k rs
  induction rs generalizing k with
  | nil => intro _ _ _ _ _ r hr; cases hr
  | cons r rs ih =>
    intro θs hlen hr_bd hθ_bd hsum
    cases θs with
    | nil => simp at hlen
    | cons θ θs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons] at hsum
      have hθ0 := hθ_bd 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hθ0
      -- Bound the tail sum by (6 / 15) * (δ / 16^k) < δ / 16^k
      have htail : |(List.zipWith (fun (r' : ℤ) (θ' : ℝ) => (r' : ℝ) * θ') rs θs).sum| ≤
          (6 / 15 : ℝ) * (δ / (16 : ℝ) ^ k) := by
        -- Prove a geometric tail bound by induction on length
        have hgeom : ∀ (m : ℕ) (rs' : List ℤ) (θs' : List ℝ),
            rs'.length = θs'.length →
            (∀ r' ∈ rs', r'.natAbs ≤ 3) →
            (∀ (j : ℕ) (hj : j < θs'.length),
              θs'[j] ≤ 2 * (δ / (16 : ℝ) ^ (m + j)) ∧ 0 ≤ θs'[j]) →
            |(List.zipWith (fun (r' : ℤ) (θ' : ℝ) => (r' : ℝ) * θ') rs' θs').sum| ≤
              (6 * 16 / 15 : ℝ) * (δ / (16 : ℝ) ^ m) := by
          intro m rs'
          induction rs' generalizing m with
          | nil =>
            intro θs' _ _ _
            change |(0 : ℝ)| ≤ _
            rw [abs_zero]
            positivity
          | cons r' rs' ih' =>
            intro θs' hlen' hr' hθ'
            cases θs' with
            | nil => simp at hlen'
            | cons θ' θs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen'
              simp only [List.zipWith_cons_cons, List.sum_cons]
              have h0 := hθ' 0 (by simp)
              simp only [List.getElem_cons_zero, Nat.add_zero] at h0
              have hr0 : |(r' : ℝ)| ≤ 3 := by
                rw [abs_intCast_real]
                exact_mod_cast hr' r' (List.mem_cons_self ..)
              have hhead : |(r' : ℝ) * θ'| ≤ 6 * (δ / (16 : ℝ) ^ m) := by
                rw [abs_mul, abs_of_nonneg h0.2]
                nlinarith [h0.1, h0.2]
              have hrest := ih' (m + 1) θs' hlen'
                (fun x hx => hr' x (List.mem_cons_of_mem _ hx))
                (fun j hj => by
                  have := hθ' (j + 1) (by simp; omega)
                  simp only [List.getElem_cons_succ] at this
                  have heq : m + (j + 1) = m + 1 + j := by omega
                  rwa [heq] at this)
              have htri := abs_add_le ((r' : ℝ) * θ')
                (List.zipWith (fun (r' : ℤ) (θ' : ℝ) => (r' : ℝ) * θ') rs' θs').sum
              have hpow : δ / (16 : ℝ) ^ (m + 1) = (δ / (16 : ℝ) ^ m) / 16 := by
                rw [pow_succ]; ring
              rw [hpow] at hrest
              linarith
        have h := hgeom (k + 1) rs θs hlen
          (fun x hx => hr_bd x (List.mem_cons_of_mem _ hx))
          (fun j hj => by
            have h' := hθ_bd (j + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at h'
            have heq : k + (j + 1) = k + 1 + j := by omega
            rw [heq] at h'
            exact ⟨h'.2, le_trans (by positivity) h'.1⟩)
        have hpow : δ / (16 : ℝ) ^ (k + 1) = (δ / (16 : ℝ) ^ k) / 16 := by
          rw [pow_succ]; ring
        rw [hpow] at h
        linarith
      have hr0 : r = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ |(r : ℝ)| := by
          rw [abs_intCast_real]
          exact_mod_cast Int.natAbs_pos.mpr hne
        have hhead_ge : δ / (16 : ℝ) ^ k ≤ |(r : ℝ) * θ| := by
          rw [abs_mul, abs_of_nonneg (le_trans (by positivity) hθ0.1)]
          nlinarith [hθ0.1, show (0 : ℝ) < δ / (16 : ℝ) ^ k by positivity]
        have heq : (r : ℝ) * θ = -(List.zipWith (fun (r' : ℤ) (θ' : ℝ) => (r' : ℝ) * θ') rs θs).sum := by
          linarith
        rw [heq, abs_neg] at hhead_ge
        have hpos : 0 < δ / (16 : ℝ) ^ k := by positivity
        linarith
      subst hr0
      simp only [Int.cast_zero, zero_mul, zero_add] at hsum
      have hrest := ih (k + 1) θs hlen
        (fun x hx => hr_bd x (List.mem_cons_of_mem _ hx))
        (fun j hj => by
          have h' := hθ_bd (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h'
          have heq : k + (j + 1) = k + 1 + j := by omega
          rwa [heq] at h')
        hsum
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · rfl
      · exact hrest x hmem

/-- Main product-equals-1 equivalence for any bounded-residual affine system. -/
theorem affineEqs_prod_eq_one_iff {n : ℕ} (eqs : List (AffineEq n)) {M : ℕ} (hM : 4 ≤ M)
    (hres : ∀ eq ∈ eqs, ∀ b : Fin n → Bool, (eq.eval b).natAbs ≤ 3)
    (b : Fin n → Bool) :
    (affineEqsTau0 eqs M).toComplex *
        (∏ i : Fin n, if b i then (affineEqsTau eqs M i).toComplex else 1) = 1 ↔
      ∀ eq ∈ eqs, eq.eval b = 0 := by
  set δ := affineEqsDelta eqs M
  -- Rewrite LHS as exp (Φ * I) where Φ = ∑ h, eval(eq_h, b) * θ_h
  have hprod_eq :
      (affineEqsTau0 eqs M).toComplex *
        (∏ i : Fin n, if b i then (affineEqsTau eqs M i).toComplex else 1) =
      Complex.exp
        ((((eqs.zipIdx.map fun (eq, h) =>
          (eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum : ℝ) : ℂ) * Complex.I) := by
    have h0 := affineEqs_prod_eq_exp eqs M (fun eq => eq.const)
    have hi : ∀ i : Fin n,
        (if b i then (affineEqsTau eqs M i).toComplex else 1) =
        Complex.exp
          ((((eqs.zipIdx.map fun (eq, h) =>
            (if b i then (eq.coeffOf i : ℝ) else 0) *
              (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum : ℝ) : ℂ) * Complex.I) := by
      intro i
      cases hbi : b i
      · simp
      · simp only [↓reduceIte]
        exact affineEqs_prod_eq_exp eqs M (fun eq => eq.coeffOf i)
    rw [show (affineEqsTau0 eqs M).toComplex = _ from h0]
    simp_rw [hi]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hreal :
        (eqs.zipIdx.map fun (eq, h) =>
          (eq.const : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum +
        ∑ i : Fin n,
          (eqs.zipIdx.map fun (eq, h) =>
            (if b i then (eq.coeffOf i : ℝ) else 0) *
              (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum =
        (eqs.zipIdx.map fun (eq, h) =>
          (eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum := by
      have hcomm : ∀ (l : List (AffineEq n × ℕ)),
          (l.map fun (eq, h) => (eq.const : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum +
          ∑ i : Fin n, (l.map fun (eq, h) =>
            (if b i then (eq.coeffOf i : ℝ) else 0) *
              (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum =
          (l.map fun (eq, h) =>
            (eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rcases x with ⟨eq, h⟩
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [← ih]
          have heval : (eq.eval b : ℝ) =
              (eq.const : ℝ) + ∑ i : Fin n, if b i then (eq.coeffOf i : ℝ) else 0 := by
            rw [eq.eval_eq_sum_coeffOf b]
            push_cast
            rfl
          rw [heval, add_mul, Finset.sum_mul]
          ring
      exact hcomm eqs.zipIdx
    rw [← Finset.sum_mul, ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    congr 1
    exact_mod_cast hreal
  rw [hprod_eq]
  set Φ : ℝ := (eqs.zipIdx.map fun (eq, h) =>
    (eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))).sum
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hS_pos : (0 : ℝ) < (affineEqsScale eqs : ℝ) := by unfold affineEqsScale; positivity
  have hδ_pos : 0 < (δ : ℝ) := by simp only [δ, affineEqsDelta]; push_cast; positivity
  have hδ_le_one : (δ : ℝ) ≤ 1 := by
    simp only [δ, affineEqsDelta]
    push_cast
    rw [div_le_one (by positivity)]
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS1 : (1 : ℝ) ≤ (affineEqsScale eqs : ℝ) := by
      exact_mod_cast (by unfold affineEqsScale; omega : 1 ≤ affineEqsScale eqs)
    nlinarith
  have hΦ_lt_2pi : |Φ| < 2 * Real.pi := by
    have htri : |Φ| ≤ (eqs.zipIdx.map fun (eq, h) =>
        |(eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))|).sum := by
      have h := list_abs_sum_le (eqs.zipIdx.map fun (eq, h) =>
        (eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)))
      rwa [List.map_map] at h
    have hterm : (eqs.zipIdx.map fun (eq, h) =>
        |(eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ))|).sum ≤
        (eqs.zipIdx.map fun (eq, _h) => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))).sum := by
      apply list_sum_le_sum eqs.zipIdx
      intro ⟨eq, h⟩ _
      have h1 : |(eq.eval b : ℝ)| ≤ (eq.l1Norm : ℝ) := by
        rw [abs_intCast_real]
        exact_mod_cast eq.abs_eval_le_l1Norm b
      have h2 : |2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)| ≤ 2 * (δ : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ha := abs_arctan_le ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)
        have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ h := one_le_pow₀ (by norm_num)
        have hq : |((δ / (16 : ℚ) ^ h : ℚ) : ℝ)| ≤ (δ : ℝ) := by
          push_cast; rw [abs_div, abs_of_pos hδ_pos, abs_of_pos (by positivity)]
          exact div_le_self hδ_pos.le h16
        linarith
      dsimp only
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsum_eq : (eqs.zipIdx.map fun (eq, _h) => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))).sum =
        (eqs.map fun eq => (eq.l1Norm : ℝ)).sum * (2 * (δ : ℝ)) := by
      have hmap : (eqs.zipIdx.map fun (eq, _h) => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))) =
          (eqs.map fun eq => (eq.l1Norm : ℝ) * (2 * (δ : ℝ))) := by
        have hfst : eqs.zipIdx.map Prod.fst = eqs := list_map_fst_zipIdx eqs
        conv_rhs => rw [← hfst]
        rw [List.map_map]; rfl
      rw [hmap, ← List.sum_map_mul_right]
    have hle_scale : (eqs.map fun eq => (eq.l1Norm : ℝ)).sum ≤ (affineEqsScale eqs : ℝ) := by
      unfold affineEqsScale
      rw [Nat.cast_add, Nat.cast_one, list_sum_natCast_real, List.map_map]
      have : (eqs.map (Nat.cast ∘ AffineEq.l1Norm)).sum = (eqs.map fun eq => (eq.l1Norm : ℝ)).sum := rfl
      linarith
    have h2δS : 2 * (δ : ℝ) * (affineEqsScale eqs : ℝ) = 1 / (2 * (M : ℝ)) := by
      simp only [δ, affineEqsDelta]; push_cast; field_simp [hM_pos.ne', hS_pos.ne']; ring
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : 1 / (2 * (M : ℝ)) ≤ 1 / 8 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hmul : (eqs.map fun eq => (eq.l1Norm : ℝ)).sum * (2 * (δ : ℝ)) ≤
        (affineEqsScale eqs : ℝ) * (2 * (δ : ℝ)) :=
      mul_le_mul_of_nonneg_right hle_scale (by positivity)
    linarith [Real.two_le_pi]
  constructor
  · intro hexp
    rw [Complex.exp_eq_one_iff] at hexp
    rcases hexp with ⟨k, hk⟩
    have hΦ0 : Φ = 0 := by
      have hk_real : Φ = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, zero_mul, add_zero,
          sub_zero] at him
        linarith
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [abs_intCast_real]
          exact_mod_cast Int.natAbs_pos.mpr hne
        have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
        have hge : 2 * Real.pi ≤ |Φ| := by
          rw [hk_real, abs_mul, abs_of_pos h2pi_pos]
          nlinarith [Real.two_le_pi]
        linarith
      subst hk0; simp [hk_real]
    -- Apply base-16 separation
    set rs : List ℤ := eqs.map (fun eq => eq.eval b)
    set θs : List ℝ := (List.range eqs.length).map fun h =>
      2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)
    have hzip : List.zipWith (fun (r : ℤ) (θ : ℝ) => (r : ℝ) * θ) rs θs =
        eqs.zipIdx.map fun (eq, h) =>
          (eq.eval b : ℝ) * (2 * Real.arctan ((δ / (16 : ℚ) ^ h : ℚ) : ℝ)) := by
      apply List.ext_getElem
      · simp only [List.length_zipWith, List.length_map, List.length_range, List.length_zipIdx,
          rs, θs, min_self]
      · intro i hi1 hi2
        simp [rs, θs]
    have hall := base16_separation hδ_pos 0 rs θs (by simp [rs, θs])
      (fun r hr => by
        simp only [rs, List.mem_map] at hr
        rcases hr with ⟨eq, heq, rfl⟩
        exact hres eq heq b)
      (fun j hj => by
        simp only [θs, List.length_map, List.length_range] at hj
        simp only [θs, List.getElem_map, List.getElem_range, zero_add]
        have hcast : ((δ / (16 : ℚ) ^ j : ℚ) : ℝ) = (δ : ℝ) / (16 : ℝ) ^ j := by push_cast; rfl
        rw [hcast]
        have hnn : 0 ≤ (δ : ℝ) / (16 : ℝ) ^ j := by positivity
        have hle1 : (δ : ℝ) / (16 : ℝ) ^ j ≤ 1 := by
          have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          exact le_trans (div_le_self hδ_pos.le h16) hδ_le_one
        constructor
        · linarith [half_le_arctan_of_mem_Icc hnn hle1]
        · have ha := abs_arctan_le ((δ : ℝ) / (16 : ℝ) ^ j)
          rw [abs_of_nonneg hnn] at ha
          have ha_nn : 0 ≤ Real.arctan ((δ : ℝ) / (16 : ℝ) ^ j) := by
            rw [← Real.arctan_zero]; exact Real.arctan_mono hnn
          rw [abs_of_nonneg ha_nn] at ha
          linarith)
      (by rw [hzip]; exact hΦ0)
    intro eq heq
    exact hall (eq.eval b) (List.mem_map.mpr ⟨eq, heq, rfl⟩)
  · intro hall
    have hΦ0 : Φ = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨⟨eq, h⟩, hmem, rfl⟩
      rw [hall eq (mem_of_mem_zipIdx hmem)]
      simp
    simp [hΦ0]

/-! ### Step 1 of Lemma 4.7: Affine equations for a Boolean circuit -/

/-- Auxiliary bit count for Lemma 4.7: one wire bit per circuit wire + one check bit per gate. -/
def circuitCodeAuxCount (C : BoolCircuit) : ℕ :=
  (C.numInputs + C.numGates) + C.numGates

/-- Combine auxiliary bits `b_aux` and original bits `b_orig`. -/
def combineBits {n_aux n₀ : ℕ} (b_aux : Fin n_aux → Bool) (b_orig : Fin n₀ → Bool) :
    Fin (n_aux + n₀) → Bool :=
  fun i => if h : i.1 < n_aux then b_aux ⟨i.1, h⟩ else b_orig ⟨i.1 - n_aux, by omega⟩

/-- Affine integer equations encoding `C`, `accWire`, and `assign` (Step 1 of Lemma 4.7). -/
def circuitAffineEqs (C : BoolCircuit) (accWire : Fin (C.numInputs + C.numGates))
    {n₀ : ℕ} (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates)) :
    List (AffineEq (circuitCodeAuxCount C + n₀)) :=
  let numWires := C.numInputs + C.numGates
  let n_aux := circuitCodeAuxCount C
  let n := n_aux + n₀
  let gateEqs : List (AffineEq n) :=
    (List.finRange C.numGates).map fun k =>
      let wOut : Fin n := ⟨C.numInputs + k.1, by simp [n, n_aux, circuitCodeAuxCount]; omega⟩
      let wChk : Fin n := ⟨numWires + k.1, by simp [n, n_aux, circuitCodeAuxCount, numWires]; omega⟩
      match C.gates k with
      | .const c => ⟨-(if c then 1 else 0), [(wOut, 1)]⟩
      | .not src =>
          let wSrc : Fin n := ⟨src.1, by simp [n, n_aux, circuitCodeAuxCount]; omega⟩
          ⟨-1, [(wSrc, 1), (wOut, 1)]⟩
      | .and s₁ s₂ =>
          let w1 : Fin n := ⟨s₁.1, by simp [n, n_aux, circuitCodeAuxCount]; omega⟩
          let w2 : Fin n := ⟨s₂.1, by simp [n, n_aux, circuitCodeAuxCount]; omega⟩
          ⟨0, [(w1, 1), (w2, 1), (wOut, -2), (wChk, -1)]⟩
  let accEq : AffineEq n :=
    ⟨-1, [(⟨accWire.1, by simp [n, n_aux, circuitCodeAuxCount]; omega⟩, 1)]⟩
  let assignEqs : List (AffineEq n) :=
    (List.finRange n₀).flatMap fun i =>
      let wOrig : Fin n := ⟨n_aux + i.1, by omega⟩
      match assign i with
      | .unassigned => []
      | .fixedZero => [⟨0, [(wOrig, 1)]⟩]
      | .wire idx =>
          let wIdx : Fin n := ⟨idx.1, by simp [n, n_aux, circuitCodeAuxCount]; omega⟩
          [⟨0, [(wOrig, 1), (wIdx, -1)]⟩]
  gateEqs ++ [accEq] ++ assignEqs

lemma circuitAffineEqs_residual_le_three (C : BoolCircuit)
    (accWire : Fin (C.numInputs + C.numGates)) {n₀ : ℕ}
    (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates)) :
    ∀ eq ∈ circuitAffineEqs C accWire assign, ∀ b, (eq.eval b).natAbs ≤ 3 := by
  intro eq heq b
  unfold circuitAffineEqs at heq
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at heq
  rcases heq with (⟨k, rfl⟩ | rfl) | ⟨i, hi⟩
  · cases h : C.gates k with
    | const c =>
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases c <;> cases b _ <;> decide
    | not src =>
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases b _ <;> cases b _ <;> decide
    | and s₁ s₂ =>
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases b _ <;> cases b _ <;> cases b _ <;> cases b _ <;> decide
  · simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases b _ <;> decide
  · cases ha : assign i with
    | unassigned => simp [ha] at hi
    | fixedZero =>
      simp only [ha, List.mem_singleton] at hi
      subst hi
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases b _ <;> decide
    | wire idx =>
      simp only [ha, List.mem_singleton] at hi
      subst hi
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases b _ <;> cases b _ <;> decide

lemma circuitAffineEqs_unassigned_coeffOf_zero (C : BoolCircuit)
    (accWire : Fin (C.numInputs + C.numGates)) {n₀ : ℕ}
    (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates))
    (i : Fin n₀) (hi : assign i = .unassigned) :
    ∀ eq ∈ circuitAffineEqs C accWire assign,
      eq.coeffOf ⟨circuitCodeAuxCount C + i.1, by omega⟩ = 0 := by
  intro eq heq
  unfold circuitAffineEqs at heq
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at heq
  have hlt_ne : ∀ (x : ℕ) (hx : x < circuitCodeAuxCount C + n₀),
      x < circuitCodeAuxCount C →
      (⟨x, hx⟩ : Fin (circuitCodeAuxCount C + n₀)) ≠ ⟨circuitCodeAuxCount C + i.1, by omega⟩ := by
    intro x hx hlt heq'
    have := congrArg Fin.val heq'
    dsimp at this; omega
  rcases heq with (⟨k, rfl⟩ | rfl) | ⟨j, hj⟩
  · cases h : C.gates k with
    | const c =>
      unfold AffineEq.coeffOf
      have hne := hlt_ne (C.numInputs + k.1) (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      simp [beq_false_of_ne hne]
    | not src =>
      unfold AffineEq.coeffOf
      have hne1 := hlt_ne src.1 (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      have hne2 := hlt_ne (C.numInputs + k.1) (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
    | and s₁ s₂ =>
      unfold AffineEq.coeffOf
      have hne1 := hlt_ne s₁.1 (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      have hne2 := hlt_ne s₂.1 (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      have hne3 := hlt_ne (C.numInputs + k.1) (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      have hne4 := hlt_ne (C.numInputs + C.numGates + k.1) (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount])
      simp [beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3, beq_false_of_ne hne4]
  · unfold AffineEq.coeffOf
    have hne := hlt_ne accWire.1 (by simp [circuitCodeAuxCount]; omega)
      (by simp [circuitCodeAuxCount]; omega)
    simp [beq_false_of_ne hne]
  · cases ha : assign j with
    | unassigned => simp [ha] at hj
    | fixedZero =>
      simp only [ha, List.mem_singleton] at hj
      subst hj
      have hji : j ≠ i := fun h => by rw [h, hi] at ha; cases ha
      have hne : (⟨circuitCodeAuxCount C + j.1, by omega⟩ : Fin (circuitCodeAuxCount C + n₀)) ≠
          ⟨circuitCodeAuxCount C + i.1, by omega⟩ := by
        intro heq'; apply hji; ext; have := congrArg Fin.val heq'; dsimp at this; omega
      unfold AffineEq.coeffOf
      simp [beq_false_of_ne hne]
    | wire idx =>
      simp only [ha, List.mem_singleton] at hj
      subst hj
      have hji : j ≠ i := fun h => by rw [h, hi] at ha; cases ha
      have hne1 : (⟨circuitCodeAuxCount C + j.1, by omega⟩ : Fin (circuitCodeAuxCount C + n₀)) ≠
          ⟨circuitCodeAuxCount C + i.1, by omega⟩ := by
        intro heq'; apply hji; ext; have := congrArg Fin.val heq'; dsimp at this; omega
      have hne2 := hlt_ne idx.1 (by simp [circuitCodeAuxCount]; omega)
        (by simp [circuitCodeAuxCount]; omega)
      unfold AffineEq.coeffOf
      simp [beq_false_of_ne hne1, beq_false_of_ne hne2]

/-- Correctness of Step 1: common zeros of `circuitAffineEqs` characterize accepting evaluations. -/
lemma circuitAffineEqs_zero_iff (C : BoolCircuit)
    (accWire : Fin (C.numInputs + C.numGates)) {n₀ : ℕ}
    (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates))
    (b_orig : Fin n₀ → Bool) :
    (∃ b_aux : Fin (circuitCodeAuxCount C) → Bool,
      ∀ eq ∈ circuitAffineEqs C accWire assign, eq.eval (combineBits b_aux b_orig) = 0) ↔
    (∀ i : Fin n₀, assign i = .fixedZero → b_orig i = false) ∧
    (∃ w : Fin C.numInputs → Bool,
      C.evalWire w accWire.1 accWire.2 = true ∧
      ∀ (i : Fin n₀) (idx : Fin (C.numInputs + C.numGates)),
        assign i = .wire idx → b_orig i = C.evalWire w idx.1 idx.2) := by
  constructor
  · rintro ⟨b_aux, hall⟩
    set b := combineBits b_aux b_orig
    let w : Fin C.numInputs → Bool := fun j => b ⟨j.1, by simp [circuitCodeAuxCount]; omega⟩
    -- Prove by strong induction on wire index that b agrees with C.evalWire w
    have hwire : ∀ (idx : ℕ) (hidx : idx < C.numInputs + C.numGates),
        b ⟨idx, by simp [circuitCodeAuxCount]; omega⟩ = C.evalWire w idx hidx := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | h idx ih =>
        intro hidx
        rw [BoolCircuit.evalWire]
        split_ifs with hlt
        · rfl
        · set k : Fin C.numGates := ⟨idx - C.numInputs, by omega⟩
          have hk_eq : C.numInputs + k.1 = idx := by simp [k]; omega
          have heq_mem :
              (let wOut : Fin (circuitCodeAuxCount C + n₀) :=
                  ⟨C.numInputs + k.1, by simp [circuitCodeAuxCount]; omega⟩
               let wChk : Fin (circuitCodeAuxCount C + n₀) :=
                  ⟨C.numInputs + C.numGates + k.1, by simp [circuitCodeAuxCount]; omega⟩
               match C.gates k with
               | .const c => ⟨-(if c then 1 else 0), [(wOut, 1)]⟩
               | .not src =>
                   let wSrc : Fin (circuitCodeAuxCount C + n₀) :=
                      ⟨src.1, by simp [circuitCodeAuxCount]; omega⟩
                   ⟨-1, [(wSrc, 1), (wOut, 1)]⟩
               | .and s₁ s₂ =>
                   let w1 : Fin (circuitCodeAuxCount C + n₀) :=
                      ⟨s₁.1, by simp [circuitCodeAuxCount]; omega⟩
                   let w2 : Fin (circuitCodeAuxCount C + n₀) :=
                      ⟨s₂.1, by simp [circuitCodeAuxCount]; omega⟩
                   ⟨0, [(w1, 1), (w2, 1), (wOut, -2), (wChk, -1)]⟩) ∈
              circuitAffineEqs C accWire assign := by
            unfold circuitAffineEqs
            apply List.mem_append_left
            apply List.mem_append_left
            exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
          have h0 := hall _ heq_mem
          have hidx_fin : (⟨C.numInputs + k.1, by simp [circuitCodeAuxCount]; omega⟩ :
              Fin (circuitCodeAuxCount C + n₀)) = ⟨idx, by simp [circuitCodeAuxCount]; omega⟩ := by
            ext; exact hk_eq
          cases hgate : C.gates k with
          | const c =>
            simp only [hgate, AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, hidx_fin] at h0
            dsimp only
            rw [hgate]
            cases c <;> cases hb : b ⟨idx, _⟩ <;> simp [hb] at h0 ⊢
          | not src =>
            simp only [hgate, AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, hidx_fin] at h0
            have hsrc := ih src.1 (by omega) (by omega)
            dsimp only
            rw [hgate]
            dsimp only
            rw [← hsrc]
            cases hb1 : b ⟨src.1, _⟩ <;> cases hb2 : b ⟨idx, _⟩ <;> simp [hb1, hb2] at h0 ⊢
          | and s₁ s₂ =>
            simp only [hgate, AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, hidx_fin] at h0
            have hs1 := ih s₁.1 (by omega) (by omega)
            have hs2 := ih s₂.1 (by omega) (by omega)
            dsimp only
            rw [hgate]
            dsimp only
            rw [← hs1, ← hs2]
            cases hb1 : b ⟨s₁.1, by simp [circuitCodeAuxCount]; omega⟩ <;>
              cases hb2 : b ⟨s₂.1, by simp [circuitCodeAuxCount]; omega⟩ <;>
              cases hb3 : b ⟨idx, by simp [circuitCodeAuxCount]; omega⟩ <;>
              cases hb4 : b ⟨C.numInputs + C.numGates + k.1, by simp [circuitCodeAuxCount]; omega⟩ <;>
              simp [hb1, hb2, hb3, hb4] at h0 ⊢
    -- Acceptance equation
    have hacc : C.evalWire w accWire.1 accWire.2 = true := by
      have hmem : (⟨-1, [(⟨accWire.1, by simp [circuitCodeAuxCount]; omega⟩, 1)]⟩ :
          AffineEq (circuitCodeAuxCount C + n₀)) ∈ circuitAffineEqs C accWire assign := by
        unfold circuitAffineEqs
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_singleton_self _
      have h0 := hall _ hmem
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at h0
      rw [← hwire accWire.1 accWire.2]
      cases hb : b ⟨accWire.1, _⟩ <;> simp [hb] at h0 ⊢
    -- Assignment equations
    have hcomb_orig : ∀ i : Fin n₀, b ⟨circuitCodeAuxCount C + i.1, by omega⟩ = b_orig i := by
      intro i
      simp only [b, combineBits]
      have hnot : ¬ (circuitCodeAuxCount C + i.1 < circuitCodeAuxCount C) := by omega
      simp [hnot]
    refine ⟨?_, w, hacc, ?_⟩
    · intro i hi
      have hmem : (⟨0, [(⟨circuitCodeAuxCount C + i.1, by omega⟩, 1)]⟩ :
          AffineEq (circuitCodeAuxCount C + n₀)) ∈ circuitAffineEqs C accWire assign := by
        unfold circuitAffineEqs
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨i, List.mem_finRange i, ?_⟩
        simp [hi]
      have h0 := hall _ hmem
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, zero_add, hcomb_orig] at h0
      cases hb : b_orig i <;> simp [hb] at h0 ⊢
    · intro i idx hi
      have hmem : (⟨0, [(⟨circuitCodeAuxCount C + i.1, by omega⟩, 1),
          (⟨idx.1, by simp [circuitCodeAuxCount]; omega⟩, -1)]⟩ :
          AffineEq (circuitCodeAuxCount C + n₀)) ∈ circuitAffineEqs C accWire assign := by
        unfold circuitAffineEqs
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨i, List.mem_finRange i, ?_⟩
        simp [hi]
      have h0 := hall _ hmem
      simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, zero_add, hcomb_orig] at h0
      rw [← hwire idx.1 idx.2]
      cases hb1 : b_orig i <;> cases hb2 : b ⟨idx.1, _⟩ <;> simp [hb1, hb2] at h0 ⊢
  · rintro ⟨hzero, w, hacc, hassign⟩
    -- Construct b_aux from C.evalWire w and AND check bits
    let b_aux : Fin (circuitCodeAuxCount C) → Bool := fun j =>
      if h1 : j.1 < C.numInputs + C.numGates then
        C.evalWire w j.1 h1
      else
        let k : Fin C.numGates := ⟨j.1 - (C.numInputs + C.numGates), by
          simp [circuitCodeAuxCount] at *; omega⟩
        match C.gates k with
        | .and s₁ s₂ => xor (C.evalWire w s₁.1 (by omega)) (C.evalWire w s₂.1 (by omega))
        | _ => false
    refine ⟨b_aux, ?_⟩
    set b := combineBits b_aux b_orig
    have hb_wire : ∀ (idx : ℕ) (hidx : idx < C.numInputs + C.numGates),
        b ⟨idx, by simp [circuitCodeAuxCount]; omega⟩ = C.evalWire w idx hidx := by
      intro idx hidx
      have hlt : idx < circuitCodeAuxCount C := by simp [circuitCodeAuxCount]; omega
      simp [b, combineBits, b_aux, hlt, hidx]
    have hb_chk : ∀ (k : Fin C.numGates),
        b ⟨C.numInputs + C.numGates + k.1, by simp [circuitCodeAuxCount]; omega⟩ =
        match C.gates k with
        | .and s₁ s₂ => xor (C.evalWire w s₁.1 (by omega)) (C.evalWire w s₂.1 (by omega))
        | _ => false := by
      intro k
      have hlt : C.numInputs + C.numGates + k.1 < circuitCodeAuxCount C := by
        simp [circuitCodeAuxCount]
      have hnot : ¬ (C.numInputs + C.numGates + k.1 < C.numInputs + C.numGates) := by omega
      simp only [b, combineBits, hlt, ↓reduceDIte, b_aux, hnot]
      let f : Fin C.numGates → Bool := fun k' =>
        match C.gates k' with
        | .and s₁ s₂ => xor (C.evalWire w s₁.1 (by omega)) (C.evalWire w s₂.1 (by omega))
        | _ => false
      exact congrArg f (by ext; simp)
    have hb_orig : ∀ i : Fin n₀, b ⟨circuitCodeAuxCount C + i.1, by omega⟩ = b_orig i := by
      intro i
      have hnot : ¬ (circuitCodeAuxCount C + i.1 < circuitCodeAuxCount C) := by omega
      simp [b, combineBits, hnot]
    intro eq heq
    unfold circuitAffineEqs at heq
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at heq
    rcases heq with (⟨k, rfl⟩ | rfl) | ⟨i, hi⟩
    · have hout : C.evalWire w (C.numInputs + k.1) (by omega) =
          match C.gates k with
          | .const c => c
          | .not src => !(C.evalWire w src.1 (by omega))
          | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega)) := by
        rw [BoolCircuit.evalWire]
        have hnot : ¬ (C.numInputs + k.1 < C.numInputs) := by omega
        simp only [hnot, ↓reduceDIte]
        let f : Fin C.numGates → Bool := fun k' =>
          match C.gates k' with
          | .const c => c
          | .not src => !(C.evalWire w src.1 (by omega))
          | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega))
        exact congrArg f (by ext; simp)
      cases hgate : C.gates k with
      | const c =>
        simp only [hgate] at hout
        simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hb_wire (C.numInputs + k.1) (by omega), hout]
        cases c <;> rfl
      | not src =>
        simp only [hgate] at hout
        simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hb_wire src.1 (by omega), hb_wire (C.numInputs + k.1) (by omega), hout]
        cases C.evalWire w src.1 (by omega) <;> rfl
      | and s₁ s₂ =>
        simp only [hgate] at hout
        have hchk := hb_chk k
        simp only [hgate] at hchk
        simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hb_wire s₁.1 (by omega), hb_wire s₂.1 (by omega),
          hb_wire (C.numInputs + k.1) (by omega), hout, hchk]
        cases C.evalWire w s₁.1 (by omega) <;> cases C.evalWire w s₂.1 (by omega) <;> rfl
    · simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hb_wire accWire.1 accWire.2, hacc]
      norm_num
    · cases ha : assign i with
      | unassigned => simp [ha] at hi
      | fixedZero =>
        simp only [ha, List.mem_singleton] at hi
        subst hi
        simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, hb_orig, hzero i ha]
        rfl
      | wire idx =>
        simp only [ha, List.mem_singleton] at hi
        subst hi
        simp only [AffineEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, hb_orig, hassign i idx ha]
        rw [hb_wire idx.1 idx.2]
        cases C.evalWire w idx.1 idx.2 <;> rfl

/-- Lemma 4.7 (Base-16 rotation code for a Boolean circuit). -/
theorem rotation_code_circuit (C : BoolCircuit) (accWire : Fin (C.numInputs + C.numGates))
    {n₀ : ℕ} (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates))
    {M : ℕ} (hM : 4 ≤ M) :
    let n_aux := circuitCodeAuxCount C
    let eqs := circuitAffineEqs C accWire assign
    let tau0 := affineEqsTau0 eqs M
    let tau := affineEqsTau eqs M
    tau0.normSq = 1 ∧
    (∀ i, (tau i).normSq = 1) ∧
    |Complex.arg tau0.toComplex| ≤ 1 / (M : ℝ) ∧
    (∀ i, |Complex.arg (tau i).toComplex| ≤ 1 / (M : ℝ)) ∧
    (∀ i : Fin n₀, assign i = .unassigned → tau ⟨n_aux + i.1, by omega⟩ = 1) ∧
    (∀ b_orig : Fin n₀ → Bool,
      (∃ b_aux : Fin n_aux → Bool,
        tau0.toComplex *
          (∏ i : Fin (n_aux + n₀), if combineBits b_aux b_orig i then (tau i).toComplex else 1) = 1) ↔
      (∀ i : Fin n₀, assign i = .fixedZero → b_orig i = false) ∧
      (∃ w : Fin C.numInputs → Bool,
        C.evalWire w accWire.1 accWire.2 = true ∧
        ∀ (i : Fin n₀) (idx : Fin (C.numInputs + C.numGates)),
          assign i = .wire idx → b_orig i = C.evalWire w idx.1 idx.2)) := by
  refine ⟨affineEqsTau0_normSq _ _, affineEqsTau_normSq _ _,
    affineEqsTau0_angle_le _ hM, affineEqsTau_angle_le _ hM, ?_, ?_⟩
  · intro i hi
    exact affineEqsTau_eq_one_of_zero _ M _ (circuitAffineEqs_unassigned_coeffOf_zero C accWire assign i hi)
  · intro b_orig
    constructor
    · rintro ⟨b_aux, hprod⟩
      rw [affineEqs_prod_eq_one_iff _ hM (circuitAffineEqs_residual_le_three C accWire assign)] at hprod
      exact (circuitAffineEqs_zero_iff C accWire assign b_orig).mp ⟨b_aux, hprod⟩
    · intro h
      rcases (circuitAffineEqs_zero_iff C accWire assign b_orig).mpr h with ⟨b_aux, hall⟩
      refine ⟨b_aux, ?_⟩
      rw [affineEqs_prod_eq_one_iff _ hM (circuitAffineEqs_residual_le_three C accWire assign)]
      exact hall

/-! ## Section 5: Lemma 4.8 — Compilation from `WeakRowSystem` to `PairedDataSetting` -/

/-! ### 5A: Self-contained `BoolCircuit` extension builder for modular arithmetic mod `2^L` -/

/-- Number of wires in a Boolean circuit. -/
abbrev BoolCircuit.numWires (C : BoolCircuit) : ℕ := C.numInputs + C.numGates

/-- Append one gate to a `BoolCircuit`. -/
def BoolCircuit.addGate (C : BoolCircuit) (g : Gate C.numInputs C.numGates) : BoolCircuit where
  numInputs := C.numInputs
  numGates := C.numGates + 1
  gates := fun k =>
    if h : k.1 < C.numGates then C.gates ⟨k.1, h⟩
    else
      have heq : C.numGates = k.1 := by omega
      cast (congrArg (Gate C.numInputs) heq) g

lemma BoolCircuit.addGate_numInputs (C : BoolCircuit) (g : Gate C.numInputs C.numGates) :
    (C.addGate g).numInputs = C.numInputs := rfl

lemma BoolCircuit.addGate_numGates (C : BoolCircuit) (g : Gate C.numInputs C.numGates) :
    (C.addGate g).numGates = C.numGates + 1 := rfl

lemma BoolCircuit.evalWire_addGate_lt (C : BoolCircuit) (g : Gate C.numInputs C.numGates)
    (w : Fin C.numInputs → Bool) :
    ∀ (idx : ℕ) (hidx : idx < C.numInputs + C.numGates),
      (C.addGate g).evalWire w idx (by simp [addGate]; omega) =
        C.evalWire w idx hidx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx
    rw [BoolCircuit.evalWire, BoolCircuit.evalWire]
    simp only [addGate_numInputs]
    split_ifs with hlt
    · rfl
    · have hklt : idx - C.numInputs < C.numGates := by omega
      have hgate : (C.addGate g).gates ⟨idx - C.numInputs, by simp [addGate]; omega⟩ =
          C.gates ⟨idx - C.numInputs, hklt⟩ := by
        simp [addGate, hklt]
      rw [hgate]
      generalize hg : C.gates ⟨idx - C.numInputs, hklt⟩ = gk
      cases gk with
      | const b => rfl
      | not src =>
        dsimp only
        have hsrc_lt : src.1 < idx := by have := src.2; dsimp at this; omega
        rw [ih src.1 hsrc_lt (by omega)]
      | and s₁ s₂ =>
        dsimp only
        have hs1_lt : s₁.1 < idx := by have := s₁.2; dsimp at this; omega
        have hs2_lt : s₂.1 < idx := by have := s₂.2; dsimp at this; omega
        rw [ih s₁.1 hs1_lt (by omega), ih s₂.1 hs2_lt (by omega)]

lemma BoolCircuit.evalWire_gate (C : BoolCircuit) (w : Fin C.numInputs → Bool)
    (k : Fin C.numGates) :
    C.evalWire w (C.numInputs + k.1) (by omega) =
      match C.gates k with
      | .const b => b
      | .not src => !(C.evalWire w src.1 (by omega))
      | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega)) := by
  rw [BoolCircuit.evalWire]
  have hnot : ¬ (C.numInputs + k.1 < C.numInputs) := by omega
  simp only [hnot, ↓reduceDIte]
  let f : Fin C.numGates → Bool := fun k' =>
    match C.gates k' with
    | .const b => b
    | .not src => !(C.evalWire w src.1 (by omega))
    | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega))
  exact congrArg f (by ext; simp)

lemma BoolCircuit.evalWire_addGate_last (C : BoolCircuit) (g : Gate C.numInputs C.numGates)
    (w : Fin C.numInputs → Bool) :
    (C.addGate g).evalWire w (C.numInputs + C.numGates) (by simp [addGate]) =
      match g with
      | .const b => b
      | .not src => !(C.evalWire w src.1 src.2)
      | .and s₁ s₂ =>
          (C.evalWire w s₁.1 s₁.2) && (C.evalWire w s₂.1 s₂.2) := by
  have h1 := (C.addGate g).evalWire_gate w ⟨C.numGates, by simp [addGate]⟩
  have hgate : (C.addGate g).gates ⟨C.numGates, by simp [addGate]⟩ = g := by
    simp [addGate]
  simp only [addGate_numInputs] at h1
  rw [hgate] at h1
  rw [h1]
  have hlt := C.evalWire_addGate_lt g w
  cases g with
  | const b => rfl
  | not src => dsimp only; rw [hlt src.1 src.2]
  | and s₁ s₂ => dsimp only; rw [hlt s₁.1 s₁.2, hlt s₂.1 s₂.2]

/-- A circuit `C'` extends `C` if it has the same inputs, at least as many gates,
and agrees with `C` on all wires of `C`. -/
structure CircuitExtends (C C' : BoolCircuit) : Prop where
  hInputs : C'.numInputs = C.numInputs
  hGates : C.numGates ≤ C'.numGates
  hEval : ∀ (w : Fin C.numInputs → Bool) (idx : ℕ) (hidx : idx < C.numInputs + C.numGates),
    C'.evalWire (fun j => w ⟨j.1, by rw [← hInputs]; exact j.2⟩) idx
      (by omega) = C.evalWire w idx hidx

lemma CircuitExtends.refl (C : BoolCircuit) : CircuitExtends C C where
  hInputs := rfl
  hGates := le_rfl
  hEval := fun _ _ _ => rfl

lemma CircuitExtends.trans {C₁ C₂ C₃ : BoolCircuit}
    (h12 : CircuitExtends C₁ C₂) (h23 : CircuitExtends C₂ C₃) :
    CircuitExtends C₁ C₃ where
  hInputs := h23.hInputs.trans h12.hInputs
  hGates := le_trans h12.hGates h23.hGates
  hEval := fun w idx hidx => by
    have h1 := h23.hEval (fun j => w ⟨j.1, by rw [← h12.hInputs]; exact j.2⟩) idx
      (by have := h12.hInputs; have := h12.hGates; omega)
    have h2 := h12.hEval w idx hidx
    convert h1.trans h2

lemma CircuitExtends.addGate (C : BoolCircuit) (g : Gate C.numInputs C.numGates) :
    CircuitExtends C (C.addGate g) where
  hInputs := rfl
  hGates := Nat.le_succ _
  hEval := fun w idx hidx => C.evalWire_addGate_lt g w idx hidx

/-- Safe evaluation of a wire index `idx : ℕ` (returns `false` if out of bounds). -/
def BoolCircuit.evalIdx (C : BoolCircuit) (w : Fin C.numInputs → Bool) (idx : ℕ) : Bool :=
  if h : idx < C.numWires then C.evalWire w idx h else false

lemma BoolCircuit.evalIdx_of_lt (C : BoolCircuit) (w : Fin C.numInputs → Bool)
    {idx : ℕ} (h : idx < C.numWires) :
    C.evalIdx w idx = C.evalWire w idx h := by
  simp [evalIdx, h]

lemma CircuitExtends.lt_numWires {C C' : BoolCircuit} (h : CircuitExtends C C')
    {idx : ℕ} (hidx : idx < C.numWires) : idx < C'.numWires := by
  dsimp only [BoolCircuit.numWires] at hidx ⊢
  have := h.hInputs; have := h.hGates; omega

lemma CircuitExtends.evalIdx_eq {C C' : BoolCircuit} (h : CircuitExtends C C')
    (w : Fin C.numInputs → Bool) {idx : ℕ} (hidx : idx < C.numWires) :
    C'.evalIdx (fun j => w ⟨j.1, by rw [← h.hInputs]; exact j.2⟩) idx = C.evalIdx w idx := by
  have hidx' : idx < C'.numWires := h.lt_numWires hidx
  rw [C'.evalIdx_of_lt _ hidx', C.evalIdx_of_lt _ hidx]
  exact h.hEval w idx hidx

lemma CircuitExtends.evalIdx_eq_of_eq {C C' : BoolCircuit} (h : CircuitExtends C C')
    (w : Fin C'.numInputs → Bool) {idx : ℕ} (hidx : idx < C.numWires) :
    C'.evalIdx w idx = C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) idx := by
  have h1 := h.evalIdx_eq (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) hidx
  simpa using h1

/-! #### Elementary gate builders with exact `evalIdx` & gate-count specs -/

def cbConst (C : BoolCircuit) (b : Bool) : BoolCircuit × ℕ :=
  (C.addGate (.const b), C.numWires)

def cbNot (C : BoolCircuit) (a : ℕ) : BoolCircuit × ℕ :=
  (C.addGate (if h : a < C.numWires then .not ⟨a, h⟩ else .const false), C.numWires)

def cbAnd (C : BoolCircuit) (a b : ℕ) : BoolCircuit × ℕ :=
  (C.addGate (if h : a < C.numWires ∧ b < C.numWires then .and ⟨a, h.1⟩ ⟨b, h.2⟩ else .const false),
   C.numWires)

def cbOr (C : BoolCircuit) (a b : ℕ) : BoolCircuit × ℕ :=
  let r1 := cbNot C a
  let r2 := cbNot r1.1 b
  let r3 := cbAnd r2.1 r1.2 r2.2
  cbNot r3.1 r3.2

def cbXor (C : BoolCircuit) (a b : ℕ) : BoolCircuit × ℕ :=
  let r1 := cbNot C a
  let r2 := cbNot r1.1 b
  let r3 := cbAnd r2.1 a r2.2
  let r4 := cbAnd r3.1 r1.2 b
  cbOr r4.1 r3.2 r4.2

def cbMux (C : BoolCircuit) (sel a b : ℕ) : BoolCircuit × ℕ :=
  let r1 := cbNot C sel
  let r2 := cbAnd r1.1 sel a
  let r3 := cbAnd r2.1 r1.2 b
  cbOr r3.1 r2.2 r3.2

lemma cbConst_spec (C : BoolCircuit) (b : Bool) :
    let r := cbConst C b
    CircuitExtends C r.1 ∧ r.1.numGates = C.numGates + 1 ∧ r.2 < r.1.numWires ∧
    ∀ w, r.1.evalIdx w r.2 = b := by
  dsimp only [cbConst]
  refine ⟨CircuitExtends.addGate C (.const b), rfl, by simp [BoolCircuit.addGate], ?_⟩
  intro w
  rw [BoolCircuit.evalIdx_of_lt _ _ (by simp [BoolCircuit.addGate])]
  exact C.evalWire_addGate_last (.const b) w

lemma cbNot_spec (C : BoolCircuit) {a : ℕ} (ha : a < C.numWires) :
    let r := cbNot C a
    CircuitExtends C r.1 ∧ r.1.numGates = C.numGates + 1 ∧ r.2 < r.1.numWires ∧
    ∀ (w : Fin r.1.numInputs → Bool), r.1.evalIdx w r.2 = !(C.evalIdx w a) := by
  dsimp only [cbNot]
  refine ⟨CircuitExtends.addGate C _, rfl, by simp [BoolCircuit.addGate], ?_⟩
  intro w
  rw [BoolCircuit.evalIdx_of_lt _ _ (by simp [BoolCircuit.addGate]),
    C.evalWire_addGate_last _ w]
  simp only [ha, ↓reduceDIte, C.evalIdx_of_lt w ha]

lemma cbAnd_spec (C : BoolCircuit) {a b : ℕ} (ha : a < C.numWires) (hb : b < C.numWires) :
    let r := cbAnd C a b
    CircuitExtends C r.1 ∧ r.1.numGates = C.numGates + 1 ∧ r.2 < r.1.numWires ∧
    ∀ (w : Fin r.1.numInputs → Bool),
      r.1.evalIdx w r.2 = (C.evalIdx w a && C.evalIdx w b) := by
  dsimp only [cbAnd]
  refine ⟨CircuitExtends.addGate C _, rfl, by simp [BoolCircuit.addGate], ?_⟩
  intro w
  rw [BoolCircuit.evalIdx_of_lt _ _ (by simp [BoolCircuit.addGate]),
    C.evalWire_addGate_last _ w]
  have hab : a < C.numWires ∧ b < C.numWires := ⟨ha, hb⟩
  rw [dif_pos hab]
  simp only [C.evalIdx_of_lt w ha, C.evalIdx_of_lt w hb]

lemma cbNot_spec' (C : BoolCircuit) {a : ℕ} (ha : a < C.numWires) :
    let r := cbNot C a
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 1 ∧ r.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        r.1.evalIdx w r.2 = !(C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) a) := by
  rcases cbNot_spec C ha with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

lemma cbAnd_spec' (C : BoolCircuit) {a b : ℕ} (ha : a < C.numWires) (hb : b < C.numWires) :
    let r := cbAnd C a b
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 1 ∧ r.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        r.1.evalIdx w r.2 =
          (C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) a &&
           C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) b) := by
  rcases cbAnd_spec C ha hb with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

lemma cbOr_spec' (C : BoolCircuit) {a b : ℕ} (ha : a < C.numWires) (hb : b < C.numWires) :
    let r := cbOr C a b
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 4 ∧ r.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        r.1.evalIdx w r.2 =
          (C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) a ||
           C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) b) := by
  dsimp only [cbOr]
  rcases cbNot_spec' C ha with ⟨e1, g1, w1, ev1⟩
  rcases cbNot_spec' (cbNot C a).1 (e1.lt_numWires hb) with ⟨e2, g2, w2, ev2⟩
  rcases cbAnd_spec' (cbNot (cbNot C a).1 b).1 (e2.lt_numWires w1) w2 with ⟨e3, g3, w3, ev3⟩
  rcases cbNot_spec' (cbAnd (cbNot (cbNot C a).1 b).1 (cbNot C a).2 (cbNot (cbNot C a).1 b).2).1 w3 with ⟨e4, g4, w4, ev4⟩
  refine ⟨((e1.trans e2).trans e3).trans e4, by omega, w4, ?_⟩
  intro w
  rw [ev4, ev3, e2.evalIdx_eq_of_eq _ w1, ev2, ev1, e1.evalIdx_eq_of_eq _ hb]
  cases C.evalIdx _ a <;> cases C.evalIdx _ b <;> rfl

lemma cbXor_spec' (C : BoolCircuit) {a b : ℕ} (ha : a < C.numWires) (hb : b < C.numWires) :
    let r := cbXor C a b
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 8 ∧ r.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        r.1.evalIdx w r.2 =
          xor (C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) a)
              (C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) b) := by
  dsimp only [cbXor]
  rcases cbNot_spec' C ha with ⟨e1, g1, w1, ev1⟩
  rcases cbNot_spec' (cbNot C a).1 (e1.lt_numWires hb) with ⟨e2, g2, w2, ev2⟩
  rcases cbAnd_spec' (cbNot (cbNot C a).1 b).1 ((e1.trans e2).lt_numWires ha) w2 with ⟨e3, g3, w3, ev3⟩
  rcases cbAnd_spec' (cbAnd (cbNot (cbNot C a).1 b).1 a (cbNot (cbNot C a).1 b).2).1
    ((e2.trans e3).lt_numWires w1) (((e1.trans e2).trans e3).lt_numWires hb) with ⟨e4, g4, w4, ev4⟩
  rcases cbOr_spec' _ (e4.lt_numWires w3) w4 with ⟨e5, g5, w5, ev5⟩
  refine ⟨(((e1.trans e2).trans e3).trans e4).trans e5, by omega, w5, ?_⟩
  intro w
  rw [ev5, e4.evalIdx_eq_of_eq _ w3, ev4, ev3, (e1.trans e2).evalIdx_eq_of_eq _ ha,
    ev2, (e2.trans e3).evalIdx_eq_of_eq _ w1, ev1, e1.evalIdx_eq_of_eq _ hb,
    ((e1.trans e2).trans e3).evalIdx_eq_of_eq _ hb]
  cases C.evalIdx _ a <;> cases C.evalIdx _ b <;> rfl

lemma cbMux_spec' (C : BoolCircuit) {sel a b : ℕ}
    (hsel : sel < C.numWires) (ha : a < C.numWires) (hb : b < C.numWires) :
    let r := cbMux C sel a b
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 7 ∧ r.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        r.1.evalIdx w r.2 =
          if C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) sel then
            C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) a
          else C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) b := by
  dsimp only [cbMux]
  rcases cbNot_spec' C hsel with ⟨e1, g1, w1, ev1⟩
  rcases cbAnd_spec' (cbNot C sel).1 (e1.lt_numWires hsel) (e1.lt_numWires ha) with ⟨e2, g2, w2, ev2⟩
  rcases cbAnd_spec' (cbAnd (cbNot C sel).1 sel a).1 (e2.lt_numWires w1) ((e1.trans e2).lt_numWires hb) with ⟨e3, g3, w3, ev3⟩
  rcases cbOr_spec' _ (e3.lt_numWires w2) w3 with ⟨e4, g4, w4, ev4⟩
  refine ⟨((e1.trans e2).trans e3).trans e4, by omega, w4, ?_⟩
  intro w
  rw [ev4, e3.evalIdx_eq_of_eq _ w2, ev3, ev2, e2.evalIdx_eq_of_eq _ w1, ev1,
    e1.evalIdx_eq_of_eq _ hsel, e1.evalIdx_eq_of_eq _ ha, (e1.trans e2).evalIdx_eq_of_eq _ hb]
  cases C.evalIdx _ sel <;> cases C.evalIdx _ a <;> cases C.evalIdx _ b <;> rfl

/-! ### 5B: Mirror-motion cancellation for `execMotions` -/

/-- Mirror of a rational motion: conjugate direction, zero offset. -/
def RatMotion.mirror (m : RatMotion) : RatMotion where
  v := m.v.conj
  v_ne_zero := by
    intro h
    apply m.v_ne_zero
    ext
    · have := congrArg GaussianRat.re h; simpa using this
    · have := congrArg GaussianRat.im h; simpa using this
  d := 0

/-- Sum of rotated offsets `∑ r_ℓ * d_ℓ` along `ms` starting from orientation `r`. -/
noncomputable def execOffsets : List RatMotion → ℂ → ℂ
  | [], _ => 0
  | m :: ms, r => r * m.d.toComplex + execOffsets ms (r * (m.v.toComplex / (‖m.v.toComplex‖ : ℂ)))

lemma execMotions_mirror_snd (H : ℝ) (ms : List RatMotion) (z₁ z₂ r : ℂ) :
    (execMotions H (ms.map RatMotion.mirror) (z₂, starRingEnd ℂ r)).2 =
      starRingEnd ℂ (execMotions H ms (z₁, r)).2 := by
  induction ms generalizing z₁ z₂ r with
  | nil => simp [execMotions]
  | cons m ms ih =>
    simp only [List.map_cons, execMotions_cons, RatMotion.act, RatMotion.mirror]
    have hconj : starRingEnd ℂ r * (m.v.conj.toComplex / ↑‖m.v.conj.toComplex‖) =
        starRingEnd ℂ (r * (m.v.toComplex / ↑‖m.v.toComplex‖)) := by
      rw [GaussianRat.toComplex_conj, Complex.norm_conj]
      simp [map_mul, map_div₀]
    rw [hconj]
    exact ih _ _ _

lemma execMotions_mirror_re_sum (H : ℝ) (ms : List RatMotion) (z₁ z₂ r : ℂ) :
    (execMotions H ms (z₁, r)).1.re +
      (execMotions H (ms.map RatMotion.mirror) (z₂, starRingEnd ℂ r)).1.re =
      z₁.re + z₂.re + (execOffsets ms r).re := by
  induction ms generalizing z₁ z₂ r with
  | nil => simp [execMotions, execOffsets]
  | cons m ms ih =>
    simp only [List.map_cons, execMotions_cons, RatMotion.act, RatMotion.mirror, execOffsets]
    have hconj : starRingEnd ℂ r * (m.v.conj.toComplex / ↑‖m.v.conj.toComplex‖) =
        starRingEnd ℂ (r * (m.v.toComplex / ↑‖m.v.toComplex‖)) := by
      rw [GaussianRat.toComplex_conj, Complex.norm_conj]
      simp [map_mul, map_div₀]
    rw [hconj, ih]
    simp only [GaussianRat.toComplex_zero, add_zero, Complex.add_re, mul_add]
    have hcancel : (r * (Complex.I * ↑H)).re + (starRingEnd ℂ r * (Complex.I * ↑H)).re = 0 := by
      simp [Complex.mul_re]
    linarith

lemma execMotions_append_mirror (H : ℝ) (ms : List RatMotion)
    (hr1 : (execMotions H ms (0, 1)).2 = 1) :
    (execMotions H (ms ++ ms.map RatMotion.mirror) (0, 1)).2 = 1 ∧
    (execMotions H (ms ++ ms.map RatMotion.mirror) (0, 1)).1.re = (execOffsets ms 1).re := by
  rw [execMotions_append]
  set st := execMotions H ms (0, 1)
  have hst2 : st.2 = 1 := hr1
  have hshift : execMotions H (ms.map RatMotion.mirror) st =
      (st.1 + (execMotions H (ms.map RatMotion.mirror) (0, 1)).1,
       (execMotions H (ms.map RatMotion.mirror) (0, 1)).2) := by
    have hst_eq : st = (st.1 + 0, 1) := by ext <;> simp [hst2]
    conv_lhs => rw [hst_eq]
    exact execMotions_fst_shift H (ms.map RatMotion.mirror) st.1 0 1
  rw [hshift]
  constructor
  · have hm := execMotions_mirror_snd H ms 0 0 1
    simp only [map_one] at hm
    rw [hm, hst2, map_one]
  · simp only [Complex.add_re]
    have hm := execMotions_mirror_re_sum H ms 0 0 1
    simp only [map_one, Complex.zero_re, zero_add] at hm
    exact hm

/-! ### 5A-2: Modular arithmetic circuits mod `2^L` -/

/-- Unsigned binary value of an `L`-bit vector (LSB first). -/
def natVal {L : ℕ} (bits : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if bits i then 2 ^ i.1 else 0

lemma natVal_zero (bits : Fin 0 → Bool) : natVal bits = 0 := by
  simp [natVal]

lemma natVal_succ {L : ℕ} (bits : Fin (L + 1) → Bool) :
    natVal bits = (if bits 0 then 1 else 0) + 2 * natVal (fun i : Fin L => bits i.succ) := by
  unfold natVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma CircuitExtends.natVal_eq {C C' : BoolCircuit} (h : CircuitExtends C C')
    {L : ℕ} (v : Fin L → ℕ) (hv : ∀ i, v i < C.numWires) (w : Fin C'.numInputs → Bool) :
    natVal (fun i => C'.evalIdx w (v i)) =
      natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (v i)) := by
  congr 1; funext i; exact h.evalIdx_eq_of_eq w (hv i)

lemma nat_mod_two_mul (n k : ℕ) : n % (2 * k) = n % 2 + 2 * ((n / 2) % k) := by
  have h1 := Nat.mod_mul_right_div_self n 2 k
  have h2 := Nat.div_add_mod (n % (2 * k)) 2
  have h3 : (n % (2 * k)) % 2 = n % 2 := Nat.mod_mul_right_mod n 2 k
  omega

lemma natVal_lt_two_pow {L : ℕ} (bits : Fin L → Bool) : natVal bits < 2 ^ L := by
  induction L with
  | zero => simp [natVal]
  | succ L ih =>
    rw [natVal_succ, pow_succ']
    have h := ih (fun i : Fin L => bits i.succ)
    cases bits 0 <;> simp <;> omega

lemma natVal_not_add {L : ℕ} (bits : Fin L → Bool) :
    natVal (fun i => !(bits i)) + natVal bits + 1 = 2 ^ L := by
  induction L with
  | zero => simp [natVal]
  | succ L ih =>
    rw [natVal_succ, natVal_succ, pow_succ']
    have h := ih (fun i : Fin L => bits i.succ)
    cases bits 0 <;> simp <;> omega

lemma twosComplement_modEq_natVal {L : ℕ} (bits : Fin L → Bool) :
    twosComplement bits ≡ (natVal bits : ℤ) [ZMOD (2 : ℤ) ^ L] := by
  unfold twosComplement
  by_cases hL : L = 0
  · subst hL; simp [natVal, Int.ModEq]
  · simp only [hL, ↓reduceDIte]
    have hL1 : L = (L - 1) + 1 := by omega
    have hsplit : (natVal bits : ℤ) =
        (∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) +
        (if bits ⟨L - 1, by omega⟩ then (2 : ℤ) ^ (L - 1) else 0) := by
      unfold natVal
      push_cast
      have hcast : ∀ (m : ℕ) (hm : m = L) (f : Fin m → ℤ),
          (∑ i : Fin m, f i) = ∑ i : Fin L, f ⟨i.1, by omega⟩ := by
        intro m hm; subst hm; intro f; rfl
      rw [← hcast (L - 1 + 1) hL1.symm (fun i => if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0)]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc, Fin.last]
    rw [hsplit]
    rw [Int.modEq_iff_dvd]
    cases bits ⟨L - 1, by omega⟩
    · simp
    · simp only [↓reduceIte]
      have hpow : (2 : ℤ) ^ L = 2 * (2 : ℤ) ^ (L - 1) := by
        conv_lhs => rw [hL1, pow_succ']
      refine ⟨1, ?_⟩
      linarith

lemma twosComplement_bounds {L : ℕ} (hL : 1 ≤ L) (bits : Fin L → Bool) :
    -(2 : ℤ) ^ (L - 1) ≤ twosComplement bits ∧ twosComplement bits < (2 : ℤ) ^ (L - 1) := by
  unfold twosComplement
  have hne : L ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  have hlo : (0 : ℤ) ≤ ∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hhi : (∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) <
      (2 : ℤ) ^ (L - 1) := by
    have hnat := natVal_lt_two_pow (fun i : Fin (L - 1) => bits ⟨i.1, by omega⟩)
    unfold natVal at hnat
    have hcast : (∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) =
        ((∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then 2 ^ i.1 else 0 : ℕ) : ℤ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _; cases bits ⟨i.1, by omega⟩ <;> simp
    rw [hcast]
    exact_mod_cast hnat
  cases bits ⟨L - 1, by omega⟩
  · constructor <;> simp <;> linarith
  · constructor <;> simp <;> linarith

lemma twosComplement_eq_of_modEq {L : ℕ} (hL : 1 ≤ L) (bits : Fin L → Bool) (z : ℤ)
    (hmod : (natVal bits : ℤ) ≡ z [ZMOD (2 : ℤ) ^ L])
    (hlo : -(2 : ℤ) ^ (L - 1) ≤ z) (hhi : z < (2 : ℤ) ^ (L - 1)) :
    twosComplement bits = z := by
  have h1 := (twosComplement_modEq_natVal bits).trans hmod
  have hbd := twosComplement_bounds hL bits
  have hdvd : (2 : ℤ) ^ L ∣ z - twosComplement bits := Int.modEq_iff_dvd.mp h1
  rcases hdvd with ⟨q, hq⟩
  have h2L : (2 : ℤ) ^ L = 2 * (2 : ℤ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (L - 1) := by positivity
  have hq0 : q = 0 := by
    by_contra hne
    have : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases this with hle | hge <;> nlinarith
  subst hq0; omega

lemma natVal_testBit (L n : ℕ) :
    natVal (fun i : Fin L => n.testBit i.1) = n % 2 ^ L := by
  induction L generalizing n with
  | zero => simp [natVal, Nat.mod_one]
  | succ L ih =>
    rw [natVal_succ]
    have htest0 : n.testBit 0 = decide (n % 2 = 1) := by
      simp [Nat.testBit_zero]
    have htestS : ∀ i : Fin L, n.testBit (i.1 + 1) = (n / 2).testBit i.1 := by
      intro i; rw [Nat.testBit_succ]
    simp_rw [Fin.val_zero, htest0, Fin.val_succ, htestS]
    rw [ih (n / 2), pow_succ', nat_mod_two_mul]
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h]

/-- Circuit builder for an `L`-bit constant natural number `n`. -/
def cbConstNat (C : BoolCircuit) : (L : ℕ) → ℕ → BoolCircuit × (Fin L → ℕ)
  | 0, _ => (C, Fin.elim0)
  | L + 1, n =>
    let r0 := cbConst C (n.testBit 0)
    let r1 := cbConstNat r0.1 L (n / 2)
    (r1.1, Fin.cons r0.2 r1.2)

lemma cbConstNat_spec (C : BoolCircuit) (L n : ℕ) :
    let r := cbConstNat C L n
    ∃ _ : CircuitExtends C r.1,
      r.1.numGates = C.numGates + L ∧
      (∀ i : Fin L, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        natVal (fun i => r.1.evalIdx w (r.2 i)) = n % 2 ^ L := by
  induction L generalizing C n with
  | zero =>
    refine ⟨CircuitExtends.refl C, by simp [cbConstNat], fun i => Fin.elim0 i, fun _ => by simp [natVal, Nat.mod_one]⟩
  | succ L ih =>
    dsimp only [cbConstNat]
    rcases cbConst_spec C (n.testBit 0) with ⟨e0, g0, w0, ev0⟩
    rcases ih (cbConst C (n.testBit 0)).1 (n / 2) with ⟨e1, g1, w1, ev1⟩
    refine ⟨e0.trans e1, by omega, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact e1.lt_numWires w0
      · intro j; exact w1 j
    · intro w
      rw [natVal_succ]
      have h0 : (cbConstNat (cbConst C (n.testBit 0)).1 L (n / 2)).1.evalIdx w (cbConst C (n.testBit 0)).2 =
          n.testBit 0 := by
        rw [e1.evalIdx_eq_of_eq w w0, ev0]
      simp only [Fin.cons_zero, Fin.cons_succ, h0, ev1 w]
      have htest0 : n.testBit 0 = decide (n % 2 = 1) := by simp [Nat.testBit_zero]
      rw [htest0, pow_succ', nat_mod_two_mul]
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h2 with h | h <;> simp [h]

/-- Full adder: `(sum, cout)` of `a + b + cin` (22 gates). -/
def cbFullAdder (C : BoolCircuit) (a b cin : ℕ) : BoolCircuit × ℕ × ℕ :=
  let r1 := cbXor C a b
  let r2 := cbXor r1.1 r1.2 cin
  let r3 := cbAnd r2.1 a b
  let r4 := cbAnd r3.1 r1.2 cin
  let r5 := cbOr r4.1 r3.2 r4.2
  (r5.1, r2.2, r5.2)

lemma cbFullAdder_spec (C : BoolCircuit) {a b cin : ℕ}
    (ha : a < C.numWires) (hb : b < C.numWires) (hc : cin < C.numWires) :
    let r := cbFullAdder C a b cin
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 22 ∧
      r.2.1 < r.1.numWires ∧ r.2.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        (if r.1.evalIdx w r.2.1 then 1 else 0) + 2 * (if r.1.evalIdx w r.2.2 then 1 else 0) =
        (if C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) a then 1 else 0) +
        (if C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) b then 1 else 0) +
        (if C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) cin then 1 else 0) := by
  dsimp only [cbFullAdder]
  rcases cbXor_spec' C ha hb with ⟨e1, g1, w1, ev1⟩
  rcases cbXor_spec' _ w1 (e1.lt_numWires hc) with ⟨e2, g2, w2, ev2⟩
  rcases cbAnd_spec' _ ((e1.trans e2).lt_numWires ha) ((e1.trans e2).lt_numWires hb) with ⟨e3, g3, w3, ev3⟩
  rcases cbAnd_spec' _ ((e2.trans e3).lt_numWires w1) (((e1.trans e2).trans e3).lt_numWires hc) with ⟨e4, g4, w4, ev4⟩
  rcases cbOr_spec' _ (e4.lt_numWires w3) w4 with ⟨e5, g5, w5, ev5⟩
  have e12 := e1.trans e2
  have e123 := e12.trans e3
  have e345 := (e3.trans e4).trans e5
  refine ⟨e12.trans e345, by omega, e345.lt_numWires w2, w5, ?_⟩
  intro w
  rw [e345.evalIdx_eq_of_eq w w2, ev2, ev1, e1.evalIdx_eq_of_eq _ hc]
  rw [ev5, e4.evalIdx_eq_of_eq _ w3, ev4, ev3,
    (e2.trans e3).evalIdx_eq_of_eq _ w1, ev1,
    e12.evalIdx_eq_of_eq _ ha, e12.evalIdx_eq_of_eq _ hb, e123.evalIdx_eq_of_eq _ hc]
  cases C.evalIdx _ a <;> cases C.evalIdx _ b <;> cases C.evalIdx _ cin <;> rfl

/-- `L`-bit ripple-carry adder with carry-in `cin` (`22 * L` gates). -/
def cbRippleAddLoop (C : BoolCircuit) : (L : ℕ) → (Fin L → ℕ) → (Fin L → ℕ) → ℕ →
    BoolCircuit × (Fin L → ℕ) × ℕ
  | 0, _, _, cin => (C, Fin.elim0, cin)
  | L + 1, x, y, cin =>
    let r0 := cbFullAdder C (x 0) (y 0) cin
    let r1 := cbRippleAddLoop r0.1 L (fun i => x i.succ) (fun i => y i.succ) r0.2.2
    (r1.1, Fin.cons r0.2.1 r1.2.1, r1.2.2)

lemma cbRippleAddLoop_spec (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ) (cin : ℕ)
    (hx : ∀ i, x i < C.numWires) (hy : ∀ i, y i < C.numWires) (hc : cin < C.numWires) :
    let r := cbRippleAddLoop C L x y cin
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 22 * L ∧
      (∀ i, r.2.1 i < r.1.numWires) ∧ r.2.2 < r.1.numWires ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        natVal (fun i => r.1.evalIdx w (r.2.1 i)) +
          2 ^ L * (if r.1.evalIdx w r.2.2 then 1 else 0) =
        natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) +
        natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (y i)) +
        (if C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) cin then 1 else 0) := by
  induction L generalizing C cin with
  | zero =>
    refine ⟨CircuitExtends.refl C, by simp [cbRippleAddLoop], fun i => Fin.elim0 i, hc, ?_⟩
    intro w; simp [cbRippleAddLoop, natVal]
  | succ L ih =>
    dsimp only [cbRippleAddLoop]
    rcases cbFullAdder_spec C (hx 0) (hy 0) hc with ⟨e0, g0, ws0, wc0, ev0⟩
    rcases ih _ (fun i => x i.succ) (fun i => y i.succ) _
      (fun i => e0.lt_numWires (hx i.succ))
      (fun i => e0.lt_numWires (hy i.succ)) wc0 with ⟨e1, g1, w1, wc1, ev1⟩
    refine ⟨e0.trans e1, by omega, ?_, wc1, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact e1.lt_numWires ws0
      · intro j; exact w1 j
    · intro w
      rw [natVal_succ, natVal_succ, natVal_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hsum0 : (cbRippleAddLoop (cbFullAdder C (x 0) (y 0) cin).1 L
          (fun i => x i.succ) (fun i => y i.succ) (cbFullAdder C (x 0) (y 0) cin).2.2).1.evalIdx w
          (cbFullAdder C (x 0) (y 0) cin).2.1 =
          (cbFullAdder C (x 0) (y 0) cin).1.evalIdx
            (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩) (cbFullAdder C (x 0) (y 0) cin).2.1 :=
        e1.evalIdx_eq_of_eq w ws0
      rw [hsum0]
      have hev1 := ev1 w
      have hev0 := ev0 (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
      have hx_eq := e0.natVal_eq (fun i : Fin L => x i.succ) (fun i => hx i.succ)
        (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
      have hy_eq := e0.natVal_eq (fun i : Fin L => y i.succ) (fun i => hy i.succ)
        (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
      rw [hx_eq, hy_eq] at hev1
      rw [pow_succ']
      linarith

/-- `L`-bit modular addition `x + y (mod 2^L)` (`22 * L + 1` gates). -/
def cbAdd (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ) : BoolCircuit × (Fin L → ℕ) :=
  let r0 := cbConst C false
  let r1 := cbRippleAddLoop r0.1 L x y r0.2
  (r1.1, r1.2.1)

lemma cbAdd_spec (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ)
    (hx : ∀ i, x i < C.numWires) (hy : ∀ i, y i < C.numWires) :
    let r := cbAdd C L x y
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + (22 * L + 1) ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        (natVal (fun i => r.1.evalIdx w (r.2 i)) : ℤ) ≡
          (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) : ℤ) +
          (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (y i)) : ℤ)
          [ZMOD (2 : ℤ) ^ L] := by
  dsimp only [cbAdd]
  rcases cbConst_spec C false with ⟨e0, g0, w0, ev0⟩
  rcases cbRippleAddLoop_spec _ L x y _ (fun i => e0.lt_numWires (hx i))
    (fun i => e0.lt_numWires (hy i)) w0 with ⟨e1, g1, w1, _, ev1⟩
  refine ⟨e0.trans e1, by omega, w1, ?_⟩
  intro w
  have hev := ev1 w
  rw [ev0] at hev
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hev
  have hx_eq := e0.natVal_eq x hx (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
  have hy_eq := e0.natVal_eq y hy (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
  rw [hx_eq, hy_eq] at hev
  rw [Int.modEq_iff_dvd]
  refine ⟨if (cbRippleAddLoop (cbConst C false).1 L x y (cbConst C false).2).1.evalIdx w
      (cbRippleAddLoop (cbConst C false).1 L x y (cbConst C false).2).2.2 then 1 else 0, ?_⟩
  have hcast : (natVal (fun i => (cbRippleAddLoop (cbConst C false).1 L x y (cbConst C false).2).1.evalIdx w
      ((cbRippleAddLoop (cbConst C false).1 L x y (cbConst C false).2).2.1 i)) : ℤ) +
      (2 : ℤ) ^ L * (if (cbRippleAddLoop (cbConst C false).1 L x y (cbConst C false).2).1.evalIdx w
        (cbRippleAddLoop (cbConst C false).1 L x y (cbConst C false).2).2.2 then 1 else 0) =
      (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [(e0.trans e1).hInputs]; exact j.2⟩) (x i)) : ℤ) +
      (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [(e0.trans e1).hInputs]; exact j.2⟩) (y i)) : ℤ) := by
    exact_mod_cast hev
  linarith

/-- Bitwise NOT of an `L`-bit vector (`L` gates). -/
def cbNotVec (C : BoolCircuit) : (L : ℕ) → (Fin L → ℕ) → BoolCircuit × (Fin L → ℕ)
  | 0, _ => (C, Fin.elim0)
  | L + 1, x =>
    let r0 := cbNot C (x 0)
    let r1 := cbNotVec r0.1 L (fun i => x i.succ)
    (r1.1, Fin.cons r0.2 r1.2)

lemma cbNotVec_spec (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ)
    (hx : ∀ i, x i < C.numWires) :
    let r := cbNotVec C L x
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + L ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool) (i : Fin L),
        r.1.evalIdx w (r.2 i) =
          !(C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) := by
  induction L generalizing C with
  | zero =>
    refine ⟨CircuitExtends.refl C, by simp [cbNotVec], fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  | succ L ih =>
    dsimp only [cbNotVec]
    rcases cbNot_spec' C (hx 0) with ⟨e0, g0, w0, ev0⟩
    rcases ih _ (fun i => x i.succ) (fun i => e0.lt_numWires (hx i.succ)) with ⟨e1, g1, w1, ev1⟩
    refine ⟨e0.trans e1, by omega, ?_, ?_⟩
    · intro i
      refine Fin.cases (e1.lt_numWires w0) (fun j => w1 j) i
    · intro w i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]
        rw [e1.evalIdx_eq_of_eq w w0, ev0]
      · intro j
        simp only [Fin.cons_succ]
        rw [ev1 w j, e0.evalIdx_eq_of_eq _ (hx j.succ)]

/-- Two's-complement negation `-x (mod 2^L)` (`24 * L + 1` gates). -/
def cbNeg (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) : BoolCircuit × (Fin L → ℕ) :=
  let r1 := cbNotVec C L x
  let r2 := cbConstNat r1.1 L 1
  cbAdd r2.1 L r1.2 r2.2

lemma cbNeg_spec (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ)
    (hx : ∀ i, x i < C.numWires) :
    let r := cbNeg C L x
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + (24 * L + 1) ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        (natVal (fun i => r.1.evalIdx w (r.2 i)) : ℤ) ≡
          -(natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) : ℤ)
          [ZMOD (2 : ℤ) ^ L] := by
  dsimp only [cbNeg]
  rcases cbNotVec_spec C L x hx with ⟨e1, g1, w1, ev1⟩
  rcases cbConstNat_spec _ L 1 with ⟨e2, g2, w2, ev2⟩
  rcases cbAdd_spec _ L _ _ (fun i => e2.lt_numWires (w1 i)) w2 with ⟨e3, g3, w3, ev3⟩
  refine ⟨(e1.trans e2).trans e3, by omega, w3, ?_⟩
  intro w
  have hev := ev3 w
  have hnot_eq : natVal (fun i => (cbConstNat (cbNotVec C L x).1 L 1).1.evalIdx
        (fun j => w ⟨j.1, by rw [e3.hInputs]; exact j.2⟩) ((cbNotVec C L x).2 i)) =
      natVal (fun i => !(C.evalIdx (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i))) := by
    congr 1; funext i
    rw [e2.evalIdx_eq_of_eq _ (w1 i), ev1]
  have hone_eq : (natVal (fun i => (cbConstNat (cbNotVec C L x).1 L 1).1.evalIdx
        (fun j => w ⟨j.1, by rw [e3.hInputs]; exact j.2⟩) ((cbConstNat (cbNotVec C L x).1 L 1).2 i)) : ℤ) ≡
      1 [ZMOD (2 : ℤ) ^ L] := by
    rw [ev2]
    rw [Int.modEq_iff_dvd]
    have : (1 % 2 ^ L : ℕ) = if L = 0 then 0 else 1 := by
      cases L with
      | zero => simp
      | succ L =>
        have : 1 < 2 ^ (L + 1) := by
          have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ']; omega
        simp [Nat.mod_eq_of_lt this]
    rw [this]
    split_ifs with hL
    · subst hL; simp
    · simp
  rw [hnot_eq] at hev
  have hsum : (natVal (fun i => !(C.evalIdx
        (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i))) : ℤ) + 1 ≡
      -(natVal (fun i => C.evalIdx
        (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i)) : ℤ)
      [ZMOD (2 : ℤ) ^ L] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have hna : (natVal (fun i => !(C.evalIdx
          (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i))) : ℤ) +
        (natVal (fun i => C.evalIdx
          (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i)) : ℤ) + 1 =
        (2 : ℤ) ^ L := by
      exact_mod_cast natVal_not_add (fun i => C.evalIdx
        (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i))
    linarith
  exact (hev.trans (Int.ModEq.add_left _ hone_eq)).trans hsum

/-- `L`-bit subtraction `x - y (mod 2^L)` (`46 * L + 2` gates). -/
def cbSub (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ) : BoolCircuit × (Fin L → ℕ) :=
  let r1 := cbNeg C L y
  cbAdd r1.1 L x r1.2

lemma cbSub_spec (C : BoolCircuit) (L : ℕ) (x y : Fin L → ℕ)
    (hx : ∀ i, x i < C.numWires) (hy : ∀ i, y i < C.numWires) :
    let r := cbSub C L x y
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + (46 * L + 2) ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        (natVal (fun i => r.1.evalIdx w (r.2 i)) : ℤ) ≡
          (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) : ℤ) -
          (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (y i)) : ℤ)
          [ZMOD (2 : ℤ) ^ L] := by
  dsimp only [cbSub]
  rcases cbNeg_spec C L y hy with ⟨e1, g1, w1, ev1⟩
  rcases cbAdd_spec _ L x _ (fun i => e1.lt_numWires (hx i)) w1 with ⟨e2, g2, w2, ev2⟩
  refine ⟨e1.trans e2, by omega, w2, ?_⟩
  intro w
  have hev := ev2 w
  have hx_eq := e1.natVal_eq x hx (fun j => w ⟨j.1, by rw [e2.hInputs]; exact j.2⟩)
  rw [hx_eq] at hev
  have hneg := ev1 (fun j => w ⟨j.1, by rw [e2.hInputs]; exact j.2⟩)
  rw [sub_eq_add_neg]
  exact hev.trans (Int.ModEq.add_left _ hneg)

/-- Componentwise mux of two `L`-bit vectors (`7 * L` gates). -/
def cbMuxVec (C : BoolCircuit) (sel : ℕ) : (L : ℕ) → (Fin L → ℕ) → (Fin L → ℕ) →
    BoolCircuit × (Fin L → ℕ)
  | 0, _, _ => (C, Fin.elim0)
  | L + 1, x, y =>
    let r0 := cbMux C sel (x 0) (y 0)
    let r1 := cbMuxVec r0.1 sel L (fun i => x i.succ) (fun i => y i.succ)
    (r1.1, Fin.cons r0.2 r1.2)

lemma cbMuxVec_spec (C : BoolCircuit) (sel : ℕ) (L : ℕ) (x y : Fin L → ℕ)
    (hsel : sel < C.numWires) (hx : ∀ i, x i < C.numWires) (hy : ∀ i, y i < C.numWires) :
    let r := cbMuxVec C sel L x y
    ∃ h : CircuitExtends C r.1,
      r.1.numGates = C.numGates + 7 * L ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        natVal (fun i => r.1.evalIdx w (r.2 i)) =
          if C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) sel then
            natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i))
          else
            natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (y i)) := by
  induction L generalizing C with
  | zero =>
    refine ⟨CircuitExtends.refl C, by simp [cbMuxVec], fun i => Fin.elim0 i, fun w => by simp [natVal]⟩
  | succ L ih =>
    dsimp only [cbMuxVec]
    rcases cbMux_spec' C hsel (hx 0) (hy 0) with ⟨e0, g0, w0, ev0⟩
    rcases ih _ (fun i => x i.succ) (fun i => y i.succ)
      (e0.lt_numWires hsel) (fun i => e0.lt_numWires (hx i.succ))
      (fun i => e0.lt_numWires (hy i.succ)) with ⟨e1, g1, w1, ev1⟩
    refine ⟨e0.trans e1, by omega, ?_, ?_⟩
    · intro i; exact Fin.cases (e1.lt_numWires w0) (fun j => w1 j) i
    · intro w
      rw [natVal_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e1.evalIdx_eq_of_eq w w0, ev0, ev1 w, e0.evalIdx_eq_of_eq _ hsel]
      have hx_eq := e0.natVal_eq (fun i : Fin L => x i.succ) (fun i => hx i.succ)
        (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
      have hy_eq := e0.natVal_eq (fun i : Fin L => y i.succ) (fun i => hy i.succ)
        (fun j => w ⟨j.1, by rw [e1.hInputs]; exact j.2⟩)
      rw [hx_eq, hy_eq]
      cases C.evalIdx (fun j => w ⟨j.1, by rw [(e0.trans e1).hInputs]; exact j.2⟩) sel
      · simp [natVal_succ]
      · simp [natVal_succ]

/-- Sign-extend a `W`-bit two's complement vector to `L` bits (`W ≤ L`, at most `L` gates). -/
def cbSignExtend (C : BoolCircuit) (W L : ℕ) (x : Fin W → ℕ) : BoolCircuit × (Fin L → ℕ) :=
  if hW : W = 0 then cbConstNat C L 0
  else (C, fun i : Fin L => if h : i.1 < W then x ⟨i.1, h⟩ else x ⟨W - 1, by omega⟩)

lemma cbSignExtend_spec (C : BoolCircuit) {W L : ℕ} (hWL : W ≤ L) (x : Fin W → ℕ)
    (hx : ∀ i, x i < C.numWires) :
    let r := cbSignExtend C W L x
    ∃ h : CircuitExtends C r.1,
      r.1.numGates ≤ C.numGates + L ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        (natVal (fun i => r.1.evalIdx w (r.2 i)) : ℤ) ≡
          twosComplement (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i))
          [ZMOD (2 : ℤ) ^ L] := by
  unfold cbSignExtend
  split_ifs with hW
  · subst hW
    rcases cbConstNat_spec C L 0 with ⟨e, g, w0, ev0⟩
    refine ⟨e, by omega, w0, fun w => ?_⟩
    rw [ev0 w]
    simp [twosComplement, Int.ModEq]
  · refine ⟨CircuitExtends.refl C, le_add_right le_rfl, fun i => by dsimp only; split_ifs <;> exact hx _, fun w => ?_⟩
    set bits : Fin W → Bool := fun i => C.evalIdx w (x i)
    set extBits : Fin L → Bool := fun i => if h : i.1 < W then bits ⟨i.1, h⟩ else bits ⟨W - 1, by omega⟩
    have hgoal : (fun i => C.evalIdx w (if h : i.1 < W then x ⟨i.1, h⟩ else x ⟨W - 1, by omega⟩)) = extBits := by
      funext i; simp only [extBits, bits]; split_ifs <;> rfl
    rw [hgoal]
    -- Split sum at W - 1
    have hsum : (natVal extBits : ℤ) =
        (∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) +
        (if bits ⟨W - 1, by omega⟩ then ((2 : ℤ) ^ L - (2 : ℤ) ^ (W - 1)) else 0) := by
      have hgeom : ∀ (a b : ℕ), a ≤ b →
          (∑ i ∈ Finset.Ico a b, (2 : ℤ) ^ i) = (2 : ℤ) ^ b - (2 : ℤ) ^ a := by
        intro a b hab
        induction b with
        | zero =>
          have ha : a = 0 := by omega
          subst ha; simp
        | succ b ih =>
          by_cases h : a ≤ b
          · rw [Finset.sum_Ico_succ_top h, ih h, pow_succ']
            ring
          · have ha : a = b + 1 := by omega
            subst ha; simp
      unfold natVal
      push_cast
      -- Directly split Finset.range L into range (W - 1) and Ico (W - 1) L
      have h1 : (∑ i : Fin L, if extBits i then (2 : ℤ) ^ i.1 else 0) =
          ∑ j ∈ Finset.range L, if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) L]
        apply Finset.sum_congr rfl
        intro i _; simp [i.2]
      have h2 : (∑ j ∈ Finset.range L, if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) =
          (∑ j ∈ Finset.range (W - 1), if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) +
          (∑ j ∈ Finset.Ico (W - 1) L, if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega)]
      have hlow : (∑ j ∈ Finset.range (W - 1), if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) =
          ∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) (W - 1)]
        apply Finset.sum_congr rfl
        intro i _
        have hiL : i.1 < L := by omega
        have hiW : i.1 < W := by omega
        simp [hiL, extBits, hiW]
      have hhigh : (∑ j ∈ Finset.Ico (W - 1) L, if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) =
          if bits ⟨W - 1, by omega⟩ then (2 : ℤ) ^ L - (2 : ℤ) ^ (W - 1) else 0 := by
        have hstep : ∀ j ∈ Finset.Ico (W - 1) L,
            (if h : j < L then (if extBits ⟨j, h⟩ then (2 : ℤ) ^ j else 0) else 0) =
            (if bits ⟨W - 1, by omega⟩ then (2 : ℤ) ^ j else 0) := by
          intro j hj
          have hj1 := (Finset.mem_Ico.mp hj).1
          have hj2 := (Finset.mem_Ico.mp hj).2
          simp only [hj2, ↓reduceDIte, extBits]
          by_cases hlt : j < W
          · simp only [hlt, ↓reduceDIte]
            have hjeq : j = W - 1 := by omega
            subst hjeq; rfl
          · simp only [hlt, ↓reduceDIte]
        rw [Finset.sum_congr rfl hstep]
        cases bits ⟨W - 1, by omega⟩
        · simp
        · simp [hgeom (W - 1) L (by omega)]
      -- Now put together
      rw [h1, h2, hlow, hhigh]
    rw [hsum]
    unfold twosComplement
    simp only [hW, ↓reduceDIte]
    rw [Int.modEq_iff_dvd]
    cases bits ⟨W - 1, by omega⟩
    · simp
    · refine ⟨-1, ?_⟩; simp; ring

/-- Multiply an `L`-bit vector by a constant natural number `n` mod `2^L` via doubling-and-adding. -/
def cbMulConstNat (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) : ℕ → BoolCircuit × (Fin L → ℕ)
  | 0 => cbConstNat C L 0
  | 1 => (C, x)
  | n + 2 =>
    let half := cbMulConstNat C L x ((n + 2) / 2)
    let dbl := cbAdd half.1 L half.2 half.2
    if (n + 2) % 2 = 1 then cbAdd dbl.1 L dbl.2 x else dbl
termination_by n => n

lemma cbMulConstNat_spec (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) (hx : ∀ i, x i < C.numWires) :
    ∀ n : ℕ,
      let r := cbMulConstNat C L x n
      ∃ h : CircuitExtends C r.1,
        r.1.numGates ≤ C.numGates + (Nat.log 2 n + 1) * (44 * L + 2) ∧
        (∀ i, r.2 i < r.1.numWires) ∧
        ∀ (w : Fin r.1.numInputs → Bool),
          (natVal (fun i => r.1.evalIdx w (r.2 i)) : ℤ) ≡
            (n : ℤ) * (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) : ℤ)
            [ZMOD (2 : ℤ) ^ L] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      unfold cbMulConstNat
      rcases cbConstNat_spec C L 0 with ⟨e, g, w0, ev0⟩
      refine ⟨e, ?_, w0, fun w => by rw [ev0 w]; simp [Int.ModEq]⟩
      have : Nat.log 2 0 = 0 := rfl
      rw [this]; omega
    | 1 =>
      unfold cbMulConstNat
      refine ⟨CircuitExtends.refl C, Nat.le_add_right _ _, hx, fun w => by simp [Int.ModEq]⟩
    | n + 2 =>
      rw [cbMulConstNat]
      have hdiv_lt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by norm_num)
      rcases ih ((n + 2) / 2) hdiv_lt with ⟨e1, g1, w1, ev1⟩
      rcases cbAdd_spec _ L _ _ w1 w1 with ⟨e2, g2, w2, ev2⟩
      have hlog_eq : Nat.log 2 (n + 2) = Nat.log 2 ((n + 2) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have hgates_bound : (Nat.log 2 ((n + 2) / 2) + 1) * (44 * L + 2) + (22 * L + 1) + (22 * L + 1) ≤
          (Nat.log 2 (n + 2) + 1) * (44 * L + 2) := by
        rw [hlog_eq]; ring_nf; omega
      by_cases hodd : (n + 2) % 2 = 1
      · dsimp only
        rw [if_pos hodd]
        rcases cbAdd_spec _ L _ x w2 (fun i => (e1.trans e2).lt_numWires (hx i)) with ⟨e3, g3, w3, ev3⟩
        refine ⟨(e1.trans e2).trans e3, by omega, w3, ?_⟩
        intro w
        have hev3 := ev3 w
        have hev2 := ev2 (fun j => w ⟨j.1, by rw [e3.hInputs]; exact j.2⟩)
        have hev1 := ev1 (fun j => w ⟨j.1, by rw [e3.hInputs, e2.hInputs]; exact j.2⟩)
        have hx_eq := (e1.trans e2).natVal_eq x hx (fun j => w ⟨j.1, by rw [e3.hInputs]; exact j.2⟩)
        rw [hx_eq] at hev3
        have hstep := hev3.trans (Int.ModEq.add_right _ (hev2.trans (hev1.add hev1)))
        have hnat : ((n + 2 : ℕ) : ℤ) = 2 * (((n + 2) / 2 : ℕ) : ℤ) + 1 := by omega
        rw [hnat]
        have hring : (((n + 2) / 2 : ℕ) : ℤ) * (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i)) : ℤ) +
            (((n + 2) / 2 : ℕ) : ℤ) * (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i)) : ℤ) +
            (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i)) : ℤ) =
            (2 * (((n + 2) / 2 : ℕ) : ℤ) + 1) * (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [((e1.trans e2).trans e3).hInputs]; exact j.2⟩) (x i)) : ℤ) := by ring
        rw [hring] at hstep
        exact hstep
      · dsimp only
        rw [if_neg hodd]
        refine ⟨e1.trans e2, by omega, w2, ?_⟩
        intro w
        have hev2 := ev2 w
        have hev1 := ev1 (fun j => w ⟨j.1, by rw [e2.hInputs]; exact j.2⟩)
        have hstep := hev2.trans (hev1.add hev1)
        have hnat : ((n + 2 : ℕ) : ℤ) = 2 * (((n + 2) / 2 : ℕ) : ℤ) := by omega
        rw [hnat]
        have hring : (((n + 2) / 2 : ℕ) : ℤ) * (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [(e1.trans e2).hInputs]; exact j.2⟩) (x i)) : ℤ) +
            (((n + 2) / 2 : ℕ) : ℤ) * (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [(e1.trans e2).hInputs]; exact j.2⟩) (x i)) : ℤ) =
            (2 * (((n + 2) / 2 : ℕ) : ℤ)) * (natVal (fun i => C.evalIdx
              (fun j => w ⟨j.1, by rw [(e1.trans e2).hInputs]; exact j.2⟩) (x i)) : ℤ) := by ring
        rw [hring] at hstep
        exact hstep

/-- Multiply an `L`-bit vector by a constant integer `z` mod `2^L`. -/
def cbMulConstInt (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) (z : ℤ) :
    BoolCircuit × (Fin L → ℕ) :=
  let r1 := cbMulConstNat C L x z.natAbs
  if z < 0 then cbNeg r1.1 L r1.2 else r1

lemma cbMulConstInt_spec (C : BoolCircuit) (L : ℕ) (x : Fin L → ℕ) (hx : ∀ i, x i < C.numWires)
    (z : ℤ) :
    let r := cbMulConstInt C L x z
    ∃ h : CircuitExtends C r.1,
      r.1.numGates ≤ C.numGates + (Nat.log 2 z.natAbs + 2) * (44 * L + 2) ∧
      (∀ i, r.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        (natVal (fun i => r.1.evalIdx w (r.2 i)) : ℤ) ≡
          z * (natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (x i)) : ℤ)
          [ZMOD (2 : ℤ) ^ L] := by
  dsimp only [cbMulConstInt]
  rcases cbMulConstNat_spec C L x hx z.natAbs with ⟨e1, g1, w1, ev1⟩
  by_cases hneg : z < 0
  · rw [if_pos hneg]
    rcases cbNeg_spec _ L _ w1 with ⟨e2, g2, w2, ev2⟩
    have hg : (Nat.log 2 z.natAbs + 1) * (44 * L + 2) + (24 * L + 1) ≤
        (Nat.log 2 z.natAbs + 2) * (44 * L + 2) := by
      have : (Nat.log 2 z.natAbs + 2) * (44 * L + 2) =
          (Nat.log 2 z.natAbs + 1) * (44 * L + 2) + (44 * L + 2) := by ring
      omega
    refine ⟨e1.trans e2, by omega, w2, fun w => ?_⟩
    have hstep := (ev2 w).trans (Int.ModEq.neg (ev1 (fun j => w ⟨j.1, by rw [e2.hInputs]; exact j.2⟩)))
    have hz : -(z.natAbs : ℤ) = z := by omega
    rw [← neg_mul, hz] at hstep
    exact hstep
  · rw [if_neg hneg]
    have hg : (Nat.log 2 z.natAbs + 1) * (44 * L + 2) ≤
        (Nat.log 2 z.natAbs + 2) * (44 * L + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨e1, by omega, w1, fun w => ?_⟩
    have hz : (z.natAbs : ℤ) = z := by omega
    have hstep := ev1 w
    rwa [hz] at hstep

/-- Multiply a Gaussian integer `(xr, xi)` mod `2^L` by a constant `(a, b) ∈ ℤ × ℤ`. -/
def cbMulGaussConst (C : BoolCircuit) (L : ℕ) (xr xi : Fin L → ℕ) (a b : ℤ) :
    BoolCircuit × (Fin L → ℕ) × (Fin L → ℕ) :=
  let r1 := cbMulConstInt C L xr a
  let r2 := cbMulConstInt r1.1 L xi b
  let r3 := cbSub r2.1 L r1.2 r2.2
  let r4 := cbMulConstInt r3.1 L xr b
  let r5 := cbMulConstInt r4.1 L xi a
  let r6 := cbAdd r5.1 L r4.2 r5.2
  (r6.1, r3.2, r6.2)

lemma cbMulGaussConst_spec (C : BoolCircuit) (L : ℕ) (xr xi : Fin L → ℕ)
    (hxr : ∀ i, xr i < C.numWires) (hxi : ∀ i, xi i < C.numWires) (a b : ℤ) :
    let r := cbMulGaussConst C L xr xi a b
    ∃ h : CircuitExtends C r.1,
      r.1.numGates ≤ C.numGates +
        (2 * (Nat.log 2 a.natAbs + 2) + 2 * (Nat.log 2 b.natAbs + 2) + 2) * (46 * L + 2) ∧
      (∀ i, r.2.1 i < r.1.numWires) ∧ (∀ i, r.2.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        let X : ℤ := natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (xr i))
        let Y : ℤ := natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (xi i))
        (natVal (fun i => r.1.evalIdx w (r.2.1 i)) : ℤ) ≡ a * X - b * Y [ZMOD (2 : ℤ) ^ L] ∧
        (natVal (fun i => r.1.evalIdx w (r.2.2 i)) : ℤ) ≡ b * X + a * Y [ZMOD (2 : ℤ) ^ L] := by
  dsimp only [cbMulGaussConst]
  rcases cbMulConstInt_spec C L xr hxr a with ⟨e1, g1, w1, ev1⟩
  rcases cbMulConstInt_spec _ L xi (fun i => e1.lt_numWires (hxi i)) b with ⟨e2, g2, w2, ev2⟩
  rcases cbSub_spec _ L _ _ (fun i => e2.lt_numWires (w1 i)) w2 with ⟨e3, g3, w3, ev3⟩
  have e123 := (e1.trans e2).trans e3
  rcases cbMulConstInt_spec _ L xr (fun i => e123.lt_numWires (hxr i)) b with ⟨e4, g4, w4, ev4⟩
  have e1234 := e123.trans e4
  rcases cbMulConstInt_spec _ L xi (fun i => e1234.lt_numWires (hxi i)) a with ⟨e5, g5, w5, ev5⟩
  rcases cbAdd_spec _ L _ _ (fun i => e5.lt_numWires (w4 i)) w5 with ⟨e6, g6, w6, ev6⟩
  have e456 := (e4.trans e5).trans e6
  have eall := e123.trans e456
  have hgb :
      (Nat.log 2 a.natAbs + 2) * (44 * L + 2) + (Nat.log 2 b.natAbs + 2) * (44 * L + 2) +
        (46 * L + 2) + (Nat.log 2 b.natAbs + 2) * (44 * L + 2) +
        (Nat.log 2 a.natAbs + 2) * (44 * L + 2) + (22 * L + 1) ≤
      (2 * (Nat.log 2 a.natAbs + 2) + 2 * (Nat.log 2 b.natAbs + 2) + 2) * (46 * L + 2) := by
    nlinarith
  refine ⟨eall, by omega, fun i => e456.lt_numWires (w3 i), w6, fun w => ?_⟩
  constructor
  · rw [e456.natVal_eq _ w3 w]
    have h3 := ev3 (fun j => w ⟨j.1, by rw [e456.hInputs]; exact j.2⟩)
    rw [e2.natVal_eq _ w1 _] at h3
    have h1 := ev1 (fun j => w ⟨j.1, by rw [e456.hInputs, e3.hInputs, e2.hInputs]; exact j.2⟩)
    have h2 := ev2 (fun j => w ⟨j.1, by rw [e456.hInputs, e3.hInputs]; exact j.2⟩)
    rw [e1.natVal_eq xi hxi _] at h2
    exact h3.trans (h1.sub h2)
  · have h6 := ev6 w
    rw [e5.natVal_eq _ w4 _] at h6
    have h4 := ev4 (fun j => w ⟨j.1, by rw [e6.hInputs, e5.hInputs]; exact j.2⟩)
    have h5 := ev5 (fun j => w ⟨j.1, by rw [e6.hInputs]; exact j.2⟩)
    rw [e123.natVal_eq xr hxr _] at h4
    rw [e1234.natVal_eq xi hxi _] at h5
    exact h6.trans (h4.add h5)

/-! ### 5C: Building the term-evaluation circuit, level table, and block semantics -/

/-- Multiply Gaussian integer `(xr, xi)` by `∏_{e < j} (if α_e then conj(hatV_e) else q_e)` mod `2^L`. -/
def cbTermProdLoop {m : ℕ} (C : BoolCircuit) (L : ℕ)
    (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ) (alphas : Fin m → ℕ)
    (xr xi : Fin L → ℕ) : (j : ℕ) → j ≤ m → BoolCircuit × (Fin L → ℕ) × (Fin L → ℕ)
  | 0, _ => (C, xr, xi)
  | j + 1, hj =>
    let rPrev := cbTermProdLoop C L hatVs qs alphas xr xi j (by omega)
    let e : Fin m := ⟨j, hj⟩
    let r1 := cbMulGaussConst rPrev.1 L rPrev.2.1 rPrev.2.2 (hatVs e).1 (-(hatVs e).2)
    let r0 := cbMulGaussConst r1.1 L rPrev.2.1 rPrev.2.2 (qs e : ℤ) 0
    let rmR := cbMuxVec r0.1 (alphas e) L r1.2.1 r0.2.1
    let rmI := cbMuxVec rmR.1 (alphas e) L r1.2.2 r0.2.2
    (rmI.1, rmR.2, rmI.2)

/-- Exact Gaussian integer product `∏_{e < j} (if α_e then conj(hatV_e) else q_e)` as a pair `(Re, Im)`. -/
def gaussProdPrefix {m : ℕ} (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ) (alphas : Fin m → Bool) :
    (j : ℕ) → j ≤ m → ℤ × ℤ
  | 0, _ => (1, 0)
  | j + 1, hj =>
    let (X, Y) := gaussProdPrefix hatVs qs alphas j (by omega)
    let e : Fin m := ⟨j, hj⟩
    if alphas e then
      let a := (hatVs e).1
      let b := -(hatVs e).2
      (a * X - b * Y, b * X + a * Y)
    else
      ((qs e : ℤ) * X, (qs e : ℤ) * Y)

lemma gaussProdPrefix_toComplex {m : ℕ} (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ)
    (alphas : Fin m → Bool) :
    ∀ (j : ℕ) (hj : j ≤ m),
      (GaussianRat.ofIntPair (gaussProdPrefix hatVs qs alphas j hj)).toComplex =
        ∏ e : Fin j,
          if alphas ⟨e.1, by omega⟩ then
            (GaussianRat.ofIntPair (hatVs ⟨e.1, by omega⟩)).conj.toComplex
          else ((qs ⟨e.1, by omega⟩ : ℕ) : ℂ) := by
  intro j
  induction j with
  | zero =>
    intro _
    apply Complex.ext <;> simp [gaussProdPrefix, GaussianRat.ofIntPair, GaussianRat.toComplex]
  | succ j ih =>
    intro hj
    rw [Fin.prod_univ_castSucc]
    have hprev := ih (by omega)
    simp only [gaussProdPrefix, Fin.val_castSucc, Fin.val_last]
    set X := (gaussProdPrefix hatVs qs alphas j (by omega)).1
    set Y := (gaussProdPrefix hatVs qs alphas j (by omega)).2
    rw [← hprev]
    cases alphas ⟨j, hj⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Complex.ext <;> simp [GaussianRat.ofIntPair, GaussianRat.toComplex] <;> ring
    · simp only [↓reduceIte]
      apply Complex.ext <;> simp [GaussianRat.ofIntPair, GaussianRat.toComplex, GaussianRat.conj] <;> ring

lemma gaussProdPrefix_bound {m : ℕ} (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ)
    (alphas : Fin m → Bool) (B : ℕ)
    (hB : ∀ e : Fin m, (hatVs e).1.natAbs ≤ B ∧ (hatVs e).2.natAbs ≤ B ∧ qs e ≤ B) :
    ∀ (j : ℕ) (hj : j ≤ m),
      (gaussProdPrefix hatVs qs alphas j hj).1.natAbs ≤ (2 * B) ^ j ∧
      (gaussProdPrefix hatVs qs alphas j hj).2.natAbs ≤ (2 * B) ^ j := by
  intro j
  induction j with
  | zero =>
    intro _; simp [gaussProdPrefix]
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨hX, hY⟩
    set e : Fin m := ⟨j, hj⟩
    rcases hB e with ⟨ha, hb, hq⟩
    simp only [gaussProdPrefix]
    set X := (gaussProdPrefix hatVs qs alphas j (by omega)).1
    set Y := (gaussProdPrefix hatVs qs alphas j (by omega)).2
    cases alphas e
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
      constructor
      · have h1 : qs e * X.natAbs ≤ B * (2 * B) ^ j := Nat.mul_le_mul hq hX
        have h2 : B * (2 * B) ^ j ≤ (2 * B) ^ j * (2 * B) := by
          have : (2 * B) ^ j * (2 * B) = 2 * (B * (2 * B) ^ j) := by ring
          omega
        change qs e * X.natAbs ≤ _
        omega
      · have h1 : qs e * Y.natAbs ≤ B * (2 * B) ^ j := Nat.mul_le_mul hq hY
        have h2 : B * (2 * B) ^ j ≤ (2 * B) ^ j * (2 * B) := by
          have : (2 * B) ^ j * (2 * B) = 2 * (B * (2 * B) ^ j) := by ring
          omega
        change qs e * Y.natAbs ≤ _
        omega
    · simp only [↓reduceIte, pow_succ]
      have h1 : ((hatVs e).1 * X).natAbs ≤ B * (2 * B) ^ j := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hX
      have h2 : (-(hatVs e).2 * Y).natAbs ≤ B * (2 * B) ^ j := by
        rw [Int.natAbs_mul, Int.natAbs_neg]; exact Nat.mul_le_mul hb hY
      have h3 : (-(hatVs e).2 * X).natAbs ≤ B * (2 * B) ^ j := by
        rw [Int.natAbs_mul, Int.natAbs_neg]; exact Nat.mul_le_mul hb hX
      have h4 : ((hatVs e).1 * Y).natAbs ≤ B * (2 * B) ^ j := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hY
      constructor
      · have htri := Int.natAbs_sub_le ((hatVs e).1 * X) (-(hatVs e).2 * Y)
        nlinarith
      · have htri := Int.natAbs_add_le (-(hatVs e).2 * X) ((hatVs e).1 * Y)
        nlinarith

lemma cbTermProdLoop_spec {m : ℕ} (C : BoolCircuit) (L : ℕ)
    (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ) (alphas : Fin m → ℕ)
    (xr xi : Fin L → ℕ) (B : ℕ)
    (hB : ∀ e : Fin m, (hatVs e).1.natAbs ≤ B ∧ (hatVs e).2.natAbs ≤ B ∧ qs e ≤ B)
    (halphas : ∀ e : Fin m, alphas e < C.numWires)
    (hxr : ∀ i, xr i < C.numWires) (hxi : ∀ i, xi i < C.numWires) :
    ∀ (j : ℕ) (hj : j ≤ m),
      let r := cbTermProdLoop C L hatVs qs alphas xr xi j hj
      ∃ h : CircuitExtends C r.1,
        r.1.numGates ≤ C.numGates + j * ((8 * (Nat.log 2 B + 2) + 5) * (46 * L + 2)) ∧
        (∀ i, r.2.1 i < r.1.numWires) ∧ (∀ i, r.2.2 i < r.1.numWires) ∧
        ∀ (w : Fin r.1.numInputs → Bool),
          let X0 : ℤ := natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (xr i))
          let Y0 : ℤ := natVal (fun i => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (xi i))
          let (P, Q) := gaussProdPrefix hatVs qs
            (fun e => C.evalIdx (fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩) (alphas e)) j hj
          (natVal (fun i => r.1.evalIdx w (r.2.1 i)) : ℤ) ≡ P * X0 - Q * Y0 [ZMOD (2 : ℤ) ^ L] ∧
          (natVal (fun i => r.1.evalIdx w (r.2.2 i)) : ℤ) ≡ Q * X0 + P * Y0 [ZMOD (2 : ℤ) ^ L] := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨CircuitExtends.refl C, by simp [cbTermProdLoop], hxr, hxi, fun w => ?_⟩
    simp [cbTermProdLoop, gaussProdPrefix, Int.ModEq]
  | succ j ih =>
    intro hj
    dsimp only [cbTermProdLoop]
    rcases ih (by omega) with ⟨ep, gp, wpr, wpi, evp⟩
    set e : Fin m := ⟨j, hj⟩
    rcases cbMulGaussConst_spec _ L _ _ wpr wpi (hatVs e).1 (-(hatVs e).2) with ⟨e1, g1, w1r, w1i, ev1⟩
    rcases cbMulGaussConst_spec _ L _ _ (fun i => e1.lt_numWires (wpr i))
      (fun i => e1.lt_numWires (wpi i)) (qs e : ℤ) 0 with ⟨e0, g0, w0r, w0i, ev0⟩
    have e_p10 := (ep.trans e1).trans e0
    rcases cbMuxVec_spec _ (alphas e) L _ _ (e_p10.lt_numWires (halphas e))
      (fun i => e0.lt_numWires (w1r i)) w0r with ⟨emR, gmR, wmR, evmR⟩
    have e_p10R := e_p10.trans emR
    rcases cbMuxVec_spec _ (alphas e) L _ _ (e_p10R.lt_numWires (halphas e))
      (fun i => (e0.trans emR).lt_numWires (w1i i)) (fun i => emR.lt_numWires (w0i i)) with ⟨emI, gmI, wmI, evmI⟩
    have eall := e_p10R.trans emI
    have hlog_a : Nat.log 2 (hatVs e).1.natAbs ≤ Nat.log 2 B := Nat.log_mono_right (hB e).1
    have hlog_b : Nat.log 2 (-(hatVs e).2).natAbs ≤ Nat.log 2 B := by
      rw [Int.natAbs_neg]; exact Nat.log_mono_right (hB e).2.1
    have hlog_q : Nat.log 2 (qs e : ℤ).natAbs ≤ Nat.log 2 B := by
      rw [Int.natAbs_natCast]; exact Nat.log_mono_right (hB e).2.2
    have hlog_0 : Nat.log 2 (0 : ℤ).natAbs ≤ Nat.log 2 B := Nat.log_mono_right (Nat.zero_le B)
    have hstep_gates :
        (2 * (Nat.log 2 (hatVs e).1.natAbs + 2) + 2 * (Nat.log 2 (-(hatVs e).2).natAbs + 2) + 2) * (46 * L + 2) +
        (2 * (Nat.log 2 (qs e : ℤ).natAbs + 2) + 2 * (Nat.log 2 (0 : ℤ).natAbs + 2) + 2) * (46 * L + 2) +
        7 * L + 7 * L ≤ (8 * (Nat.log 2 B + 2) + 5) * (46 * L + 2) := by
      nlinarith
    have htot_gates : (j + 1) * ((8 * (Nat.log 2 B + 2) + 5) * (46 * L + 2)) =
        j * ((8 * (Nat.log 2 B + 2) + 5) * (46 * L + 2)) + (8 * (Nat.log 2 B + 2) + 5) * (46 * L + 2) := by
      ring
    refine ⟨eall, by omega, fun i => emI.lt_numWires (wmR i), wmI, fun w => ?_⟩
    set wC : Fin C.numInputs → Bool := fun k => w ⟨k.1, by rw [eall.hInputs]; exact k.2⟩
    set X0 : ℤ := (natVal (fun i => C.evalIdx wC (xr i)) : ℤ)
    set Y0 : ℤ := (natVal (fun i => C.evalIdx wC (xi i)) : ℤ)
    set P : ℤ := (gaussProdPrefix hatVs qs (fun e' => C.evalIdx wC (alphas e')) j (by omega)).1
    set Q : ℤ := (gaussProdPrefix hatVs qs (fun e' => C.evalIdx wC (alphas e')) j (by omega)).2
    have hp := evp (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 ((e1.trans e0).trans (emR.trans emI)).hInputs.symm⟩)
    rcases hp with ⟨hpR, hpI⟩
    have h1 := ev1 (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 (e0.trans (emR.trans emI)).hInputs.symm⟩)
    rcases h1 with ⟨h1R, h1I⟩
    have h0 := ev0 (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 (emR.trans emI).hInputs.symm⟩)
    rcases h0 with ⟨h0R, h0I⟩
    rw [e1.natVal_eq _ wpr _, e1.natVal_eq _ wpi _] at h0R h0I
    have hmR := evmR (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 emI.hInputs.symm⟩)
    rw [e0.natVal_eq _ w1r _] at hmR
    have hmI := evmI w
    rw [(e0.trans emR).natVal_eq _ w1i _, emR.natVal_eq _ w0i _] at hmI
    have hselR : (cbMulGaussConst _ L _ _ (qs e : ℤ) 0).1.evalIdx
        (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 (emR.trans emI).hInputs.symm⟩) (alphas e) =
        C.evalIdx wC (alphas e) :=
      e_p10.evalIdx_eq_of_eq _ (halphas e)
    have hselI : (cbMuxVec _ (alphas e) L _ _).1.evalIdx
        (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 emI.hInputs.symm⟩) (alphas e) =
        C.evalIdx wC (alphas e) :=
      e_p10R.evalIdx_eq_of_eq _ (halphas e)
    rw [emI.natVal_eq _ wmR w, hmR, hselR]
    rw [hmI, hselI]
    simp only [gaussProdPrefix]
    cases hα : C.evalIdx wC (alphas e)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · have hzero : (0 : ℤ) * (natVal (fun i => (cbTermProdLoop C L hatVs qs alphas xr xi j (by omega)).1.evalIdx
              (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 ((e1.trans e0).trans (emR.trans emI)).hInputs.symm⟩)
              ((cbTermProdLoop C L hatVs qs alphas xr xi j (by omega)).2.2 i)) : ℤ) ≡ 0 [ZMOD (2 : ℤ) ^ L] := by
          simp [Int.ModEq]
        have hstep := h0R.trans ((Int.ModEq.mul_left (qs e : ℤ) hpR).sub hzero)
        have hring : (qs e : ℤ) * (P * X0 - Q * Y0) - 0 =
            (qs e : ℤ) * P * X0 - (qs e : ℤ) * Q * Y0 := by ring
        rw [hring] at hstep
        exact hstep
      · have hzero : (0 : ℤ) * (natVal (fun i => (cbTermProdLoop C L hatVs qs alphas xr xi j (by omega)).1.evalIdx
              (fun k => w ⟨k.1, Nat.lt_of_lt_of_eq k.2 ((e1.trans e0).trans (emR.trans emI)).hInputs.symm⟩)
              ((cbTermProdLoop C L hatVs qs alphas xr xi j (by omega)).2.1 i)) : ℤ) ≡ 0 [ZMOD (2 : ℤ) ^ L] := by
          simp [Int.ModEq]
        have hstep := h0I.trans (hzero.add (Int.ModEq.mul_left (qs e : ℤ) hpI))
        have hring : 0 + (qs e : ℤ) * (Q * X0 + P * Y0) =
            (qs e : ℤ) * Q * X0 + (qs e : ℤ) * P * Y0 := by ring
        rw [hring] at hstep
        exact hstep
    · simp only [↓reduceIte]
      constructor
      · have hstep := h1R.trans ((Int.ModEq.mul_left (hatVs e).1 hpR).sub (Int.ModEq.mul_left (-(hatVs e).2) hpI))
        have hring : (hatVs e).1 * (P * X0 - Q * Y0) - -(hatVs e).2 * (Q * X0 + P * Y0) =
            ((hatVs e).1 * P - -(hatVs e).2 * Q) * X0 - (-(hatVs e).2 * P + (hatVs e).1 * Q) * Y0 := by ring
        rw [hring] at hstep
        exact hstep
      · have hstep := h1I.trans ((Int.ModEq.mul_left (-(hatVs e).2) hpR).add (Int.ModEq.mul_left (hatVs e).1 hpI))
        have hring : -(hatVs e).2 * (P * X0 - Q * Y0) + (hatVs e).1 * (Q * X0 + P * Y0) =
            (-(hatVs e).2 * P + (hatVs e).1 * Q) * X0 + ((hatVs e).1 * P - -(hatVs e).2 * Q) * Y0 := by ring
        rw [hring] at hstep
        exact hstep

/-- Build the circuit computing `N_t(w) = (if neg then +h else -h) * ∏ (if α_e then conj(hatV_e) else q_e)` mod `2^L`. -/
def cbTermN {m coeffWidth numWires : ℕ} (C : BoolCircuit) (L : ℕ)
    (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ)
    (spec : RowTermSpec numWires m coeffWidth) (neg : Bool) :
    BoolCircuit × (Fin L → ℕ) × (Fin L → ℕ) :=
  let rExt := cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)
  let rRe0 := if neg then rExt else cbNeg rExt.1 L rExt.2
  let rIm0 := cbConstNat rRe0.1 L 0
  cbTermProdLoop rIm0.1 L hatVs qs (fun e => (spec.alphaWires e).1) rRe0.2 rIm0.2 m le_rfl

lemma cbTermN_spec {m coeffWidth numWires : ℕ} (C : BoolCircuit) (L : ℕ)
    (hWL : coeffWidth ≤ L)
    (hatVs : Fin m → ℤ × ℤ) (qs : Fin m → ℕ) (B : ℕ)
    (hB : ∀ e : Fin m, (hatVs e).1.natAbs ≤ B ∧ (hatVs e).2.natAbs ≤ B ∧ qs e ≤ B)
    (spec : RowTermSpec numWires m coeffWidth) (neg : Bool)
    (hWires : numWires ≤ C.numWires) :
    let r := cbTermN C L hatVs qs spec neg
    ∃ h : CircuitExtends C r.1,
      r.1.numGates ≤ C.numGates + (26 * L + 1) + m * ((8 * (Nat.log 2 B + 2) + 5) * (46 * L + 2)) ∧
      (∀ i, r.2.1 i < r.1.numWires) ∧ (∀ i, r.2.2 i < r.1.numWires) ∧
      ∀ (w : Fin r.1.numInputs → Bool),
        let wC : Fin C.numInputs → Bool := fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩
        let h0 : ℤ := twosComplement (fun b => C.evalIdx wC (spec.coeffWires b).1)
        let hSigned : ℤ := if neg then h0 else -h0
        let (P, Q) := gaussProdPrefix hatVs qs (fun e => C.evalIdx wC (spec.alphaWires e).1) m le_rfl
        (natVal (fun i => r.1.evalIdx w (r.2.1 i)) : ℤ) ≡ hSigned * P [ZMOD (2 : ℤ) ^ L] ∧
        (natVal (fun i => r.1.evalIdx w (r.2.2 i)) : ℤ) ≡ hSigned * Q [ZMOD (2 : ℤ) ^ L] := by
  dsimp only [cbTermN]
  have hcoeff : ∀ b, (spec.coeffWires b).1 < C.numWires := fun b => lt_of_lt_of_le (spec.coeffWires b).2 hWires
  have halpha : ∀ e, (spec.alphaWires e).1 < C.numWires := fun e => lt_of_lt_of_le (spec.alphaWires e).2 hWires
  rcases cbSignExtend_spec C hWL (fun b => (spec.coeffWires b).1) hcoeff with ⟨eExt, gExt, wExt, evExt⟩
  have hRe0 :
      let rRe0 := if neg then cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)
        else cbNeg (cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)).1 L
          (cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)).2
      ∃ eRe : CircuitExtends C rRe0.1,
        rRe0.1.numGates ≤ C.numGates + (25 * L + 1) ∧
        (∀ i, rRe0.2 i < rRe0.1.numWires) ∧
        ∀ (w : Fin rRe0.1.numInputs → Bool),
          (natVal (fun i => rRe0.1.evalIdx w (rRe0.2 i)) : ℤ) ≡
            (if neg then
              twosComplement (fun b => C.evalIdx (fun j => w ⟨j.1, by rw [eRe.hInputs]; exact j.2⟩) (spec.coeffWires b).1)
             else
              -twosComplement (fun b => C.evalIdx (fun j => w ⟨j.1, by rw [eRe.hInputs]; exact j.2⟩) (spec.coeffWires b).1))
            [ZMOD (2 : ℤ) ^ L] := by
    cases neg
    · dsimp only
      rw [if_neg Bool.false_ne_true]
      rcases cbNeg_spec _ L _ wExt with ⟨eN, gN, wN, evN⟩
      refine ⟨eExt.trans eN, by omega, wN, fun w => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (evN w).trans (Int.ModEq.neg (evExt (fun j => w ⟨j.1, by rw [eN.hInputs]; exact j.2⟩)))
    · dsimp only
      rw [if_pos rfl]
      refine ⟨eExt, by omega, wExt, fun w => ?_⟩
      simp only [↓reduceIte]
      exact evExt w
  rcases hRe0 with ⟨eRe, gRe, wRe, evRe⟩
  set rRe0 := if neg then cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)
    else cbNeg (cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)).1 L
      (cbSignExtend C coeffWidth L (fun b => (spec.coeffWires b).1)).2
  rcases cbConstNat_spec rRe0.1 L 0 with ⟨eIm, gIm, wIm, evIm⟩
  have ePre := eRe.trans eIm
  rcases cbTermProdLoop_spec (cbConstNat rRe0.1 L 0).1 L hatVs qs (fun e => (spec.alphaWires e).1)
    rRe0.2 (cbConstNat rRe0.1 L 0).2 B hB
    (fun e => ePre.lt_numWires (halpha e))
    (fun i => eIm.lt_numWires (wRe i)) wIm m le_rfl with ⟨eLoop, gLoop, wLoopR, wLoopI, evLoop⟩
  refine ⟨ePre.trans eLoop, by omega, wLoopR, wLoopI, fun w => ?_⟩
  rcases evLoop w with ⟨hLR, hLI⟩
  have hY0 : (natVal (fun i => (cbConstNat rRe0.1 L 0).1.evalIdx
      (fun j => w ⟨j.1, Nat.lt_of_lt_of_eq j.2 eLoop.hInputs.symm⟩) ((cbConstNat rRe0.1 L 0).2 i)) : ℤ) = 0 := by
    rw [evIm]; simp
  have hX0 := evRe (fun j => w ⟨j.1, Nat.lt_of_lt_of_eq j.2 (eIm.trans eLoop).hInputs.symm⟩)
  rw [eIm.natVal_eq rRe0.2 wRe _] at hLR hLI
  rw [hY0, mul_zero, sub_zero] at hLR
  rw [hY0, mul_zero, add_zero] at hLI
  have halpha_eq : (fun e => (cbConstNat rRe0.1 L 0).1.evalIdx
        (fun j => w ⟨j.1, Nat.lt_of_lt_of_eq j.2 eLoop.hInputs.symm⟩) (spec.alphaWires e).1) =
      (fun e => C.evalIdx (fun j => w ⟨j.1, Nat.lt_of_lt_of_eq j.2 (ePre.trans eLoop).hInputs.symm⟩) (spec.alphaWires e).1) := by
    funext e; exact ePre.evalIdx_eq_of_eq _ (halpha e)
  rw [halpha_eq] at hLR hLI
  constructor
  · have h1 := hLR.trans (Int.ModEq.mul_left _ hX0)
    rw [mul_comm] at h1
    exact h1
  · have h2 := hLI.trans (Int.ModEq.mul_left _ hX0)
    rw [mul_comm] at h2
    exact h2

/-! ### 5D: Schedule, adjusted vectors, bit-width, level table, and `compileWeakRowSystem` -/

/-- Items in the evaluate–checkpoint–reset schedule of Lemma 4.8. -/
inductive SchedItem (S : WeakRowSystem) where
  | term (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth) (neg : Bool)
  | checkpoint (rowIdx : Fin S.k)

def rowSched (S : WeakRowSystem) (j : Fin S.k) : List (SchedItem S) :=
  let evals := (S.rowTerms j).map fun spec => SchedItem.term spec false
  if j.1 + 1 < S.k then
    evals ++ [SchedItem.checkpoint j] ++ (S.rowTerms j).map fun spec => SchedItem.term spec true
  else
    evals

def fullSched (S : WeakRowSystem) : List (SchedItem S) :=
  (List.finRange S.k).flatMap (rowSched S)

def countTerms {S : WeakRowSystem} : List (SchedItem S) → ℕ
  | [] => 0
  | .term _ _ :: rest => 1 + countTerms rest
  | .checkpoint _ :: rest => countTerms rest

lemma countTerms_append {S : WeakRowSystem} (l₁ l₂ : List (SchedItem S)) :
    countTerms (l₁ ++ l₂) = countTerms l₁ + countTerms l₂ := by
  induction l₁ with
  | nil => simp [countTerms]
  | cons x xs ih =>
    cases x
    · simp [countTerms, ih]; omega
    · simp [countTerms, ih]

lemma countTerms_map_term {S : WeakRowSystem}
    (ts : List (RowTermSpec S.circuit.numWires S.m S.coeffWidth)) (neg : Bool) :
    countTerms (ts.map fun spec => SchedItem.term spec neg) = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [countTerms, ih]; omega

lemma countTerms_fullSched_pos (S : WeakRowSystem) : 1 ≤ countTerms (fullSched S) := by
  unfold fullSched
  have h0 : (⟨0, S.hk⟩ : Fin S.k) ∈ List.finRange S.k := List.mem_finRange _
  have hle : countTerms (rowSched S ⟨0, S.hk⟩) ≤ countTerms ((List.finRange S.k).flatMap (rowSched S)) := by
    have haux : ∀ (l : List (Fin S.k)), ⟨0, S.hk⟩ ∈ l →
        countTerms (rowSched S ⟨0, S.hk⟩) ≤ countTerms (l.flatMap (rowSched S)) := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a as ih =>
        rw [List.flatMap_cons, countTerms_append]
        rcases List.mem_cons.mp hl with rfl | hmem
        · omega
        · have := ih hmem; omega
    exact haux _ h0
  have hrow : 1 ≤ countTerms (rowSched S ⟨0, S.hk⟩) := by
    unfold rowSched
    have hne := S.rowNonempty ⟨0, S.hk⟩
    split_ifs
    · rw [countTerms_append, countTerms_append, countTerms_map_term, countTerms_map_term]
      omega
    · rw [countTerms_map_term]; omega
  omega

/-- Small-angle adjusted vectors `v_e` at precision `2 * M`, and their cleared denominators `q_e`, `hatV_e`. -/
def adjV (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) : GaussianRat :=
  (S.vecs e).angleAdjustVec (2 * M)

def adjQ (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) : ℕ :=
  (adjV S M e).re.den * (adjV S M e).im.den

def adjHat (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) : ℤ × ℤ :=
  ((adjV S M e).re.num * ((adjV S M e).im.den : ℤ),
   (adjV S M e).im.num * ((adjV S M e).re.den : ℤ))

def adjQProd (S : WeakRowSystem) (M : ℕ) : ℕ :=
  ∏ e : Fin S.m, adjQ S M e

lemma adjQ_pos (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) : 0 < adjQ S M e :=
  Nat.mul_pos (adjV S M e).re.den_pos (adjV S M e).im.den_pos

lemma adjQProd_pos (S : WeakRowSystem) (M : ℕ) : 0 < adjQProd S M := by
  unfold adjQProd
  exact Finset.prod_pos fun e _ => adjQ_pos S M e

lemma adjHat_toComplex_eq (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) :
    (GaussianRat.ofIntPair (adjHat S M e)).toComplex =
      ((adjQ S M e : ℕ) : ℂ) * (adjV S M e).toComplex := by
  set v := adjV S M e
  have hre : (v.re.num * (v.im.den : ℤ) : ℚ) = ((v.re.den * v.im.den : ℕ) : ℚ) * v.re := by
    have hden : (v.re.den : ℚ) ≠ 0 := by exact_mod_cast v.re.den_nz
    conv_rhs => arg 2; rw [← v.re.num_div_den]
    push_cast
    field_simp [hden]
  have him : (v.im.num * (v.re.den : ℤ) : ℚ) = ((v.re.den * v.im.den : ℕ) : ℚ) * v.im := by
    have hden : (v.im.den : ℚ) ≠ 0 := by exact_mod_cast v.im.den_nz
    conv_rhs => arg 2; rw [← v.im.num_div_den]
    push_cast
    field_simp [hden]
  have hre_r : ((v.re.num * (v.im.den : ℤ) : ℤ) : ℝ) = ((v.re.den * v.im.den : ℕ) : ℝ) * (v.re : ℝ) := by
    exact_mod_cast hre
  have him_r : ((v.im.num * (v.re.den : ℤ) : ℤ) : ℝ) = ((v.re.den * v.im.den : ℕ) : ℝ) * (v.im : ℝ) := by
    exact_mod_cast him
  apply Complex.ext
  · simp only [GaussianRat.ofIntPair, GaussianRat.toComplex, adjHat, adjQ, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact hre_r
  · simp only [GaussianRat.ofIntPair, GaussianRat.toComplex, adjHat, adjQ, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact him_r

/-- Coarse upper bound on `‖u_e‖^2 + 1` across all `e : Fin S.m`. -/
def maxNormSq (S : WeakRowSystem) : ℕ :=
  ∑ e : Fin S.m, ((S.vecs e).normSq + 1)

lemma normSq_add_one_le_maxNormSq (S : WeakRowSystem) (e : Fin S.m) :
    (S.vecs e).normSq + 1 ≤ maxNormSq S := by
  unfold maxNormSq
  exact Finset.single_le_sum (f := fun e' : Fin S.m => (S.vecs e').normSq + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

/-- Uniform upper bound on `|(adjHat S M e).1|`, `|(adjHat S M e).2|`, and `adjQ S M e`. -/
def factorBound (S : WeakRowSystem) (M : ℕ) : ℕ :=
  1024 * M ^ 4 * (maxNormSq S + 1) ^ 5

lemma adj_factor_bound (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M) (e : Fin S.m) :
    (adjHat S M e).1.natAbs ≤ factorBound S M ∧
    (adjHat S M e).2.natAbs ≤ factorBound S M ∧
    adjQ S M e ≤ factorBound S M := by
  have h2M : 4 ≤ 2 * M := by omega
  rcases (S.vecs e).angleAdjustVec_den_le h2M with ⟨hd1, hd2⟩
  have hns : (S.vecs e).normSq + 1 ≤ maxNormSq S + 1 :=
    le_trans (normSq_add_one_le_maxNormSq S e) (Nat.le_succ _)
  have hns_sq : ((S.vecs e).normSq + 1) ^ 2 ≤ (maxNormSq S + 1) ^ 2 := Nat.pow_le_pow_left hns 2
  have hd1' : (adjV S M e).re.den ≤ 32 * M ^ 2 * (maxNormSq S + 1) ^ 2 := by
    have : 8 * (2 * M) ^ 2 * ((S.vecs e).normSq + 1) ^ 2 = 32 * M ^ 2 * ((S.vecs e).normSq + 1) ^ 2 := by ring
    have hmul := Nat.mul_le_mul_left (32 * M ^ 2) hns_sq
    unfold adjV
    omega
  have hd2' : (adjV S M e).im.den ≤ 32 * M ^ 2 * (maxNormSq S + 1) ^ 2 := by
    have : 8 * (2 * M) ^ 2 * ((S.vecs e).normSq + 1) ^ 2 = 32 * M ^ 2 * ((S.vecs e).normSq + 1) ^ 2 := by ring
    have hmul := Nat.mul_le_mul_left (32 * M ^ 2) hns_sq
    unfold adjV
    omega
  have hq_le : adjQ S M e ≤ 1024 * M ^ 4 * (maxNormSq S + 1) ^ 4 := by
    unfold adjQ
    have hmul := Nat.mul_le_mul hd1' hd2'
    have hring : 32 * M ^ 2 * (maxNormSq S + 1) ^ 2 * (32 * M ^ 2 * (maxNormSq S + 1) ^ 2) =
        1024 * M ^ 4 * (maxNormSq S + 1) ^ 4 := by ring
    omega
  have hq_fb : adjQ S M e ≤ factorBound S M := by
    unfold factorBound
    have : 1 ≤ maxNormSq S + 1 := by omega
    have hpow : (maxNormSq S + 1) ^ 4 ≤ (maxNormSq S + 1) ^ 5 :=
      Nat.pow_le_pow_right this (by omega)
    have := Nat.mul_le_mul_left (1024 * M ^ 4) hpow
    omega
  -- Bound |hatV.1| and |hatV.2| via normSq = (S.vecs e).normSq
  have hnorm_sq : ((adjHat S M e).1.natAbs : ℕ) ^ 2 + ((adjHat S M e).2.natAbs : ℕ) ^ 2 =
      (adjQ S M e) ^ 2 * (S.vecs e).normSq := by
    have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) (adjHat_toComplex_eq S M e)
    simp only [norm_mul, mul_pow, Complex.norm_natCast] at h1
    rw [GaussianRat.norm_toComplex_sq, GaussianRat.norm_toComplex_sq] at h1
    have hv_ns : (adjV S M e).normSq = ((S.vecs e).normSq : ℚ) :=
      (S.vecs e).angleAdjustVec_normSq (2 * M)
    rw [hv_ns] at h1
    simp only [GaussianRat.ofIntPair, GaussianRat.normSq] at h1
    have h2 : (((adjHat S M e).1.natAbs : ℕ) ^ 2 + ((adjHat S M e).2.natAbs : ℕ) ^ 2 : ℝ) =
        ((adjQ S M e : ℕ) ^ 2 * (S.vecs e).normSq : ℝ) := by
      have hre : ((adjHat S M e).1 : ℝ) ^ 2 = ((adjHat S M e).1.natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
      have him : ((adjHat S M e).2 : ℝ) ^ 2 = ((adjHat S M e).2.natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
      push_cast at h1 ⊢
      linarith
    exact_mod_cast h2
  have hbound_coord : ∀ c : ℕ, c ^ 2 ≤ (adjQ S M e) ^ 2 * (S.vecs e).normSq → c ≤ factorBound S M := by
    intro c hc
    have hle1 : c ^ 2 ≤ (adjQ S M e * (maxNormSq S + 1)) ^ 2 := by
      have : (S.vecs e).normSq ≤ (maxNormSq S + 1) ^ 2 := by nlinarith
      have hmul := Nat.mul_le_mul_left ((adjQ S M e) ^ 2) this
      have hring : (adjQ S M e) ^ 2 * (maxNormSq S + 1) ^ 2 = (adjQ S M e * (maxNormSq S + 1)) ^ 2 := by ring
      omega
    have hle2 : c ≤ adjQ S M e * (maxNormSq S + 1) := by
      by_contra h
      push Not at h
      have := Nat.mul_lt_mul_of_lt_of_lt h h
      rw [← pow_two, ← pow_two] at this
      omega
    have hle3 : adjQ S M e * (maxNormSq S + 1) ≤ factorBound S M := by
      unfold factorBound
      have hmul := Nat.mul_le_mul_right (maxNormSq S + 1) hq_le
      have hring : 1024 * M ^ 4 * (maxNormSq S + 1) ^ 4 * (maxNormSq S + 1) =
          1024 * M ^ 4 * (maxNormSq S + 1) ^ 5 := by ring
      omega
    omega
  exact ⟨hbound_coord _ (by omega), hbound_coord _ (by omega), hq_fb⟩

/-- Common two's-complement bit-width `L` for all `N_t(w)` at adjustment parameter `M`. -/
def bitWidth (S : WeakRowSystem) (M : ℕ) : ℕ :=
  S.coeffWidth + 2 + S.m * (Nat.log 2 (2 * factorBound S M) + 2)

lemma bitWidth_ge_two (S : WeakRowSystem) (M : ℕ) : 2 ≤ bitWidth S M := by
  unfold bitWidth; omega

lemma bitWidth_ge_coeffWidth (S : WeakRowSystem) (M : ℕ) : S.coeffWidth ≤ bitWidth S M := by
  unfold bitWidth; omega

lemma term_val_in_range (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M)
    (h0 : ℤ) (hh0 : h0.natAbs ≤ 2 ^ S.coeffWidth) (α : Fin S.m → Bool) :
    let (P, Q) := gaussProdPrefix (adjHat S M) (adjQ S M) α S.m le_rfl
    let L := bitWidth S M
    (-(2 : ℤ) ^ (L - 1) ≤ h0 * P ∧ h0 * P < (2 : ℤ) ^ (L - 1)) ∧
    (-(2 : ℤ) ^ (L - 1) ≤ h0 * Q ∧ h0 * Q < (2 : ℤ) ^ (L - 1)) := by
  have hB := adj_factor_bound S hM
  rcases gaussProdPrefix_bound (adjHat S M) (adjQ S M) α (factorBound S M) hB S.m le_rfl with ⟨hP, hQ⟩
  set B := factorBound S M
  have h2B_lt : 2 * B < 2 ^ (Nat.log 2 (2 * B) + 2) := by
    have h1 : 2 * B < 2 ^ (Nat.log 2 (2 * B) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * B)
    have h2 : 2 ^ (Nat.log 2 (2 * B) + 1) ≤ 2 ^ (Nat.log 2 (2 * B) + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpow_lt : (2 * B) ^ S.m < 2 ^ (S.m * (Nat.log 2 (2 * B) + 2)) := by
    calc
      (2 * B) ^ S.m < (2 ^ (Nat.log 2 (2 * B) + 2)) ^ S.m :=
        Nat.pow_lt_pow_left h2B_lt (by have := S.hm; omega)
      _ = 2 ^ ((Nat.log 2 (2 * B) + 2) * S.m) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (S.m * (Nat.log 2 (2 * B) + 2)) := by rw [Nat.mul_comm]
  have hprod_lt : ∀ z : ℤ, z.natAbs ≤ (2 * B) ^ S.m →
      -(2 : ℤ) ^ (bitWidth S M - 1) ≤ h0 * z ∧ h0 * z < (2 : ℤ) ^ (bitWidth S M - 1) := by
    intro z hz
    have hna : (h0 * z).natAbs < 2 ^ (bitWidth S M - 1) := by
      rw [Int.natAbs_mul]
      have h1 : h0.natAbs * z.natAbs ≤ 2 ^ S.coeffWidth * (2 * B) ^ S.m := Nat.mul_le_mul hh0 hz
      have h2 : 2 ^ S.coeffWidth * (2 * B) ^ S.m <
          2 ^ S.coeffWidth * 2 ^ (S.m * (Nat.log 2 (2 * B) + 2)) :=
        Nat.mul_lt_mul_of_pos_left hpow_lt (by positivity)
      have h3 : 2 ^ S.coeffWidth * 2 ^ (S.m * (Nat.log 2 (2 * B) + 2)) =
          2 ^ (S.coeffWidth + S.m * (Nat.log 2 (2 * B) + 2)) := (Nat.pow_add 2 _ _).symm
      have h4 : 2 ^ (S.coeffWidth + S.m * (Nat.log 2 (2 * B) + 2)) ≤ 2 ^ (bitWidth S M - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold bitWidth; dsimp only [B]; omega
      omega
    have hna_z : ((h0 * z).natAbs : ℤ) < (2 : ℤ) ^ (bitWidth S M - 1) := by exact_mod_cast hna
    have habs : |h0 * z| < (2 : ℤ) ^ (bitWidth S M - 1) := by
      rwa [Int.abs_eq_natAbs]
    rcases abs_lt.mp habs with ⟨hlo, hhi⟩
    exact ⟨le_of_lt hlo, hhi⟩
  exact ⟨hprod_lt _ hP, hprod_lt _ hQ⟩

/-- Compiled schedule item carrying the `L`-bit output wire arrays for each term. -/
inductive CompiledItem (S : WeakRowSystem) (L : ℕ) where
  | term (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth) (neg : Bool)
         (reWires imWires : Fin L → ℕ)
  | checkpoint (rowIdx : Fin S.k)

/-- Compile a list of schedule items into an extended circuit and compiled items. -/
def compileSchedCircuit (S : WeakRowSystem) (M : ℕ) (C : BoolCircuit) :
    List (SchedItem S) → BoolCircuit × List (CompiledItem S (bitWidth S M))
  | [] => (C, [])
  | .checkpoint j :: rest =>
    let r := compileSchedCircuit S M C rest
    (r.1, .checkpoint j :: r.2)
  | .term spec neg :: rest =>
    let rTerm := cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg
    let rRest := compileSchedCircuit S M rTerm.1 rest
    (rRest.1, .term spec neg rTerm.2.1 rTerm.2.2 :: rRest.2)

/-- Gate-count upper bound per term in `compileSchedCircuit`. -/
def termGateBound (S : WeakRowSystem) (M : ℕ) : ℕ :=
  let L := bitWidth S M
  (26 * L + 1) + S.m * ((8 * (Nat.log 2 (factorBound S M) + 2) + 5) * (46 * L + 2))

lemma compileSchedCircuit_spec (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M)
    (C : BoolCircuit) (hWires : S.circuit.numWires ≤ C.numWires)
    (items : List (SchedItem S)) :
    let r := compileSchedCircuit S M C items
    ∃ h : CircuitExtends C r.1,
      r.1.numGates ≤ C.numGates + countTerms items * termGateBound S M ∧
      (∀ it ∈ r.2, match it with
        | .checkpoint _ => True
        | .term spec neg reW imW =>
          (∀ i, reW i < r.1.numWires) ∧ (∀ i, imW i < r.1.numWires) ∧
          ∀ (w : Fin r.1.numInputs → Bool),
            let wC : Fin C.numInputs → Bool := fun j => w ⟨j.1, by rw [h.hInputs]; exact j.2⟩
            let h0 : ℤ := twosComplement (fun b => C.evalIdx wC (spec.coeffWires b).1)
            let hSigned : ℤ := if neg then h0 else -h0
            let (P, Q) := gaussProdPrefix (adjHat S M) (adjQ S M)
              (fun e => C.evalIdx wC (spec.alphaWires e).1) S.m le_rfl
            twosComplement (fun i => r.1.evalIdx w (reW i)) = hSigned * P ∧
            twosComplement (fun i => r.1.evalIdx w (imW i)) = hSigned * Q) := by
  induction items generalizing C with
  | nil =>
    refine ⟨CircuitExtends.refl C, by simp [compileSchedCircuit, countTerms], fun _ h => by cases h⟩
  | cons it rest ih =>
    cases it with
    | checkpoint j =>
      dsimp only [compileSchedCircuit, countTerms]
      rcases ih C hWires with ⟨e, g, hall⟩
      refine ⟨e, g, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · trivial
      · exact hall x hmem
    | term spec neg =>
      dsimp only [compileSchedCircuit, countTerms]
      rcases cbTermN_spec C (bitWidth S M) (bitWidth_ge_coeffWidth S M)
        (adjHat S M) (adjQ S M) (factorBound S M) (adj_factor_bound S hM)
        spec neg hWires with ⟨eT, gT, wR, wI, evT⟩
      have hWires' : S.circuit.numWires ≤ (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1.numWires := by
        dsimp only [BoolCircuit.numWires] at hWires ⊢
        have := eT.hInputs; have := eT.hGates; omega
      rcases ih _ hWires' with ⟨eR, gR, hall⟩
      have eall := eT.trans eR
      have hgb : (1 + countTerms rest) * termGateBound S M =
          termGateBound S M + countTerms rest * termGateBound S M := by ring
      have gT' : (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1.numGates ≤
          C.numGates + termGateBound S M := by
        dsimp only [termGateBound]; omega
      refine ⟨eall, by omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · refine ⟨fun i => eR.lt_numWires (wR i), fun i => eR.lt_numWires (wI i), fun w => ?_⟩
        set wC : Fin C.numInputs → Bool := fun j => w ⟨j.1, by rw [eall.hInputs]; exact j.2⟩
        set h0 : ℤ := twosComplement (fun b => C.evalIdx wC (spec.coeffWires b).1)
        set hSigned : ℤ := if neg then h0 else -h0
        have hh0_bd : hSigned.natAbs ≤ 2 ^ S.coeffWidth := by
          have h1 : hSigned.natAbs = h0.natAbs := by
            simp only [hSigned]; cases neg <;> simp
          rw [h1]
          by_cases hcw : S.coeffWidth = 0
          · have : h0 = 0 := by simp [h0, twosComplement, hcw]
            rw [this]; simp
          · rcases twosComplement_bounds (by omega : 1 ≤ S.coeffWidth)
              (fun b => C.evalIdx wC (spec.coeffWires b).1) with ⟨hlo, hhi⟩
            have habs : |h0| ≤ (2 : ℤ) ^ (S.coeffWidth - 1) := abs_le.mpr ⟨hlo, le_of_lt hhi⟩
            have hna : h0.natAbs ≤ 2 ^ (S.coeffWidth - 1) := by
              have : (h0.natAbs : ℤ) ≤ (2 : ℤ) ^ (S.coeffWidth - 1) := by
                rwa [← Int.abs_eq_natAbs]
              exact_mod_cast this
            exact le_trans hna (Nat.pow_le_pow_right (by norm_num) (by omega))
        rcases term_val_in_range S hM hSigned hh0_bd
          (fun e => C.evalIdx wC (spec.alphaWires e).1) with ⟨⟨hRlo, hRhi⟩, ⟨hIlo, hIhi⟩⟩
        rcases evT (fun j => w ⟨j.1, by rw [eR.hInputs]; exact j.2⟩) with ⟨hmodR, hmodI⟩
        have hre_eq : (fun i => (compileSchedCircuit S M _ rest).1.evalIdx w
              ((cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).2.1 i)) =
            (fun i => (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1.evalIdx
              (fun j => w ⟨j.1, by rw [eR.hInputs]; exact j.2⟩)
              ((cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).2.1 i)) := by
          funext i; exact eR.evalIdx_eq_of_eq w (wR i)
        have him_eq : (fun i => (compileSchedCircuit S M _ rest).1.evalIdx w
              ((cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).2.2 i)) =
            (fun i => (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1.evalIdx
              (fun j => w ⟨j.1, by rw [eR.hInputs]; exact j.2⟩)
              ((cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).2.2 i)) := by
          funext i; exact eR.evalIdx_eq_of_eq w (wI i)
        rw [hre_eq, him_eq]
        have hL1 : 1 ≤ bitWidth S M := by have := bitWidth_ge_two S M; omega
        exact ⟨twosComplement_eq_of_modEq hL1 _ _ hmodR hRlo hRhi,
               twosComplement_eq_of_modEq hL1 _ _ hmodI hIlo hIhi⟩
      · have hx' := hall x hmem
        cases x with
        | checkpoint _ => trivial
        | term spec' neg' reW' imW' =>
          rcases hx' with ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun w => ?_⟩
          have h3w := h3 w
          have hcoeff_eq : (fun b => (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1.evalIdx
                (fun j => w ⟨j.1, by rw [eR.hInputs]; exact j.2⟩) (spec'.coeffWires b).1) =
              (fun b => C.evalIdx (fun j => w ⟨j.1, by rw [eall.hInputs]; exact j.2⟩) (spec'.coeffWires b).1) := by
            funext b; exact eT.evalIdx_eq_of_eq _ (lt_of_lt_of_le (spec'.coeffWires b).2 hWires)
          have halpha_eq : (fun e => (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1.evalIdx
                (fun j => w ⟨j.1, by rw [eR.hInputs]; exact j.2⟩) (spec'.alphaWires e).1) =
              (fun e => C.evalIdx (fun j => w ⟨j.1, by rw [eall.hInputs]; exact j.2⟩) (spec'.alphaWires e).1) := by
            funext e; exact eT.evalIdx_eq_of_eq _ (lt_of_lt_of_le (spec'.alphaWires e).2 hWires)
          dsimp only at h3w ⊢
          rwa [hcoeff_eq, halpha_eq] at h3w

/-! ### 5E: Level table, parameter choice `chooseM`, and `compileWeakRowSystem` -/

/-- Identity motion `(1, 0)`. -/
def idMotion : RatMotion where
  v := 1
  v_ne_zero := by intro h; have := congrArg GaussianRat.re h; simp at this
  d := 0

lemma idMotion_mirror : idMotion.mirror = idMotion := by
  unfold idMotion RatMotion.mirror
  congr 1

lemma idMotion_arg : Complex.arg idMotion.v.toComplex = 0 := by
  simp [idMotion, GaussianRat.toComplex_one]

lemma idMotion_act (H : ℝ) (z r : ℂ) :
    idMotion.act H (z, r) = (z + r * (Complex.I * ↑H), r) := by
  simp [idMotion, RatMotion.act, GaussianRat.toComplex_one, GaussianRat.toComplex_zero]

/-- One original level in the compiled paired return word. -/
structure LevelSpec (numWires : ℕ) where
  fwdFalse : RatMotion
  fwdTrue : RatMotion
  assign : WireAssign numWires
  isMarked : Bool

def mkWireAssign (numWires : ℕ) (idx : ℕ) : WireAssign numWires :=
  if h : idx < numWires then .wire ⟨idx, h⟩ else .unassigned

/-- Signed binary step weight `ω_β` of Step 2 of Lemma 4.8. -/
def digitWeight (Q T_off L : ℕ) (β : Fin L) : ℚ :=
  if β.1 + 1 < L then ((2 : ℚ) ^ β.1) / ((Q : ℚ) * (T_off : ℚ))
  else -((2 : ℚ) ^ β.1) / ((Q : ℚ) * (T_off : ℚ))

lemma sum_digitWeight_eq (Q T_off L : ℕ) (hL : 1 ≤ L) (bits : Fin L → Bool) :
    (∑ β : Fin L, if bits β then (digitWeight Q T_off L β : ℝ) else 0) =
      (twosComplement bits : ℝ) / ((Q : ℝ) * (T_off : ℝ)) := by
  have hne : L ≠ 0 := by omega
  unfold twosComplement
  simp only [hne, ↓reduceDIte]
  have hL1 : L = (L - 1) + 1 := by omega
  have hsplit : (∑ β : Fin L, if bits β then (digitWeight Q T_off L β : ℝ) else 0) =
      (∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then ((2 : ℝ) ^ i.1) / ((Q : ℝ) * (T_off : ℝ)) else 0) +
      (if bits ⟨L - 1, by omega⟩ then -((2 : ℝ) ^ (L - 1)) / ((Q : ℝ) * (T_off : ℝ)) else 0) := by
    have hcast : ∀ (m : ℕ) (hm : m = L) (f : Fin m → ℝ),
        (∑ i : Fin m, f i) = ∑ i : Fin L, f ⟨i.1, by omega⟩ := by
      intro m hm; subst hm; intro f; rfl
    rw [← hcast (L - 1 + 1) hL1.symm (fun i => if bits ⟨i.1, by omega⟩ then (digitWeight Q T_off L ⟨i.1, by omega⟩ : ℝ) else 0)]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_castSucc, digitWeight]
      have hlt : i.1 + 1 < L := by omega
      simp only [hlt, ↓reduceIte]
      split_ifs <;> push_cast <;> rfl
    · simp only [Fin.val_last, digitWeight]
      have hnot : ¬ (L - 1 + 1 < L) := by omega
      simp only [hnot, ↓reduceIte]
      split_ifs <;> push_cast <;> rfl
  rw [hsplit]
  have hsum_div : (∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then ((2 : ℝ) ^ i.1) / ((Q : ℝ) * (T_off : ℝ)) else 0) =
      (∑ i : Fin (L - 1), if bits ⟨i.1, by omega⟩ then (2 : ℝ) ^ i.1 else 0) / ((Q : ℝ) * (T_off : ℝ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    cases bits ⟨i.1, by omega⟩ <;> simp
  rw [hsum_div]
  push_cast
  cases bits ⟨L - 1, by omega⟩
  · simp
  · simp; ring

/-- Motion `(adjV S M e, 0)` and its conjugate `(conj(adjV S M e), 0)`. -/
def adjVMotion (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) : RatMotion where
  v := adjV S M e
  v_ne_zero := (S.vecs e).angleAdjustVec_ne_zero (2 * M)
  d := 0

def adjVConjMotion (S : WeakRowSystem) (M : ℕ) (e : Fin S.m) : RatMotion where
  v := (adjV S M e).conj
  v_ne_zero := by
    intro h
    apply (S.vecs e).angleAdjustVec_ne_zero (2 * M)
    unfold adjV at h
    ext
    · have := congrArg GaussianRat.re h; simpa using this
    · have := congrArg GaussianRat.im h; simpa using this
  d := 0

/-- Computation block `W_t` (`2*m + 2*L` levels). -/
def compBlockLevels (S : WeakRowSystem) (M T_off numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth)
    (reW imW : Fin (bitWidth S M) → ℕ) : List (LevelSpec numWires) :=
  let L := bitWidth S M
  let Q := adjQProd S M
  let turnLvls : List (LevelSpec numWires) :=
    (List.finRange S.m).map fun e =>
      ⟨idMotion, adjVMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩
  let reLvls : List (LevelSpec numWires) :=
    (List.finRange L).map fun β =>
      ⟨idMotion, ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩,
        mkWireAssign numWires (reW β), false⟩
  let imLvls : List (LevelSpec numWires) :=
    (List.finRange L).map fun β =>
      ⟨idMotion, ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩,
        mkWireAssign numWires (imW β), false⟩
  let unturnLvls : List (LevelSpec numWires) :=
    (List.finRange S.m).map fun e =>
      ⟨idMotion, adjVConjMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩
  turnLvls ++ reLvls ++ imLvls ++ unturnLvls

/-- Mirror block `W̄_t` (`2*m + 2*L` levels): conjugate directions, zero offsets, unassigned middle. -/
def mirrorBlockLevels (S : WeakRowSystem) (M numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth) : List (LevelSpec numWires) :=
  let L := bitWidth S M
  let turnLvls : List (LevelSpec numWires) :=
    (List.finRange S.m).map fun e =>
      ⟨idMotion, adjVConjMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩
  let midLvls : List (LevelSpec numWires) :=
    List.replicate (2 * L) ⟨idMotion, idMotion, .unassigned, false⟩
  let unturnLvls : List (LevelSpec numWires) :=
    (List.finRange S.m).map fun e =>
      ⟨idMotion, adjVMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩
  turnLvls ++ midLvls ++ unturnLvls

/-- Full `W_t ++ W̄_t` block (`4*m + 4*L` levels). -/
def termBlockLevels (S : WeakRowSystem) (M T_off numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth)
    (reW imW : Fin (bitWidth S M) → ℕ) : List (LevelSpec numWires) :=
  compBlockLevels S M T_off numWires spec reW imW ++ mirrorBlockLevels S M numWires spec

lemma compBlockLevels_length (S : WeakRowSystem) (M T_off numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth)
    (reW imW : Fin (bitWidth S M) → ℕ) :
    (compBlockLevels S M T_off numWires spec reW imW).length = 2 * S.m + 2 * bitWidth S M := by
  unfold compBlockLevels
  simp [List.length_finRange]; omega

lemma mirrorBlockLevels_length (S : WeakRowSystem) (M numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth) :
    (mirrorBlockLevels S M numWires spec).length = 2 * S.m + 2 * bitWidth S M := by
  unfold mirrorBlockLevels
  simp [List.length_finRange]; omega

lemma termBlockLevels_length (S : WeakRowSystem) (M T_off numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth)
    (reW imW : Fin (bitWidth S M) → ℕ) :
    (termBlockLevels S M T_off numWires spec reW imW).length = 4 * S.m + 4 * bitWidth S M := by
  unfold termBlockLevels
  rw [List.length_append, compBlockLevels_length, mirrorBlockLevels_length]; omega

/-- Build the original level table from compiled schedule items. -/
def buildOrigLevels (S : WeakRowSystem) (M T_off numWires : ℕ) :
    List (CompiledItem S (bitWidth S M)) → List (LevelSpec numWires)
  | [] => []
  | .checkpoint _ :: rest =>
    ⟨idMotion, idMotion, .fixedZero, true⟩ :: buildOrigLevels S M T_off numWires rest
  | .term spec _ reW imW :: rest =>
    termBlockLevels S M T_off numWires spec reW imW ++ buildOrigLevels S M T_off numWires rest

lemma buildOrigLevels_length_indep (S : WeakRowSystem) (M T₁ T₂ numWires : ℕ)
    (items : List (CompiledItem S (bitWidth S M))) :
    (buildOrigLevels S M T₁ numWires items).length =
      (buildOrigLevels S M T₂ numWires items).length := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | checkpoint _ => simp [buildOrigLevels, ih]
    | term spec _ reW imW =>
      simp only [buildOrigLevels, List.length_append, termBlockLevels_length, ih]

lemma compileSchedCircuit_length (S : WeakRowSystem) (M : ℕ) (C : BoolCircuit)
    (items : List (SchedItem S)) :
    (compileSchedCircuit S M C items).2.length = items.length := by
  induction items generalizing C with
  | nil => rfl
  | cons it rest ih =>
    cases it <;> simp [compileSchedCircuit, ih]

lemma buildOrigLevels_length_le (S : WeakRowSystem) (M T_off numWires : ℕ) (C : BoolCircuit)
    (items : List (SchedItem S)) :
    (buildOrigLevels S M T_off numWires (compileSchedCircuit S M C items).2).length ≤
      items.length * (4 * S.m + 4 * bitWidth S M + 1) := by
  induction items generalizing C with
  | nil => simp [compileSchedCircuit, buildOrigLevels]
  | cons it rest ih =>
    cases it with
    | checkpoint _ =>
      simp only [compileSchedCircuit, buildOrigLevels, List.length_cons]
      have h := ih C
      nlinarith
    | term spec neg =>
      simp only [compileSchedCircuit, buildOrigLevels, List.length_append, termBlockLevels_length,
        List.length_cons]
      have h := ih (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1
      nlinarith

lemma buildOrigLevels_pos (S : WeakRowSystem) (M T_off numWires : ℕ) :
    1 ≤ (buildOrigLevels S M T_off numWires (compileSchedCircuit S M S.circuit (fullSched S)).2).length := by
  have hct := countTerms_fullSched_pos S
  have haux : ∀ (C : BoolCircuit) (items : List (SchedItem S)),
      1 ≤ countTerms items →
      1 ≤ (buildOrigLevels S M T_off numWires (compileSchedCircuit S M C items).2).length := by
    intro C items
    induction items generalizing C with
    | nil => simp [countTerms]
    | cons it rest ih =>
      intro h
      cases it with
      | checkpoint _ => simp [compileSchedCircuit, buildOrigLevels]
      | term spec neg =>
        simp only [compileSchedCircuit, buildOrigLevels, List.length_append, termBlockLevels_length]
        have := S.hm; omega
  exact haux S.circuit (fullSched S) hct

/-- Compiled `PairedReturnWord` at a given adjustment parameter `M ≥ 4`. -/
def compileWordAt (S : WeakRowSystem) (M : ℕ) (hM : 4 ≤ M) : PairedReturnWord :=
  let compiled := compileSchedCircuit S M S.circuit (fullSched S)
  let C_ext := compiled.1
  let cItems := compiled.2
  let n_aux := circuitCodeAuxCount C_ext
  let n₀ := (buildOrigLevels S M 1 C_ext.numWires cItems).length
  let n := n_aux + n₀
  let Λ_nat := 10 ^ 7 * (2 * n + 2)
  let T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
  let origLevels := buildOrigLevels S M T_off C_ext.numWires cItems
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 C_ext.numWires cItems
  let assign : Fin n₀ → WireAssign C_ext.numWires :=
    fun i => (origLevels[i.1]'(by omega)).assign
  let accExt : Fin C_ext.numWires :=
    ⟨S.accWire.1, by
      have hspec := compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S)
      rcases hspec with ⟨hext, _, _⟩
      exact hext.lt_numWires S.accWire.2⟩
  let eqs := circuitAffineEqs C_ext accExt assign
  { n := n
    hn := by
      have h1 := buildOrigLevels_pos S M 1 C_ext.numWires
      dsimp only [n, n₀, cItems, compiled]
      omega
    fwd := fun i a =>
      if h : i.1 < n_aux then idMotion
      else
        let lvl := origLevels[i.1 - n_aux]'(by omega)
        if a then lvl.fwdTrue else lvl.fwdFalse
    tau0 := affineEqsTau0 eqs M
    tau0_unit := affineEqsTau0_normSq eqs M
    tau := affineEqsTau eqs M
    tau_unit := affineEqsTau_normSq eqs M
    marked := Finset.univ.filter fun i : Fin n =>
      if h : i.1 < n_aux then false
      else (origLevels[i.1 - n_aux]'(by omega)).isMarked }

/-- Explicit polynomial-in-`K` coefficient bounding `(compileWordAt S (2^K)).n ≤ polyCoeff S * (K+1)^2`. -/
def polyCoeff (S : WeakRowSystem) : ℕ :=
  let baseLog := Nat.log 2 (2048 * (maxNormSq S + 1) ^ 5) + 6
  let L_coef := S.coeffWidth + 2 + S.m * (baseLog + 6)
  let T_coef := (26 * L_coef + 1) + S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2))
  let C_coef := S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef
  let O_coef := (fullSched S).length * (4 * S.m + 4 * L_coef + 1)
  C_coef + O_coef + 1

lemma nat_log_two_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have h3 : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc
      a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by congr 1; omega
  have h4 : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.mul_ne_zero ha hb)).mpr h3
  omega

lemma compileWordAt_n_le (S : WeakRowSystem) (K : ℕ) (hK : 2 ≤ K) :
    (compileWordAt S (2 ^ K) (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK)).n ≤
      polyCoeff S * (K + 1) ^ 2 := by
  have hM : 4 ≤ 2 ^ K := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  set M := 2 ^ K
  set baseLog := Nat.log 2 (2048 * (maxNormSq S + 1) ^ 5) + 6
  set L_coef := S.coeffWidth + 2 + S.m * (baseLog + 6)
  have hlog2FB : Nat.log 2 (2 * factorBound S M) ≤ (baseLog + 4) * (K + 1) := by
    have hrew : 2 * factorBound S M = (2048 * (maxNormSq S + 1) ^ 5) * (2 ^ (4 * K)) := by
      unfold factorBound
      have hpow : M ^ 4 = 2 ^ (4 * K) := by
        simp only [M, ← Nat.pow_mul, Nat.mul_comm]
      rw [hpow]; ring
    rw [hrew]
    have h1 := nat_log_two_mul_le (2048 * (maxNormSq S + 1) ^ 5) (2 ^ (4 * K))
    rw [Nat.log_pow (by norm_num)] at h1
    have h2 : Nat.log 2 (2048 * (maxNormSq S + 1) ^ 5) + 4 * K + 1 ≤ (baseLog + 4) * (K + 1) := by
      have : (baseLog + 4) * (K + 1) = baseLog * K + baseLog + 4 * K + 4 := by ring
      omega
    omega
  have hlogFB : Nat.log 2 (factorBound S M) + 2 ≤ (baseLog + 6) * (K + 1) := by
    have h1 : Nat.log 2 (factorBound S M) ≤ Nat.log 2 (2 * factorBound S M) :=
      Nat.log_mono_right (by omega)
    have h2 : (baseLog + 6) * (K + 1) = (baseLog + 4) * (K + 1) + 2 * (K + 1) := by ring
    omega
  have hL_le : bitWidth S M ≤ L_coef * (K + 1) := by
    unfold bitWidth
    have h1 : Nat.log 2 (2 * factorBound S M) + 2 ≤ (baseLog + 6) * (K + 1) := by
      have : (baseLog + 6) * (K + 1) = (baseLog + 4) * (K + 1) + 2 * (K + 1) := by ring
      omega
    have h2 : S.m * (Nat.log 2 (2 * factorBound S M) + 2) ≤ S.m * ((baseLog + 6) * (K + 1)) :=
      Nat.mul_le_mul_left S.m h1
    have h3 : L_coef * (K + 1) = (S.coeffWidth + 2) * (K + 1) + S.m * ((baseLog + 6) * (K + 1)) := by
      simp only [L_coef]; ring
    have h4 : S.coeffWidth + 2 ≤ (S.coeffWidth + 2) * (K + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set T_coef := (26 * L_coef + 1) + S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2))
  have hT_le : termGateBound S M ≤ T_coef * (K + 1) ^ 2 := by
    dsimp only [termGateBound]
    have hK1 : 1 ≤ K + 1 := by omega
    have hK1_sq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
    have hp1 : 26 * bitWidth S M + 1 ≤ (26 * L_coef + 1) * (K + 1) ^ 2 := by
      have : 26 * bitWidth S M ≤ 26 * L_coef * (K + 1) := by
        have := Nat.mul_le_mul_left 26 hL_le; linarith
      nlinarith
    have hp2 : 8 * (Nat.log 2 (factorBound S M) + 2) + 5 ≤ (8 * (baseLog + 6) + 5) * (K + 1) := by
      nlinarith
    have hp3 : 46 * bitWidth S M + 2 ≤ (46 * L_coef + 2) * (K + 1) := by
      have := Nat.mul_le_mul_left 46 hL_le; nlinarith
    have hp4 : (8 * (Nat.log 2 (factorBound S M) + 2) + 5) * (46 * bitWidth S M + 2) ≤
        ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) * (K + 1) ^ 2 := by
      have := Nat.mul_le_mul hp2 hp3
      have hring : (8 * (baseLog + 6) + 5) * (K + 1) * ((46 * L_coef + 2) * (K + 1)) =
          ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) * (K + 1) ^ 2 := by ring
      omega
    have hp5 : S.m * ((8 * (Nat.log 2 (factorBound S M) + 2) + 5) * (46 * bitWidth S M + 2)) ≤
        S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) * (K + 1) ^ 2 := by
      have := Nat.mul_le_mul_left S.m hp4
      have hring : S.m * (((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) * (K + 1) ^ 2) =
          S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) * (K + 1) ^ 2 := by ring
      omega
    have hring : T_coef * (K + 1) ^ 2 =
        (26 * L_coef + 1) * (K + 1) ^ 2 +
        S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) * (K + 1) ^ 2 := by
      simp only [T_coef]; ring
    omega
  -- Now bound compileWordAt.n = circuitCodeAuxCount C_ext + n₀
  dsimp only [compileWordAt, circuitCodeAuxCount]
  change (compileSchedCircuit S M S.circuit (fullSched S)).1.numInputs +
      (compileSchedCircuit S M S.circuit (fullSched S)).1.numGates +
      (compileSchedCircuit S M S.circuit (fullSched S)).1.numGates +
      (buildOrigLevels S M 1 (compileSchedCircuit S M S.circuit (fullSched S)).1.numWires
        (compileSchedCircuit S M S.circuit (fullSched S)).2).length ≤
      polyCoeff S * (K + 1) ^ 2
  rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, hgates, _⟩
  have hn0 := buildOrigLevels_length_le S M 1 (compileSchedCircuit S M S.circuit (fullSched S)).1.numWires
    S.circuit (fullSched S)
  have hK1_sq : 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hK1_le_sq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hn0' : (buildOrigLevels S M 1 (compileSchedCircuit S M S.circuit (fullSched S)).1.numWires
      (compileSchedCircuit S M S.circuit (fullSched S)).2).length ≤
      ((fullSched S).length * (4 * S.m + 4 * L_coef + 1)) * (K + 1) ^ 2 := by
    have h1 : 4 * S.m + 4 * bitWidth S M + 1 ≤ (4 * S.m + 4 * L_coef + 1) * (K + 1) ^ 2 := by
      have := Nat.mul_le_mul_left 4 hL_le
      nlinarith
    have h2 := Nat.mul_le_mul_left (fullSched S).length h1
    have hring : (fullSched S).length * ((4 * S.m + 4 * L_coef + 1) * (K + 1) ^ 2) =
        ((fullSched S).length * (4 * S.m + 4 * L_coef + 1)) * (K + 1) ^ 2 := by ring
    omega
  have hCext_le : (compileSchedCircuit S M S.circuit (fullSched S)).1.numInputs +
      (compileSchedCircuit S M S.circuit (fullSched S)).1.numGates +
      (compileSchedCircuit S M S.circuit (fullSched S)).1.numGates ≤
      (S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef) * (K + 1) ^ 2 := by
    have hin : (compileSchedCircuit S M S.circuit (fullSched S)).1.numInputs = S.circuit.numInputs :=
      hext.hInputs
    have h2T : 2 * (countTerms (fullSched S) * termGateBound S M) ≤
        (2 * countTerms (fullSched S) * T_coef) * (K + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (2 * countTerms (fullSched S)) hT_le
      have hring : 2 * countTerms (fullSched S) * (T_coef * (K + 1) ^ 2) =
          (2 * countTerms (fullSched S) * T_coef) * (K + 1) ^ 2 := by ring
      have hring2 : 2 * (countTerms (fullSched S) * termGateBound S M) =
          2 * countTerms (fullSched S) * termGateBound S M := by ring
      omega
    have hbase : S.circuit.numInputs + 2 * S.circuit.numGates ≤
        (S.circuit.numInputs + 2 * S.circuit.numGates) * (K + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hring : (S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef) * (K + 1) ^ 2 =
        (S.circuit.numInputs + 2 * S.circuit.numGates) * (K + 1) ^ 2 +
        (2 * countTerms (fullSched S) * T_coef) * (K + 1) ^ 2 := by ring
    omega
  dsimp only [polyCoeff]
  have hring :
      (S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef +
        (fullSched S).length * (4 * S.m + 4 * L_coef + 1) + 1) * (K + 1) ^ 2 =
      (S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef) * (K + 1) ^ 2 +
      ((fullSched S).length * (4 * S.m + 4 * L_coef + 1)) * (K + 1) ^ 2 + (K + 1) ^ 2 := by
    ring
  change _ ≤ (S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef +
        (fullSched S).length * (4 * S.m + 4 * L_coef + 1) + 1) * (K + 1) ^ 2
  omega

/-- Exponential beats degree-8 polynomial for `k ≥ 60`: `(2k + 1)^8 ≤ 2^k`. -/
lemma two_pow_ge_poly8 : ∀ k : ℕ, 60 ≤ k → (2 * k + 1) ^ 8 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hratio : (2 * (k + 1) + 1) ^ 8 ≤ 2 * (2 * k + 1) ^ 8 := by
      have h1 : (2 * k + 3) * 121 ≤ 123 * (2 * k + 1) := by omega
      have hpow : ((2 * k + 3) * 121) ^ 8 ≤ (123 * (2 * k + 1)) ^ 8 := Nat.pow_le_pow_left h1 8
      rw [mul_pow, mul_pow] at hpow
      have hconst : 123 ^ 8 ≤ 2 * 121 ^ 8 := by norm_num
      have hmul : 123 ^ 8 * (2 * k + 1) ^ 8 ≤ (2 * 121 ^ 8) * (2 * k + 1) ^ 8 :=
        Nat.mul_le_mul_right _ hconst
      have hle : (2 * k + 3) ^ 8 * 121 ^ 8 ≤ (2 * (2 * k + 1) ^ 8) * 121 ^ 8 := by
        calc
          (2 * k + 3) ^ 8 * 121 ^ 8 ≤ 123 ^ 8 * (2 * k + 1) ^ 8 := hpow
          _ ≤ (2 * 121 ^ 8) * (2 * k + 1) ^ 8 := hmul
          _ = (2 * (2 * k + 1) ^ 8) * 121 ^ 8 := by ring
      have hpos : 0 < 121 ^ 8 := by norm_num
      have hfin := Nat.le_of_mul_le_mul_right hle hpos
      have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rwa [heq]
    rw [pow_succ' 2 k]
    omega

/-- Explicit computable choice of `M = 2^K` satisfying `M ≥ Λ^4`. -/
def chooseK (S : WeakRowSystem) : ℕ :=
  let D := (10 ^ 7 * (2 * polyCoeff S + 2)) ^ 4
  2 * (Nat.log 2 D + 60)

def chooseM (S : WeakRowSystem) : ℕ :=
  2 ^ chooseK S

lemma chooseK_ge_two (S : WeakRowSystem) : 2 ≤ chooseK S := by
  dsimp only [chooseK]; omega

lemma chooseM_ge_four (S : WeakRowSystem) : 4 ≤ chooseM S := by
  unfold chooseM
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ chooseK S := Nat.pow_le_pow_right (by norm_num) (chooseK_ge_two S)

/-- Lemma 4.8: Explicit computable compilation of a `WeakRowSystem` into a `PairedReturnWord`. -/
def compileWeakRowSystem (S : WeakRowSystem) : PairedReturnWord :=
  compileWordAt S (chooseM S) (chooseM_ge_four S)

lemma chooseM_ge_Lambda_pow_four (S : WeakRowSystem) :
    (compileWeakRowSystem S).Lambda ^ 4 ≤ (chooseM S : ℝ) := by
  set W := compileWeakRowSystem S
  set D := (10 ^ 7 * (2 * polyCoeff S + 2)) ^ 4
  set k := Nat.log 2 D + 60
  have hK : chooseK S = 2 * k := rfl
  have hM_eq : chooseM S = 2 ^ k * 2 ^ k := by
    unfold chooseM
    rw [hK, two_mul, pow_add]
  have h1 : D ≤ 2 ^ k := by
    have hlt : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
    have hle : 2 ^ (Nat.log 2 D + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : (chooseK S + 1) ^ 8 ≤ 2 ^ k := by
    rw [hK]
    exact two_pow_ge_poly8 k (by omega)
  have hM_ge_nat : D * (chooseK S + 1) ^ 8 ≤ chooseM S := by
    rw [hM_eq]; exact Nat.mul_le_mul h1 h2
  have hn_le : W.n ≤ polyCoeff S * (chooseK S + 1) ^ 2 :=
    compileWordAt_n_le S (chooseK S) (chooseK_ge_two S)
  have hP_le : 2 * W.n + 2 ≤ (2 * polyCoeff S + 2) * (chooseK S + 1) ^ 2 := by
    have hsq : 1 ≤ (chooseK S + 1) ^ 2 := by nlinarith
    nlinarith
  have hL_nat_le : (10 ^ 7 * (2 * W.n + 2)) ^ 4 ≤ D * (chooseK S + 1) ^ 8 := by
    have hmul : 10 ^ 7 * (2 * W.n + 2) ≤ (10 ^ 7 * (2 * polyCoeff S + 2)) * (chooseK S + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (10 ^ 7) hP_le
      have hring : 10 ^ 7 * ((2 * polyCoeff S + 2) * (chooseK S + 1) ^ 2) =
          (10 ^ 7 * (2 * polyCoeff S + 2)) * (chooseK S + 1) ^ 2 := by ring
      omega
    have hpow := Nat.pow_le_pow_left hmul 4
    have hrew : ((10 ^ 7 * (2 * polyCoeff S + 2)) * (chooseK S + 1) ^ 2) ^ 4 =
        D * (chooseK S + 1) ^ 8 := by
      simp only [D, mul_pow, ← pow_mul]
    rwa [hrew] at hpow
  have hnat_all : (10 ^ 7 * (2 * W.n + 2)) ^ 4 ≤ chooseM S := le_trans hL_nat_le hM_ge_nat
  have hcast : (((10 ^ 7 * (2 * W.n + 2)) ^ 4 : ℕ) : ℝ) ≤ (chooseM S : ℝ) := by
    exact_mod_cast hnat_all
  have hL_eq : W.Lambda ^ 4 = (((10 ^ 7 * (2 * W.n + 2)) ^ 4 : ℕ) : ℝ) := by
    unfold PairedReturnWord.Lambda PairedReturnWord.pieceCount
    push_cast; norm_num
  rwa [hL_eq]

/-! ### 5F: Verification of `PairedDataSetting` and `Accepted` equivalence (Lemma 4.8) -/

lemma abs_arg_adjV_le (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M) (e : Fin S.m) :
    |Complex.arg (adjV S M e).toComplex| ≤ 2 / (M : ℝ) := by
  have h2M : 4 ≤ 2 * M := by omega
  have h := (S.vecs e).abs_arg_angleAdjustVec h2M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hrew : 4 / ((2 * M : ℕ) : ℝ) = 2 / (M : ℝ) := by push_cast; field_simp [hM_pos.ne']; ring
  unfold adjV
  rwa [hrew] at h

lemma abs_arg_adjV_conj_le (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M) (e : Fin S.m) :
    |Complex.arg (adjV S M e).conj.toComplex| ≤ 2 / (M : ℝ) := by
  have h := abs_arg_adjV_le S hM e
  have hlt_pi : |Complex.arg (adjV S M e).toComplex| < Real.pi := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2M : 2 / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [Real.two_le_pi]
  rw [GaussianRat.toComplex_conj, abs_arg_conj_eq hlt_pi]
  exact h

lemma buildOrigLevels_angle_le (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M) (T_off numWires : ℕ)
    (items : List (CompiledItem S (bitWidth S M))) :
    ∀ lvl ∈ buildOrigLevels S M T_off numWires items,
      |Complex.arg lvl.fwdFalse.v.toComplex| ≤ 2 / (M : ℝ) ∧
      |Complex.arg lvl.fwdTrue.v.toComplex| ≤ 2 / (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
  induction items with
  | nil => intro _ h; cases h
  | cons it rest ih =>
    intro lvl hlvl
    cases it with
    | checkpoint _ =>
      simp only [buildOrigLevels, List.mem_cons] at hlvl
      rcases hlvl with rfl | hmem
      · simp [idMotion_arg, hM_nn]
      · exact ih lvl hmem
    | term spec _ reW imW =>
      simp only [buildOrigLevels, List.mem_append, termBlockLevels, compBlockLevels,
        mirrorBlockLevels, List.mem_map, List.mem_finRange, List.mem_replicate, true_and] at hlvl
      rcases hlvl with ((((⟨e, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨e, rfl⟩) | ((⟨e, rfl⟩ | ⟨_, rfl⟩) | ⟨e, rfl⟩)) | hmem
      · exact ⟨by simp [idMotion_arg, hM_nn], abs_arg_adjV_le S hM e⟩
      · exact ⟨by simp [idMotion_arg, hM_nn], by simp [GaussianRat.toComplex_one, hM_nn]⟩
      · exact ⟨by simp [idMotion_arg, hM_nn], by simp [GaussianRat.toComplex_one, hM_nn]⟩
      · exact ⟨by simp [idMotion_arg, hM_nn], abs_arg_adjV_conj_le S hM e⟩
      · exact ⟨by simp [idMotion_arg, hM_nn], abs_arg_adjV_conj_le S hM e⟩
      · exact ⟨by simp [idMotion_arg, hM_nn], by simp [idMotion_arg, hM_nn]⟩
      · exact ⟨by simp [idMotion_arg, hM_nn], abs_arg_adjV_le S hM e⟩
      · exact ih lvl hmem

lemma sum_two_pow_fin (L : ℕ) : (∑ i : Fin L, (2 : ℝ) ^ i.1) = (2 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ']
    ring

lemma buildOrigLevels_offset_sum_le (S : WeakRowSystem) (M T_off numWires : ℕ)
    (C : BoolCircuit) (items : List (SchedItem S)) :
    ((buildOrigLevels S M T_off numWires (compileSchedCircuit S M C items).2).map
      fun lvl => max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖).sum ≤
      (countTerms items : ℝ) * (2 * (2 : ℝ) ^ (bitWidth S M)) /
        ((adjQProd S M : ℝ) * (T_off : ℝ)) := by
  set L := bitWidth S M
  set Q := adjQProd S M
  have hQT_nn : (0 : ℝ) ≤ (Q : ℝ) * (T_off : ℝ) := by positivity
  induction items generalizing C with
  | nil => simp [compileSchedCircuit, buildOrigLevels, countTerms]
  | cons it rest ih =>
    cases it with
    | checkpoint _ =>
      simp only [compileSchedCircuit, buildOrigLevels, countTerms, List.map_cons, List.sum_cons,
        idMotion, GaussianRat.toComplex_zero, norm_zero, max_self, zero_add]
      exact ih C
    | term spec neg =>
      simp only [compileSchedCircuit, buildOrigLevels, countTerms, List.map_append, List.sum_append]
      have hrest := ih (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).1
      -- Bound the term block offset sum
      have hblk : ((termBlockLevels S M T_off numWires spec
            (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).2.1
            (cbTermN C (bitWidth S M) (adjHat S M) (adjQ S M) spec neg).2.2).map
          fun lvl => max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖).sum ≤
          (2 * (2 : ℝ) ^ L) / ((Q : ℝ) * (T_off : ℝ)) := by
        unfold termBlockLevels compBlockLevels mirrorBlockLevels
        simp only [List.map_append, List.sum_append]
        have hzero_sum : ∀ l : List (LevelSpec numWires),
            (∀ x ∈ l, x.fwdFalse.d = 0 ∧ x.fwdTrue.d = 0) →
            (l.map fun lvl => max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖).sum = 0 := by
          intro l hl
          apply List.sum_eq_zero
          intro y hy
          simp only [List.mem_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          rcases hl x hx with ⟨h1, h2⟩
          simp [h1, h2, GaussianRat.toComplex_zero]
        have hz3 : (List.map (fun lvl : LevelSpec numWires =>
            max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖)
            (List.replicate (2 * bitWidth S M) ⟨idMotion, idMotion, .unassigned, false⟩)).sum = 0 :=
          hzero_sum _ (fun x hx => by simp only [List.mem_replicate] at hx; rw [hx.2]; exact ⟨rfl, rfl⟩)
        -- Sum of real-digit and imag-digit offsets
        have hdw_norm : ∀ β : Fin L,
            |(digitWeight Q T_off L β : ℝ)| = (2 : ℝ) ^ β.1 / ((Q : ℝ) * (T_off : ℝ)) := by
          intro β
          unfold digitWeight
          split_ifs
          · push_cast; rw [abs_of_nonneg (by positivity)]
          · push_cast; rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
        have hre_sum : ((List.finRange L).map fun β =>
            max ‖idMotion.d.toComplex‖ ‖(⟨digitWeight Q T_off L β, 0⟩ : GaussianRat).toComplex‖).sum =
            ((2 : ℝ) ^ L - 1) / ((Q : ℝ) * (T_off : ℝ)) := by
          have hfin : ∀ f : Fin L → ℝ, ((List.finRange L).map f).sum = ∑ β : Fin L, f β := by
            intro f; rw [Fin.sum_univ_def]
          rw [hfin]
          have hterm : ∀ β : Fin L,
              max ‖idMotion.d.toComplex‖ ‖(⟨digitWeight Q T_off L β, 0⟩ : GaussianRat).toComplex‖ =
              (2 : ℝ) ^ β.1 / ((Q : ℝ) * (T_off : ℝ)) := by
            intro β
            have h0 : ‖idMotion.d.toComplex‖ = 0 := by simp [idMotion, GaussianRat.toComplex_zero]
            have h1 : ‖(⟨digitWeight Q T_off L β, 0⟩ : GaussianRat).toComplex‖ =
                |(digitWeight Q T_off L β : ℝ)| := by
              rw [GaussianRat.norm_toComplex_eq_sqrt]
              simp only [GaussianRat.normSq]
              push_cast; simp [Real.sqrt_sq_eq_abs]
            rw [h0, h1, hdw_norm β, max_eq_right (by positivity)]
          simp_rw [hterm, ← Finset.sum_div, sum_two_pow_fin]
        have him_sum : ((List.finRange L).map fun β =>
            max ‖idMotion.d.toComplex‖ ‖(⟨0, digitWeight Q T_off L β⟩ : GaussianRat).toComplex‖).sum =
            ((2 : ℝ) ^ L - 1) / ((Q : ℝ) * (T_off : ℝ)) := by
          have hfin : ∀ f : Fin L → ℝ, ((List.finRange L).map f).sum = ∑ β : Fin L, f β := by
            intro f; rw [Fin.sum_univ_def]
          rw [hfin]
          have hterm : ∀ β : Fin L,
              max ‖idMotion.d.toComplex‖ ‖(⟨0, digitWeight Q T_off L β⟩ : GaussianRat).toComplex‖ =
              (2 : ℝ) ^ β.1 / ((Q : ℝ) * (T_off : ℝ)) := by
            intro β
            have h0 : ‖idMotion.d.toComplex‖ = 0 := by simp [idMotion, GaussianRat.toComplex_zero]
            have h1 : ‖(⟨0, digitWeight Q T_off L β⟩ : GaussianRat).toComplex‖ =
                |(digitWeight Q T_off L β : ℝ)| := by
              rw [GaussianRat.norm_toComplex_eq_sqrt]
              simp only [GaussianRat.normSq]
              push_cast; simp [Real.sqrt_sq_eq_abs]
            rw [h0, h1, hdw_norm β, max_eq_right (by positivity)]
          simp_rw [hterm, ← Finset.sum_div, sum_two_pow_fin]
        simp only [List.map_map]
        -- Zero out the 5 zero-offset pieces and evaluate the 2 digit pieces
        have hz_turn : (List.map ((fun lvl : LevelSpec numWires =>
            max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖) ∘ fun e =>
            ⟨idMotion, adjVMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩)
            (List.finRange S.m)).sum = 0 := by
          apply List.sum_eq_zero; intro y hy; simp only [List.mem_map, Function.comp_apply] at hy
          rcases hy with ⟨_, _, rfl⟩; simp [idMotion, adjVMotion, GaussianRat.toComplex_zero]
        have hz_unturn : (List.map ((fun lvl : LevelSpec numWires =>
            max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖) ∘ fun e =>
            ⟨idMotion, adjVConjMotion S M e, mkWireAssign numWires (spec.alphaWires e).1, false⟩)
            (List.finRange S.m)).sum = 0 := by
          apply List.sum_eq_zero; intro y hy; simp only [List.mem_map, Function.comp_apply] at hy
          rcases hy with ⟨_, _, rfl⟩; simp [idMotion, adjVConjMotion, GaussianRat.toComplex_zero]
        have hre_sum' : (List.map ((fun lvl : LevelSpec numWires =>
            max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖) ∘ fun β =>
            ⟨idMotion, ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩,
              mkWireAssign numWires ((cbTermN C L (adjHat S M) (adjQ S M) spec neg).2.1 β), false⟩)
            (List.finRange L)).sum = ((2 : ℝ) ^ L - 1) / ((Q : ℝ) * (T_off : ℝ)) := hre_sum
        have him_sum' : (List.map ((fun lvl : LevelSpec numWires =>
            max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖) ∘ fun β =>
            ⟨idMotion, ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩,
              mkWireAssign numWires ((cbTermN C L (adjHat S M) (adjQ S M) spec neg).2.2 β), false⟩)
            (List.finRange L)).sum = ((2 : ℝ) ^ L - 1) / ((Q : ℝ) * (T_off : ℝ)) := him_sum
        rw [hz_turn, hz_unturn, hz3, hre_sum', him_sum']
        have hle : ((2 : ℝ) ^ L - 1) / ((Q : ℝ) * (T_off : ℝ)) +
            ((2 : ℝ) ^ L - 1) / ((Q : ℝ) * (T_off : ℝ)) ≤
            2 * (2 : ℝ) ^ L / ((Q : ℝ) * (T_off : ℝ)) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right (by linarith) hQT_nn
        linarith
      push_cast
      have hring : (1 + (countTerms rest : ℝ)) * (2 * (2 : ℝ) ^ L) / ((Q : ℝ) * (T_off : ℝ)) =
          2 * (2 : ℝ) ^ L / ((Q : ℝ) * (T_off : ℝ)) +
          (countTerms rest : ℝ) * (2 * (2 : ℝ) ^ L) / ((Q : ℝ) * (T_off : ℝ)) := by ring
      linarith

/-! ### Execution semantics of `LevelSpec` lists and `compileWordAt` -/

/-- Execute a `LevelSpec` list starting at bit-index `off` under bit function `b : ℕ → Bool`. -/
def evalLevels {numWires : ℕ} (lvls : List (LevelSpec numWires)) (off : ℕ) (b : ℕ → Bool) :
    List RatMotion :=
  lvls.zipIdx.map fun (lvl, i) => if b (off + i) then lvl.fwdTrue else lvl.fwdFalse

lemma evalLevels_nil {numWires : ℕ} (off : ℕ) (b : ℕ → Bool) :
    evalLevels ([] : List (LevelSpec numWires)) off b = [] := rfl

lemma evalLevels_cons {numWires : ℕ} (lvl : LevelSpec numWires) (rest : List (LevelSpec numWires))
    (off : ℕ) (b : ℕ → Bool) :
    evalLevels (lvl :: rest) off b =
      (if b off then lvl.fwdTrue else lvl.fwdFalse) :: evalLevels rest (off + 1) b := by
  apply List.ext_getElem
  · simp [evalLevels]
  · intro i hi1 hi2
    cases i with
    | zero => simp [evalLevels]
    | succ i =>
      simp only [evalLevels, List.getElem_cons_succ, List.getElem_map, List.getElem_zipIdx,
        Nat.zero_add]
      have : off + (i + 1) = off + 1 + i := by omega
      rw [this]

lemma evalLevels_append {numWires : ℕ} (l₁ l₂ : List (LevelSpec numWires))
    (off : ℕ) (b : ℕ → Bool) :
    evalLevels (l₁ ++ l₂) off b = evalLevels l₁ off b ++ evalLevels l₂ (off + l₁.length) b := by
  induction l₁ generalizing off with
  | nil => simp [evalLevels]
  | cons x xs ih =>
    simp only [List.cons_append, evalLevels_cons, List.length_cons, ih]
    have : off + 1 + xs.length = off + (xs.length + 1) := by omega
    rw [this]

/-- Agreement of `b : ℕ → Bool` on `[off, off + lvls.length)` with wire valuation `val : ℕ → Bool`. -/
def AgreesWithWire {numWires : ℕ} (lvls : List (LevelSpec numWires)) (off : ℕ)
    (b : ℕ → Bool) (val : ℕ → Bool) : Prop :=
  ∀ (i : ℕ) (hi : i < lvls.length),
    match lvls[i].assign with
    | .unassigned => True
    | .fixedZero => b (off + i) = false
    | .wire idx => b (off + i) = val idx.1

lemma agreesWithWire_append {numWires : ℕ} {l₁ l₂ : List (LevelSpec numWires)} {off : ℕ}
    {b val : ℕ → Bool} :
    AgreesWithWire (l₁ ++ l₂) off b val ↔
      AgreesWithWire l₁ off b val ∧ AgreesWithWire l₂ (off + l₁.length) b val := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at h1
    · have h2 := h (l₁.length + i) (by simp; omega)
      have hge : ¬ (l₁.length + i < l₁.length) := by omega
      rw [List.getElem_append_right (by omega)] at h2
      have hsub : l₁.length + i - l₁.length = i := by omega
      have hadd : off + (l₁.length + i) = off + l₁.length + i := by omega
      simpa [hsub, hadd] using h2
  · rintro ⟨h1, h2⟩ i hi
    by_cases hlt : i < l₁.length
    · rw [List.getElem_append_left hlt]; exact h1 i hlt
    · rw [List.getElem_append_right (by omega)]
      have hi2 : i - l₁.length < l₂.length := by simp at hi; omega
      have h2' := h2 (i - l₁.length) hi2
      have hadd : off + l₁.length + (i - l₁.length) = off + i := by omega
      rwa [hadd] at h2'

lemma execOffsets_append (ms₁ ms₂ : List RatMotion) (r : ℂ) :
    execOffsets (ms₁ ++ ms₂) r =
      execOffsets ms₁ r +
        execOffsets ms₂ (r * (ms₁.map fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ)).prod) := by
  induction ms₁ generalizing r with
  | nil => simp [execOffsets]
  | cons m ms ih =>
    simp only [List.cons_append, execOffsets, List.map_cons, List.prod_cons, ih, mul_assoc, add_assoc]

lemma execOffsets_zero_d {ms : List RatMotion} (h0 : ∀ m ∈ ms, m.d = 0) (r : ℂ) :
    execOffsets ms r = 0 := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih =>
    simp only [execOffsets, h0 m (List.mem_cons_self ..), GaussianRat.toComplex_zero, mul_zero,
      zero_add]
    exact ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) _

lemma execOffsets_unit_v {ms : List RatMotion} (h1 : ∀ m ∈ ms, m.v = 1) (r : ℂ) :
    execOffsets ms r = r * (ms.map fun m => m.d.toComplex).sum := by
  induction ms generalizing r with
  | nil => simp [execOffsets]
  | cons m ms ih =>
    have hm1 := h1 m (List.mem_cons_self ..)
    have hdiv : m.v.toComplex / (‖m.v.toComplex‖ : ℂ) = 1 := by
      rw [hm1, GaussianRat.toComplex_one]; simp
    simp only [execOffsets, hdiv, mul_one, List.map_cons, List.sum_cons, mul_add]
    rw [ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))]

lemma evalLevels_map_wire {numWires α : ℕ} (f : Fin α → RatMotion) (g : Fin α → ℕ)
    (hg : ∀ i, g i < numWires) (off : ℕ) (b val : ℕ → Bool)
    (hagree : AgreesWithWire
      ((List.finRange α).map fun i => ⟨idMotion, f i, mkWireAssign numWires (g i), false⟩)
      off b val) :
    evalLevels
      ((List.finRange α).map fun i => ⟨idMotion, f i, mkWireAssign numWires (g i), false⟩)
      off b =
    (List.finRange α).map fun i => if val (g i) then f i else idMotion := by
  apply List.ext_getElem
  · simp [evalLevels]
  · intro i hi1 hi2
    have hi : i < α := by simpa [evalLevels] using hi1
    have hbi := hagree i (by simp [hi])
    simp only [List.getElem_map, List.getElem_finRange, mkWireAssign, hg, ↓reduceDIte] at hbi
    simp only [evalLevels, List.getElem_map, List.getElem_zipIdx, List.getElem_finRange,
      Nat.zero_add, hbi]

/-- Exact evaluation of a single `W_t ++ W̄_t` term block on any agreeing bit assignment. -/
lemma execMotions_termBlock (S : WeakRowSystem) (M T_off numWires : ℕ) (hT : 0 < T_off)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth)
    (reW imW : Fin (bitWidth S M) → ℕ)
    (hWires : S.circuit.numWires ≤ numWires)
    (hreW : ∀ β, reW β < numWires) (himW : ∀ β, imW β < numWires)
    (off : ℕ) (b val : ℕ → Bool)
    (hagree : AgreesWithWire (termBlockLevels S M T_off numWires spec reW imW) off b val)
    (hSigned : ℤ)
    (hRe_eq : twosComplement (fun β => val (reW β)) =
      hSigned * (gaussProdPrefix (adjHat S M) (adjQ S M) (fun e => val (spec.alphaWires e).1) S.m le_rfl).1)
    (hIm_eq : twosComplement (fun β => val (imW β)) =
      hSigned * (gaussProdPrefix (adjHat S M) (adjQ S M) (fun e => val (spec.alphaWires e).1) S.m le_rfl).2)
    (H : ℝ) (z : ℂ) :
    let ms := evalLevels (termBlockLevels S M T_off numWires spec reW imW) off b
    (execMotions H ms (z, 1)).2 = 1 ∧
    (execMotions H ms (z, 1)).1.re =
      z.re + ((hSigned : ℝ) / (T_off : ℝ)) *
        ∏ e : Fin S.m, if val (spec.alphaWires e).1 then (S.vecs e).len else 1 := by
  let L := bitWidth S M
  let Q := adjQProd S M
  let W_lvls := compBlockLevels S M T_off numWires spec reW imW
  let M_lvls := mirrorBlockLevels S M numWires spec
  have halphaW : ∀ e : Fin S.m, (spec.alphaWires e).1 < numWires :=
    fun e => lt_of_lt_of_le (spec.alphaWires e).2 hWires
  rcases agreesWithWire_append.mp hagree with ⟨hagreeW, hagreeM⟩
  have hW_eval : evalLevels W_lvls off b =
      ((List.finRange S.m).map fun e =>
        if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion) ++
      ((List.finRange L).map fun β =>
        if val (reW β) then ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩ else idMotion) ++
      ((List.finRange L).map fun β =>
        if val (imW β) then ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩ else idMotion) ++
      ((List.finRange S.m).map fun e =>
        if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion) := by
    dsimp only [W_lvls, compBlockLevels]
    rw [evalLevels_append, evalLevels_append, evalLevels_append]
    have ha1 := agreesWithWire_append.mp hagreeW
    have ha2 := agreesWithWire_append.mp ha1.1
    have ha3 := agreesWithWire_append.mp ha2.1
    rw [evalLevels_map_wire (adjVMotion S M) (fun e => (spec.alphaWires e).1) halphaW _ _ _ ha3.1,
      evalLevels_map_wire (fun β => ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩) reW hreW _ _ _ ha3.2,
      evalLevels_map_wire (fun β => ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩) imW himW _ _ _ ha2.2,
      evalLevels_map_wire (adjVConjMotion S M) (fun e => (spec.alphaWires e).1) halphaW _ _ _ ha1.2]
  have hM_eval : evalLevels M_lvls (off + W_lvls.length) b =
      ((List.finRange S.m).map fun e =>
        if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion) ++
      List.replicate (2 * L) idMotion ++
      ((List.finRange S.m).map fun e =>
        if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion) := by
    dsimp only [M_lvls, mirrorBlockLevels]
    rw [evalLevels_append, evalLevels_append]
    have ha1 := agreesWithWire_append.mp hagreeM
    have ha2 := agreesWithWire_append.mp ha1.1
    rw [evalLevels_map_wire (adjVConjMotion S M) (fun e => (spec.alphaWires e).1) halphaW _ _ _ ha2.1,
      evalLevels_map_wire (adjVMotion S M) (fun e => (spec.alphaWires e).1) halphaW _ _ _ ha1.2]
    congr 1; congr 1
    apply List.ext_getElem
    · simp [evalLevels, L]
    · intro i hi1 hi2
      simp [evalLevels, ite_self]
  -- Show evalLevels M_lvls = (evalLevels W_lvls).map RatMotion.mirror
  have hmirror_eq : evalLevels M_lvls (off + W_lvls.length) b =
      (evalLevels W_lvls off b).map RatMotion.mirror := by
    rw [hM_eval, hW_eval]
    simp only [List.map_append, List.map_map, List.append_assoc]
    have hmir_turn : (List.map (RatMotion.mirror ∘ fun e =>
        if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion) (List.finRange S.m)) =
        (List.finRange S.m).map fun e =>
          if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion := by
      apply List.map_congr_left; intro e _
      simp only [Function.comp_apply]
      cases val (spec.alphaWires e).1
      · simp [idMotion_mirror]
      · simp [RatMotion.mirror, adjVMotion, adjVConjMotion]
    have hmir_unturn : (List.map (RatMotion.mirror ∘ fun e =>
        if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion) (List.finRange S.m)) =
        (List.finRange S.m).map fun e =>
          if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion := by
      apply List.map_congr_left; intro e _
      simp only [Function.comp_apply]
      cases val (spec.alphaWires e).1
      · simp [idMotion_mirror]
      · simp only [↓reduceIte, RatMotion.mirror, adjVMotion, adjVConjMotion]
        congr 1; ext <;> simp
    have hmir_re : (List.map (RatMotion.mirror ∘ fun β =>
        if val (reW β) then ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩ else idMotion)
        (List.finRange L)) = List.replicate L idMotion := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate, Function.comp_apply]
        split_ifs
        · simp [RatMotion.mirror, idMotion, GaussianRat.conj]; rfl
        · exact idMotion_mirror
    have hmir_im : (List.map (RatMotion.mirror ∘ fun β =>
        if val (imW β) then ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩ else idMotion)
        (List.finRange L)) = List.replicate L idMotion := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate, Function.comp_apply]
        split_ifs
        · simp [RatMotion.mirror, idMotion, GaussianRat.conj]; rfl
        · exact idMotion_mirror
    have hrep2 : List.replicate (2 * L) idMotion = List.replicate L idMotion ++ List.replicate L idMotion := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hmir_turn, hmir_re, hmir_im, hmir_unturn, hrep2, List.append_assoc]
  -- Compute W_lvls direction (= 1) and execOffsets using hW_eval directly!
  let U : ℂ := ∏ e : Fin S.m,
    if val (spec.alphaWires e).1 then (adjV S M e).toComplex / (‖(adjV S M e).toComplex‖ : ℂ) else 1
  have hturn_prod : (List.map (fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ))
      ((List.finRange S.m).map fun e =>
        if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion)).prod = U := by
    rw [List.map_map]
    have hcongr : List.map ((fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ)) ∘ fun e =>
        if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion) (List.finRange S.m) =
        (List.finRange S.m).map fun e =>
          if val (spec.alphaWires e).1 then (adjV S M e).toComplex / (‖(adjV S M e).toComplex‖ : ℂ) else 1 := by
      apply List.map_congr_left; intro e _; simp only [Function.comp_apply]
      cases val (spec.alphaWires e).1 <;> simp [idMotion, adjVMotion, GaussianRat.toComplex_one]
    rw [hcongr, ← Fin.prod_univ_def]
  have hunturn_prod : (List.map (fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ))
      ((List.finRange S.m).map fun e =>
        if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion)).prod =
      ∏ e : Fin S.m,
        if val (spec.alphaWires e).1 then (adjV S M e).conj.toComplex / (‖(adjV S M e).conj.toComplex‖ : ℂ) else 1 := by
    rw [List.map_map]
    have hcongr : List.map ((fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ)) ∘ fun e =>
        if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion) (List.finRange S.m) =
        (List.finRange S.m).map fun e =>
          if val (spec.alphaWires e).1 then (adjV S M e).conj.toComplex / (‖(adjV S M e).conj.toComplex‖ : ℂ) else 1 := by
      apply List.map_congr_left; intro e _; simp only [Function.comp_apply]
      cases val (spec.alphaWires e).1 <;> simp [idMotion, adjVConjMotion, GaussianRat.toComplex_one]
    rw [hcongr, ← Fin.prod_univ_def]
  have hre_prod : (List.map (fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ))
      ((List.finRange L).map fun β =>
        if val (reW β) then ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩ else idMotion)).prod = 1 := by
    apply List.prod_eq_one; intro y hy; simp only [List.mem_map] at hy
    rcases hy with ⟨_, ⟨β, _, rfl⟩, rfl⟩; split_ifs <;> simp [idMotion, GaussianRat.toComplex_one]
  have him_prod : (List.map (fun m => m.v.toComplex / (‖m.v.toComplex‖ : ℂ))
      ((List.finRange L).map fun β =>
        if val (imW β) then ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩ else idMotion)).prod = 1 := by
    apply List.prod_eq_one; intro y hy; simp only [List.mem_map] at hy
    rcases hy with ⟨_, ⟨β, _, rfl⟩, rfl⟩; split_ifs <;> simp [idMotion, GaussianRat.toComplex_one]
  have hW_dir : (execMotions H (evalLevels W_lvls off b) (0, 1)).2 = 1 := by
    rw [execMotions_snd, one_mul, hW_eval]
    simp only [List.map_append, List.prod_append, hturn_prod, hre_prod, him_prod, hunturn_prod,
      mul_one]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro e _
    cases val (spec.alphaWires e).1
    · simp
    · simp only [↓reduceIte]
      exact div_norm_mul_conj_div_norm ((S.vecs e).angleAdjustVec_ne_zero (2 * M))
  -- Compute execOffsets (evalLevels W_lvls off b) 1
  have hW_off : (execOffsets (evalLevels W_lvls off b) 1).re =
      ((hSigned : ℝ) / (T_off : ℝ)) *
        ∏ e : Fin S.m, if val (spec.alphaWires e).1 then (S.vecs e).len else 1 := by
    have hoff_eq : execOffsets (evalLevels W_lvls off b) 1 =
        (((hSigned : ℝ) / (T_off : ℝ) *
          ∏ e : Fin S.m, if val (spec.alphaWires e).1 then (S.vecs e).len else 1 : ℝ) : ℂ) := by
      rw [hW_eval, execOffsets_append, execOffsets_append, execOffsets_append]
      have hz_turn : execOffsets ((List.finRange S.m).map fun e =>
          if val (spec.alphaWires e).1 then adjVMotion S M e else idMotion) 1 = 0 := by
        apply execOffsets_zero_d; intro m hm; simp only [List.mem_map] at hm
        rcases hm with ⟨e, _, rfl⟩; split_ifs <;> rfl
      have hz_unturn : ∀ r : ℂ, execOffsets ((List.finRange S.m).map fun e =>
          if val (spec.alphaWires e).1 then adjVConjMotion S M e else idMotion) r = 0 := by
        intro r; apply execOffsets_zero_d; intro m hm; simp only [List.mem_map] at hm
        rcases hm with ⟨e, _, rfl⟩; split_ifs <;> rfl
      have hre_off : execOffsets ((List.finRange L).map fun β =>
          if val (reW β) then ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩ else idMotion) U =
          U * (((twosComplement (fun β => val (reW β)) : ℝ) / ((Q : ℝ) * (T_off : ℝ)) : ℝ) : ℂ) := by
        rw [execOffsets_unit_v]
        · congr 1
          rw [List.map_map]
          have hcongr : List.map ((fun m => m.d.toComplex) ∘ fun β =>
              if val (reW β) then ⟨1, idMotion.v_ne_zero, ⟨digitWeight Q T_off L β, 0⟩⟩ else idMotion)
              (List.finRange L) =
              (List.finRange L).map fun β =>
                ((if val (reW β) then (digitWeight Q T_off L β : ℝ) else 0 : ℝ) : ℂ) := by
            apply List.map_congr_left; intro β _; simp only [Function.comp_apply]
            cases val (reW β)
            · simp [idMotion, GaussianRat.toComplex_zero]
            · apply Complex.ext <;> simp [GaussianRat.toComplex]
          rw [hcongr, ← Fin.sum_univ_def, ← Complex.ofReal_sum]
          congr 1
          exact sum_digitWeight_eq Q T_off L (by have := bitWidth_ge_two S M; omega) (fun β => val (reW β))
        · intro m hm; simp only [List.mem_map] at hm; rcases hm with ⟨β, _, rfl⟩; split_ifs <;> rfl
      have him_off : execOffsets ((List.finRange L).map fun β =>
          if val (imW β) then ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩ else idMotion) U =
          U * (Complex.I * (((twosComplement (fun β => val (imW β)) : ℝ) / ((Q : ℝ) * (T_off : ℝ)) : ℝ) : ℂ)) := by
        rw [execOffsets_unit_v]
        · congr 1
          rw [List.map_map]
          have hcongr : List.map ((fun m => m.d.toComplex) ∘ fun β =>
              if val (imW β) then ⟨1, idMotion.v_ne_zero, ⟨0, digitWeight Q T_off L β⟩⟩ else idMotion)
              (List.finRange L) =
              (List.finRange L).map fun β =>
                Complex.I * ((if val (imW β) then (digitWeight Q T_off L β : ℝ) else 0 : ℝ) : ℂ) := by
            apply List.map_congr_left; intro β _; simp only [Function.comp_apply]
            cases val (imW β)
            · simp [idMotion, GaussianRat.toComplex_zero]
            · apply Complex.ext <;> simp [GaussianRat.toComplex]
          rw [hcongr, ← Fin.sum_univ_def, ← Finset.mul_sum, ← Complex.ofReal_sum]
          congr 2
          exact sum_digitWeight_eq Q T_off L (by have := bitWidth_ge_two S M; omega) (fun β => val (imW β))
        · intro m hm; simp only [List.mem_map] at hm; rcases hm with ⟨β, _, rfl⟩; split_ifs <;> rfl
      rw [hz_turn, hz_unturn, zero_add, add_zero, one_mul, hturn_prod,
        List.map_append, List.prod_append, hturn_prod, hre_prod, mul_one, one_mul, hre_off, him_off]
      -- Combine U * (re + I * im) / (Q * T_off) = (hSigned / T_off) * ∏ len
      rw [hRe_eq, hIm_eq]
      set G := gaussProdPrefix (adjHat S M) (adjQ S M) (fun e => val (spec.alphaWires e).1) S.m le_rfl
      have hG_c : (GaussianRat.ofIntPair G).toComplex =
          (Q : ℂ) * ∏ e : Fin S.m, if val (spec.alphaWires e).1 then (adjV S M e).conj.toComplex else 1 := by
        rw [gaussProdPrefix_toComplex]
        have hQ : (Q : ℂ) = ∏ e : Fin S.m, ((adjQ S M e : ℕ) : ℂ) := by
          unfold Q adjQProd; push_cast; rfl
        rw [hQ, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro e _
        cases val (spec.alphaWires e).1
        · simp
        · simp only [↓reduceIte, GaussianRat.toComplex_conj, adjHat_toComplex_eq, map_mul,
            map_natCast]
      have hUG : U * (GaussianRat.ofIntPair G).toComplex =
          (Q : ℂ) * ∏ e : Fin S.m, if val (spec.alphaWires e).1 then ((S.vecs e).len : ℂ) else 1 := by
        rw [hG_c, mul_left_comm]
        congr 1
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro e _
        cases val (spec.alphaWires e).1
        · simp
        · simp only [↓reduceIte]
          have hv_ne : (adjV S M e).toComplex ≠ 0 :=
            (GaussianRat.toComplex_ne_zero_iff _).mpr ((S.vecs e).angleAdjustVec_ne_zero (2 * M))
          have hn_ne : (‖(adjV S M e).toComplex‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne)
          have hnorm : ‖(adjV S M e).toComplex‖ = (S.vecs e).len :=
            (S.vecs e).norm_angleAdjustVec (2 * M)
          rw [GaussianRat.toComplex_conj]
          calc
            (adjV S M e).toComplex / ↑‖(adjV S M e).toComplex‖ * (starRingEnd ℂ) (adjV S M e).toComplex
                = ((adjV S M e).toComplex * (starRingEnd ℂ) (adjV S M e).toComplex) / ↑‖(adjV S M e).toComplex‖ := by ring
            _ = (↑‖(adjV S M e).toComplex‖ ^ 2) / ↑‖(adjV S M e).toComplex‖ := by
                  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
            _ = ↑‖(adjV S M e).toComplex‖ := by field_simp [hn_ne]
            _ = ((S.vecs e).len : ℂ) := by rw [hnorm]
      have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (adjQProd_pos S M).ne'
      have hT_ne : (T_off : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      have hcomb :
          U * ↑((↑(hSigned * G.1) : ℝ) / ((Q : ℝ) * (T_off : ℝ))) +
          U * (Complex.I * ↑((↑(hSigned * G.2) : ℝ) / ((Q : ℝ) * (T_off : ℝ)))) =
          ((hSigned : ℂ) / ((Q : ℂ) * (T_off : ℂ))) * (U * (GaussianRat.ofIntPair G).toComplex) := by
        have hG_reim : (GaussianRat.ofIntPair G).toComplex = (G.1 : ℂ) + Complex.I * (G.2 : ℂ) := by
          apply Complex.ext <;> simp [GaussianRat.ofIntPair, GaussianRat.toComplex]
        rw [hG_reim]
        push_cast
        ring
      rw [hcomb, hUG]
      have hprod_cast : (∏ e : Fin S.m, if val (spec.alphaWires e).1 then ((S.vecs e).len : ℂ) else 1) =
          ↑(∏ e : Fin S.m, if val (spec.alphaWires e).1 then (S.vecs e).len else 1) := by
        rw [Complex.ofReal_prod]
        apply Finset.prod_congr rfl; intro e _; cases val (spec.alphaWires e).1 <;> simp
      rw [hprod_cast]
      have hLHS : ((hSigned : ℂ) / ((Q : ℂ) * (T_off : ℂ))) *
          ((Q : ℂ) * ↑(∏ e : Fin S.m, if val (spec.alphaWires e).1 then (S.vecs e).len else 1)) =
          ((hSigned : ℂ) / (T_off : ℂ)) *
          ↑(∏ e : Fin S.m, if val (spec.alphaWires e).1 then (S.vecs e).len else 1) := by
        field_simp [hQ_ne, hT_ne]
      rw [hLHS]
      simp [Complex.ofReal_mul, Complex.ofReal_div]
    rw [hoff_eq, Complex.ofReal_re]
  -- Combine W_lvls and M_lvls via execMotions_append_mirror
  dsimp only [termBlockLevels]
  rw [evalLevels_append, hmirror_eq]
  have hshift : execMotions H (evalLevels W_lvls off b ++ (evalLevels W_lvls off b).map RatMotion.mirror) (z, 1) =
      (z + (execMotions H (evalLevels W_lvls off b ++ (evalLevels W_lvls off b).map RatMotion.mirror) (0, 1)).1,
       (execMotions H (evalLevels W_lvls off b ++ (evalLevels W_lvls off b).map RatMotion.mirror) (0, 1)).2) := by
    have hz : (z, (1 : ℂ)) = (z + 0, 1) := by ext <;> simp
    conv_lhs => rw [hz]
    exact execMotions_fst_shift H _ z 0 1
  rw [hshift]
  rcases execMotions_append_mirror H (evalLevels W_lvls off b) hW_dir with ⟨h2, h1⟩
  exact ⟨h2, by simp only [Complex.add_re, h1, hW_off]⟩

/-! ### Row-by-row execution and final Lemma 4.8 theorems -/

def CompiledItem.toSched {S : WeakRowSystem} {L : ℕ} : CompiledItem S L → SchedItem S
  | .term spec neg _ _ => .term spec neg
  | .checkpoint j => .checkpoint j

lemma compileSchedCircuit_map_toSched (S : WeakRowSystem) (M : ℕ) (C : BoolCircuit)
    (items : List (SchedItem S)) :
    (compileSchedCircuit S M C items).2.map CompiledItem.toSched = items := by
  induction items generalizing C with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | checkpoint j => simp [compileSchedCircuit, CompiledItem.toSched, ih]
    | term spec neg => simp [compileSchedCircuit, CompiledItem.toSched, ih]

lemma buildOrigLevels_append (S : WeakRowSystem) (M T_off numWires : ℕ)
    (c₁ c₂ : List (CompiledItem S (bitWidth S M))) :
    buildOrigLevels S M T_off numWires (c₁ ++ c₂) =
      buildOrigLevels S M T_off numWires c₁ ++ buildOrigLevels S M T_off numWires c₂ := by
  induction c₁ with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | checkpoint j => simp [buildOrigLevels, ih]
    | term spec neg reW imW => simp [buildOrigLevels, ih, List.append_assoc]

lemma termBlockLevels_not_marked (S : WeakRowSystem) (M T_off numWires : ℕ)
    (spec : RowTermSpec S.circuit.numWires S.m S.coeffWidth)
    (reW imW : Fin (bitWidth S M) → ℕ) :
    ∀ lvl ∈ termBlockLevels S M T_off numWires spec reW imW, lvl.isMarked = false := by
  intro lvl hlvl
  unfold termBlockLevels compBlockLevels mirrorBlockLevels at hlvl
  simp only [List.mem_append, List.mem_map, List.mem_finRange, List.mem_replicate, true_and] at hlvl
  rcases hlvl with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> rfl

/-- Evaluation of a list of row terms under witness `wS`. -/
noncomputable def evalTermList (S : WeakRowSystem) (wS : Fin S.circuit.numInputs → Bool)
    (ts : List (RowTermSpec S.circuit.numWires S.m S.coeffWidth)) : ℝ :=
  (ts.map fun term =>
    let h : ℤ := twosComplement (fun b => S.circuit.evalWire wS (term.coeffWires b).1 (term.coeffWires b).2)
    let prod : ℝ := ∏ e : Fin S.m,
      if S.circuit.evalWire wS (term.alphaWires e).1 (term.alphaWires e).2 then (S.vecs e).len else 1
    (h : ℝ) * prod).sum

/-- Validity predicate for a compiled schedule item with respect to `C_ext` and `w`. -/
def CompiledItemValid (S : WeakRowSystem) (M : ℕ) (C_ext : BoolCircuit)
    (w : Fin C_ext.numInputs → Bool) (wS : Fin S.circuit.numInputs → Bool) :
    CompiledItem S (bitWidth S M) → Prop
  | .checkpoint _ => True
  | .term spec neg reW imW =>
    (∀ i, reW i < C_ext.numWires) ∧ (∀ i, imW i < C_ext.numWires) ∧
    let h0 : ℤ := twosComplement (fun b => S.circuit.evalIdx wS (spec.coeffWires b).1)
    let hSigned : ℤ := if neg then h0 else -h0
    let (P, Q) := gaussProdPrefix (adjHat S M) (adjQ S M)
      (fun e => S.circuit.evalIdx wS (spec.alphaWires e).1) S.m le_rfl
    twosComplement (fun i => C_ext.evalIdx w (reW i)) = hSigned * P ∧
    twosComplement (fun i => C_ext.evalIdx w (imW i)) = hSigned * Q

lemma execMotions_termItems (S : WeakRowSystem) (M T_off : ℕ) (hT : 0 < T_off)
    (C_ext : BoolCircuit) (hext : CircuitExtends S.circuit C_ext)
    (w : Fin C_ext.numInputs → Bool)
    (ts : List (RowTermSpec S.circuit.numWires S.m S.coeffWidth)) (neg : Bool)
    (cItems : List (CompiledItem S (bitWidth S M)))
    (hmap : cItems.map CompiledItem.toSched = ts.map fun spec => SchedItem.term spec neg)
    (hvalid : ∀ it ∈ cItems,
      CompiledItemValid S M C_ext w (fun j => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩) it)
    (off : ℕ) (b : ℕ → Bool)
    (hagree : AgreesWithWire (buildOrigLevels S M T_off C_ext.numWires cItems) off b (C_ext.evalIdx w))
    (H : ℝ) (z : ℂ) :
    let wS : Fin S.circuit.numInputs → Bool := fun j => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩
    let lvls := buildOrigLevels S M T_off C_ext.numWires cItems
    (∀ lvl ∈ lvls, lvl.isMarked = false) ∧
    (execMotions H (evalLevels lvls off b) (z, 1)).2 = 1 ∧
    (execMotions H (evalLevels lvls off b) (z, 1)).1.re =
      z.re + (if neg then (1 : ℝ) else -1) * (evalTermList S wS ts / (T_off : ℝ)) := by
  set wS : Fin S.circuit.numInputs → Bool := fun j => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩
  have hWires : S.circuit.numWires ≤ C_ext.numWires := by
    dsimp only [BoolCircuit.numWires]; have := hext.hInputs; have := hext.hGates; omega
  induction ts generalizing cItems off z with
  | nil =>
    cases cItems with
    | nil =>
      refine ⟨(fun _ h => by cases h), rfl, ?_⟩
      simp [buildOrigLevels, evalLevels, execMotions, evalTermList]
    | cons _ _ => simp at hmap
  | cons spec rest ih =>
    cases cItems with
    | nil => simp at hmap
    | cons it cRest =>
      cases it with
      | checkpoint _ => simp [CompiledItem.toSched] at hmap
      | term spec' neg' reW imW =>
        simp only [List.map_cons, CompiledItem.toSched] at hmap
        rcases List.cons.inj hmap with ⟨h1, hmapRest⟩
        cases h1
        have hvit := hvalid (.term spec neg reW imW) (List.mem_cons_self ..)
        rcases hvit with ⟨hreW, himW, hRe_eq, hIm_eq⟩
        have hvalidRest : ∀ x ∈ cRest, CompiledItemValid S M C_ext w wS x :=
          fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
        dsimp only [buildOrigLevels] at hagree ⊢
        rcases agreesWithWire_append.mp hagree with ⟨haBlk, haRest⟩
        have halpha_eq : (fun e : Fin S.m => C_ext.evalIdx w (spec.alphaWires e).1) =
            (fun e : Fin S.m => S.circuit.evalIdx wS (spec.alphaWires e).1) := by
          funext e; exact hext.evalIdx_eq_of_eq w (spec.alphaWires e).2
        rw [← halpha_eq] at hRe_eq hIm_eq
        set h0 : ℤ := twosComplement (fun b => S.circuit.evalIdx wS (spec.coeffWires b).1)
        set hSigned : ℤ := if neg then h0 else -h0
        rcases execMotions_termBlock S M T_off C_ext.numWires hT spec reW imW hWires hreW himW
          off b (C_ext.evalIdx w) haBlk hSigned hRe_eq hIm_eq H z with ⟨hblk2, hblk1⟩
        let st1 := execMotions H (evalLevels (termBlockLevels S M T_off C_ext.numWires spec reW imW) off b) (z, 1)
        have hst1_eq : execMotions H (evalLevels (termBlockLevels S M T_off C_ext.numWires spec reW imW) off b) (z, 1) = (st1.1, 1) := by
          ext; rfl; exact hblk2
        rcases ih cRest hmapRest (off + (termBlockLevels S M T_off C_ext.numWires spec reW imW).length)
          haRest st1.1 hvalidRest with ⟨hmRest, hrest2, hrest1⟩
        refine ⟨?_, ?_, ?_⟩
        · intro lvl hlvl
          rcases List.mem_append.mp hlvl with h1 | h2
          · exact termBlockLevels_not_marked S M T_off C_ext.numWires spec reW imW lvl h1
          · exact hmRest lvl h2
        · rw [evalLevels_append, execMotions_append, hst1_eq]; exact hrest2
        · rw [evalLevels_append, execMotions_append, hst1_eq, hrest1, hblk1]
          have hcoeff_eq : h0 = twosComplement (fun i => S.circuit.evalWire wS (spec.coeffWires i).1 (spec.coeffWires i).2) := by
            dsimp only [h0]; congr 1; funext i; exact S.circuit.evalIdx_of_lt wS (spec.coeffWires i).2
          have hprod_eq : (∏ e : Fin S.m, if C_ext.evalIdx w (spec.alphaWires e).1 then (S.vecs e).len else 1) =
              ∏ e : Fin S.m, if S.circuit.evalWire wS (spec.alphaWires e).1 (spec.alphaWires e).2 then (S.vecs e).len else 1 := by
            apply Finset.prod_congr rfl; intro e _
            rw [hext.evalIdx_eq_of_eq w (spec.alphaWires e).2, S.circuit.evalIdx_of_lt wS (spec.alphaWires e).2]
          have hsgn : (hSigned : ℝ) = (if neg then (1 : ℝ) else -1) * (h0 : ℝ) := by
            simp only [hSigned]; cases neg <;> simp
          rw [hprod_eq, hsgn, hcoeff_eq]
          simp only [evalTermList, List.map_cons, List.sum_cons]
          ring

lemma execMotions_idMotion (H : ℝ) (z : ℂ) :
    idMotion.act H (z, 1) = (z + Complex.I * (H : ℂ), 1) := by
  simp [RatMotion.act, idMotion, GaussianRat.toComplex_one, GaussianRat.toComplex_zero]

lemma execMotions_replicate_id (H : ℝ) (k : ℕ) (z : ℂ) :
    (execMotions H (List.replicate k idMotion) (z, 1)).2 = 1 ∧
    (execMotions H (List.replicate k idMotion) (z, 1)).1.re = z.re := by
  induction k generalizing z with
  | zero => simp [execMotions]
  | succ k ih =>
    simp only [List.replicate_succ, execMotions, List.foldl_cons, execMotions_idMotion]
    rcases ih (z + Complex.I * (H : ℂ)) with ⟨h2, h1⟩
    exact ⟨h2, by
      change (execMotions H (List.replicate k idMotion) (z + Complex.I * (H : ℂ), 1)).1.re = z.re
      rw [h1]; simp⟩

/-- Execution of a single reset row (`j.1 + 1 < S.k`). -/
lemma execMotions_row_reset (S : WeakRowSystem) (M T_off : ℕ) (hT : 0 < T_off)
    (C_ext : BoolCircuit) (hext : CircuitExtends S.circuit C_ext)
    (w : Fin C_ext.numInputs → Bool) (j : Fin S.k) (hj : j.1 + 1 < S.k)
    (cItems : List (CompiledItem S (bitWidth S M)))
    (hmap : cItems.map CompiledItem.toSched = rowSched S j)
    (hvalid : ∀ it ∈ cItems,
      CompiledItemValid S M C_ext w (fun i => w ⟨i.1, by rw [hext.hInputs]; exact i.2⟩) it)
    (off : ℕ) (b : ℕ → Bool)
    (hagree : AgreesWithWire (buildOrigLevels S M T_off C_ext.numWires cItems) off b (C_ext.evalIdx w))
    (H : ℝ) (z : ℂ) (hz : z.re = 0) :
    let wS : Fin S.circuit.numInputs → Bool := fun i => w ⟨i.1, by rw [hext.hInputs]; exact i.2⟩
    let lvls := buildOrigLevels S M T_off C_ext.numWires cItems
    (execMotions H (evalLevels lvls off b) (z, 1)).2 = 1 ∧
    (execMotions H (evalLevels lvls off b) (z, 1)).1.re = 0 ∧
    (∀ (p : ℕ) (hp : p < lvls.length), lvls[p].isMarked = true →
      b (off + p) = false ∧
      (execMotions H ((evalLevels lvls off b).take p) (z, 1)).2 = 1 ∧
      (execMotions H ((evalLevels lvls off b).take p) (z, 1)).1.re = -S.evalRow wS j / (T_off : ℝ)) ∧
    (∃ (p : ℕ) (hp : p < lvls.length), lvls[p].isMarked = true ∧
      (execMotions H ((evalLevels lvls off b).take p) (z, 1)).1.re = -S.evalRow wS j / (T_off : ℝ)) := by
  set wS : Fin S.circuit.numInputs → Bool := fun i => w ⟨i.1, by rw [hext.hInputs]; exact i.2⟩
  have hrow : rowSched S j =
      ((S.rowTerms j).map fun spec => SchedItem.term spec false) ++
      ([SchedItem.checkpoint j] ++ (S.rowTerms j).map fun spec => SchedItem.term spec true) := by
    unfold rowSched; simp [hj, List.append_assoc]
  rw [hrow] at hmap
  rcases List.map_eq_append_iff.mp hmap with ⟨cEval, cRest, rfl, hmapEval, hmapRest⟩
  cases cRest with
  | nil => simp at hmapRest
  | cons itChk cReset =>
    cases itChk with
    | term _ _ _ _ => simp [CompiledItem.toSched] at hmapRest
    | checkpoint j' =>
      simp only [List.map_cons, CompiledItem.toSched] at hmapRest
      rcases List.cons.inj hmapRest with ⟨hjeq, hmapReset⟩
      cases hjeq
      have hvEval : ∀ it ∈ cEval, CompiledItemValid S M C_ext w wS it :=
        fun it hit => hvalid it (List.mem_append_left _ hit)
      have hvReset : ∀ it ∈ cReset, CompiledItemValid S M C_ext w wS it :=
        fun it hit => hvalid it (List.mem_append_right _ (List.mem_cons_of_mem _ hit))
      set lvlsEval := buildOrigLevels S M T_off C_ext.numWires cEval
      set lvlsReset := buildOrigLevels S M T_off C_ext.numWires cReset
      set chkLvl : LevelSpec C_ext.numWires := ⟨idMotion, idMotion, .fixedZero, true⟩
      have hlvls_eq : buildOrigLevels S M T_off C_ext.numWires (cEval ++ CompiledItem.checkpoint j :: cReset) =
          lvlsEval ++ chkLvl :: lvlsReset := by
        rw [buildOrigLevels_append]; rfl
      rw [hlvls_eq] at hagree ⊢
      rcases agreesWithWire_append.mp hagree with ⟨haEval, haTail⟩
      have hchk_b : b (off + lvlsEval.length) = false := by
        have h0 := haTail 0 (by simp)
        simpa [chkLvl] using h0
      have haReset : AgreesWithWire lvlsReset (off + lvlsEval.length + 1) b (C_ext.evalIdx w) := by
        intro i hi
        have h1 := haTail (i + 1) (by simp; omega)
        have hadd : off + lvlsEval.length + (i + 1) = off + lvlsEval.length + 1 + i := by omega
        simpa [hadd] using h1
      rcases execMotions_termItems S M T_off hT C_ext hext w (S.rowTerms j) false cEval hmapEval
        hvEval off b haEval H z with ⟨hmEval, he2, he1⟩
      let st1 := execMotions H (evalLevels lvlsEval off b) (z, 1)
      have hst1_eq : execMotions H (evalLevels lvlsEval off b) (z, 1) = (st1.1, 1) := by
        ext; rfl; exact he2
      have hst1_re : st1.1.re = -S.evalRow wS j / (T_off : ℝ) := by
        rw [he1, hz]; simp only [Bool.false_eq_true, ↓reduceIte]; unfold WeakRowSystem.evalRow evalTermList; ring
      have hst2_eq : execMotions H (evalLevels (lvlsEval ++ chkLvl :: lvlsReset) off b) (z, 1) =
          execMotions H (evalLevels lvlsReset (off + lvlsEval.length + 1) b) (st1.1 + Complex.I * (H : ℂ), 1) := by
        rw [evalLevels_append, evalLevels_cons, execMotions_append, hst1_eq]
        simp only [execMotions, List.foldl_cons, hchk_b, Bool.false_eq_true, ↓reduceIte, chkLvl,
          execMotions_idMotion]
      rcases execMotions_termItems S M T_off hT C_ext hext w (S.rowTerms j) true cReset hmapReset
        hvReset (off + lvlsEval.length + 1) b haReset H (st1.1 + Complex.I * (H : ℂ)) with ⟨hmReset, hr2, hr1⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hst2_eq]; exact hr2
      · rw [hst2_eq, hr1]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero, hst1_re, ↓reduceIte, one_mul]
        unfold WeakRowSystem.evalRow evalTermList; ring
      · intro p hp hmk
        have htake_eval : (evalLevels (lvlsEval ++ chkLvl :: lvlsReset) off b).take lvlsEval.length =
            evalLevels lvlsEval off b := by
          rw [evalLevels_append, List.take_left' (by simp [evalLevels])]
        by_cases hlt : p < lvlsEval.length
        · rw [List.getElem_append_left hlt] at hmk
          have := hmEval lvlsEval[p] (List.getElem_mem hlt)
          rw [this] at hmk; cases hmk
        · by_cases heq : p = lvlsEval.length
          · subst heq
            rw [htake_eval]
            exact ⟨hchk_b, he2, hst1_re⟩
          · have hgt : lvlsEval.length < p := by omega
            have hp_len : p < lvlsEval.length + (lvlsReset.length + 1) := by
              simpa [List.length_append, List.length_cons] using hp
            have hidx : p - lvlsEval.length - 1 < lvlsReset.length := by omega
            rw [List.getElem_append_right (by omega)] at hmk
            have hget : (chkLvl :: lvlsReset)[p - lvlsEval.length]'(by simp only [List.length_cons]; omega) =
                lvlsReset[p - lvlsEval.length - 1]'hidx := by
              have hpos : p - lvlsEval.length = (p - lvlsEval.length - 1) + 1 := by omega
              have hsucc := List.getElem_cons_succ chkLvl lvlsReset (p - lvlsEval.length - 1)
                (by simp only [List.length_cons]; omega)
              simpa only [← hpos] using hsucc
            rw [hget] at hmk
            have := hmReset lvlsReset[p - lvlsEval.length - 1] (List.getElem_mem hidx)
            rw [this] at hmk; cases hmk
      · refine ⟨lvlsEval.length, by simp, ?_, ?_⟩
        · rw [List.getElem_append_right (le_refl _)]; simp [chkLvl]
        · rw [evalLevels_append, List.take_left' (by simp [evalLevels])]
          exact hst1_re

/-- Execution of the prefix of reset rows (`j.1 + 1 < S.k`). -/
lemma execMotions_resetRows (S : WeakRowSystem) (M T_off : ℕ) (hT : 0 < T_off)
    (C_ext : BoolCircuit) (hext : CircuitExtends S.circuit C_ext)
    (w : Fin C_ext.numInputs → Bool) (rows : List (Fin S.k))
    (hrows : ∀ j ∈ rows, j.1 + 1 < S.k)
    (cItems : List (CompiledItem S (bitWidth S M)))
    (hmap : cItems.map CompiledItem.toSched = rows.flatMap (rowSched S))
    (hvalid : ∀ it ∈ cItems,
      CompiledItemValid S M C_ext w (fun i => w ⟨i.1, by rw [hext.hInputs]; exact i.2⟩) it)
    (off : ℕ) (b : ℕ → Bool)
    (hagree : AgreesWithWire (buildOrigLevels S M T_off C_ext.numWires cItems) off b (C_ext.evalIdx w))
    (H : ℝ) (z : ℂ) (hz : z.re = 0) :
    let wS : Fin S.circuit.numInputs → Bool := fun i => w ⟨i.1, by rw [hext.hInputs]; exact i.2⟩
    let lvls := buildOrigLevels S M T_off C_ext.numWires cItems
    (execMotions H (evalLevels lvls off b) (z, 1)).2 = 1 ∧
    (execMotions H (evalLevels lvls off b) (z, 1)).1.re = 0 ∧
    (∀ (p : ℕ) (hp : p < lvls.length), lvls[p].isMarked = true →
      b (off + p) = false ∧
      (execMotions H ((evalLevels lvls off b).take p) (z, 1)).2 = 1 ∧
      ∃ j ∈ rows, (execMotions H ((evalLevels lvls off b).take p) (z, 1)).1.re =
        -S.evalRow wS j / (T_off : ℝ)) ∧
    (∀ j ∈ rows, ∃ (p : ℕ) (hp : p < lvls.length), lvls[p].isMarked = true ∧
      (execMotions H ((evalLevels lvls off b).take p) (z, 1)).1.re = -S.evalRow wS j / (T_off : ℝ)) := by
  set wS : Fin S.circuit.numInputs → Bool := fun i => w ⟨i.1, by rw [hext.hInputs]; exact i.2⟩
  induction rows generalizing cItems off z with
  | nil =>
    cases cItems with
    | nil =>
      refine ⟨rfl, hz, fun _ hp => by simp [buildOrigLevels] at hp, fun _ h => by cases h⟩
    | cons _ _ => simp at hmap
  | cons j rest ih =>
    rw [List.flatMap_cons] at hmap
    rcases List.map_eq_append_iff.mp hmap with ⟨c1, c2, rfl, hm1, hm2⟩
    have hv1 : ∀ it ∈ c1, CompiledItemValid S M C_ext w wS it :=
      fun it hit => hvalid it (List.mem_append_left _ hit)
    have hv2 : ∀ it ∈ c2, CompiledItemValid S M C_ext w wS it :=
      fun it hit => hvalid it (List.mem_append_right _ hit)
    rw [buildOrigLevels_append] at hagree ⊢
    rcases agreesWithWire_append.mp hagree with ⟨ha1, ha2⟩
    let l1 := buildOrigLevels S M T_off C_ext.numWires c1
    let l2 := buildOrigLevels S M T_off C_ext.numWires c2
    rcases execMotions_row_reset S M T_off hT C_ext hext w j (hrows j (List.mem_cons_self ..))
      c1 hm1 hv1 off b ha1 H z hz with ⟨he1_2, he1_1, hmk1, hex1⟩
    let st1 := execMotions H (evalLevels l1 off b) (z, 1)
    have hst1_eq : execMotions H (evalLevels l1 off b) (z, 1) = (st1.1, 1) := by ext; rfl; exact he1_2
    rcases ih (fun r hr => hrows r (List.mem_cons_of_mem _ hr)) c2 hm2 (off + l1.length) ha2
      st1.1 he1_1 hv2 with ⟨he2_2, he2_1, hmk2, hex2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [evalLevels_append, execMotions_append, hst1_eq]; exact he2_2
    · rw [evalLevels_append, execMotions_append, hst1_eq]; exact he2_1
    · intro p hp hmk
      by_cases hlt : p < l1.length
      · rw [List.getElem_append_left hlt] at hmk
        rcases hmk1 p hlt hmk with ⟨hb0, hd2, hd1⟩
        have htake : (evalLevels (l1 ++ l2) off b).take p = (evalLevels l1 off b).take p := by
          rw [evalLevels_append, List.take_append_of_le_length (by simp [evalLevels]; omega)]
        rw [htake]
        exact ⟨hb0, hd2, ⟨j, List.mem_cons_self .., hd1⟩⟩
      · have hle1 : l1.length ≤ p := by omega
        rw [List.getElem_append_right hle1] at hmk
        have hp2 : p - l1.length < l2.length := by
          simp only [List.length_append] at hp; dsimp only [l1, l2] at *; omega
        rcases hmk2 (p - l1.length) hp2 hmk with ⟨hb0, hd2, ⟨j', hj', hd1⟩⟩
        have hadd : off + l1.length + (p - l1.length) = off + p := by omega
        rw [hadd] at hb0
        have htake : (evalLevels (l1 ++ l2) off b).take p =
            evalLevels l1 off b ++ (evalLevels l2 (off + l1.length) b).take (p - l1.length) := by
          rw [evalLevels_append, List.take_append]
          have hlen1 : (evalLevels l1 off b).length = l1.length := by simp [evalLevels]
          rw [List.take_of_length_le (by rw [hlen1]; exact hle1), hlen1]
        rw [htake, execMotions_append, hst1_eq]
        exact ⟨hb0, hd2, ⟨j', List.mem_cons_of_mem _ hj', hd1⟩⟩
    · intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'rest
      · rcases hex1 with ⟨p, hp, hmk, hre⟩
        refine ⟨p, by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [List.getElem_append_left hp]; exact hmk
        · rw [evalLevels_append, List.take_append_of_le_length (by simp [evalLevels]; exact le_of_lt hp)]
          exact hre
      · rcases hex2 j' hj'rest with ⟨p, hp, hmk, hre⟩
        refine ⟨l1.length + p, by simp only [List.length_append]; dsimp only [l1, l2] at *; omega, ?_, ?_⟩
        · rw [List.getElem_append_right (Nat.le_add_right _ _)]
          have : l1.length + p - l1.length = p := Nat.add_sub_cancel_left _ _
          simpa [this] using hmk
        · rw [evalLevels_append, List.take_append]
          have hlen1 : (evalLevels l1 off b).length = l1.length := by simp [evalLevels]
          rw [List.take_of_length_le (by rw [hlen1]; exact Nat.le_add_right _ _), hlen1, Nat.add_sub_cancel_left,
            execMotions_append, hst1_eq]
          exact hre

lemma finRange_eq_init_append_last (k : ℕ) (hk : 1 ≤ k) :
    List.finRange k =
      ((List.finRange (k - 1)).map fun r => ⟨r.1, by omega⟩) ++ [⟨k - 1, by omega⟩] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi : i < k := by simpa using hi1
    simp only [List.getElem_finRange]
    by_cases hlt : i < k - 1
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      have heq : i - ((List.finRange (k - 1)).map fun r : Fin (k - 1) => (⟨r.1, by omega⟩ : Fin k)).length = 0 := by
        simp; omega
      simp only [heq, List.getElem_singleton]
      ext; dsimp; omega

/-- Full execution of `origLevels` for `compileWordAt S M hM`. -/
lemma execMotions_origLevels (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M) (H : ℝ)
    (b : Fin (compileWordAt S M hM).n → Bool)
    (w : Fin (compileSchedCircuit S M S.circuit (fullSched S)).1.numInputs → Bool)
    (hagree_orig :
      let compiled := compileSchedCircuit S M S.circuit (fullSched S)
      let C_ext := compiled.1
      let n_aux := circuitCodeAuxCount C_ext
      let n₀ := (buildOrigLevels S M 1 C_ext.numWires compiled.2).length
      let Λ_nat := 10 ^ 7 * (2 * (n_aux + n₀) + 2)
      let T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
      let origLevels := buildOrigLevels S M T_off C_ext.numWires compiled.2
      AgreesWithWire origLevels n_aux (fun i => if h : i < (compileWordAt S M hM).n then b ⟨i, h⟩ else false)
        (C_ext.evalIdx w)) :
    let W := compileWordAt S M hM
    let compiled := compileSchedCircuit S M S.circuit (fullSched S)
    let C_ext := compiled.1
    let n_aux := circuitCodeAuxCount C_ext
    let n₀ := (buildOrigLevels S M 1 C_ext.numWires compiled.2).length
    let T_off : ℕ := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * (10 ^ 7 * (2 * (n_aux + n₀) + 2))
    ∃ hext : CircuitExtends S.circuit C_ext,
      let wS : Fin S.circuit.numInputs → Bool := fun j => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩
      (∀ i ∈ W.marked, b i = false ∧
        (W.fwdState H b i.1 (Nat.le_of_lt i.2)).2 = 1 ∧
        ∃ j : Fin S.k, j.1 + 1 < S.k ∧
          (W.fwdState H b i.1 (Nat.le_of_lt i.2)).1.re = -S.evalRow wS j / (T_off : ℝ)) ∧
      (∀ j : Fin S.k, j.1 + 1 < S.k →
        ∃ i ∈ W.marked,
          (W.fwdState H b i.1 (Nat.le_of_lt i.2)).1.re = -S.evalRow wS j / (T_off : ℝ)) ∧
      (W.fwdState H b W.n le_rfl).2 = 1 ∧
      (W.fwdState H b W.n le_rfl).1.re = -S.evalRow wS ⟨S.k - 1, by have := S.hk; omega⟩ / (T_off : ℝ) := by
  let compiled := compileSchedCircuit S M S.circuit (fullSched S)
  let C_ext := compiled.1
  let cItems := compiled.2
  let n_aux := circuitCodeAuxCount C_ext
  let n₀ := (buildOrigLevels S M 1 C_ext.numWires cItems).length
  let Λ_nat := 10 ^ 7 * (2 * (n_aux + n₀) + 2)
  let T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
  let origLevels := buildOrigLevels S M T_off C_ext.numWires cItems
  let W := compileWordAt S M hM
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 C_ext.numWires cItems
  have hWn : W.n = n_aux + n₀ := rfl
  have hT_pos : 0 < T_off := by
    have hct := countTerms_fullSched_pos S
    have h2 : 0 < 2 ^ (bitWidth S M + 2) := by positivity
    have hL : 0 < Λ_nat := by dsimp only [Λ_nat]; omega
    exact Nat.mul_pos (Nat.mul_pos h2 hct) hL
  rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, hspec⟩
  refine ⟨hext, ?_⟩
  let wS : Fin S.circuit.numInputs → Bool := fun j => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩
  have hvalid : ∀ it ∈ cItems, CompiledItemValid S M C_ext w wS it := by
    intro it hit
    have h := hspec it hit
    cases it with
    | checkpoint _ => trivial
    | term spec neg reW imW =>
      rcases h with ⟨hre, him, hev⟩
      exact ⟨hre, him, hev w⟩
  let bNat : ℕ → Bool := fun i => if h : i < W.n then b ⟨i, h⟩ else false
  -- Connect W.fwdState at n_aux + p to evalLevels origLevels n_aux bNat
  have hfwd_eq : ∀ (p : ℕ) (hp : p ≤ n₀),
      W.fwdState H b (n_aux + p) (by omega) =
        execMotions H ((evalLevels origLevels n_aux bNat).take p)
          (execMotions H (List.replicate n_aux idMotion) (0, 1)) := by
    intro p hp
    unfold PairedReturnWord.fwdState
    dsimp only
    rw [← execMotions_append]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_finRange, List.length_append,
        List.length_replicate, evalLevels, List.length_zipIdx, hlen, hWn]
      omega
    · intro k hk1 hk2
      have hk : k < n_aux + p := by
        simp only [List.length_map, List.length_take, List.length_finRange, hWn] at hk1; omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
      by_cases hlt : k < n_aux
      · rw [List.getElem_append_left (by simp [hlt])]
        simp only [List.getElem_replicate]
        change (if h : k < n_aux then idMotion else _) = idMotion
        simp [hlt]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_take, evalLevels, List.getElem_map,
          List.getElem_zipIdx, Nat.zero_add]
        have hadd : n_aux + (k - n_aux) = k := by omega
        have hkW : k < W.n := by omega
        simp only [bNat, hadd, hkW, ↓reduceDIte]
        change (if h : k < n_aux then idMotion else
          if b ⟨k, hkW⟩ then (origLevels[k - n_aux]'(by omega)).fwdTrue else (origLevels[k - n_aux]'(by omega)).fwdFalse) = _
        simp only [hlt, ↓reduceDIte]
  -- Split fullSched S = initRows ++ [lastRow]
  let initRows : List (Fin S.k) := (List.finRange (S.k - 1)).map fun r => ⟨r.1, by omega⟩
  let lastRow : Fin S.k := ⟨S.k - 1, by have := S.hk; omega⟩
  have hsched : fullSched S = initRows.flatMap (rowSched S) ++ rowSched S lastRow := by
    unfold fullSched
    rw [finRange_eq_init_append_last S.k S.hk, List.flatMap_append, List.flatMap_singleton]
  have hmap_all : cItems.map CompiledItem.toSched =
      initRows.flatMap (rowSched S) ++ rowSched S lastRow := by
    rw [← hsched]; exact compileSchedCircuit_map_toSched S M S.circuit (fullSched S)
  rcases List.map_eq_append_iff.mp hmap_all with ⟨cInit, cLast, hcEq, hmapInit, hmapLast⟩
  have hvInit : ∀ it ∈ cInit, CompiledItemValid S M C_ext w wS it :=
    fun it hit => hvalid it (by rw [hcEq]; exact List.mem_append_left _ hit)
  have hvLast : ∀ it ∈ cLast, CompiledItemValid S M C_ext w wS it :=
    fun it hit => hvalid it (by rw [hcEq]; exact List.mem_append_right _ hit)
  let lInit := buildOrigLevels S M T_off C_ext.numWires cInit
  let lLast := buildOrigLevels S M T_off C_ext.numWires cLast
  have horig_eq : origLevels = lInit ++ lLast := by
    dsimp only [origLevels, lInit, lLast]
    rw [hcEq, buildOrigLevels_append]
  have hagree_split : AgreesWithWire (lInit ++ lLast) n_aux bNat (C_ext.evalIdx w) := by
    rw [← horig_eq]; exact hagree_orig
  rcases agreesWithWire_append.mp hagree_split with ⟨haInit, haLast⟩
  -- Execute prefix n_aux idMotions
  let st0 := execMotions H (List.replicate n_aux idMotion) (0, 1)
  rcases execMotions_replicate_id H n_aux 0 with ⟨hst0_2, hst0_1⟩
  have hst0_eq : execMotions H (List.replicate n_aux idMotion) (0, 1) = (st0.1, 1) := by
    ext; rfl; exact hst0_2
  -- Execute initRows
  have hinit_lt : ∀ j ∈ initRows, j.1 + 1 < S.k := by
    intro j hj
    simp only [initRows, List.mem_map, List.mem_finRange, true_and] at hj
    rcases hj with ⟨r, rfl⟩
    have hr := r.2
    have hk := S.hk
    dsimp only
    omega
  rcases execMotions_resetRows S M T_off hT_pos C_ext hext w initRows hinit_lt cInit hmapInit hvInit
    n_aux bNat haInit H st0.1 (by simpa using hst0_1) with ⟨hI2, hI1, hImk, hIex⟩
  let stInit := execMotions H (evalLevels lInit n_aux bNat) (st0.1, 1)
  have hstInit_eq : execMotions H (evalLevels lInit n_aux bNat) (st0.1, 1) = (stInit.1, 1) := by
    ext; rfl; exact hI2
  -- Execute lastRow
  have hlast_sched : rowSched S lastRow = (S.rowTerms lastRow).map fun spec => SchedItem.term spec false := by
    unfold rowSched
    have hnot : ¬ (lastRow.1 + 1 < S.k) := by dsimp [lastRow]; have := S.hk; omega
    simp [hnot]
  rw [hlast_sched] at hmapLast
  rcases execMotions_termItems S M T_off hT_pos C_ext hext w (S.rowTerms lastRow) false cLast hmapLast
    hvLast (n_aux + lInit.length) bNat haLast H stInit.1 with ⟨hLmk, hL2, hL1⟩
  -- Assemble all 4 conclusions
  have hmarked_iff : ∀ i : Fin W.n, i ∈ W.marked ↔
      ∃ (p : ℕ) (hp : p < origLevels.length), i.1 = n_aux + p ∧ origLevels[p].isMarked = true := by
    intro i
    have hi_mem : i ∈ W.marked ↔
        (if h : i.1 < n_aux then false else (origLevels[i.1 - n_aux]'(by have := i.2; omega)).isMarked) = true := by
      change i ∈ Finset.univ.filter (fun j : Fin W.n =>
        if h : j.1 < n_aux then false else (origLevels[j.1 - n_aux]'(by have := j.2; omega)).isMarked) ↔ _
      simp
    rw [hi_mem]
    constructor
    · intro h
      by_cases hlt : i.1 < n_aux
      · rw [dif_pos hlt] at h; cases h
      · rw [dif_neg hlt] at h
        refine ⟨i.1 - n_aux, by have := i.2; omega, by omega, h⟩
    · rintro ⟨p, hp, hi, hmk⟩
      have hnot : ¬ (i.1 < n_aux) := by omega
      rw [dif_neg hnot]
      have hsub : i.1 - n_aux = p := by omega
      simpa [hsub] using hmk
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Every i ∈ W.marked
    intro i hi
    rcases (hmarked_iff i).mp hi with ⟨p, hp, hi_eq, hmk⟩
    have hp_le : p ≤ n₀ := by omega
    have hfwd_i : W.fwdState H b i.1 (Nat.le_of_lt i.2) =
        execMotions H ((evalLevels (lInit ++ lLast) n_aux bNat).take p) (st0.1, 1) := by
      have h1 := hfwd_eq p hp_le
      have h1' : W.fwdState H b i.1 (Nat.le_of_lt i.2) =
          execMotions H ((evalLevels origLevels n_aux bNat).take p)
            (execMotions H (List.replicate n_aux idMotion) (0, 1)) := by
        simpa only [hi_eq] using h1
      rw [h1', horig_eq, hst0_eq]
    have hp' : p < (lInit ++ lLast).length := by rwa [← horig_eq]
    have hmk' : (lInit ++ lLast)[p].isMarked = true := by
      have hget : (lInit ++ lLast)[p]'hp' = origLevels[p]'hp := by
        simp [horig_eq]
      rwa [hget]
    have hp_init : p < lInit.length := by
      by_contra hge
      rw [List.getElem_append_right (by omega)] at hmk'
      have hpL : p - lInit.length < lLast.length := by
        simp only [List.length_append] at hp'; omega
      have := hLmk lLast[p - lInit.length] (List.getElem_mem hpL)
      rw [this] at hmk'; cases hmk'
    rw [List.getElem_append_left hp_init] at hmk'
    rcases hImk p hp_init hmk' with ⟨hb0, hd2, ⟨j, hj, hd1⟩⟩
    have htake : (evalLevels (lInit ++ lLast) n_aux bNat).take p = (evalLevels lInit n_aux bNat).take p := by
      rw [evalLevels_append, List.take_append_of_le_length (by simp [evalLevels]; exact le_of_lt hp_init)]
    rw [hfwd_i, htake]
    have hbi : b i = false := by
      have : bNat (n_aux + p) = b i := by
        dsimp only [bNat]
        rw [← hi_eq, dif_pos i.2]
      rwa [← this]
    exact ⟨hbi, hd2, ⟨j, hinit_lt j hj, hd1⟩⟩
  · -- Every j with j.1 + 1 < S.k has a marked level
    intro j hj
    have hj_mem : j ∈ initRows := by
      simp only [initRows, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨j.1, by omega⟩, by ext; rfl⟩
    rcases hIex j hj_mem with ⟨p, hp, hmk, hre⟩
    have hp_orig : p < origLevels.length := by
      rw [horig_eq, List.length_append]; exact Nat.lt_add_right lLast.length hp
    have hi_lt : n_aux + p < W.n := by omega
    refine ⟨⟨n_aux + p, hi_lt⟩, ?_, ?_⟩
    · rw [hmarked_iff]
      refine ⟨p, hp_orig, rfl, ?_⟩
      have hget : origLevels[p]'hp_orig = (lInit ++ lLast)[p]'(by rw [← horig_eq]; exact hp_orig) := by
        simp [horig_eq]
      rw [hget, List.getElem_append_left hp]
      exact hmk
    · have h1 := hfwd_eq p (by omega)
      rw [h1, horig_eq, hst0_eq, evalLevels_append,
        List.take_append_of_le_length (by simp [evalLevels]; exact le_of_lt hp)]
      exact hre
  · -- Final direction at W.n
    change (W.fwdState H b (n_aux + n₀) le_rfl).2 = 1
    have h1 := hfwd_eq n₀ le_rfl
    have htake : (evalLevels origLevels n_aux bNat).take n₀ = evalLevels origLevels n_aux bNat :=
      List.take_of_length_le (by simp [evalLevels, hlen])
    rw [h1, htake, horig_eq, hst0_eq, evalLevels_append, execMotions_append, hstInit_eq]
    exact hL2
  · -- Final real part at W.n
    change (W.fwdState H b (n_aux + n₀) le_rfl).1.re = -S.evalRow wS ⟨S.k - 1, by have := S.hk; omega⟩ / (T_off : ℝ)
    have h1 := hfwd_eq n₀ le_rfl
    have htake : (evalLevels origLevels n_aux bNat).take n₀ = evalLevels origLevels n_aux bNat :=
      List.take_of_length_le (by simp [evalLevels, hlen])
    rw [h1, htake, horig_eq, hst0_eq, evalLevels_append, execMotions_append, hstInit_eq, hL1, hI1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold WeakRowSystem.evalRow evalTermList
    ring

lemma combineBits_split {n_aux n₀ : ℕ} (b : Fin (n_aux + n₀) → Bool) :
    combineBits (fun i : Fin n_aux => b ⟨i.1, by omega⟩)
      (fun i : Fin n₀ => b ⟨n_aux + i.1, by omega⟩) = b := by
  funext i; unfold combineBits
  split_ifs with h
  · rfl
  · exact congrArg b (Fin.ext (by dsimp; omega))

/-- Lemma 4.8 (Part 1): The compiled paired return word satisfies Setting 4.4 (`PairedDataSetting`). -/
theorem pairedWord_setting (S : WeakRowSystem) :
    PairedDataSetting (compileWeakRowSystem S) := by
  let M := chooseM S
  have hM : 4 ≤ M := chooseM_ge_four S
  let W := compileWeakRowSystem S
  let compiled := compileSchedCircuit S M S.circuit (fullSched S)
  let C_ext := compiled.1
  let cItems := compiled.2
  let n_aux := circuitCodeAuxCount C_ext
  let n₀ := (buildOrigLevels S M 1 C_ext.numWires cItems).length
  let Λ_nat := 10 ^ 7 * (2 * (n_aux + n₀) + 2)
  let T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
  let origLevels := buildOrigLevels S M T_off C_ext.numWires cItems
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 C_ext.numWires cItems
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hLam_pos : (0 : ℝ) < W.Lambda := by
    have := W.Lambda_ge; linarith
  have hinv_M : 1 / (M : ℝ) ≤ W.eps ^ 4 := by
    have hge := chooseM_ge_Lambda_pow_four S
    rw [PairedReturnWord.eps, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hge
  have heps4_pos : (0 : ℝ) < W.eps ^ 4 := pow_pos W.eps_pos 4
  have h1M_le : 1 / (M : ℝ) ≤ 4 * W.eps ^ 4 := by linarith
  have h2M_le : 2 / (M : ℝ) ≤ 4 * W.eps ^ 4 := by
    have h2 : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    linarith
  have h3M_le : 3 / (M : ℝ) ≤ 4 * W.eps ^ 4 := by
    have h3 : 3 / (M : ℝ) = 3 * (1 / (M : ℝ)) := by ring
    linarith
  have hfwd_2M : ∀ i a, |Complex.arg (W.fwd i a).v.toComplex| ≤ 2 / (M : ℝ) := by
    intro i a
    have hi2 : i.1 < n_aux + n₀ := i.2
    change |Complex.arg (if h : i.1 < n_aux then idMotion else
      if a then (origLevels[i.1 - n_aux]'(by omega)).fwdTrue else (origLevels[i.1 - n_aux]'(by omega)).fwdFalse).v.toComplex| ≤ 2 / (M : ℝ)
    split_ifs with hlt
    · rw [idMotion_arg, abs_zero]; exact div_nonneg (by norm_num) (le_of_lt hM_pos)
    · have hi_lt : i.1 - n_aux < origLevels.length := by omega
      have hmem : origLevels[i.1 - n_aux]'hi_lt ∈ origLevels := List.getElem_mem hi_lt
      exact (buildOrigLevels_angle_le S hM T_off C_ext.numWires cItems _ hmem).2
    · have hi_lt : i.1 - n_aux < origLevels.length := by omega
      have hmem : origLevels[i.1 - n_aux]'hi_lt ∈ origLevels := List.getElem_mem hi_lt
      exact (buildOrigLevels_angle_le S hM T_off C_ext.numWires cItems _ hmem).1
  have htau0_1M : |Complex.arg W.tau0.toComplex| ≤ 1 / (M : ℝ) :=
    affineEqsTau0_angle_le _ hM
  have htau_1M : ∀ i, |Complex.arg (W.tau i).toComplex| ≤ 1 / (M : ℝ) :=
    affineEqsTau_angle_le _ hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- fwd_angle
    intro i a; exact le_trans (hfwd_2M i a) h2M_le
  · -- turn_angle
    exact le_trans htau0_1M h1M_le
  · -- ret_angle
    intro i a
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlt_pi : |Complex.arg (W.fwd i (!a)).v.toComplex| < Real.pi := by
      have h1 : 2 / (M : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
      linarith [hfwd_2M i (!a), Real.two_le_pi]
    have hconj : |Complex.arg (W.fwd i (!a)).v.conj.toComplex| ≤ 2 / (M : ℝ) := by
      rw [GaussianRat.toComplex_conj, abs_arg_conj_eq hlt_pi]; exact hfwd_2M i (!a)
    dsimp only [PairedReturnWord.retMotion]
    cases a
    · simp only [Bool.not_false] at hconj
      simp only [Bool.not_false, ↓reduceIte, GaussianRat.toComplex_mul]
      have hsum_lt : |Complex.arg (W.fwd i true).v.conj.toComplex| +
          |Complex.arg (W.tau i).toComplex| < Real.pi := by
        have h1 : 3 / (M : ℝ) ≤ 3 / 4 := by
          rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
        have h21 : 2 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
        have := htau_1M i
        linarith [Real.two_le_pi]
      have hconj_ne : (W.fwd i true).v.conj.toComplex ≠ 0 := by
        rw [GaussianRat.toComplex_conj, map_ne_zero]
        exact (GaussianRat.toComplex_ne_zero_iff _).mpr (W.fwd i true).v_ne_zero
      have htau_ne : (W.tau i).toComplex ≠ 0 := by
        intro h0
        have h1 : (W.tau i).normSq = 1 := W.tau_unit i
        have h2 : W.tau i = 0 := by
          by_contra hne
          exact ((GaussianRat.toComplex_ne_zero_iff _).mpr hne) h0
        rw [h2, GaussianRat.normSq_zero] at h1; norm_num at h1
      have hmul := abs_arg_mul_le hconj_ne htau_ne hsum_lt
      have h21 : 2 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
      have := htau_1M i
      linarith
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact le_trans hconj h2M_le
  · -- offset_sum
    have hsum_eq : (∑ i : Fin W.n, max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖) =
        (origLevels.map fun lvl => max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖).sum := by
      have hfin : (∑ i : Fin W.n, max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖) =
          ∑ i : Fin n_aux, max ‖(W.fwd ⟨i.1, by change i.1 < n_aux + n₀; omega⟩ false).d.toComplex‖
            ‖(W.fwd ⟨i.1, by change i.1 < n_aux + n₀; omega⟩ true).d.toComplex‖ +
          ∑ i : Fin n₀, max ‖(W.fwd ⟨n_aux + i.1, by change n_aux + i.1 < n_aux + n₀; omega⟩ false).d.toComplex‖
            ‖(W.fwd ⟨n_aux + i.1, by change n_aux + i.1 < n_aux + n₀; omega⟩ true).d.toComplex‖ := by
        exact Fin.sum_univ_add (fun i : Fin (n_aux + n₀) =>
          max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖)
      have hzero : (∑ i : Fin n_aux, max ‖(W.fwd ⟨i.1, by change i.1 < n_aux + n₀; omega⟩ false).d.toComplex‖
          ‖(W.fwd ⟨i.1, by change i.1 < n_aux + n₀; omega⟩ true).d.toComplex‖) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hi : i.1 < n_aux := i.2
        change max ‖(if h : i.1 < n_aux then idMotion else _).d.toComplex‖
          ‖(if h : i.1 < n_aux then idMotion else _).d.toComplex‖ = 0
        simp [hi, idMotion, GaussianRat.toComplex_zero]
      rw [hfin, hzero, zero_add]
      have horig_sum : (origLevels.map fun lvl => max ‖lvl.fwdFalse.d.toComplex‖ ‖lvl.fwdTrue.d.toComplex‖).sum =
          ∑ i : Fin n₀, max ‖(origLevels[i.1]'(by omega)).fwdFalse.d.toComplex‖
            ‖(origLevels[i.1]'(by omega)).fwdTrue.d.toComplex‖ := by
        rw [Fin.sum_univ_def]
        congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 hk2; simp
      rw [horig_sum]
      apply Finset.sum_congr rfl; intro i _
      have hnot : ¬ (n_aux + i.1 < n_aux) := by omega
      change max ‖(if h : n_aux + i.1 < n_aux then idMotion else (origLevels[n_aux + i.1 - n_aux]'(by omega)).fwdFalse).d.toComplex‖
        ‖(if h : n_aux + i.1 < n_aux then idMotion else (origLevels[n_aux + i.1 - n_aux]'(by omega)).fwdTrue).d.toComplex‖ = _
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hsum_eq]
    have hbd := buildOrigLevels_offset_sum_le S M T_off C_ext.numWires S.circuit (fullSched S)
    have hQ_ge : (1 : ℝ) ≤ (adjQProd S M : ℝ) := by exact_mod_cast adjQProd_pos S M
    have hct_pos : (0 : ℝ) < (countTerms (fullSched S) : ℝ) := by
      exact_mod_cast countTerms_fullSched_pos S
    have hLam_eq : (Λ_nat : ℝ) = W.Lambda := by
      change ((10 ^ 7 * (2 * (n_aux + n₀) + 2) : ℕ) : ℝ) = (10 ^ 7 : ℝ) * ((2 * (n_aux + n₀) + 2 : ℕ) : ℝ)
      push_cast; norm_num
    have hT_eq : (T_off : ℝ) = 4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda := by
      dsimp only [T_off]
      push_cast
      rw [hLam_eq, pow_add]
      ring
    have hfrac : (countTerms (fullSched S) : ℝ) * (2 * (2 : ℝ) ^ (bitWidth S M)) /
        ((adjQProd S M : ℝ) * (T_off : ℝ)) ≤ W.eps / 2 := by
      rw [hT_eq, PairedReturnWord.eps]
      have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ (bitWidth S M) := by positivity
      have hprod_pos : (0 : ℝ) < 4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda :=
        mul_pos (mul_pos (mul_pos (by norm_num) h2L_pos) hct_pos) hLam_pos
      have hden_ge : 4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda ≤
          (adjQProd S M : ℝ) * (4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda) := by
        simpa using mul_le_mul_of_nonneg_right hQ_ge (le_of_lt hprod_pos)
      have hstep1 : (countTerms (fullSched S) : ℝ) * (2 * (2 : ℝ) ^ (bitWidth S M)) /
          ((adjQProd S M : ℝ) * (4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda)) ≤
          (countTerms (fullSched S) : ℝ) * (2 * (2 : ℝ) ^ (bitWidth S M)) /
          (4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda) :=
        div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hct_pos) (mul_nonneg (by norm_num) (le_of_lt h2L_pos)))
          hprod_pos hden_ge
      have hstep2 : (countTerms (fullSched S) : ℝ) * (2 * (2 : ℝ) ^ (bitWidth S M)) /
          (4 * (2 : ℝ) ^ (bitWidth S M) * (countTerms (fullSched S) : ℝ) * W.Lambda) = W.Lambda⁻¹ / 2 := by
        field_simp [hct_pos.ne', h2L_pos.ne', hLam_pos.ne']; ring
      linarith
    linarith [W.eps_pos]
  · -- marked_upright
    intro b hterm
    rw [PairedReturnWord.terminalState_snd] at hterm
    let assign : Fin n₀ → WireAssign C_ext.numWires :=
      fun i => (origLevels[i.1]'(by omega)).assign
    let accExt : Fin C_ext.numWires :=
      ⟨S.accWire.1, by
        rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
        exact hext.lt_numWires S.accWire.2⟩
    have hcode := (rotation_code_circuit C_ext accExt assign hM).2.2.2.2.2
      (fun i : Fin n₀ => b ⟨n_aux + i.1, by change n_aux + i.1 < n_aux + n₀; omega⟩)
    have hprod_ex : ∃ b_aux : Fin n_aux → Bool,
        W.tau0.toComplex * (∏ i : Fin (n_aux + n₀),
          if combineBits b_aux (fun j : Fin n₀ => b ⟨n_aux + j.1, by change n_aux + j.1 < n_aux + n₀; omega⟩) i
          then (W.tau i).toComplex else 1) = 1 := by
      refine ⟨fun i : Fin n_aux => b ⟨i.1, by change i.1 < n_aux + n₀; omega⟩, ?_⟩
      have hcb : combineBits (fun i : Fin n_aux => b ⟨i.1, by change i.1 < n_aux + n₀; omega⟩)
          (fun j : Fin n₀ => b ⟨n_aux + j.1, by change n_aux + j.1 < n_aux + n₀; omega⟩) = b :=
        combineBits_split (n_aux := n_aux) (n₀ := n₀) b
      rw [hcb]
      exact hterm
    rcases hcode.mp hprod_ex with ⟨hzero, w, _, hwire⟩
    have hagree : AgreesWithWire origLevels n_aux
        (fun i => if h : i < W.n then b ⟨i, h⟩ else false) (C_ext.evalIdx w) := by
      intro i hi
      have hi0 : i < n₀ := by omega
      have hiW : n_aux + i < W.n := by change n_aux + i < n_aux + n₀; omega
      simp only [hiW, ↓reduceDIte]
      cases ha : origLevels[i].assign with
      | unassigned => trivial
      | fixedZero =>
        dsimp only
        exact hzero ⟨i, hi0⟩ ha
      | wire idx =>
        dsimp only
        rw [hwire ⟨i, hi0⟩ idx ha, C_ext.evalIdx_of_lt w idx.2]
    rcases execMotions_origLevels S hM W.height b w hagree with ⟨_, hmk, _, hfin2, _⟩
    exact ⟨fun i hi => ⟨(hmk i hi).1, (hmk i hi).2.1⟩, hfin2⟩

/-- Lemma 4.8 (Part 2): Acceptance of the compiled paired return word is equivalent to acceptance of `S`. -/
theorem pairedWord_accepted_iff (S : WeakRowSystem) :
    (compileWeakRowSystem S).Accepted (compileWeakRowSystem S).height ↔ S.Accepted := by
  let M := chooseM S
  have hM : 4 ≤ M := chooseM_ge_four S
  let W := compileWeakRowSystem S
  let compiled := compileSchedCircuit S M S.circuit (fullSched S)
  let C_ext := compiled.1
  let cItems := compiled.2
  let n_aux := circuitCodeAuxCount C_ext
  let n₀ := (buildOrigLevels S M 1 C_ext.numWires cItems).length
  let Λ_nat := 10 ^ 7 * (2 * (n_aux + n₀) + 2)
  let T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
  let origLevels := buildOrigLevels S M T_off C_ext.numWires cItems
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 C_ext.numWires cItems
  have hT_pos : (0 : ℝ) < (T_off : ℝ) := by
    have hct := countTerms_fullSched_pos S
    have h2 : 0 < 2 ^ (bitWidth S M + 2) := by positivity
    have hL : 0 < Λ_nat := by dsimp only [Λ_nat]; omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h2 hct) hL
  let assign : Fin n₀ → WireAssign C_ext.numWires :=
    fun i => (origLevels[i.1]'(by omega)).assign
  let accExt : Fin C_ext.numWires :=
    ⟨S.accWire.1, by
      rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
      exact hext.lt_numWires S.accWire.2⟩
  constructor
  · -- Forward direction: W.Accepted → S.Accepted
    rintro ⟨b, hmk_le, hfin_le, hterm⟩
    rw [PairedReturnWord.terminalState_snd] at hterm
    have hcode := (rotation_code_circuit C_ext accExt assign hM).2.2.2.2.2
      (fun i : Fin n₀ => b ⟨n_aux + i.1, by change n_aux + i.1 < n_aux + n₀; omega⟩)
    have hprod_ex : ∃ b_aux : Fin n_aux → Bool,
        W.tau0.toComplex * (∏ i : Fin (n_aux + n₀),
          if combineBits b_aux (fun j : Fin n₀ => b ⟨n_aux + j.1, by change n_aux + j.1 < n_aux + n₀; omega⟩) i
          then (W.tau i).toComplex else 1) = 1 := by
      refine ⟨fun i : Fin n_aux => b ⟨i.1, by change i.1 < n_aux + n₀; omega⟩, ?_⟩
      have hcb : combineBits (fun i : Fin n_aux => b ⟨i.1, by change i.1 < n_aux + n₀; omega⟩)
          (fun j : Fin n₀ => b ⟨n_aux + j.1, by change n_aux + j.1 < n_aux + n₀; omega⟩) = b :=
        combineBits_split (n_aux := n_aux) (n₀ := n₀) b
      rw [hcb]
      exact hterm
    rcases hcode.mp hprod_ex with ⟨hzero, w, hacc, hwire⟩
    have hagree : AgreesWithWire origLevels n_aux
        (fun i => if h : i < W.n then b ⟨i, h⟩ else false) (C_ext.evalIdx w) := by
      intro i hi
      have hi0 : i < n₀ := by omega
      have hiW : n_aux + i < W.n := by change n_aux + i < n_aux + n₀; omega
      simp only [hiW, ↓reduceDIte]
      cases ha : origLevels[i].assign with
      | unassigned => trivial
      | fixedZero => dsimp only; exact hzero ⟨i, hi0⟩ ha
      | wire idx => dsimp only; rw [hwire ⟨i, hi0⟩ idx ha, C_ext.evalIdx_of_lt w idx.2]
    rcases execMotions_origLevels S hM W.height b w hagree with ⟨hext, _, hex_j, _, hfin_re⟩
    let wS : Fin S.circuit.numInputs → Bool := fun j => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩
    refine ⟨wS, ?_, ?_⟩
    · have h1 := hext.evalIdx_eq_of_eq w S.accWire.2
      rw [C_ext.evalIdx_of_lt w accExt.2, S.circuit.evalIdx_of_lt wS S.accWire.2] at h1
      rw [← h1]; exact hacc
    · intro j
      by_cases hj : j.1 + 1 < S.k
      · rcases hex_j j hj with ⟨i, hi, hre⟩
        have hle : ((compileWordAt S M hM).fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re ≤ 0 :=
          hmk_le i hi
        rw [hre] at hle
        have hneg : -S.evalRow wS j ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hT_pos)
          rwa [div_mul_cancel₀ _ hT_pos.ne'] at this
        linarith
      · have hj_eq : j = ⟨S.k - 1, by have := S.hk; omega⟩ := by ext; dsimp; omega
        rw [hj_eq]
        have hfin_le' : ((compileWordAt S M hM).fwdState W.height b (compileWordAt S M hM).n le_rfl).1.re ≤ 0 :=
          hfin_le
        rw [hfin_re] at hfin_le'
        have hneg : -S.evalRow wS ⟨S.k - 1, by have := S.hk; omega⟩ ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hfin_le' (le_of_lt hT_pos)
          rwa [div_mul_cancel₀ _ hT_pos.ne'] at this
        linarith
  · -- Backward direction: S.Accepted → W.Accepted
    rintro ⟨wS, haccS, hrowsS⟩
    rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
    let w : Fin C_ext.numInputs → Bool := fun j => wS ⟨j.1, by rw [← hext.hInputs]; exact j.2⟩
    have haccExt : C_ext.evalWire w accExt.1 accExt.2 = true := by
      have h1 := hext.evalIdx_eq_of_eq w S.accWire.2
      rw [C_ext.evalIdx_of_lt w accExt.2, S.circuit.evalIdx_of_lt _ S.accWire.2] at h1
      have hw_eq : (fun j : Fin S.circuit.numInputs => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩) = wS := by
        funext j; rfl
      rw [hw_eq] at h1
      rw [h1]; exact haccS
    let b_orig : Fin n₀ → Bool := fun i =>
      match assign i with
      | .wire idx => C_ext.evalWire w idx.1 idx.2
      | _ => false
    have hcode := (rotation_code_circuit C_ext accExt assign hM).2.2.2.2.2 b_orig
    have hcond : (∀ i : Fin n₀, assign i = .fixedZero → b_orig i = false) ∧
        (∃ w' : Fin C_ext.numInputs → Bool, C_ext.evalWire w' accExt.1 accExt.2 = true ∧
          ∀ (i : Fin n₀) (idx : Fin C_ext.numWires),
            assign i = .wire idx → b_orig i = C_ext.evalWire w' idx.1 idx.2) := by
      refine ⟨fun i hi => by simp [b_orig, hi], ⟨w, haccExt, fun i idx hi => by simp [b_orig, hi]⟩⟩
    rcases hcode.mpr hcond with ⟨b_aux, hprod⟩
    let b : Fin W.n → Bool := combineBits b_aux b_orig
    have hagree : AgreesWithWire origLevels n_aux
        (fun i => if h : i < W.n then b ⟨i, h⟩ else false) (C_ext.evalIdx w) := by
      intro i hi
      have hi0 : i < n₀ := by omega
      have hiW : n_aux + i < W.n := by change n_aux + i < n_aux + n₀; omega
      simp only [hiW, ↓reduceDIte]
      have hb_eq : b ⟨n_aux + i, hiW⟩ = b_orig ⟨i, hi0⟩ := by
        have hnot : ¬ (n_aux + i < n_aux) := by omega
        change (if h : n_aux + i < n_aux then b_aux ⟨n_aux + i, h⟩
          else b_orig ⟨n_aux + i - n_aux, by omega⟩) = b_orig ⟨i, hi0⟩
        rw [dif_neg hnot]
        exact congrArg b_orig (Fin.ext (Nat.add_sub_cancel_left n_aux i))
      rw [hb_eq]
      cases ha : origLevels[i].assign with
      | unassigned => trivial
      | fixedZero => dsimp only; simp [b_orig, assign, ha]
      | wire idx => dsimp only; simp [b_orig, assign, ha, C_ext.evalIdx_of_lt w idx.2]
    rcases execMotions_origLevels S hM W.height b w hagree with ⟨hext', hmk, _, _, hfin_re⟩
    have hw_eq' : (fun j : Fin S.circuit.numInputs => w ⟨j.1, by rw [hext'.hInputs]; exact j.2⟩) = wS := by
      funext j; rfl
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i hi
      rcases (hmk i hi).2.2 with ⟨j, _, hre⟩
      change ((compileWordAt S M hM).fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re ≤ 0
      rw [hre, hw_eq']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hrowsS j]) (le_of_lt hT_pos)
    · change ((compileWordAt S M hM).fwdState W.height b (compileWordAt S M hM).n le_rfl).1.re ≤ 0
      rw [hfin_re, hw_eq']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hrowsS ⟨S.k - 1, by have := S.hk; omega⟩]) (le_of_lt hT_pos)
    · rw [PairedReturnWord.terminalState_snd]
      exact hprod

end ConnLean
