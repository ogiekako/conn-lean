import ConnLean.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Geometric Toolkit (Sections 5.2–5.4)

Formalization of:
1. Tagged rational octagon `taggedOctagon z a b g` (Eq. (13)) and its outer/inner rectangle
   enclosures under small rotations `|arg g| ≤ 10⁻⁶`.
2. Lemma 5.4 (`Uniform slab certificate`): adjacent interior overlap, non-adjacent disjointness,
   interior coverage of the closed core `[-3000, 3000] × [2000, H - 2000]`, and probe-bridge
   exclusivity to slab `0`.
3. Lemma 5.6 (`Component contract`): octagon and probe-tip (`Q_tip`) inward-disk parameters
   (`cot(α/2) < 4/5`, nonincident support distance `> 3 * 10⁻⁴`), unique rightmost tip of
   `g * Q_tip`, and core/span/bounding-box bounds.
4. Lemma 5.8 Step 2 (`Exterior gear confinement`): quantitative radial disk-overlap argument
   showing `Metric.ball z' (ρ / 50)` lies inside both `Metric.ball z ρ` and
   `Metric.ball 0 (R - d_tooth)`, stays in the outer collar `‖y‖ ≥ R - 24 H`, and escapes the
   slit `|y.im| > w_slit / 2`, plus contact-graph propagation bound.
5. Lemma 5.9 (`Canonical clearances`): nominal active-interface gaps, inactive port and mode
   separations, wall/floor/ceiling margins, drift perturbation bound `< 6 ε < 10⁻⁶`, and
   terminal slide `u_{B_0} (t + i t)` (`0 ≤ t ≤ 1.01`) clearance and facet-overlap preservation.
-/

namespace ConnLean.Toolkit

open Complex

noncomputable section

/-! ## Section 1: 2D Dot Product and Small-Rotation Bounds -/

/-- 2D dot product on `ℂ`. -/
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

lemma dot_comm (u v : ℂ) : dot u v = dot v u := by
  unfold dot; ring

lemma dot_add_right (u v w : ℂ) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; simp; ring

lemma dot_smul_right (r : ℝ) (u v : ℂ) : dot u ((r : ℂ) * v) = r * dot u v := by
  unfold dot; simp; ring

lemma dot_self (u : ℂ) : dot u u = ‖u‖ ^ 2 := by
  unfold dot
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma abs_dot_le (u v : ℂ) : |dot u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : dot u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    unfold dot
    nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
  have h2 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  nlinarith [sq_abs (dot u v), abs_nonneg (dot u v)]

lemma norm_add_sq_eq (u v : ℂ) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * dot u v + ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  unfold dot
  simp
  ring

/-- For a unit complex number `g`, `g.re = cos (arg g)` and `g.im = sin (arg g)`. -/
lemma unit_re_eq_cos_arg {g : ℂ} (hg : ‖g‖ = 1) : g.re = Real.cos (Complex.arg g) := by
  have h := Complex.norm_mul_exp_arg_mul_I g
  rw [hg, Complex.ofReal_one, one_mul] at h
  have hre := congrArg Complex.re h
  simpa [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im] using hre.symm

lemma unit_im_eq_sin_arg {g : ℂ} (hg : ‖g‖ = 1) : g.im = Real.sin (Complex.arg g) := by
  have h := Complex.norm_mul_exp_arg_mul_I g
  rw [hg, Complex.ofReal_one, one_mul] at h
  have him := congrArg Complex.im h
  simpa [Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re] using him.symm

/-- For any unit `g : ℂ`, `‖g - 1‖ ≤ |Complex.arg g|`. -/
lemma norm_unit_sub_one_le_abs_arg {g : ℂ} (hg : ‖g‖ = 1) :
    ‖g - 1‖ ≤ |Complex.arg g| := by
  set θ := Complex.arg g
  have hre : g.re = Real.cos θ := unit_re_eq_cos_arg hg
  have him : g.im = Real.sin θ := unit_im_eq_sin_arg hg
  have hsq : ‖g - 1‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hle : ‖g - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, sq_abs]
    linarith
  nlinarith [norm_nonneg (g - 1), abs_nonneg θ]

/-- Rotation by `g` (with `‖g‖ = 1`, `|arg g| ≤ 10⁻⁶`) displaces any `u` with `‖u‖ ≤ 4000`
by at most `0.004`. -/
lemma norm_rot_sub_le {g u : ℂ} (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (hu : ‖u‖ ≤ 4000) : ‖g * u - u‖ ≤ 0.004 := by
  have h1 : g * u - u = (g - 1) * u := by ring
  rw [h1, norm_mul]
  have h2 : ‖g - 1‖ ≤ (10 : ℝ) ^ (-6 : ℤ) := le_trans (norm_unit_sub_one_le_abs_arg hg) harg
  have h3 : ‖g - 1‖ * ‖u‖ ≤ (10 : ℝ) ^ (-6 : ℤ) * 4000 :=
    mul_le_mul h2 hu (norm_nonneg u) (by norm_num)
  have h4 : (10 : ℝ) ^ (-6 : ℤ) * 4000 = 0.004 := by norm_num
  rwa [h4] at h3

lemma norm_conj_rot_sub_le {g u : ℂ} (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (hu : ‖u‖ ≤ 4000) : ‖starRingEnd ℂ g * u - u‖ ≤ 0.004 := by
  have h1 : starRingEnd ℂ g * u - u = starRingEnd ℂ (g - 1) * u := by
    simp [sub_mul]
  rw [h1, norm_mul, Complex.norm_conj]
  have h2 : ‖g - 1‖ ≤ (10 : ℝ) ^ (-6 : ℤ) := le_trans (norm_unit_sub_one_le_abs_arg hg) harg
  have h3 : ‖g - 1‖ * ‖u‖ ≤ (10 : ℝ) ^ (-6 : ℤ) * 4000 :=
    mul_le_mul h2 hu (norm_nonneg u) (by norm_num)
  have h4 : (10 : ℝ) ^ (-6 : ℤ) * 4000 = 0.004 := by norm_num
  rwa [h4] at h3

lemma unit_mul_conj {g : ℂ} (hg : ‖g‖ = 1) : g * starRingEnd ℂ g = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg]
  norm_num

/-! ## Section 2: Rectangles and Tagged Rational Octagons (Eq. (13)) -/

/-- Open axis-aligned rectangle centered at `z` with halfwidth `a` and halfheight `b`. -/
def openRect (z : ℂ) (a b : ℝ) : Set ℂ :=
  {w | |w.re - z.re| < a ∧ |w.im - z.im| < b}

/-- Closed axis-aligned rectangle centered at `z` with halfwidth `a` and halfheight `b`. -/
def closedRect (z : ℂ) (a b : ℝ) : Set ℂ :=
  {w | |w.re - z.re| ≤ a ∧ |w.im - z.im| ≤ b}

/-- Closed axis-aligned rectangle `[x1, x2] × [y1, y2]`. -/
def closedBox (x1 x2 y1 y2 : ℝ) : Set ℂ :=
  {w | x1 ≤ w.re ∧ w.re ≤ x2 ∧ y1 ≤ w.im ∧ w.im ≤ y2}

lemma isOpen_openRect (z : ℂ) (a b : ℝ) : IsOpen (openRect z a b) := by
  unfold openRect
  have h1 : IsOpen {w : ℂ | |w.re - z.re| < a} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  have h2 : IsOpen {w : ℂ | |w.im - z.im| < b} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  exact h1.inter h2

/-- Unrotated chamfered octagon centered at `0` for halfwidth `a` and halfheight `b`. -/
def rawOctagon (a b : ℝ) : Set ℂ :=
  {u | |u.re| ≤ a - 0.02 ∧ |u.im| ≤ b - 0.02 ∧ |u.re| + |u.im| ≤ a + b - 0.042}

/-- Tagged rational octagon `z + g * rawOctagon a b` (Eq. (13)). -/
def taggedOctagon (z : ℂ) (a b : ℝ) (g : ℂ) : Set ℂ :=
  {w | ∃ u ∈ rawOctagon a b, w = z + g * u}

/-- Outer enclosure with margin `0.016`: `taggedOctagon z a b g ⊆ closedRect z (a - 0.016) (b - 0.016)`. -/
theorem taggedOctagon_subset_closedRect_inset {z g : ℂ} {a b : ℝ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (_ha : (1 : ℝ) / 10 ≤ a) (_hb : (1 : ℝ) / 10 ≤ b) (hdiam : a ^ 2 + b ^ 2 ≤ 4000 ^ 2) :
    taggedOctagon z a b g ⊆ closedRect z (a - 0.016) (b - 0.016) := by
  intro w ⟨u, ⟨hure, huim, _⟩, hw⟩
  subst hw
  have hu_norm : ‖u‖ ≤ 4000 := by
    have hsq : ‖u‖ ^ 2 ≤ 4000 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hx : u.re ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs u.re]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have hy : u.im ^ 2 ≤ b ^ 2 := by
        rw [← sq_abs u.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      linarith
    nlinarith [norm_nonneg u]
  have hdisp : ‖g * u - u‖ ≤ 0.004 := norm_rot_sub_le hg harg hu_norm
  have hdre : |(g * u).re - u.re| ≤ 0.004 := by
    have := Complex.abs_re_le_norm (g * u - u)
    simpa [Complex.sub_re] using le_trans this hdisp
  have hdim : |(g * u).im - u.im| ≤ 0.004 := by
    have := Complex.abs_im_le_norm (g * u - u)
    simpa [Complex.sub_im] using le_trans this hdisp
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, add_sub_cancel_left]
    have htri : |(g * u).re| ≤ |(g * u).re - u.re| + |u.re| := by
      simpa using abs_add_le ((g * u).re - u.re) u.re
    linarith
  · simp only [Complex.add_im, add_sub_cancel_left]
    have htri : |(g * u).im| ≤ |(g * u).im - u.im| + |u.im| := by
      simpa using abs_add_le ((g * u).im - u.im) u.im
    linarith

/-- Outer enclosure: `taggedOctagon z a b g ⊆ openRect z a b`. -/
theorem taggedOctagon_subset_openRect {z g : ℂ} {a b : ℝ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (ha : (1 : ℝ) / 10 ≤ a) (hb : (1 : ℝ) / 10 ≤ b) (hdiam : a ^ 2 + b ^ 2 ≤ 4000 ^ 2) :
    taggedOctagon z a b g ⊆ openRect z a b := by
  intro w hw
  have ⟨h1, h2⟩ := taggedOctagon_subset_closedRect_inset hg harg ha hb hdiam hw
  exact ⟨by linarith, by linarith⟩

/-- Open `0.039`-inset rectangle lies inside `taggedOctagon z a b g`. -/
lemma openRect_inset_subset_taggedOctagon {z g : ℂ} {a b : ℝ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (_ha : (1 : ℝ) / 10 ≤ a) (_hb : (1 : ℝ) / 10 ≤ b) (hdiam : a ^ 2 + b ^ 2 ≤ 4000 ^ 2) :
    openRect z (a - 0.039) (b - 0.039) ⊆ taggedOctagon z a b g := by
  intro w ⟨hwre, hwim⟩
  set v : ℂ := w - z
  set u : ℂ := starRingEnd ℂ g * v
  have hv_norm : ‖v‖ ≤ 4000 := by
    have hsq : ‖v‖ ^ 2 ≤ 4000 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hx : v.re ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs v.re]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simp only [v, Complex.sub_re]; linarith) 2
      have hy : v.im ^ 2 ≤ b ^ 2 := by
        rw [← sq_abs v.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simp only [v, Complex.sub_im]; linarith) 2
      linarith
    nlinarith [norm_nonneg v]
  have hdisp : ‖u - v‖ ≤ 0.004 := norm_conj_rot_sub_le hg harg hv_norm
  have hdre : |u.re - v.re| ≤ 0.004 := by
    have := Complex.abs_re_le_norm (u - v)
    simpa [Complex.sub_re] using le_trans this hdisp
  have hdim : |u.im - v.im| ≤ 0.004 := by
    have := Complex.abs_im_le_norm (u - v)
    simpa [Complex.sub_im] using le_trans this hdisp
  have hure : |u.re| ≤ a - 0.035 := by
    have htri : |u.re| ≤ |u.re - v.re| + |v.re| := by simpa using abs_add_le (u.re - v.re) v.re
    simp only [v, Complex.sub_re] at htri hdre
    linarith
  have huim : |u.im| ≤ b - 0.035 := by
    have htri : |u.im| ≤ |u.im - v.im| + |v.im| := by simpa using abs_add_le (u.im - v.im) v.im
    simp only [v, Complex.sub_im] at htri hdim
    linarith
  refine ⟨u, ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  have hmul : g * u = v := by
    simp only [u]
    rw [← mul_assoc, unit_mul_conj hg, one_mul]
  rw [hmul]
  ring

/-- Inner enclosure: the closed `0.04`-inset rectangle lies in `interior (taggedOctagon z a b g)`. -/
theorem closedRect_inset_subset_interior_taggedOctagon {z g : ℂ} {a b : ℝ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (ha : (1 : ℝ) / 10 ≤ a) (hb : (1 : ℝ) / 10 ≤ b) (hdiam : a ^ 2 + b ^ 2 ≤ 4000 ^ 2) :
    closedRect z (a - 0.04) (b - 0.04) ⊆ interior (taggedOctagon z a b g) := by
  have hopen : openRect z (a - 0.039) (b - 0.039) ⊆ interior (taggedOctagon z a b g) :=
    interior_maximal (openRect_inset_subset_taggedOctagon hg harg ha hb hdiam) (isOpen_openRect _ _ _)
  intro w ⟨h1, h2⟩
  exact hopen ⟨by linarith, by linarith⟩

/-! ## Section 3: Lemma 5.4 (Uniform Slab Certificate) -/

/-- Lower y-coordinate of slab `j` (Eq. (14)). -/
def slabYLo {N : ℕ} (j : Fin N) : ℝ := 68 + 4000 * (j.1 : ℝ)

/-- Upper y-coordinate of slab `j` at height `H = 4000 * N` (Eq. (14)). -/
def slabYHi {N : ℕ} (j : Fin N) : ℝ :=
  min (5068 + 4000 * (j.1 : ℝ)) (4000 * (N : ℝ) - 22)

/-- Center of slab `j`. -/
def slabCenter {N : ℕ} (j : Fin N) : ℂ :=
  ⟨0, (slabYLo j + slabYHi j) / 2⟩

/-- Halfwidth of every slab rectangle (`[-3002, 3002]`). -/
def slabHalfW : ℝ := 3002

/-- Halfheight of slab `j`. -/
def slabHalfH {N : ℕ} (j : Fin N) : ℝ :=
  (slabYHi j - slabYLo j) / 2

/-- Tagged octagon for slab `j` at `H = 4000 * N`. -/
def slabOctagon {N : ℕ} (g : ℂ) (j : Fin N) : Set ℂ :=
  taggedOctagon (slabCenter j) slabHalfW (slabHalfH j) g

/-- Closed symmetric core rectangle `[-3000, 3000] × [2000, H - 2000]` (Eq. (15)). -/
def coreRect (N : ℕ) : Set ℂ :=
  closedBox (-3000) 3000 2000 (4000 * (N : ℝ) - 2000)

lemma slabYHi_of_lt {N : ℕ} {j : Fin N} (hj : j.1 + 1 < N) :
    slabYHi j = 5068 + 4000 * (j.1 : ℝ) := by
  unfold slabYHi
  apply min_eq_left
  have hN : (j.1 : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show j.1 + 2 ≤ N by omega)
  linarith

lemma slabYHi_of_last {N : ℕ} {j : Fin N} (hj : j.1 + 1 = N) :
    slabYHi j = 4000 * (N : ℝ) - 22 := by
  unfold slabYHi
  apply min_eq_right
  have hN : (j.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hj
  linarith

lemma slabHalfH_bounds {N : ℕ} (j : Fin N) :
    1955 ≤ slabHalfH j ∧ slabHalfH j ≤ 2500 := by
  unfold slabHalfH slabYLo
  by_cases hj : j.1 + 1 < N
  · rw [slabYHi_of_lt hj]; constructor <;> linarith
  · have hlast : j.1 + 1 = N := by omega
    rw [slabYHi_of_last hlast]
    have hN : (j.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
    constructor <;> linarith

lemma slab_diam_le {N : ℕ} (j : Fin N) :
    slabHalfW ^ 2 + slabHalfH j ^ 2 ≤ 4000 ^ 2 := by
  have ⟨hlo, hhi⟩ := slabHalfH_bounds j
  unfold slabHalfW
  nlinarith

lemma slabOctagon_subset_openRect {N : ℕ} {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ)) (j : Fin N) :
    slabOctagon g j ⊆ openRect (slabCenter j) slabHalfW (slabHalfH j) :=
  taggedOctagon_subset_openRect hg harg (by unfold slabHalfW; norm_num)
    (by linarith [(slabHalfH_bounds j).1]) (slab_diam_le j)

lemma slab_inset_subset_interior {N : ℕ} {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ)) (j : Fin N) :
    closedBox (-3001.96) 3001.96 (slabYLo j + 0.04) (slabYHi j - 0.04) ⊆
      interior (slabOctagon g j) := by
  have hsub := closedRect_inset_subset_interior_taggedOctagon (z := slabCenter j) hg harg
    (by unfold slabHalfW; norm_num) (by linarith [(slabHalfH_bounds j).1]) (slab_diam_le j)
  intro w ⟨hx1, hx2, hy1, hy2⟩
  apply hsub
  unfold closedRect slabCenter slabHalfW slabHalfH
  refine ⟨?_, ?_⟩
  · simp only [sub_zero]; rw [abs_le]; constructor <;> linarith
  · simp only; rw [abs_le]; constructor <;> linarith

/-- Lemma 5.4(1): Consecutive slabs `j₁` and `j₂` (`j₂ = j₁ + 1`) overlap in their interiors
(containing a rectangle of height `999.92`). -/
theorem lemma_5_4_adjacent_interior_overlap {N : ℕ} {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    {j₁ j₂ : Fin N} (hadj : j₂.1 = j₁.1 + 1) :
    (interior (slabOctagon g j₁) ∩ interior (slabOctagon g j₂)).Nonempty := by
  have h1 : j₁.1 + 1 < N := by omega
  have hhi1 : slabYHi j₁ = 5068 + 4000 * (j₁.1 : ℝ) := slabYHi_of_lt h1
  have hj2 : (j₂.1 : ℝ) = (j₁.1 : ℝ) + 1 := by exact_mod_cast hadj
  have hlo2 : slabYLo j₂ = 4068 + 4000 * (j₁.1 : ℝ) := by unfold slabYLo; linarith
  have hhi2_ge : slabYLo j₂ + 3910 ≤ slabYHi j₂ := by
    have := (slabHalfH_bounds j₂).1
    unfold slabHalfH at this
    linarith
  refine ⟨⟨0, 4568 + 4000 * (j₁.1 : ℝ)⟩, ?_, ?_⟩
  · apply slab_inset_subset_interior hg harg j₁
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · unfold slabYLo; linarith
    · linarith
  · apply slab_inset_subset_interior hg harg j₂
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · linarith
    · linarith

/-- Lemma 5.4(2): Non-adjacent slabs (`|j₁ - j₂| ≥ 2`) are disjoint (vertical gap `≥ 3000`). -/
theorem lemma_5_4_nonadjacent_disjoint {N : ℕ} {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    {j₁ j₂ : Fin N} (hgap : j₁.1 + 2 ≤ j₂.1) :
    Disjoint (slabOctagon g j₁) (slabOctagon g j₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have h1 := (slabOctagon_subset_openRect hg harg j₁ hw1).2
  have h2 := (slabOctagon_subset_openRect hg harg j₂ hw2).2
  unfold slabCenter slabHalfH at h1 h2
  simp only at h1 h2
  rw [abs_lt] at h1 h2
  have hhi1 : slabYHi j₁ ≤ 5068 + 4000 * (j₁.1 : ℝ) := min_le_left _ _
  have hj : (j₁.1 : ℝ) + 2 ≤ (j₂.1 : ℝ) := by exact_mod_cast hgap
  have hlo2 : 8068 + 4000 * (j₁.1 : ℝ) ≤ slabYLo j₂ := by unfold slabYLo; linarith
  linarith

/-- Lemma 5.4(3): The union of all slabs contains the closed core `[-3000, 3000] × [2000, H - 2000]`
in its interior. -/
theorem lemma_5_4_core_in_interior_union {N : ℕ} {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ)) :
    coreRect N ⊆ interior (⋃ j : Fin N, slabOctagon g j) := by
  intro w ⟨hx1, hx2, hy1, hy2⟩
  set k : ℕ := Nat.floor ((w.im - 1000) / 4000)
  have hnonneg : 0 ≤ (w.im - 1000) / 4000 := by linarith
  have hk_le : (k : ℝ) ≤ (w.im - 1000) / 4000 := Nat.floor_le hnonneg
  have hk_lt_add : (w.im - 1000) / 4000 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_lt_N : k < N := by
    have hlt : (k : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hlt
  set j : Fin N := ⟨k, hk_lt_N⟩
  have hw_in : w ∈ interior (slabOctagon g j) := by
    apply slab_inset_subset_interior hg harg j
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · unfold slabYLo; simp only [j]; linarith
    · by_cases hlt : k + 1 < N
      · rw [slabYHi_of_lt (j := j) hlt]; simp only [j]; linarith
      · have hlast : k + 1 = N := by omega
        rw [slabYHi_of_last (j := j) hlast]; linarith
  exact interior_mono (Set.subset_iUnion (slabOctagon g) j) hw_in

/-- Bridge octagon for `[x1, x2] × [h - 1.5, h + 1.5]`. -/
def bridgeOctagon (x1 x2 h : ℝ) (g : ℂ) : Set ℂ :=
  taggedOctagon ⟨(x1 + x2) / 2, h⟩ ((x2 - x1) / 2) 1.5 g

/-- Lemma 5.4(4a): Right probe bridges `[2995, ξ_R - 20] × [h - 1.5, h + 1.5]`
(`h ∈ {3000, 3500, 4000}`, `ξ_R ∈ [3209, 3210]`) meet exclusively slab `0`, overlapping its interior. -/
theorem lemma_5_4_right_bridge_slabs {N : ℕ} (hN : 2 ≤ N) {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    {h ξR : ℝ} (hh : h = 3000 ∨ h = 3500 ∨ h = 4000) (hξ : 3209 ≤ ξR ∧ ξR ≤ 3210) :
    (interior (bridgeOctagon 2995 (ξR - 20) h g) ∩
      interior (slabOctagon g ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩)).Nonempty ∧
    ∀ j : Fin N, 1 ≤ j.1 → Disjoint (bridgeOctagon 2995 (ξR - 20) h g) (slabOctagon g j) := by
  have ha : (1 : ℝ) / 10 ≤ (ξR - 20 - 2995) / 2 := by linarith
  have hb : (1 : ℝ) / 10 ≤ (1.5 : ℝ) := by norm_num
  have hdiam : ((ξR - 20 - 2995) / 2) ^ 2 + (1.5 : ℝ) ^ 2 ≤ 4000 ^ 2 := by nlinarith
  have hh_bounds : 3000 ≤ h ∧ h ≤ 4000 := by rcases hh with rfl | rfl | rfl <;> constructor <;> norm_num
  constructor
  · refine ⟨⟨2998.5, h⟩, ?_, ?_⟩
    · apply closedRect_inset_subset_interior_taggedOctagon hg harg ha hb hdiam
      refine ⟨?_, ?_⟩
      · simp only; rw [abs_le]; constructor <;> linarith
      · simp only [sub_self, abs_zero]; norm_num
    · apply slab_inset_subset_interior hg harg ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩
      have hhi0 : slabYHi (⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩ : Fin N) = 5068 := by
        rw [slabYHi_of_lt (by show 0 + 1 < N; omega)]; norm_num
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩
      · unfold slabYLo; simp; linarith
      · rw [hhi0]; linarith
  · intro j hj
    rw [Set.disjoint_left]
    intro w hwb hws
    have h1 := (taggedOctagon_subset_openRect hg harg ha hb hdiam hwb).2
    have h2 := (slabOctagon_subset_openRect hg harg j hws).2
    simp only [slabCenter, slabHalfH] at h1 h2
    rw [abs_lt] at h1 h2
    have hjr : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj
    have hlo : 4068 ≤ slabYLo j := by unfold slabYLo; linarith
    linarith

/-- Lemma 5.4(4b): Left probe bridges `[ξ_L + 20, -2995] × [h - 1.5, h + 1.5]`
(`h ∈ {3000, 3500, 4000}`, `ξ_L = -3211`) meet exclusively slab `0`, overlapping its interior. -/
theorem lemma_5_4_left_bridge_slabs {N : ℕ} (hN : 2 ≤ N) {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    {h : ℝ} (hh : h = 3000 ∨ h = 3500 ∨ h = 4000) :
    (interior (bridgeOctagon (-3211 + 20) (-2995) h g) ∩
      interior (slabOctagon g ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩)).Nonempty ∧
    ∀ j : Fin N, 1 ≤ j.1 → Disjoint (bridgeOctagon (-3211 + 20) (-2995) h g) (slabOctagon g j) := by
  have ha : (1 : ℝ) / 10 ≤ (-2995 - (-3211 + 20)) / 2 := by norm_num
  have hb : (1 : ℝ) / 10 ≤ (1.5 : ℝ) := by norm_num
  have hdiam : ((-2995 - (-3211 + 20)) / 2) ^ 2 + (1.5 : ℝ) ^ 2 ≤ 4000 ^ 2 := by norm_num
  have hh_bounds : 3000 ≤ h ∧ h ≤ 4000 := by rcases hh with rfl | rfl | rfl <;> constructor <;> norm_num
  constructor
  · refine ⟨⟨-2998.5, h⟩, ?_, ?_⟩
    · apply closedRect_inset_subset_interior_taggedOctagon hg harg ha hb hdiam
      refine ⟨?_, ?_⟩
      · simp only; rw [abs_le]; constructor <;> norm_num
      · simp only [sub_self, abs_zero]; norm_num
    · apply slab_inset_subset_interior hg harg ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩
      have hhi0 : slabYHi (⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩ : Fin N) = 5068 := by
        rw [slabYHi_of_lt (by show 0 + 1 < N; omega)]; norm_num
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩
      · unfold slabYLo; simp; linarith
      · rw [hhi0]; linarith
  · intro j hj
    rw [Set.disjoint_left]
    intro w hwb hws
    have h1 := (taggedOctagon_subset_openRect hg harg ha hb hdiam hwb).2
    have h2 := (slabOctagon_subset_openRect hg harg j hws).2
    simp only [slabCenter, slabHalfH] at h1 h2
    rw [abs_lt] at h1 h2
    have hjr : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj
    have hlo : 4068 ≤ slabYLo j := by unfold slabYLo; linarith
    linarith

/-! ## Section 4: Lemma 5.6 (Component Contract — Inward-Disk Parameters, Probe Tips, Core/Span) -/

/-- Octagon corner parameter: `cot(135°/2) = √2 - 1 < 4/5`. -/
theorem octagon_cot_half_angle_lt : Real.sqrt 2 - 1 < 4 / 5 := by
  have hsq : Real.sqrt 2 < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Octagon nonincident support distance bound: `0.002 / √2 > 0.0014 > 3 * 10⁻⁴`. -/
theorem octagon_nonincident_dist_bound :
    (3 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) < 0.0014 ∧ 0.0014 < 0.002 / Real.sqrt 2 := by
  constructor
  · norm_num
  · rw [lt_div_iff₀ (by positivity)]
    have hsq : Real.sqrt 2 < 10 / 7 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- The 8 CCW vertices of `rawOctagon a b`. -/
def rawOctagonVert (a b : ℝ) : Fin 8 → ℂ
  | ⟨0, _⟩ => ⟨a - 0.02, -(b - 0.022)⟩
  | ⟨1, _⟩ => ⟨a - 0.02, b - 0.022⟩
  | ⟨2, _⟩ => ⟨a - 0.022, b - 0.02⟩
  | ⟨3, _⟩ => ⟨-(a - 0.022), b - 0.02⟩
  | ⟨4, _⟩ => ⟨-(a - 0.02), b - 0.022⟩
  | ⟨5, _⟩ => ⟨-(a - 0.02), -(b - 0.022)⟩
  | ⟨6, _⟩ => ⟨-(a - 0.022), -(b - 0.02)⟩
  | ⟨7, _⟩ => ⟨a - 0.022, -(b - 0.02)⟩

/-- Outward unit normals of the 8 edges of `rawOctagon a b` (edge `i` goes from `i` to `i+1`). -/
noncomputable def rawOctagonNormal : Fin 8 → ℂ
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  | ⟨2, _⟩ => ⟨0, 1⟩
  | ⟨3, _⟩ => ⟨-1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  | ⟨4, _⟩ => ⟨-1, 0⟩
  | ⟨5, _⟩ => ⟨-1 / Real.sqrt 2, -1 / Real.sqrt 2⟩
  | ⟨6, _⟩ => ⟨0, -1⟩
  | ⟨7, _⟩ => ⟨1 / Real.sqrt 2, -1 / Real.sqrt 2⟩

/-- Every nonincident vertex of `rawOctagon a b` (`a, b ≥ 1/10`) has distance at least
`0.002 / √2 > 0.0014 > 3 * 10⁻⁴` from each edge's supporting line. -/
theorem rawOctagon_nonincident_support_dist {a b : ℝ} (ha : (1 : ℝ) / 10 ≤ a) (hb : (1 : ℝ) / 10 ≤ b)
    (e v : Fin 8) (hv0 : v ≠ e) (hv1 : v.1 ≠ (e.1 + 1) % 8) :
    0.002 / Real.sqrt 2 ≤ dot (rawOctagonNormal e) (rawOctagonVert a b e - rawOctagonVert a b v) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h002 : 0.002 / Real.sqrt 2 ≤ 0.002 := by
    rw [div_le_iff₀ hsqrt_pos]; linarith
  have hpp : ∀ u w : ℝ, (1 / Real.sqrt 2 * u + 1 / Real.sqrt 2 * w) * Real.sqrt 2 = u + w := by
    intros; field_simp
  have hmp : ∀ u w : ℝ, (-1 / Real.sqrt 2 * u + 1 / Real.sqrt 2 * w) * Real.sqrt 2 = -u + w := by
    intros; field_simp
  have hmm : ∀ u w : ℝ, (-1 / Real.sqrt 2 * u + -1 / Real.sqrt 2 * w) * Real.sqrt 2 = -u - w := by
    intros; field_simp; ring
  have hpm : ∀ u w : ℝ, (1 / Real.sqrt 2 * u + -1 / Real.sqrt 2 * w) * Real.sqrt 2 = u - w := by
    intros; field_simp; ring
  fin_cases e
  · fin_cases v <;> simp_all [rawOctagonNormal, rawOctagonVert, dot] <;> linarith
  · rw [div_le_iff₀ hsqrt_pos]
    fin_cases v <;> (dsimp at hv0 hv1; first | exact absurd rfl hv0 | exact absurd rfl hv1 | (simp only [rawOctagonNormal, rawOctagonVert, dot, Complex.sub_re, Complex.sub_im]; rw [hpp]; linarith))
  · fin_cases v <;> simp_all [rawOctagonNormal, rawOctagonVert, dot] <;> linarith
  · rw [div_le_iff₀ hsqrt_pos]
    fin_cases v <;> (dsimp at hv0 hv1; first | exact absurd rfl hv0 | exact absurd rfl hv1 | (simp only [rawOctagonNormal, rawOctagonVert, dot, Complex.sub_re, Complex.sub_im]; rw [hmp]; linarith))
  · fin_cases v <;> simp_all [rawOctagonNormal, rawOctagonVert, dot] <;> linarith
  · rw [div_le_iff₀ hsqrt_pos]
    fin_cases v <;> (dsimp at hv0 hv1; first | exact absurd rfl hv0 | exact absurd rfl hv1 | (simp only [rawOctagonNormal, rawOctagonVert, dot, Complex.sub_re, Complex.sub_im]; rw [hmm]; linarith))
  · fin_cases v <;> simp_all [rawOctagonNormal, rawOctagonVert, dot] <;> linarith
  · rw [div_le_iff₀ hsqrt_pos]
    fin_cases v <;> (dsimp at hv0 hv1; first | exact absurd rfl hv0 | exact absurd rfl hv1 | (simp only [rawOctagonNormal, rawOctagonVert, dot, Complex.sub_re, Complex.sub_im]; rw [hpm]; linarith))

/-- Probe head `Q_tip = conv {(-31,-2), (-1,-2), (0,0), (-1,2), (-31,2), (-32,0)}`,
expressed by its 6 supporting half-planes. -/
def qTip : Set ℂ :=
  {u | |u.im| ≤ 2 ∧ 2 * u.re + |u.im| ≤ 0 ∧ -2 * u.re + |u.im| ≤ 64}

/-- The 6 CCW vertices of `Q_tip`. -/
def qTipVert : Fin 6 → ℂ
  | ⟨0, _⟩ => ⟨-31, -2⟩
  | ⟨1, _⟩ => ⟨-1, -2⟩
  | ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩ => ⟨-1, 2⟩
  | ⟨4, _⟩ => ⟨-31, 2⟩
  | ⟨5, _⟩ => ⟨-32, 0⟩

/-- Outward unit normals of the 6 edges of `Q_tip`. -/
noncomputable def qTipNormal : Fin 6 → ℂ
  | ⟨0, _⟩ => ⟨0, -1⟩
  | ⟨1, _⟩ => ⟨2 / Real.sqrt 5, -1 / Real.sqrt 5⟩
  | ⟨2, _⟩ => ⟨2 / Real.sqrt 5, 1 / Real.sqrt 5⟩
  | ⟨3, _⟩ => ⟨0, 1⟩
  | ⟨4, _⟩ => ⟨-2 / Real.sqrt 5, 1 / Real.sqrt 5⟩
  | ⟨5, _⟩ => ⟨-2 / Real.sqrt 5, -1 / Real.sqrt 5⟩

lemma qTipVert_mem_qTip (i : Fin 6) : qTipVert i ∈ qTip := by
  fin_cases i <;> simp [qTip, qTipVert] <;> norm_num

/-- Probe head `Q_tip` corner parameter: `cot(α/2) ≤ (√5 - 1)/2 < 4/5`. -/
theorem qTip_cot_half_angle_lt : (Real.sqrt 5 - 1) / 2 < 4 / 5 := by
  have hsq : Real.sqrt 5 < 13 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Every nonincident vertex of `Q_tip` has distance `> 1 > 3 * 10⁻⁴` from each edge's
supporting line (minimum is `4 / √5 > 1`). -/
theorem qTip_nonincident_support_dist (e v : Fin 6) (hv0 : v ≠ e) (hv1 : v.1 ≠ (e.1 + 1) % 6) :
    1 < dot (qTipNormal e) (qTipVert e - qTipVert v) := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  fin_cases e <;> fin_cases v <;>
    simp_all [qTipNormal, qTipVert, dot] <;>
    (field_simp; linarith)

/-- `(0, 0)` is the unique rightmost point of `g * Q_tip` for `‖g‖ = 1`, `|arg g| ≤ 10⁻⁶`. -/
theorem qTip_unique_rightmost {g u : ℂ} (hg : ‖g‖ = 1)
    (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (hu : u ∈ qTip) (hne : u ≠ 0) :
    (g * u).re < 0 := by
  have h10 : (10 : ℝ) ^ (-6 : ℤ) = 0.000001 := by norm_num
  rw [h10] at harg
  have hre_ge : 1 / 2 < g.re := by
    have h1 := norm_unit_sub_one_le_abs_arg hg
    have h2 : |g.re - 1| ≤ ‖g - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (g - 1)
    have h3 : |g.re - 1| ≤ 0.000001 := le_trans h2 (le_trans h1 harg)
    rw [abs_le] at h3
    linarith
  have him_le : |g.im| ≤ 0.000001 := by
    rw [unit_im_eq_sin_arg hg]
    exact le_trans Real.abs_sin_le_abs harg
  have hmul_re : (g * u).re = g.re * u.re - g.im * u.im := Complex.mul_re g u
  rw [hmul_re]
  have hcone : 2 * u.re + |u.im| ≤ 0 := hu.2.1
  by_cases hy : u.im = 0
  · have hx : u.re < 0 := by
      have hxle : u.re ≤ 0 := by rw [hy, abs_zero] at hcone; linarith
      rcases lt_or_eq_of_le hxle with hlt | heq
      · exact hlt
      · exfalso; apply hne; exact Complex.ext heq hy
    rw [hy, mul_zero, sub_zero]
    nlinarith
  · have hypos : 0 < |u.im| := abs_pos.mpr hy
    have hgi : -g.im * u.im ≤ |g.im| * |u.im| := by
      have := neg_le_abs (g.im * u.im)
      rw [abs_mul] at this
      linarith
    have h2 : g.re * u.re ≤ -(g.re / 2) * |u.im| := by nlinarith
    have hgap : |g.im| < g.re / 2 := by linarith
    nlinarith

/-- Span and bounding-box bounds (Lemma 5.6 Step 3): input stem contains `(c + 10, 0)`,
output stem contains `(c - 20, H)`, terminal top plate contains `(0, H)`, and all lie in
`[-3212, 3211] × [-21, H + 19]`. -/
theorem lemma_5_6_span_and_bbox {H : ℝ} (hH : 8000 ≤ H) {g : ℂ}
    (hg : ‖g‖ = 1) (harg : |Complex.arg g| ≤ (10 : ℝ) ^ (-6 : ℤ)) :
    (∀ c : ℝ, c ∈ ({-2200, -2000, -1800} : Set ℝ) →
      (⟨c + 10, 0⟩ : ℂ) ∈ interior (taggedOctagon ⟨c + 15, 25⟩ 15 45 g) ∧
      (⟨c - 20, H⟩ : ℂ) ∈ interior (taggedOctagon ⟨c - 21, H - 3⟩ 9 21 g)) ∧
    (⟨0, H⟩ : ℂ) ∈ interior (taggedOctagon ⟨0, H - 3⟩ 3002 21 g) ∧
    taggedOctagon ⟨0, H - 3⟩ 3002 21 g ⊆ closedBox (-3212) 3211 (-21) (H + 19) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c _
    constructor
    · apply closedRect_inset_subset_interior_taggedOctagon hg harg (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, ?_⟩ <;> (simp; norm_num)
    · apply closedRect_inset_subset_interior_taggedOctagon hg harg (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, ?_⟩ <;> (simp; norm_num)
  · apply closedRect_inset_subset_interior_taggedOctagon hg harg (by norm_num) (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩ <;> (simp; norm_num)
  · intro w hw
    have ⟨h1, h2⟩ := taggedOctagon_subset_openRect hg harg (by norm_num) (by norm_num) (by norm_num) hw
    simp only at h1 h2
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 5: Lemma 5.8 Step 2 (Exterior Gear Confinement — Radial Disk Argument) -/

/-- Lemma 5.8 Step 2: Quantitative radial disk-overlap argument for exterior collar exclusion.
Given `R = 16 P H` (`H ≥ 8000`, `P ≥ 4`), `ρ = 10⁻⁴`, `d_tooth = 2 * 10⁻⁶`, `w_slit = 10⁻⁹`,
a boundary contact point `x` with `R - 20 H ≤ ‖x‖ ≤ R`, orthonormal frame `(ν, t)` with
`⟨ν, x⟩ / ‖x‖ ≤ 1/50`, and inward disk center `z = x + ρ ν + τ t` (`|τ| ≤ 4 ρ / 5`):
1. `‖z‖ < R + 0.85 * ρ`,
2. for `z' = (1 - 0.95 * ρ / ‖z‖) * z`, the disk `Metric.ball z' (ρ / 50)` lies inside both
   `Metric.ball z ρ` and `Metric.ball 0 (R - d_tooth)`,
3. every `y ∈ Metric.ball z' (ρ / 50)` stays in the outer collar `‖y‖ ≥ R - 24 H`, and
4. `Metric.ball z' (ρ / 50)` contains a point `y` with `|y.im| > w_slit / 2` (escaping the slit). -/
theorem lemma_5_8_radial_disk_confinement
    {H P : ℝ} (hH : 8000 ≤ H) (hP : 4 ≤ P)
    {x ν t : ℂ} {τ : ℝ}
    (hx_lo : 16 * P * H - 20 * H ≤ ‖x‖) (hx_hi : ‖x‖ ≤ 16 * P * H)
    (hν : ‖ν‖ = 1) (ht : ‖t‖ = 1) (horth : dot ν t = 0)
    (hproj : dot ν x / ‖x‖ ≤ 1 / 50)
    (hτ : |τ| ≤ 4 * ((10 : ℝ) ^ (-4 : ℤ)) / 5) :
    let R : ℝ := 16 * P * H
    let ρ : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let d_tooth : ℝ := 2 * (10 : ℝ) ^ (-6 : ℤ)
    let w_slit : ℝ := (10 : ℝ) ^ (-9 : ℤ)
    let z : ℂ := x + (ρ : ℂ) * ν + (τ : ℂ) * t
    let z' : ℂ := ((1 - 0.95 * ρ / ‖z‖ : ℝ) : ℂ) * z
    ‖z‖ < R + 0.85 * ρ ∧
    Metric.ball z' (ρ / 50) ⊆ Metric.ball z ρ ∧
    Metric.ball z' (ρ / 50) ⊆ Metric.ball 0 (R - d_tooth) ∧
    (∀ y ∈ Metric.ball z' (ρ / 50), R - 24 * H ≤ ‖y‖) ∧
    (∃ y ∈ Metric.ball z' (ρ / 50), w_slit / 2 < |y.im|) := by
  intro R ρ d_tooth w_slit z z'
  have hR_eq : R = 16 * P * H := rfl
  have hR_ge : 512000 ≤ R := by rw [hR_eq]; nlinarith
  have hR20 : 44 * H ≤ R - 20 * H := by rw [hR_eq]; nlinarith
  have hx_lo' : R - 20 * H ≤ ‖x‖ := hx_lo
  have hx_hi' : ‖x‖ ≤ R := hx_hi
  have hρ_val : ρ = 1 / 10000 := by norm_num [ρ]
  have hρ_pos : 0 < ρ := by rw [hρ_val]; norm_num
  have hτ' : |τ| ≤ 4 * ρ / 5 := hτ
  have hd_val : d_tooth = (1 / 50) * ρ := by rw [hρ_val]; norm_num [d_tooth]
  have hw_lt : w_slit / 2 < ρ / 100 := by rw [hρ_val]; norm_num [w_slit]
  have h85 : (0.85 : ℝ) = 17 / 20 := by norm_num
  have h95 : (0.95 : ℝ) = 19 / 20 := by norm_num
  have hzx : z - x = (ρ : ℂ) * ν + (τ : ℂ) * t := by dsimp only [z]; ring
  have hz'_eq : z' = ((1 - (19 / 20) * ρ / ‖z‖ : ℝ) : ℂ) * z := by dsimp only [z']; rw [h95]
  clear_value R ρ d_tooth w_slit z z'
  have hx_pos : 0 < ‖x‖ := by linarith
  have hdot_xν : dot x ν ≤ (1 / 50) * ‖x‖ := by
    rw [dot_comm]
    exact (div_le_iff₀ hx_pos).mp hproj
  have hdot_xt : τ * dot x t ≤ (4 / 5) * ρ * ‖x‖ := by
    have h1 : |τ * dot x t| ≤ |τ| * (‖x‖ * ‖t‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_dot_le x t) (abs_nonneg τ)
    rw [ht, mul_one] at h1
    have h2 : |τ| * ‖x‖ ≤ (4 * ρ / 5) * ‖x‖ := mul_le_mul_of_nonneg_right hτ' (le_of_lt hx_pos)
    have h3 : τ * dot x t ≤ |τ * dot x t| := le_abs_self _
    linarith
  have hdot_xz : dot x (z - x) ≤ (41 / 50) * ‖x‖ * ρ := by
    rw [hzx, dot_add_right, dot_smul_right, dot_smul_right]
    nlinarith
  have hzx_sq : ‖z - x‖ ^ 2 < 2 * ρ ^ 2 := by
    rw [hzx, norm_add_sq_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hν, ht,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hcross : dot ((ρ : ℂ) * ν) ((τ : ℂ) * t) = 0 := by
      rw [dot_comm, dot_smul_right, dot_comm, dot_smul_right, horth]; ring
    rw [hcross, mul_zero, add_zero]
    have hτsq : τ ^ 2 ≤ (16 / 25) * ρ ^ 2 := by
      have h1 : τ ^ 2 ≤ (4 * ρ / 5) ^ 2 := by
        rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) hτ' 2
      linarith [show (4 * ρ / 5) ^ 2 = (16 / 25) * ρ ^ 2 by ring]
    have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    linarith
  have hzx_le : ‖z - x‖ < 2 * ρ := by
    nlinarith [norm_nonneg (z - x)]
  have hz_sq_lt : ‖z‖ ^ 2 < (R + (17 / 20) * ρ) ^ 2 := by
    have hz_eq : z = x + (z - x) := by ring
    rw [hz_eq, norm_add_sq_eq]
    have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith
    have hlin : dot x (z - x) ≤ (41 / 50) * R * ρ := by nlinarith
    have hRρ : 2 * ρ ^ 2 < (3 / 50) * R * ρ := by
      rw [hρ_val]; linarith
    have hexp : (R + (17 / 20) * ρ) ^ 2 = R ^ 2 + (17 / 10) * R * ρ + (289 / 400) * ρ ^ 2 := by ring
    have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    linarith
  have hz_lt : ‖z‖ < R + 0.85 * ρ := by
    rw [h85]; nlinarith [norm_nonneg z]
  have hz_ge : R - 20 * H - 2 * ρ < ‖z‖ := by
    have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
      have := norm_add_le z (x - z)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hscale_pos : 0 < 1 - (19 / 20) * ρ / ‖z‖ := by
    rw [sub_pos, div_lt_one hz_pos]
    linarith
  have hz'_norm : ‖z'‖ = ‖z‖ - (19 / 20) * ρ := by
    rw [hz'_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
    field_simp
  have hz'_dist : ‖z' - z‖ = (19 / 20) * ρ := by
    have hsub : z' - z = ((- ((19 / 20) * ρ / ‖z‖) : ℝ) : ℂ) * z := by
      rw [hz'_eq]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    field_simp
  refine ⟨hz_lt, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have htri : ‖y - z‖ ≤ ‖y - z'‖ + ‖z' - z‖ := by
      have := norm_add_le (y - z') (z' - z)
      rwa [sub_add_sub_cancel] at this
    linarith
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [sub_zero]
    have htri : ‖y‖ ≤ ‖y - z'‖ + ‖z'‖ := by
      have := norm_add_le (y - z') z'
      rwa [sub_add_cancel] at this
    rw [h85] at hz_lt
    linarith
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri : ‖z'‖ ≤ ‖y‖ + ‖y - z'‖ := by
      have := norm_add_le y (z' - y)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  · by_cases him : 0 ≤ z'.im
    · refine ⟨z' + ⟨0, ρ / 100⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [Real.sqrt_sq (by linarith)]
        linarith
      · simp only [Complex.add_im]
        rw [abs_of_nonneg (by linarith)]
        linarith
    · refine ⟨z' - ⟨0, ρ / 100⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [Real.sqrt_sq (by linarith)]
        linarith
      · simp only [Complex.sub_im]
        rw [abs_of_neg (by linarith)]
        linarith

/-- Contact-graph propagation bound (Lemma 5.8 Step 2): `2 P H + (P - 1) (8 H) < 16 P H - 8 H`. -/
theorem lemma_5_8_propagation_bound {H P : ℝ} (hH : 8000 ≤ H) (hP : 4 ≤ P) :
    2 * P * H + (P - 1) * (8 * H) < 16 * P * H - 8 * H := by
  nlinarith

/-! ## Section 6: Lemma 5.9 (Canonical Clearances) -/

/-- Return shift `s_i = (-1)^i * 200` (Eq. (11)). -/
def returnShift (i : ℕ) : ℝ := if i % 2 = 0 then 200 else -200

/-- Nominal clearances and dimension margins (Table 1 and Lemma 5.9). -/
theorem lemma_5_9_nominal_clearances (i : ℕ) {H : ℝ} (hH : 8000 ≤ H) :
    -- Active-interface nominal gaps (4 pairs)
    ((-20 : ℝ) - (-22) = 2) ∧
    ((-8.9 : ℝ) - (-12) = 3.1) ∧
    ((0 : ℝ) - (-2.1) = 2.1) ∧
    ((68 : ℝ) - 18 = 50) ∧
    -- Inactive consecutive apex separation `|s_i - s_{i+1}| = 400 > 2 * 41`
    (|returnShift i - returnShift (i + 1)| = 400 ∧ 2 * (41 : ℝ) < 400) ∧
    -- Active–inactive horizontal separation `D - 2 * 41 = 118 > 0`
    ((200 : ℝ) - 2 * 41 = 118) ∧
    -- Body/wall margins: `[-3002, 3002] + [-200, 200] = [-3202, 3202] ⊂ [-3210, 3210]` (margin 8)
    ((-3210 : ℝ) + 8 = -3202 ∧ (3202 : ℝ) + 8 = 3210) ∧
    -- Core width vs chamber width: `6000 < 6420 < 2 * 6000`
    ((6000 : ℝ) < 6420 ∧ (6420 : ℝ) < 2 * 6000) ∧
    -- Nonconsecutive vertical separation `H - 50 > 0`
    (0 < H - 50) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by linarith⟩
  unfold returnShift
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have h1' : (i + 1) % 2 ≠ 0 := by omega
    simp [h0, h1']; norm_num
  · have h0' : i % 2 ≠ 0 := by omega
    have h1' : (i + 1) % 2 = 0 := by omega
    simp [h0', h1']; norm_num

/-- Accumulated drift perturbation bound (Lemma 5.9):
for `P ≥ 4`, `Λ = 10^7 P`, `ε = Λ⁻¹`, `H = 10^8 Λ`,
`ε + 4 ε + 4 P ε^4 (2 H) = 5 ε + 80 ε^2 < 6 ε < 10⁻⁶`. -/
theorem lemma_5_9_drift_perturbation_bound {P : ℝ} (hP : 4 ≤ P) :
    let Λ : ℝ := (10 ^ 7 : ℝ) * P
    let ε : ℝ := Λ⁻¹
    let H : ℝ := (10 ^ 8 : ℝ) * Λ
    ε + 4 * ε + 4 * P * ε ^ 4 * (2 * H) = 5 * ε + 80 * ε ^ 2 ∧
    5 * ε + 80 * ε ^ 2 < 6 * ε ∧
    6 * ε < (10 : ℝ) ^ (-6 : ℤ) := by
  intro Λ ε H
  have hΛ_ge : (4 * 10 ^ 7 : ℝ) ≤ Λ := by dsimp only [Λ]; nlinarith
  have hΛ_pos : 0 < Λ := by linarith
  have hε_pos : 0 < ε := inv_pos.mpr hΛ_pos
  have hε_le : ε ≤ (4 * 10 ^ 7 : ℝ)⁻¹ := inv_anti₀ (by positivity) hΛ_ge
  have hP_eq : P = Λ / 10 ^ 7 := by dsimp only [Λ]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [H, ε]
    rw [hP_eq]
    field_simp
    ring
  · have h80 : 80 * ε < 1 := by
      have : (4 * 10 ^ 7 : ℝ)⁻¹ = 1 / 40000000 := by norm_num
      linarith
    nlinarith
  · have h4 : (4 * 10 ^ 7 : ℝ)⁻¹ = 1 / 40000000 := by norm_num
    have h6 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
    rw [h6]
    linarith

/-- Terminal slide clearance and facet-overlap preservation (Lemma 5.9):
for `‖u‖ = 1`, `|arg u| ≤ 10⁻⁶`, and `0 ≤ t ≤ 1.01`, the slide `e = u * (t + i t)` satisfies:
1. `‖e‖ < 1.5`,
2. `0 ≤ e.re` and `0 ≤ e.im` (preserving all 4 active-interface gaps),
3. the shifted lower input facet `[-8.5 + t, -3.5 + t]` intersects the lower output facet
   `[-7, -3]` in a segment of length at least `3.5 > 0` (containing `[-7, -3.5]`). -/
theorem lemma_5_9_terminal_slide_clearance {u : ℂ} {t : ℝ}
    (hu : ‖u‖ = 1) (harg : |Complex.arg u| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1.01) :
    let e : ℂ := u * ⟨t, t⟩
    ‖e‖ < 1.5 ∧
    0 ≤ e.re ∧ 0 ≤ e.im ∧
    Set.Icc (-7 : ℝ) (-3.5) ⊆ Set.Icc (-7 : ℝ) (-3) ∩ Set.Icc (-8.5 + t) (-3.5 + t) := by
  intro e
  have h10 : (10 : ℝ) ^ (-6 : ℤ) = 0.000001 := by norm_num
  rw [h10] at harg
  have hre_ge : 1 / 2 < u.re := by
    have h1 := norm_unit_sub_one_le_abs_arg hu
    have h2 : |u.re - 1| ≤ ‖u - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (u - 1)
    have h3 : |u.re - 1| ≤ 0.000001 := le_trans h2 (le_trans h1 harg)
    rw [abs_le] at h3
    linarith
  have him_le : |u.im| ≤ 0.000001 := by
    rw [unit_im_eq_sin_arg hu]
    exact le_trans Real.abs_sin_le_abs harg
  have him_abs : -0.000001 ≤ u.im ∧ u.im ≤ 0.000001 := abs_le.mp him_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnorm_sq : ‖e‖ ^ 2 < 1.5 ^ 2 := by
      dsimp only [e]
      rw [norm_mul, hu, one_mul, Complex.sq_norm, Complex.normSq_apply]
      simp only
      nlinarith
    nlinarith [norm_nonneg e]
  · dsimp only [e]
    rw [Complex.mul_re]
    simp only
    nlinarith
  · dsimp only [e]
    rw [Complex.mul_im]
    simp only
    nlinarith
  · intro x ⟨hx1, hx2⟩
    exact ⟨⟨hx1, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end

end ConnLean.Toolkit
