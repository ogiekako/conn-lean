import ConnLean.Variants.LowerInstance

/-!
# Disk-Gluing and `CONNSimple` Completeness for `pairedWordToConnEta` (`ConnLean.Variants.HoleFreeLower`)

Proves that any accepting choice `b` of `W` at height `W.height` satisfying strict negative
x-drift at marked forward positions (`hmark_strict`) and at the turn position (`hturn_strict`)
admits a rigid-motion placement of `pairedWordToConnEta W hW` that:
1. Is pairwise open-interior disjoint;
2. Can be assembled one piece at a time along the Hamiltonian chain `ord k = finOfPiece W (compPiece W b k)`
   by gluing along a single nondegenerate line segment (`glue_simplePolygon_along_segment`), so every
   prefix union is a `SimplePolygon` (`pairedWordToConnEta_diskGluing_complete`);
3. Therefore yields `CONNSimple.Accepted (pairedWordToConnEta W hW)` (`pairedWordToConnEta_simple_complete`).
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Section 1: Perturbed Placement Family `motionEta` -/

/-- Terminal slide parameter `t_last` placing `(m_0 .terminal).t.re = 1 + etaQ W`. -/
noncomputable def terminalSlideParamEta (W : PairedReturnWord) (b : Fin W.n → Bool) : ℝ :=
  let u_tag := VPort.unitFrame (tagRotQ W (W.n + 2))
  (1 + (etaQ W : ℝ) - (W.terminalState W.height b).1.re) / (u_tag.re - u_tag.im)

lemma terminalSlideParamEta_bounds (W : PairedReturnWord) (hW : PairedDataSetting W)
    (b : Fin W.n → Bool) :
    let u_tag := VPort.unitFrame (tagRotQ W (W.n + 2))
    let t_last := terminalSlideParamEta W b
    0.99 < t_last ∧ t_last < 1.01 ∧
    ((W.terminalState W.height b).1 + u_tag * ⟨t_last, t_last⟩).re = 1 + (etaQ W : ℝ) ∧
    0 < (u_tag * ⟨t_last, t_last⟩).im ∧ (u_tag * ⟨t_last, t_last⟩).im < 11 / 10 := by
  intro u_tag t_last
  have hB0_le : W.n + 2 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
  have hlam_pos : 0 < Forcing.tagAngle W (W.n + 2) := by
    have ⟨h0, hsep⟩ := Forcing.eq12_tag_gaps W
    have hgap := hsep (W.n + 2) 0 hB0_le (Nat.zero_le _) (by omega)
    have hrange := h0 (W.n + 2) hB0_le
    rw [Forcing.tagAngle_zero, sub_zero, abs_of_nonneg hrange.1] at hgap
    linarith [Forcing.eps_pos W]
  have hlam_le : Forcing.tagAngle W (W.n + 2) ≤ 4 / 10 ^ 7 :=
    ((Forcing.eq12_tag_gaps W).1 (W.n + 2) hB0_le).2
  have huf : u_tag = Complex.exp (↑(Forcing.tagAngle W (W.n + 2)) * Complex.I) :=
    unitFrame_tagRotQ_eq_exp W hB0_le
  have hure : u_tag.re = Real.cos (Forcing.tagAngle W (W.n + 2)) := by
    rw [huf, Complex.exp_ofReal_mul_I_re]
  have huim : u_tag.im = Real.sin (Forcing.tagAngle W (W.n + 2)) := by
    rw [huf, Complex.exp_ofReal_mul_I_im]
  have hcos_gt : 1 - 1 / 10 ^ 12 < u_tag.re := by
    rw [hure]
    have hc := Forcing.one_sub_cos_le_half_sq (Forcing.tagAngle W (W.n + 2))
    have hsq : Forcing.tagAngle W (W.n + 2) ^ 2 ≤ (4 / 10 ^ 7 : ℝ) ^ 2 := by nlinarith
    linarith [show (4 / 10 ^ 7 : ℝ) ^ 2 / 2 < 1 / 10 ^ 12 by norm_num]
  have hcos_le : u_tag.re ≤ 1 := by rw [hure]; exact Real.cos_le_one _
  have hsin_pos : 0 < u_tag.im := by
    rw [huim]; exact Real.sin_pos_of_pos_of_lt_pi hlam_pos (by linarith [Real.pi_gt_three])
  have hsin_le : u_tag.im ≤ 4 / 10 ^ 7 := by
    rw [huim]; linarith [Real.sin_le (le_of_lt hlam_pos)]
  have hden_gt : 99999 / 100000 < u_tag.re - u_tag.im := by linarith
  have hden_pos : 0 < u_tag.re - u_tag.im := by linarith
  have hdrift : |(W.terminalState W.height b).1.re| < 5 * W.eps := by
    rw [← compState_terminal]
    exact (pairedWord_drift_bounds hW b (2 * W.n + 1) (by rw [W.fullSeq_length])).2.2.1
  have heps_lt : W.eps < 1 / 10 ^ 7 := by
    have := Forcing.eps_lt_inv_1e7 W; norm_num at this ⊢; exact this
  have hz_abs := abs_lt.mp hdrift
  have heta_pos : (0 : ℝ) < (etaQ W : ℝ) := by exact_mod_cast etaQ_pos W
  have heta_le : (etaQ W : ℝ) ≤ 1 / 10 ^ 7 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (etaQ_le W)
  have ht_lo : 0.99 < t_last := by
    dsimp [t_last, terminalSlideParamEta]
    rw [lt_div_iff₀ hden_pos]
    nlinarith only [hz_abs.2, heps_lt, heta_pos, hcos_le, hsin_pos]
  have ht_hi : t_last < 1.01 := by
    dsimp [t_last, terminalSlideParamEta]
    rw [div_lt_iff₀ hden_pos]
    nlinarith only [hz_abs.1, heps_lt, heta_le, hden_gt]
  have hre_eq : ((W.terminalState W.height b).1 + u_tag * ⟨t_last, t_last⟩).re = 1 + (etaQ W : ℝ) := by
    have ht_def : t_last = (1 + (etaQ W : ℝ) - (W.terminalState W.height b).1.re) / (u_tag.re - u_tag.im) := rfl
    have hmul_re : (u_tag * ⟨t_last, t_last⟩).re = (u_tag.re - u_tag.im) * t_last := by
      simp only [Complex.mul_re]; ring
    rw [Complex.add_re, hmul_re, ht_def, mul_div_cancel₀ _ (ne_of_gt hden_pos)]
    ring
  have him_eq : (u_tag * ⟨t_last, t_last⟩).im = t_last * (u_tag.re + u_tag.im) := by
    simp only [Complex.mul_im]; ring
  have him_pos : 0 < (u_tag * ⟨t_last, t_last⟩).im := by
    rw [him_eq]; exact mul_pos (by linarith only [ht_lo]) (by linarith only [hcos_gt, hsin_pos])
  have him_lt : (u_tag * ⟨t_last, t_last⟩).im < 11 / 10 := by
    rw [him_eq]; nlinarith only [ht_lo, ht_hi, hcos_le, hsin_le]
  exact ⟨ht_lo, ht_hi, hre_eq, him_pos, him_lt⟩

/-- Baseline (`δ = 0`) placement for `pairedWordToConnEta`, identical to `compMotion` except
that `.terminal` uses `terminalSlideParamEta W b` so `(m_0 .terminal).t.re = 1 + etaQ W`. -/
noncomputable def compMotionEta0 (W : PairedReturnWord) (b : Fin W.n → Bool)
    (p : Forcing.PieceId W) : Forcing.RigidMotion :=
  if p = .terminal then
    let u_tag := VPort.unitFrame (tagRotQ W (W.n + 2))
    let t_last := terminalSlideParamEta W b
    ⟨(W.terminalState W.height b).1 + u_tag * ⟨t_last, t_last⟩, 1, by simp⟩
  else compMotion W b p

/-- Global active V-port unit frame `F_ℓ` at joint `ℓ ∈ {0, ..., 2 * W.n}`. -/
noncomputable def jointUnitFrame (W : PairedReturnWord) (b : Fin W.n → Bool)
    (ℓ : Fin (2 * W.n + 1)) : ℂ :=
  (compState W b ℓ.1).2 *
    VPort.unitFrame (tagRotQ W (if ℓ.1 ≤ W.n then ℓ.1 + 1 else 3 * W.n + 3 - ℓ.1))

lemma norm_jointUnitFrame (W : PairedReturnWord) (b : Fin W.n → Bool) (ℓ : Fin (2 * W.n + 1)) :
    ‖jointUnitFrame W b ℓ‖ = 1 := by
  unfold jointUnitFrame
  have ha_ne : tagRotQ W (if ℓ.1 ≤ W.n then ℓ.1 + 1 else 3 * W.n + 3 - ℓ.1) ≠ 0 := by
    intro h0
    have hns := normSq_tagRotQ W (if ℓ.1 ≤ W.n then ℓ.1 + 1 else 3 * W.n + 3 - ℓ.1)
    rw [h0] at hns
    simp [GaussianRat.normSq] at hns
  rw [norm_mul, compState_snd_norm, one_mul, norm_unitFrame_eq_one ha_ne]

/-- Cumulative lower-facet translation shift for step index `k : ℕ`. -/
noncomputable def jointShiftVec (W : PairedReturnWord) (b : Fin W.n → Bool)
    (δ : ℝ) (k : ℕ) : ℂ :=
  ∑ ℓ : Fin (2 * W.n + 1), if ℓ.1 < k then jointUnitFrame W b ℓ * ⟨δ, δ⟩ else 0

lemma jointShiftVec_zero (W : PairedReturnWord) (b : Fin W.n → Bool) (δ : ℝ) :
    jointShiftVec W b δ 0 = 0 := by
  simp [jointShiftVec]

lemma jointShiftVec_succ (W : PairedReturnWord) (b : Fin W.n → Bool) (δ : ℝ)
    {k : ℕ} (hk : k < 2 * W.n + 1) :
    jointShiftVec W b δ (k + 1) - jointShiftVec W b δ k =
      jointUnitFrame W b ⟨k, hk⟩ * ⟨δ, δ⟩ := by
  unfold jointShiftVec
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ ℓ : Fin (2 * W.n + 1),
      (if ℓ.1 < k + 1 then jointUnitFrame W b ℓ * ⟨δ, δ⟩ else 0) -
      (if ℓ.1 < k then jointUnitFrame W b ℓ * ⟨δ, δ⟩ else 0) =
      if ℓ = ⟨k, hk⟩ then jointUnitFrame W b ⟨k, hk⟩ * ⟨δ, δ⟩ else 0 := by
    intro ℓ
    by_cases heq : ℓ = ⟨k, hk⟩
    · subst heq; simp
    · have hval : ℓ.1 ≠ k := fun h => heq (Fin.ext h)
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · simp
  simp_rw [hterm]
  simp

lemma jointShiftVec_terminal (W : PairedReturnWord) (b : Fin W.n → Bool) (δ : ℝ) :
    jointShiftVec W b δ (2 * W.n + 2) = jointShiftVec W b δ (2 * W.n + 1) := by
  unfold jointShiftVec
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 : ℓ.1 < 2 * W.n + 2 := by omega
  have h2 : ℓ.1 < 2 * W.n + 1 := ℓ.2
  rw [if_pos h1, if_pos h2]

lemma norm_jointShiftVec_le (W : PairedReturnWord) (b : Fin W.n → Bool)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    ‖jointShiftVec W b δ k‖ ≤ ((2 * W.n + 1 : ℕ) : ℝ) * (2 * δ) := by
  unfold jointShiftVec
  calc ‖∑ ℓ : Fin (2 * W.n + 1), if ℓ.1 < k then jointUnitFrame W b ℓ * ⟨δ, δ⟩ else 0‖
      ≤ ∑ ℓ : Fin (2 * W.n + 1), ‖if ℓ.1 < k then jointUnitFrame W b ℓ * ⟨δ, δ⟩ else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ℓ : Fin (2 * W.n + 1), (2 * δ) := by
        apply Finset.sum_le_sum
        intro ℓ _
        split_ifs
        · rw [norm_mul, norm_jointUnitFrame, one_mul]
          have hsq : ‖(⟨δ, δ⟩ : ℂ)‖ ^ 2 ≤ (2 * δ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [sq_nonneg δ]
          nlinarith only [hsq, norm_nonneg (⟨δ, δ⟩ : ℂ), hδ]
        · simpa using hδ
    _ = ((2 * W.n + 1 : ℕ) : ℝ) * (2 * δ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Perturbed placement family for `pairedWordToConnEta W hW`. -/
noncomputable def motionEta (W : PairedReturnWord) (b : Fin W.n → Bool) (δ : ℝ)
    (p : Forcing.PieceId W) : Forcing.RigidMotion :=
  let m0 := compMotionEta0 W b p
  ⟨m0.t + jointShiftVec W b δ (compStep W b p), m0.r, m0.norm_r⟩

lemma motionEta_frame_apply (W : PairedReturnWord) (b : Fin W.n → Bool) (δ : ℝ) :
    (motionEta W b δ .frame).toPlaneRigid.apply = id := by
  ext p j
  rw [← c2p_p2c p, Forcing.RigidMotion.toPlaneRigid_apply]
  simp [motionEta, compMotionEta0, compMotion, compStep, jointShiftVec_zero,
    Forcing.RigidMotion.apply, c2p, p2c]

/-! ## Section 2: Closed `polyRegion` Coordinate Bounds and Explicit `δ` -/

/-- Helper: global `xy`-bounds on `polyRegion` for every movable piece `p ≠ .frame` under `compMotionEta0`. -/
lemma compMotionEta0_polyRegion_xy_bounds (W : PairedReturnWord) (hW : PairedDataSetting W)
    (b : Fin W.n → Bool) (hacc : W.AcceptsChoice W.height b)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) {x : Plane}
    (hx : x ∈ (compMotionEta0 W b p).toPlaneRigid.apply ''
      (cardPolySimple (cardSpecOfPieceEta W p) (validCardSpec_ofPieceEta W hW p hp)).polyRegion) :
    let k : ℕ := compStep W b p - 1
    ((k : ℝ) * W.height - 20.1 ≤ x 1 ∧
     x 1 ≤ if p = .terminal then ((2 * W.n + 2 : ℕ) : ℝ) * W.height + 19.2
           else ((k + 1 : ℕ) : ℝ) * W.height + 18.1) ∧
    (if p = .terminal then -3210 + (etaQ W : ℝ) ≤ x 0 ∧ x 0 ≤ 3210 - (etaQ W : ℝ)
     else if p = .turn then -3004 ≤ x 0 ∧ x 0 ≤ 3210 + (W.fwdState W.height b W.n le_rfl).1.re
     else match p with
       | .card i a =>
         if a = b i then
           if !a && decide (i ∈ W.marked) then
             -3004 ≤ x 0 ∧ x 0 ≤ 3210 + (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re
           else -3005 ≤ x 0 ∧ x 0 ≤ 3005
         else -3205 ≤ x 0 ∧ x 0 ≤ 3205
       | _ => False) := by
  rcases hx with ⟨q, hq_reg, rfl⟩
  have hS := validCardSpec_ofPieceEta W hW p hp
  have hqb := (cardPoly_xy_bounds hS).1 q hq_reg
  have hH_eq : (8000 * ((cardSpecOfPieceEta W p).M : ℝ)) = W.height := by
    rw [cardSpecOfPieceEta_M]
    have : (cardSpecOfPiece W p).M = halfSlabCount W := by cases p <;> rfl
    rw [this]; exact cardSpec_height_eq W
  have heps_pos : 0 < W.eps := Forcing.eps_pos W
  have heps_lt : W.eps < 1 / 10 ^ 7 := by
    have := Forcing.eps_lt_inv_1e7 W; norm_num at this ⊢; exact this
  have hH_ge : 8000 ≤ W.height := Forcing.height_ge_8000 W
  have hdrift_term : |(W.terminalState W.height b).1.re| < 5 * W.eps := by
    rw [← compState_terminal]
    exact (pairedWord_drift_bounds hW b (2 * W.n + 1) (by rw [W.fullSeq_length])).2.2.1
  have hcomp := Forcing.lemma_6_4_completeness W hW b hacc hdrift_term
  have hrot_approx : ∀ (m : Forcing.RigidMotion), |Complex.arg m.r| < 4 * W.eps ^ 3 →
      |q 0| ≤ 3212 → |q 1| ≤ W.height + 22 →
      |(m.toPlaneRigid.apply q) 0 - (m.t.re + q 0)| ≤ 1 / 1000 ∧
      |(m.toPlaneRigid.apply q) 1 - (m.t.im + q 1)| ≤ 1 / 1000 := by
    intro m harg hq0 hq1
    have hrm : ‖m.r - 1‖ ≤ 4 * W.eps ^ 3 := le_trans (norm_sub_one_le_abs_arg m.norm_r) (le_of_lt harg)
    have hq_norm : ‖p2c q‖ ≤ 3212 + (W.height + 22) := by
      have h1 : ‖p2c q‖ ≤ |q 0| + |q 1| := by
        have hsq : ‖p2c q‖ ^ 2 ≤ (|q 0| + |q 1|) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [p2c]
          nlinarith only [abs_nonneg (q 0), abs_nonneg (q 1), sq_abs (q 0), sq_abs (q 1)]
        nlinarith only [hsq, norm_nonneg (p2c q), abs_nonneg (q 0), abs_nonneg (q 1)]
      linarith only [h1, hq0, hq1]
    have hW_eps_H : W.eps * W.height = 10 ^ 8 := by
      unfold PairedReturnWord.height PairedReturnWord.eps
      have hL : 0 < W.Lambda := W.Lambda_pos
      field_simp [hL.ne']
    have hprod : 4 * W.eps ^ 3 * (3212 + (W.height + 22)) ≤ 1 / 1000 := by
      have h1 : 4 * W.eps ^ 3 * W.height = 4 * W.eps ^ 2 * (W.eps * W.height) := by ring
      rw [mul_add, mul_add, h1, hW_eps_H]
      have h2 : W.eps ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ (le_of_lt heps_pos) (le_of_lt heps_lt) 2
      have h3 : W.eps ^ 3 ≤ (1 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (le_of_lt heps_pos) (le_of_lt heps_lt) 3
      nlinarith only [h2, h3]
    have herr : ‖m.apply (p2c q) - (m.t + p2c q)‖ ≤ 1 / 1000 := by
      have hsub : m.apply (p2c q) - (m.t + p2c q) = (m.r - 1) * p2c q := by
        unfold Forcing.RigidMotion.apply; ring
      rw [hsub, norm_mul]
      exact le_trans (mul_le_mul hrm hq_norm (norm_nonneg _) (by positivity)) hprod
    have hre := le_trans (Complex.abs_re_le_norm _) herr
    have him := le_trans (Complex.abs_im_le_norm _) herr
    have hmap : m.toPlaneRigid.apply q = c2p (m.apply (p2c q)) := by
      rw [← c2p_p2c q, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
    rw [hmap]
    simpa only [c2p, p2c, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] using ⟨hre, him⟩
  cases p with
  | frame => exact absurd rfl hp
  | terminal =>
    simp only [compStep, compMotionEta0, ↓reduceIte]
    have hq_left : -3211 ≤ q 0 := by
      simpa [cardSpecOfPieceEta, cardSpecOfPiece] using hqb.1
    have hq_right : q 0 ≤ 3209 - 2 * (etaQ W : ℝ) := by
      have h := hqb.2.1
      simp only [cardSpecOfPieceEta, cardSpecOfPiece, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        termRightProbeX] at h
      push_cast at h
      exact h
    have hq_bot : -20.05 ≤ q 1 := hqb.2.2.1
    have hq_top : q 1 ≤ W.height + 18.05 := by rw [← hH_eq]; exact hqb.2.2.2
    have htb := terminalSlideParamEta_bounds W hW b
    have him_z : |(W.terminalState W.height b).1.im - ((2 * W.n + 1 : ℕ) : ℝ) * W.height| < 2 * W.eps := by
      have h := (pairedWord_drift_bounds hW b (2 * W.n + 1) (by rw [W.fullSeq_length])).2.2.2
      change |(compState W b (2 * W.n + 1)).1.im - _| < _ at h
      rwa [compState_terminal] at h
    have him_z' := abs_lt.mp him_z
    have hmap : ({ t := (W.terminalState W.height b).1 +
                      VPort.unitFrame (tagRotQ W (W.n + 2)) * ⟨terminalSlideParamEta W b, terminalSlideParamEta W b⟩,
                   r := 1, norm_r := by simp } : Forcing.RigidMotion).toPlaneRigid.apply q =
        c2p ((W.terminalState W.height b).1 +
          VPort.unitFrame (tagRotQ W (W.n + 2)) * ⟨terminalSlideParamEta W b, terminalSlideParamEta W b⟩ + p2c q) := by
      rw [← c2p_p2c q, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
      simp [Forcing.RigidMotion.apply]
    rw [hmap]
    have h0 : (c2p ((W.terminalState W.height b).1 +
        VPort.unitFrame (tagRotQ W (W.n + 2)) * ⟨terminalSlideParamEta W b, terminalSlideParamEta W b⟩ + p2c q)) 0 =
        1 + (etaQ W : ℝ) + q 0 := by
      change ((_ + _) + p2c q).re = _; rw [Complex.add_re, htb.2.2.1]; rfl
    have h1 : (c2p ((W.terminalState W.height b).1 +
        VPort.unitFrame (tagRotQ W (W.n + 2)) * ⟨terminalSlideParamEta W b, terminalSlideParamEta W b⟩ + p2c q)) 1 =
        (W.terminalState W.height b).1.im +
        (VPort.unitFrame (tagRotQ W (W.n + 2)) * ⟨terminalSlideParamEta W b, terminalSlideParamEta W b⟩).im + q 1 := by
      change ((_ + _) + p2c q).im = _; rw [Complex.add_im, Complex.add_im]; rfl
    rw [h0, h1]
    have hsub : (2 * W.n + 2 - 1 : ℕ) = 2 * W.n + 1 := by omega
    rw [hsub]
    have hcast : ((2 * W.n + 2 : ℕ) : ℝ) * W.height = ((2 * W.n + 1 : ℕ) : ℝ) * W.height + W.height := by
      push_cast; ring
    have heta_pos : (0 : ℝ) < (etaQ W : ℝ) := by exact_mod_cast etaQ_pos W
    refine ⟨⟨by linarith only [hq_bot, him_z'.1, htb.2.2.2.1, heps_lt],
             by linarith only [hq_top, him_z'.2, htb.2.2.2.2, heps_lt, hcast]⟩,
            ⟨by linarith only [hq_left, heta_pos], by linarith only [hq_right]⟩⟩
  | turn =>
    simp only [compStep, compMotionEta0, compMotion, reduceCtorEq, ↓reduceIte]
    have hq_left : -3003 ≤ q 0 := by simpa [cardSpecOfPieceEta, cardSpecOfPiece] using hqb.1
    have hq_right : q 0 ≤ 3210 := by simpa [cardSpecOfPieceEta, cardSpecOfPiece] using hqb.2.1
    have hq_bot : -20.05 ≤ q 1 := hqb.2.2.1
    have hq_top : q 1 ≤ W.height + 18.05 := by rw [← hH_eq]; exact hqb.2.2.2
    have hup : (compState W b W.n).2 = 1 := by rw [compState_fwd W b W.n le_rfl]; exact hcomp.2.1.2.1
    have hdr := pairedWord_drift_bounds hW b W.n (by rw [W.fullSeq_length]; omega)
    have hre_drift' := abs_lt.mp hdr.2.2.1
    have him_drift' := abs_lt.mp hdr.2.2.2
    have hmap : ({ t := (compState W b W.n).1 - 2000 + 2000 * (compState W b W.n).2,
                   r := (compState W b W.n).2, norm_r := compState_snd_norm W b W.n } : Forcing.RigidMotion).toPlaneRigid.apply q =
        c2p ((compState W b W.n).1 + p2c q) := by
      rw [← c2p_p2c q, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
      simp only [Forcing.RigidMotion.apply, hup, mul_one, one_mul, sub_add_cancel]
    rw [hmap]
    have h0 : (c2p ((compState W b W.n).1 + p2c q)) 0 = (compState W b W.n).1.re + q 0 := rfl
    have h1 : (c2p ((compState W b W.n).1 + p2c q)) 1 = (compState W b W.n).1.im + q 1 := rfl
    rw [h0, h1]
    change _ at hre_drift' him_drift'
    have hsub : (W.n + 1 - 1 : ℕ) = W.n := by omega
    rw [hsub]
    have hcast : ((W.n + 1 : ℕ) : ℝ) * W.height = (W.n : ℝ) * W.height + W.height := by push_cast; ring
    have hst_fwd : (compState W b W.n).1.re = (W.fwdState W.height b W.n le_rfl).1.re := by
      rw [compState_fwd W b W.n le_rfl]
    dsimp only [compState] at hre_drift' him_drift' h0 h1 hst_fwd ⊢
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | card i a =>
    simp only [compStep, compMotionEta0, compMotion, reduceCtorEq, ↓reduceIte]
    have hq_left : -3003 ≤ q 0 := by simpa [cardSpecOfPieceEta, cardSpecOfPiece] using hqb.1
    have hq_bot : -20.05 ≤ q 1 := hqb.2.2.1
    have hq_top : q 1 ≤ W.height + 18.05 := by rw [← hH_eq]; exact hqb.2.2.2
    by_cases hab : a = b i
    · simp only [hab, ↓reduceIte]
      have hsub : (i.1 + 1 - 1 : ℕ) = i.1 := by omega
      rw [hsub]
      have hdr := pairedWord_drift_bounds hW b i.1 (by rw [W.fullSeq_length]; omega)
      have hre_drift' := abs_lt.mp hdr.2.2.1
      have him_drift' := abs_lt.mp hdr.2.2.2
      have hcast : ((i.1 + 1 : ℕ) : ℝ) * W.height = (i.1 : ℝ) * W.height + W.height := by push_cast; ring
      by_cases hmk : !a && decide (i ∈ W.marked)
      · have hmk_b : (!b i && decide (i ∈ W.marked)) = true := by rw [← hab]; exact hmk
        have hi_mk : i ∈ W.marked := by
          have : decide (i ∈ W.marked) = true := by revert hmk; cases a <;> simp
          exact of_decide_eq_true this
        have hup : (compState W b i.1).2 = 1 := by
          rw [compState_fwd W b i.1 (Nat.le_of_lt i.2)]; exact (hcomp.2.1.1 i hi_mk).2.1
        have hq_right : q 0 ≤ 3210 := by
          have := hqb.2.1; simp only [cardSpecOfPieceEta, cardSpecOfPiece, hmk, ↓reduceIte] at this
          simpa using this
        have hmap : ({ t := (compState W b i.1).1 - 2000 + 2000 * (compState W b i.1).2,
                       r := (compState W b i.1).2, norm_r := compState_snd_norm W b i.1 } : Forcing.RigidMotion).toPlaneRigid.apply q =
            c2p ((compState W b i.1).1 + p2c q) := by
          rw [← c2p_p2c q, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
          simp only [Forcing.RigidMotion.apply, hup, mul_one, one_mul, sub_add_cancel]
        rw [hmap]
        have h0 : (c2p ((compState W b i.1).1 + p2c q)) 0 = (compState W b i.1).1.re + q 0 := rfl
        have h1 : (c2p ((compState W b i.1).1 + p2c q)) 1 = (compState W b i.1).1.im + q 1 := rfl
        rw [h0, h1]
        have hst_fwd : (compState W b i.1).1.re = (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re := by
          rw [compState_fwd W b i.1 (Nat.le_of_lt i.2)]
        simp only [hmk_b, ↓reduceIte]
        change _ at hre_drift' him_drift'
        dsimp only [compState] at hre_drift' him_drift' hst_fwd ⊢
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · have hmk' : (!a && decide (i ∈ W.marked)) = false := by
          cases h : (!a && decide (i ∈ W.marked)) <;> simp_all
        have hmk_b' : (!b i && decide (i ∈ W.marked)) = false := by rw [← hab]; exact hmk'
        have hq_right : q 0 ≤ 3003 := by
          have := hqb.2.1
          simp only [cardSpecOfPieceEta, cardSpecOfPiece, hmk', Bool.false_eq_true, ↓reduceIte] at this
          simpa using this
        let m : Forcing.RigidMotion :=
          ⟨(compState W b i.1).1 - 2000 + 2000 * (compState W b i.1).2, (compState W b i.1).2,
            compState_snd_norm W b i.1⟩
        have harg : |Complex.arg m.r| < 4 * W.eps ^ 3 := lt_of_le_of_lt hdr.1 hdr.2.1
        have hq0_abs : |q 0| ≤ 3212 := abs_le.mpr ⟨by linarith only [hq_left], by linarith only [hq_right]⟩
        have hq1_abs : |q 1| ≤ W.height + 22 := abs_le.mpr ⟨by linarith only [hq_bot, hH_ge], by linarith only [hq_top]⟩
        have ⟨ha0, ha1⟩ := hrot_approx m harg hq0_abs hq1_abs
        have ha0' := abs_le.mp ha0; have ha1' := abs_le.mp ha1
        have hrm : ‖(compState W b i.1).2 - 1‖ ≤ 4 * W.eps ^ 3 :=
          le_trans (norm_sub_one_le_abs_arg m.norm_r) (le_of_lt harg)
        have hmt_err : ‖m.t - (compState W b i.1).1‖ ≤ 1 / 1000 := by
          have hsub : m.t - (compState W b i.1).1 = 2000 * ((compState W b i.1).2 - 1) := by dsimp [m]; ring
          rw [hsub, norm_mul, Complex.norm_ofNat]
          have h3 : W.eps ^ 3 ≤ (1 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (le_of_lt heps_pos) (le_of_lt heps_lt) 3
          nlinarith only [hrm, h3]
        have hmt_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hmt_err)
        have hmt_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hmt_err)
        rw [Complex.sub_re] at hmt_re; rw [Complex.sub_im] at hmt_im
        simp only [hmk_b', Bool.false_eq_true, ↓reduceIte]
        change _ at hre_drift' him_drift'
        dsimp only [compState, m] at hre_drift' him_drift' hmt_re hmt_im ha0' ha1' ⊢
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [hab, ↓reduceIte]
      have hsub : (2 * W.n + 1 - i.1 - 1 : ℕ) = 2 * W.n - i.1 := by omega
      rw [hsub]
      have hmk' : (!a && decide (i ∈ W.marked)) = false := by
        cases ha : a
        · simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
          intro hi_mk
          exact hab (by rw [ha, (hcomp.2.1.1 i hi_mk).1])
        · simp
      have hq_right : q 0 ≤ 3003 := by
        have := hqb.2.1
        simp only [cardSpecOfPieceEta, cardSpecOfPiece, hmk', Bool.false_eq_true, ↓reduceIte] at this
        simpa using this
      have hdr := pairedWord_drift_bounds hW b (2 * W.n - i.1) (by rw [W.fullSeq_length]; omega)
      have hre_drift' := abs_lt.mp hdr.2.2.1
      have him_drift' := abs_lt.mp hdr.2.2.2
      have hcast : ((2 * W.n - i.1 + 1 : ℕ) : ℝ) * W.height = ((2 * W.n - i.1 : ℕ) : ℝ) * W.height + W.height := by
        push_cast; ring
      let s : ℝ := (sShiftQ (i.1 + 1) : ℝ)
      have hs_abs : |s| = 200 := by dsimp only [s]; unfold sShiftQ; split_ifs <;> norm_num
      have hs_b := abs_le.mp (le_of_eq hs_abs)
      let m : Forcing.RigidMotion :=
        ⟨(compState W b (2 * W.n - i.1)).1 - 2000 - (compState W b (2 * W.n - i.1)).2 * ⟨-2000 + s, 0⟩,
         (compState W b (2 * W.n - i.1)).2, compState_snd_norm W b (2 * W.n - i.1)⟩
      have harg : |Complex.arg m.r| < 4 * W.eps ^ 3 := lt_of_le_of_lt hdr.1 hdr.2.1
      have hq0_abs : |q 0| ≤ 3212 := abs_le.mpr ⟨by linarith only [hq_left], by linarith only [hq_right]⟩
      have hq1_abs : |q 1| ≤ W.height + 22 := abs_le.mpr ⟨by linarith only [hq_bot, hH_ge], by linarith only [hq_top]⟩
      have ⟨ha0, ha1⟩ := hrot_approx m harg hq0_abs hq1_abs
      have ha0' := abs_le.mp ha0; have ha1' := abs_le.mp ha1
      have hrm : ‖(compState W b (2 * W.n - i.1)).2 - 1‖ ≤ 4 * W.eps ^ 3 :=
        le_trans (norm_sub_one_le_abs_arg m.norm_r) (le_of_lt harg)
      have hmt_err : ‖m.t - ((compState W b (2 * W.n - i.1)).1 - (s : ℂ))‖ ≤ 1 / 1000 := by
        have hsub' : m.t - ((compState W b (2 * W.n - i.1)).1 - (s : ℂ)) =
            -((compState W b (2 * W.n - i.1)).2 - 1) * ⟨-2000 + s, 0⟩ := by
          dsimp [m]
          have hc : (⟨-2000 + s, 0⟩ : ℂ) = (-2000 : ℂ) + (s : ℂ) := by apply Complex.ext <;> simp
          rw [hc]; ring
        rw [hsub', norm_mul, norm_neg]
        have hsn : ‖(⟨-2000 + s, 0⟩ : ℂ)‖ ≤ 2200 := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp only [mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
          exact abs_le.mpr ⟨by linarith only [hs_b.1], by linarith only [hs_b.2]⟩
        have h3 : W.eps ^ 3 ≤ (1 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (le_of_lt heps_pos) (le_of_lt heps_lt) 3
        have hmul := mul_le_mul hrm hsn (norm_nonneg _) (by positivity)
        nlinarith only [hmul, h3]
      have hmt_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hmt_err)
      have hmt_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hmt_err)
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hmt_re hmt_im
      change _ at hre_drift' him_drift'
      dsimp only [compState, m, s] at hre_drift' him_drift' hmt_re hmt_im ha0' ha1' hs_b ⊢
      refine ⟨⟨by linarith only [hq_bot, him_drift'.1, hmt_im.1, ha1'.1, heps_lt],
               by linarith only [hq_top, him_drift'.2, hmt_im.2, ha1'.2, heps_lt, hcast]⟩,
              ⟨by linarith only [hq_left, hre_drift'.1, hmt_re.1, ha0'.1, hs_b.2, heps_lt],
               by linarith only [hq_right, hre_drift'.2, hmt_re.2, ha0'.2, hs_b.1, heps_lt]⟩⟩

/-- Explicit positive horizontal clearance margin to `±3210` across all movable pieces at `δ = 0`. -/
noncomputable def etaMargin (W : PairedReturnWord) (b : Fin W.n → Bool) : ℝ :=
  (1 / 2) * min (min 1 (etaQ W : ℝ))
    (min (-(W.fwdState W.height b W.n le_rfl).1.re)
         ((Finset.univ : Finset (Fin W.n)).inf' ⟨⟨0, W.hn⟩, Finset.mem_univ _⟩
           (fun i => if i ∈ W.marked then -(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re else 1)))

lemma etaMargin_pos (W : PairedReturnWord) (b : Fin W.n → Bool)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    (hturn_strict : (W.fwdState W.height b W.n le_rfl).1.re < 0) :
    0 < etaMargin W b := by
  unfold etaMargin
  have heta : (0 : ℝ) < (etaQ W : ℝ) := by exact_mod_cast etaQ_pos W
  have hinf : 0 < (Finset.univ : Finset (Fin W.n)).inf' ⟨⟨0, W.hn⟩, Finset.mem_univ _⟩
      (fun i => if i ∈ W.marked then -(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re else 1) := by
    rw [Finset.lt_inf'_iff]
    intro i _
    split_ifs with him
    · linarith [hmark_strict i him]
    · norm_num
  have hturn : 0 < -(W.fwdState W.height b W.n le_rfl).1.re := by linarith
  positivity

lemma etaMargin_le_half (W : PairedReturnWord) (b : Fin W.n → Bool) :
    etaMargin W b ≤ 1 / 2 := by
  unfold etaMargin
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)) (by norm_num)

lemma etaMargin_le_etaQ (W : PairedReturnWord) (b : Fin W.n → Bool) :
    etaMargin W b ≤ (etaQ W : ℝ) / 2 := by
  unfold etaMargin
  calc (1 / 2 : ℝ) * min (min 1 (etaQ W : ℝ))
        (min (-(W.fwdState W.height b W.n le_rfl).1.re)
          ((Finset.univ : Finset (Fin W.n)).inf' ⟨⟨0, W.hn⟩, Finset.mem_univ _⟩
            (fun i => if i ∈ W.marked then -(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re else 1)))
      ≤ (1 / 2 : ℝ) * (etaQ W : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
    _ = (etaQ W : ℝ) / 2 := by ring

lemma etaMargin_le_turn (W : PairedReturnWord) (b : Fin W.n → Bool) :
    etaMargin W b ≤ -(W.fwdState W.height b W.n le_rfl).1.re / 2 := by
  unfold etaMargin
  calc (1 / 2 : ℝ) * min (min 1 (etaQ W : ℝ))
        (min (-(W.fwdState W.height b W.n le_rfl).1.re)
          ((Finset.univ : Finset (Fin W.n)).inf' ⟨⟨0, W.hn⟩, Finset.mem_univ _⟩
            (fun i => if i ∈ W.marked then -(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re else 1)))
      ≤ (1 / 2 : ℝ) * (-(W.fwdState W.height b W.n le_rfl).1.re) :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    _ = -(W.fwdState W.height b W.n le_rfl).1.re / 2 := by ring

lemma etaMargin_le_marked (W : PairedReturnWord) (b : Fin W.n → Bool)
    {i : Fin W.n} (hi : i ∈ W.marked) :
    etaMargin W b ≤ -(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re / 2 := by
  unfold etaMargin
  have hinf := Finset.inf'_le (fun j : Fin W.n =>
    if j ∈ W.marked then -(W.fwdState W.height b j.1 (Nat.le_of_lt j.2)).1.re else 1)
    (Finset.mem_univ i)
  rw [if_pos hi] at hinf
  calc (1 / 2 : ℝ) * min (min 1 (etaQ W : ℝ))
        (min (-(W.fwdState W.height b W.n le_rfl).1.re)
          ((Finset.univ : Finset (Fin W.n)).inf' ⟨⟨0, W.hn⟩, Finset.mem_univ _⟩
            (fun j => if j ∈ W.marked then -(W.fwdState W.height b j.1 (Nat.le_of_lt j.2)).1.re else 1)))
      ≤ (1 / 2 : ℝ) * (-(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re) :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hinf)) (by norm_num)
    _ = -(W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re / 2 := by ring

/-- Explicit positive perturbation parameter `δ` ensuring all `k ≥ 2` pieces stay strictly inside
`frameOpenVoid W` while keeping `0 < δ ≤ 0.01`. -/
noncomputable def etaDelta (W : PairedReturnWord) (b : Fin W.n → Bool) : ℝ :=
  min (1 / (100 * ((2 * W.n + 3 : ℕ) : ℝ))) (etaMargin W b / (4 * ((2 * W.n + 3 : ℕ) : ℝ)))

lemma etaDelta_bounds (W : PairedReturnWord) (b : Fin W.n → Bool)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    (hturn_strict : (W.fwdState W.height b W.n le_rfl).1.re < 0) :
    0 < etaDelta W b ∧ etaDelta W b ≤ 1 / 500 ∧
    ((2 * W.n + 1 : ℕ) : ℝ) * (2 * etaDelta W b) < 1 / 50 ∧
    ((2 * W.n + 1 : ℕ) : ℝ) * (2 * etaDelta W b) < etaMargin W b := by
  have hμ := etaMargin_pos W b hmark_strict hturn_strict
  have hN : (5 : ℝ) ≤ ((2 * W.n + 3 : ℕ) : ℝ) := by
    have := W.hn
    exact_mod_cast (by omega : 5 ≤ 2 * W.n + 3)
  have hN1 : ((2 * W.n + 1 : ℕ) : ℝ) < ((2 * W.n + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * W.n + 1 < 2 * W.n + 3)
  have hpos : 0 < etaDelta W b := by
    unfold etaDelta
    exact lt_min (by positivity) (by positivity)
  have hle1 : etaDelta W b ≤ 1 / (100 * ((2 * W.n + 3 : ℕ) : ℝ)) := min_le_left _ _
  have hle2 : etaDelta W b ≤ etaMargin W b / (4 * ((2 * W.n + 3 : ℕ) : ℝ)) := min_le_right _ _
  have hle500 : etaDelta W b ≤ 1 / 500 := by
    have h1 : 1 / (100 * ((2 * W.n + 3 : ℕ) : ℝ)) ≤ 1 / 500 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hk_nn : (0 : ℝ) ≤ ((2 * W.n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb1 : ((2 * W.n + 1 : ℕ) : ℝ) * (2 * etaDelta W b) < 1 / 50 := by
    have hmul : ((2 * W.n + 1 : ℕ) : ℝ) * (2 * etaDelta W b) ≤
        ((2 * W.n + 1 : ℕ) : ℝ) * (2 / (100 * ((2 * W.n + 3 : ℕ) : ℝ))) := by
      have h2 : 2 * etaDelta W b ≤ 2 / (100 * ((2 * W.n + 3 : ℕ) : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hle1 (by norm_num)
      exact mul_le_mul_of_nonneg_left h2 hk_nn
    have hlt : ((2 * W.n + 1 : ℕ) : ℝ) * (2 / (100 * ((2 * W.n + 3 : ℕ) : ℝ))) < 1 / 50 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hN1]
    linarith
  have hb2 : ((2 * W.n + 1 : ℕ) : ℝ) * (2 * etaDelta W b) < etaMargin W b := by
    have hmul : ((2 * W.n + 1 : ℕ) : ℝ) * (2 * etaDelta W b) ≤
        ((2 * W.n + 1 : ℕ) : ℝ) * (2 * (etaMargin W b / (4 * ((2 * W.n + 3 : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hle2]) hk_nn
    have hlt : ((2 * W.n + 1 : ℕ) : ℝ) * (2 * (etaMargin W b / (4 * ((2 * W.n + 3 : ℕ) : ℝ)))) < etaMargin W b := by
      have heq : ((2 * W.n + 1 : ℕ) : ℝ) * (2 * (etaMargin W b / (4 * ((2 * W.n + 3 : ℕ) : ℝ)))) =
          etaMargin W b * (((2 * W.n + 1 : ℕ) : ℝ) / (2 * ((2 * W.n + 3 : ℕ) : ℝ))) := by ring
      rw [heq]
      have hfrac : ((2 * W.n + 1 : ℕ) : ℝ) / (2 * ((2 * W.n + 3 : ℕ) : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith only [hN, hN1]
      nlinarith only [hμ, hfrac]
    linarith
  exact ⟨hpos, hle500, hb1, hb2⟩

/-- Helper: `motionEta W b δ p` acts on `q` as `(compMotionEta0 W b p).toPlaneRigid.apply q + c2p (jointShiftVec ...)`. -/
private lemma motionEta_apply_eq (W : PairedReturnWord) (b : Fin W.n → Bool) (δ : ℝ)
    (p : Forcing.PieceId W) (q : Plane) :
    (motionEta W b δ p).toPlaneRigid.apply q =
      (compMotionEta0 W b p).toPlaneRigid.apply q + c2p (jointShiftVec W b δ (compStep W b p)) := by
  ext j
  rw [← c2p_p2c q, Forcing.RigidMotion.toPlaneRigid_apply, Forcing.RigidMotion.toPlaneRigid_apply]
  fin_cases j <;> simp [motionEta, Forcing.RigidMotion.apply, c2p, p2c, Complex.add_re, Complex.add_im] <;> ring

/-- Non-adjacent pieces (including `.frame` vs step `≥ 2`) have disjoint closed `polyRegion`s under
`motionEta W b (etaDelta W b)`. -/
lemma motionEta_polyRegion_nonadj_disjoint (W : PairedReturnWord) (hW : PairedDataSetting W)
    (b : Fin W.n → Bool) (hacc : W.AcceptsChoice W.height b)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    (hturn_strict : (W.fwdState W.height b W.n le_rfl).1.re < 0)
    {u v : Forcing.PieceId W} (hgap : compStep W b u + 2 ≤ compStep W b v) :
    let δ := etaDelta W b
    Disjoint
      ((motionEta W b δ u).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW u)).polyRegion
      ((motionEta W b δ v).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW v)).polyRegion := by
  intro δ
  have hδ := etaDelta_bounds W b hmark_strict hturn_strict
  have hv_ne : v ≠ .frame := by intro h; rw [h] at hgap; simp [compStep] at hgap
  have hshift_le : ∀ k : ℕ, ‖jointShiftVec W b δ k‖ < min (1 / 50) (etaMargin W b) := fun k => by
    have hn := norm_jointShiftVec_le W b (le_of_lt hδ.1) k
    exact lt_min (lt_of_le_of_lt hn hδ.2.2.1) (lt_of_le_of_lt hn hδ.2.2.2)
  rw [PlaneRigidMotion.polyRegion_mapSimplePolygon, PlaneRigidMotion.polyRegion_mapSimplePolygon]
  rw [Set.disjoint_left]
  rintro x hxu ⟨qv, hqv_reg, rfl⟩
  simp only [pieceSimplePolyEta, dif_neg hv_ne] at hqv_reg
  have hv0 := compMotionEta0_polyRegion_xy_bounds W hW b hacc v hv_ne ⟨qv, hqv_reg, rfl⟩
  have hmv_eq := motionEta_apply_eq W b δ v qv
  set sv := jointShiftVec W b δ (compStep W b v)
  have hsv_norm := hshift_le (compStep W b v)
  have hsv_50 := lt_of_lt_of_le hsv_norm (min_le_left _ _)
  have hsv_mu := lt_of_lt_of_le hsv_norm (min_le_right _ _)
  have hsv_re := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm sv) hsv_mu)
  have hsv_im := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm sv) hsv_50)
  have hH : 8000 ≤ W.height := Forcing.height_ge_8000 W
  by_cases hu_f : u = .frame
  · subst hu_f
    simp only [pieceSimplePolyEta, ↓reduceDIte] at hxu
    have hxu' : (motionEta W b δ v).toPlaneRigid.apply qv ∈ (framePoly W hW).toSimplePolygon.polyRegion := by
      simpa [motionEta_frame_apply] using hxu
    have hv_x : -3210 < ((motionEta W b δ v).toPlaneRigid.apply qv) 0 ∧
        ((motionEta W b δ v).toPlaneRigid.apply qv) 0 < 3210 := by
      have hmv0 : ((motionEta W b δ v).toPlaneRigid.apply qv) 0 =
          ((compMotionEta0 W b v).toPlaneRigid.apply qv) 0 + sv.re := by rw [hmv_eq]; rfl
      rw [hmv0]
      have hμ_pos := etaMargin_pos W b hmark_strict hturn_strict
      have hμ_half := etaMargin_le_half W b
      have hμ_eta := etaMargin_le_etaQ W b
      have hμ_turn := etaMargin_le_turn W b
      have hx0 := hv0.2
      cases v with
      | frame => exact absurd rfl hv_ne
      | terminal =>
        simp only [↓reduceIte] at hx0
        exact ⟨by linarith only [hx0.1, hsv_re.1, hμ_eta, hμ_pos],
               by linarith only [hx0.2, hsv_re.2, hμ_eta, hμ_pos]⟩
      | turn =>
        simp only [reduceCtorEq, ↓reduceIte] at hx0
        exact ⟨by linarith only [hx0.1, hsv_re.1, hμ_half],
               by linarith only [hx0.2, hsv_re.2, hμ_turn, hμ_pos]⟩
      | card i a =>
        simp only [reduceCtorEq, ↓reduceIte] at hx0
        by_cases hab : a = b i
        · subst hab
          simp only [↓reduceIte] at hx0
          by_cases hmk : !b i && decide (i ∈ W.marked)
          · simp only [hmk, ↓reduceIte] at hx0
            have hi_mk : i ∈ W.marked := by
              have : decide (i ∈ W.marked) = true := by revert hmk; cases b i <;> simp
              exact of_decide_eq_true this
            have hμ_mk := etaMargin_le_marked W b hi_mk
            exact ⟨by linarith only [hx0.1, hsv_re.1, hμ_half],
                   by linarith only [hx0.2, hsv_re.2, hμ_mk, hμ_pos]⟩
          · have hmk' : (!b i && decide (i ∈ W.marked)) = false := by
              cases h : (!b i && decide (i ∈ W.marked)) <;> simp_all
            simp only [hmk', Bool.false_eq_true, ↓reduceIte] at hx0
            exact ⟨by linarith only [hx0.1, hsv_re.1, hμ_half], by linarith only [hx0.2, hsv_re.2, hμ_half]⟩
        · simp only [hab, ↓reduceIte] at hx0
          exact ⟨by linarith only [hx0.1, hsv_re.1, hμ_half], by linarith only [hx0.2, hsv_re.2, hμ_half]⟩
    have hv_y : 18.5 < ((motionEta W b δ v).toPlaneRigid.apply qv) 1 ∧
        ((motionEta W b δ v).toPlaneRigid.apply qv) 1 < ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
      have hmv1 : ((motionEta W b δ v).toPlaneRigid.apply qv) 1 =
          ((compMotionEta0 W b v).toPlaneRigid.apply qv) 1 + sv.im := by rw [hmv_eq]; rfl
      rw [hmv1, heightNat_eq_word_height]
      have hkv : (1 : ℝ) ≤ ((compStep W b v - 1 : ℕ) : ℝ) := by
        have : 1 ≤ compStep W b v - 1 := by omega
        exact_mod_cast this
      have hy_lo : 18.5 < ((compMotionEta0 W b v).toPlaneRigid.apply qv) 1 + sv.im := by
        nlinarith only [hv0.1.1, hkv, hH, hsv_im.1]
      have hy_hi : ((compMotionEta0 W b v).toPlaneRigid.apply qv) 1 + sv.im <
          ((2 * W.n + 2 : ℕ) : ℝ) * W.height + 21 := by
        have htop := hv0.1.2
        by_cases hvt : v = .terminal
        · rw [if_pos hvt] at htop
          linarith only [htop, hsv_im.2]
        · rw [if_neg hvt] at htop
          have hk_le : compStep W b v - 1 + 1 ≤ 2 * W.n + 1 := by
            have hlt' := compStep_lt W b v
            have hne_t : compStep W b v ≠ 2 * W.n + 2 := by
              intro h; exact hvt (compStep_inj W b (by rw [h]; rfl))
            have hpos : 1 ≤ compStep W b v := by omega
            omega
          have hle_r : ((compStep W b v - 1 + 1 : ℕ) : ℝ) ≤ ((2 * W.n + 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
          have hcast : ((2 * W.n + 2 : ℕ) : ℝ) * W.height = ((2 * W.n + 1 : ℕ) : ℝ) * W.height + W.height := by
            push_cast; ring
          nlinarith only [htop, hsv_im.2, hle_r, hH, hcast]
      exact ⟨hy_lo, hy_hi⟩
    have hmem : (motionEta W b δ v).toPlaneRigid.apply qv ∈ frameOpenVoid W :=
      Or.inl (Or.inl (Or.inl ⟨hv_x.1, hv_x.2, hv_y.1, hv_y.2⟩))
    have hout : (motionEta W b δ v).toPlaneRigid.apply qv ∈ Schoenflies.outside (framePoly W hW).poly.carrier :=
      frameOpenVoid_subset_outside W hW hmem
    have hcompl : (motionEta W b δ v).toPlaneRigid.apply qv ∉ (framePoly W hW).toSimplePolygon.polyRegion := by
      intro hmem_reg
      have hc : (motionEta W b δ v).toPlaneRigid.apply qv ∈ ((framePoly W hW).toSimplePolygon.polyRegion)ᶜ := by
        rw [SimplePolygon.compl_polyRegion_eq_outside]
        exact hout
      exact hc hmem_reg
    exact hcompl hxu'
  · simp only [pieceSimplePolyEta, dif_neg hu_f] at hxu
    rcases hxu with ⟨qu, hqu_reg, hqu_eq⟩
    have hu0 := compMotionEta0_polyRegion_xy_bounds W hW b hacc u hu_f ⟨qu, hqu_reg, rfl⟩
    have hmu_eq := motionEta_apply_eq W b δ u qu
    set su := jointShiftVec W b δ (compStep W b u)
    have hsu_50 := lt_of_lt_of_le (hshift_le (compStep W b u)) (min_le_left _ _)
    have hsu_im := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm su) hsu_50)
    have hu_nt : u ≠ .terminal := by
      intro h; rw [h] at hgap; have hlt' := compStep_lt W b v
      have ht : compStep W b .terminal = 2 * W.n + 2 := rfl; omega
    have hu_top : ((compMotionEta0 W b u).toPlaneRigid.apply qu) 1 ≤
        ((compStep W b u - 1 + 1 : ℕ) : ℝ) * W.height + 18.1 := by
      simpa [hu_nt] using hu0.1.2
    have hstep_le : compStep W b u - 1 + 1 + 1 ≤ compStep W b v - 1 := by
      have hu_pos : 1 ≤ compStep W b u := by
        cases u <;> (simp [compStep] at hu_f ⊢; try split_ifs <;> omega)
      omega
    have hle_r : ((compStep W b u - 1 + 1 : ℕ) : ℝ) + 1 ≤ ((compStep W b v - 1 : ℕ) : ℝ) := by
      exact_mod_cast hstep_le
    have hy_eq : ((compMotionEta0 W b u).toPlaneRigid.apply qu) 1 + su.im =
        ((compMotionEta0 W b v).toPlaneRigid.apply qv) 1 + sv.im := by
      have h1 := congrArg (fun p : Plane => p 1) hqu_eq
      rw [hmu_eq, hmv_eq] at h1
      exact h1
    nlinarith only [hu_top, hv0.1.1, hsu_im.2, hsv_im.1, hle_r, hH, hy_eq]

/-! ## Section 3: Closure Lifting & Exact Single-Segment Intersection at V-Port Joints -/

private lemma mem_closure_inter_open {X : Type*} [TopologicalSpace X] {S O : Set X} {x : X}
    (hxS : x ∈ closure S) (hO : IsOpen O) (hxO : x ∈ O) :
    x ∈ closure (S ∩ O) := by
  rw [_root_.mem_closure_iff] at hxS ⊢
  intro U hU hxU
  obtain ⟨y, hyUO, hyS⟩ := hxS (U ∩ O) (hU.inter hO) ⟨hxU, hxO⟩
  exact ⟨y, hyUO.1, hyS, hyUO.2⟩

/-- Closed `polyRegion` version of `cardPoly_inPort_sep_of_below`. -/
lemma cardPoly_inPort_sep_of_below_polyRegion {S : CardSpec} (hS : ValidCardSpec S) {p : Plane}
    (hp : p ∈ (cardPolySimple S hS).polyRegion) (hy : p 1 < 66) :
    ∃ (j : ℕ) (hj : j < S.inPorts.length),
      let pt := S.inPorts[j]'hj
      let w := vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) p
      (-9.1 : ℝ) ≤ w.re ∧ w.re ≤ 30.1 ∧ -20.1 ≤ w.im ∧ 0 ≤ w.re + min |w.im| 11 := by
  let K : Fin S.inPorts.length → Set Plane := fun j =>
    let pt := S.inPorts[j.1]'j.2
    {q | (-9.1 : ℝ) ≤ (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).re ∧
         (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).re ≤ 30.1 ∧
         -20.1 ≤ (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).im ∧
         0 ≤ (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).re +
             min |(vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).im| 11}
  have hK_closed : ∀ j : Fin S.inPorts.length, IsClosed (K j) := by
    intro j
    let pt := S.inPorts[j.1]'j.2
    let u := VPort.unitFrame pt.a
    let A := pt.apex.toComplex
    have hre_cont : Continuous (fun q : Plane => (vportCoord A u q).re) := by
      have : (fun q : Plane => (vportCoord A u q).re) =
          fun q => vportReLin u q - (starRingEnd ℂ u * A).re := funext (vportCoord_re A u)
      rw [this]
      exact (LinearMap.continuous_of_finiteDimensional (vportReLin u)).sub continuous_const
    have him_cont : Continuous (fun q : Plane => (vportCoord A u q).im) := by
      have : (fun q : Plane => (vportCoord A u q).im) =
          fun q => vportImLin u q - (starRingEnd ℂ u * A).im := funext (vportCoord_im A u)
      rw [this]
      exact (LinearMap.continuous_of_finiteDimensional (vportImLin u)).sub continuous_const
    have hsep_cont : Continuous (fun q : Plane =>
        (vportCoord A u q).re + min |(vportCoord A u q).im| 11) :=
      hre_cont.add ((him_cont.abs).min continuous_const)
    simpa only [K, Set.setOf_and] using
      (isClosed_le (continuous_const : Continuous fun _ : Plane => (-9.1 : ℝ)) hre_cont).inter
      ((isClosed_le hre_cont (continuous_const : Continuous fun _ : Plane => (30.1 : ℝ))).inter
      ((isClosed_le (continuous_const : Continuous fun _ : Plane => (-20.1 : ℝ)) him_cont).inter
      (isClosed_le (continuous_const : Continuous fun _ : Plane => (0 : ℝ)) hsep_cont)))
  let U : Set Plane := ⋃ j : Fin S.inPorts.length, K j
  have hU_closed : IsClosed U := isClosed_iUnion_of_finite hK_closed
  have hO_open : IsOpen {q : Plane | q 1 < 66} :=
    isOpen_lt (LinearMap.continuous_of_finiteDimensional linY) continuous_const
  have hp_cl : p ∈ closure ((cardPolySimple S hS).polyInt ∩ {q : Plane | q 1 < 66}) :=
    mem_closure_inter_open hp hO_open hy
  have hsub : (cardPolySimple S hS).polyInt ∩ {q : Plane | q 1 < 66} ⊆ U := by
    rintro q ⟨hq_in, hq_y⟩
    obtain ⟨j, hj, h1, h2, h3, h4⟩ := cardPoly_inPort_sep_of_below hS hq_in hq_y
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩
  have hp_U : p ∈ U := (closure_minimal hsub hU_closed) hp_cl
  obtain ⟨⟨j, hj⟩, hpK⟩ := Set.mem_iUnion.mp hp_U
  exact ⟨j, hj, hpK⟩

/-- Closed `polyRegion` version of `cardPoly_outPort_box_of_above`. -/
lemma cardPoly_outPort_box_of_above_polyRegion {S : CardSpec} (hS : ValidCardSpec S)
    (hterm : S.isTerminal = false) {p : Plane}
    (hp : p ∈ (cardPolySimple S hS).polyRegion) (hy : (8000 * S.M : ℝ) - 21.9 < p 1) :
    ∃ (j : ℕ) (hj : j < S.outPorts.length),
      ((S.outPorts[j]'hj).apex.re : ℝ) - 30.2 ≤ p 0 ∧ p 0 ≤ ((S.outPorts[j]'hj).apex.re : ℝ) - 2.0 := by
  let K : Fin S.outPorts.length → Set Plane := fun j =>
    let pt := S.outPorts[j.1]'j.2
    {q | (pt.apex.re : ℝ) - 30.2 ≤ q 0 ∧ q 0 ≤ (pt.apex.re : ℝ) - 2.0}
  have hK_closed : ∀ j : Fin S.outPorts.length, IsClosed (K j) := by
    intro j
    have hx_cont : Continuous (fun q : Plane => q 0) :=
      LinearMap.continuous_of_finiteDimensional linX
    exact (isClosed_le continuous_const hx_cont).inter (isClosed_le hx_cont continuous_const)
  let U : Set Plane := ⋃ j : Fin S.outPorts.length, K j
  have hU_closed : IsClosed U := isClosed_iUnion_of_finite hK_closed
  have hO_open : IsOpen {q : Plane | (8000 * S.M : ℝ) - 21.9 < q 1} :=
    isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional linY)
  have hp_cl : p ∈ closure ((cardPolySimple S hS).polyInt ∩ {q : Plane | (8000 * S.M : ℝ) - 21.9 < q 1}) :=
    mem_closure_inter_open hp hO_open hy
  have hsub : (cardPolySimple S hS).polyInt ∩ {q : Plane | (8000 * S.M : ℝ) - 21.9 < q 1} ⊆ U := by
    rintro q ⟨hq_in, hq_y⟩
    obtain ⟨j, hj, h1, h2⟩ := cardPoly_outPort_box_of_above hS hterm hq_in hq_y
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h1, h2⟩
  have hp_U : p ∈ U := (closure_minimal hsub hU_closed) hp_cl
  obtain ⟨⟨j, hj⟩, hpK⟩ := Set.mem_iUnion.mp hp_U
  exact ⟨j, hj, hpK⟩

lemma not_mem_vportOpenSep_of_mem_polyRegion {S : CardSpec} (hS : ValidCardSpec S)
    (hterm : S.isTerminal = false) {j : ℕ} (hj : j < S.outPorts.length) {p : Plane}
    (hp : p ∈ (cardPolySimple S hS).polyRegion) :
    p ∉ vportOpenSep (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) := by
  intro hmem
  have hout := cardPoly_outPort_vportOpenSep_subset_outside hS hterm hj hmem
  have hcompl : p ∈ ((cardPolySimple S hS).polyRegion)ᶜ := by
    rw [SimplePolygon.compl_polyRegion_eq_outside]; exact hout
  exact hcompl hp

lemma not_mem_inPortOpenSep_of_mem_polyRegion {S : CardSpec} (hS : ValidCardSpec S)
    {j : ℕ} (hj : j < S.inPorts.length) {p : Plane}
    (hp : p ∈ (cardPolySimple S hS).polyRegion) :
    p ∉ inPortOpenSep (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) := by
  intro hmem
  have hout := cardPoly_inPort_openSep_subset_outside hS hj hmem
  have hcompl : p ∈ ((cardPolySimple S hS).polyRegion)ᶜ := by
    rw [SimplePolygon.compl_polyRegion_eq_outside]; exact hout
  exact hcompl hp

lemma not_mem_frameRootOpenSep_of_mem_polyRegion (W : PairedReturnWord) (hW : PairedDataSetting W)
    {p : Plane} (hp : p ∈ (framePoly W hW).toSimplePolygon.polyRegion) :
    p ∉ frameRootOpenSep rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) := by
  intro hmem
  have hout := framePoly_rootPort_vportOpenSep_subset_outside W hW hmem
  have hcompl : p ∈ ((framePoly W hW).toSimplePolygon.polyRegion)ᶜ := by
    rw [SimplePolygon.compl_polyRegion_eq_outside]; exact hout
  exact hcompl hp

private lemma vportOpenSep_mem_of_sep' {apex u : ℂ} {p : Plane}
    (hre1 : -11 < (vportCoord apex u p).re) (hre2 : (vportCoord apex u p).re < 100)
    (him1 : -21.5 < (vportCoord apex u p).im)
    (hsep : 0 < (vportCoord apex u p).re + min |(vportCoord apex u p).im| 11) :
    p ∈ vportOpenSep apex u := by
  by_cases h1 : 11 < (vportCoord apex u p).im
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hre1, hre2, h1⟩))))
  · by_cases h2 : 0 < (vportCoord apex u p).im
    · apply Or.inl; apply Or.inl; apply Or.inr
      refine ⟨hre1, hre2, h2, ?_⟩
      have hm : min |(vportCoord apex u p).im| 11 ≤ (vportCoord apex u p).im := by
        rw [abs_of_pos h2]; exact min_le_left _ _
      linarith only [hsep, hm]
    · by_cases h3 : (vportCoord apex u p).im = 0
      · apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inr
        have hm : min |(vportCoord apex u p).im| 11 = 0 := by rw [h3, abs_zero]; norm_num
        exact ⟨by linarith only [hsep, hm], hre2, him1⟩
      · have hneg : (vportCoord apex u p).im < 0 := lt_of_le_of_ne (not_lt.mp h2) h3
        by_cases h4 : (vportCoord apex u p).im < -11
        · exact Or.inr ⟨hre1, hre2, him1, h4⟩
        · apply Or.inl; apply Or.inr
          refine ⟨hre1, hre2, him1, hneg, ?_⟩
          have hm : min |(vportCoord apex u p).im| 11 ≤ -(vportCoord apex u p).im := by
            rw [abs_of_neg hneg]; exact min_le_left _ _
          linarith only [hsep, hm]

private lemma y_ge_of_gCoordV_ge_vBot0' {S : CardSpec} (hS : ValidCardSpec S) {p : Plane}
    (hx : |p 0| ≤ 3212) (hv : (vBot0 S.g : ℝ) ≤ gCoordVLin S.g p) :
    67.95 ≤ p 1 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hv_bot : (vBot0 S.g : ℝ) = (S.g.re : ℝ) * 2000 - 193198 / 100 := by
    unfold vBot0 slabV slabCenterQ gCoordV VPort.qdot; push_cast; ring
  have hgv : gCoordVLin S.g p = -(S.g.im : ℝ) * p 0 + (S.g.re : ℝ) * p 1 := by dsimp [gCoordVLin]
  have him_p0 : |(S.g.im : ℝ) * p 0| ≤ (1 / 10 ^ 6) * 3212 := by
    rw [abs_mul]; exact mul_le_mul him_le hx (abs_nonneg _) (by norm_num)
  have him' := (abs_le.mp him_p0).1
  have h1 : 68.01 ≤ (S.g.re : ℝ) * p 1 := by nlinarith only [hv, hv_bot, hgv, him', hre_lo, hre_hi]
  have hpos : 0 ≤ p 1 := by nlinarith only [h1, hre_lo]
  nlinarith only [h1, hre_lo, hre_hi, hpos]

/-- Helper: `vportCoord` in terms of `gCoordULin, gCoordVLin` for an admissible port `(a, g)`. -/
private lemma vportCoord_gCoord_approx {a g : GaussianRat} (hp : VPort.AdmissibleParams a g)
    (apex : GaussianRat) (p : Plane) :
    let du := gCoordULin g p - (gCoordU g apex : ℝ)
    let dv := gCoordVLin g p - (gCoordV g apex : ℝ)
    let w := vportCoord apex.toComplex (VPort.unitFrame a) p
    |w.re - du| ≤ (3 / 10 ^ 6) * (|du| + |dv|) ∧
    |w.im - dv| ≤ (3 / 10 ^ 6) * (|du| + |dv|) := by
  intro du dv w
  have hg_ns : g.toComplex * starRingEnd ℂ g.toComplex = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hns : ‖g.toComplex‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = 1 := by
        have := hp.g_unit; unfold GaussianRat.normSq at this
        have h' : g.re ^ 2 + g.im ^ 2 = 1 := by linarith only [this]
        exact_mod_cast h'
      simpa [GaussianRat.toComplex, sq] using this
    rw [hns, Complex.ofReal_one]
  have hgv : starRingEnd ℂ g.toComplex * (p2c p - apex.toComplex) = ⟨du, dv⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        p2c, GaussianRat.toComplex]
      dsimp only [du, gCoordULin, gCoordU, VPort.qdot, LinearMap.coe_mk, AddHom.coe_mk]; push_cast; ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        p2c, GaussianRat.toComplex]
      dsimp only [dv, gCoordVLin, gCoordV, VPort.qdot, LinearMap.coe_mk, AddHom.coe_mk]; push_cast; ring
  have hw_eq : w - ⟨du, dv⟩ = (starRingEnd ℂ (VPort.unitFrame a) * g.toComplex - 1) * ⟨du, dv⟩ := by
    have h1 : w = (starRingEnd ℂ (VPort.unitFrame a) * g.toComplex) * ⟨du, dv⟩ := by
      dsimp only [w]; unfold vportCoord
      rw [← hgv, ← mul_assoc, mul_assoc (starRingEnd ℂ (VPort.unitFrame a)), hg_ns, mul_one]
    rw [h1]; ring
  have hnorm : ‖w - ⟨du, dv⟩‖ ≤ (3 / 10 ^ 6) * (|du| + |dv|) := by
    rw [hw_eq, norm_mul]
    have h1 := norm_relRot_sub_one_le hp
    have h2 : ‖(⟨du, dv⟩ : ℂ)‖ ≤ |du| + |dv| := by
      have hsq : ‖(⟨du, dv⟩ : ℂ)‖ ^ 2 ≤ (|du| + |dv|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith only [sq_abs du, sq_abs dv, abs_nonneg du, abs_nonneg dv]
      nlinarith only [hsq, norm_nonneg (⟨du, dv⟩ : ℂ), abs_nonneg du, abs_nonneg dv]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  exact ⟨by simpa only [Complex.sub_re] using le_trans (Complex.abs_re_le_norm _) hnorm,
         by simpa only [Complex.sub_im] using le_trans (Complex.abs_im_le_norm _) hnorm⟩

private lemma vportCoord_shift_add {apex u z : ℂ} (hu : ‖u‖ = 1) (p : Plane) :
    dist (c2p (p2c p + u * z)) p = ‖z‖ ∧
    vportCoord apex u (c2p (p2c p + u * z)) = vportCoord apex u p + z := by
  have hdist : dist (c2p (p2c p + u * z)) p = ‖z‖ := by
    rw [dist_eq_norm]
    have hsub : c2p (p2c p + u * z) - p = c2p (u * z) := by ext k; fin_cases k <;> simp [c2p, p2c]
    rw [hsub, norm_c2p, norm_mul, hu, one_mul]
  have hvc : vportCoord apex u (c2p (p2c p + u * z)) = vportCoord apex u p + z := by
    unfold vportCoord; rw [p2c_c2p]
    have hcu : starRingEnd ℂ u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    calc starRingEnd ℂ u * (p2c p + u * z - apex)
        = starRingEnd ℂ u * (p2c p - apex) + (starRingEnd ℂ u * u) * z := by ring
      _ = starRingEnd ℂ u * (p2c p - apex) + z := by rw [hcu, one_mul]
  exact ⟨hdist, hvc⟩

private lemma inPort_carrier_lower_desig_of_w {S : CardSpec} (hS : ValidCardSpec S)
    {j : ℕ} (hj : j < S.inPorts.length) {xq : Plane}
    (hxq : xq ∈ (cardPolySimple S hS).polyRegion)
    (hre_lo : -9.1 ≤ (vportCoord (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) xq).re)
    (hre_hi : (vportCoord (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) xq).re < 0)
    (him_lo : -20.1 ≤ (vportCoord (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) xq).im)
    (him_hi : (vportCoord (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) xq).im ≤ -2.9)
    (heq : (vportCoord (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) xq).re =
           (vportCoord (S.inPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.inPorts[j]'hj).a) xq).im) :
    xq ∈ segment ℝ
      (c2p ((S.inPorts[j]'hj).apex + VPort.tunedVert VPort.protoInLower (S.inPorts[j]'hj).a S.g ⟨0, by omega⟩).toComplex)
      (c2p ((S.inPorts[j]'hj).apex + VPort.tunedVert VPort.protoInLower (S.inPorts[j]'hj).a S.g ⟨1, by omega⟩).toComplex) := by
  let pt := S.inPorts[j]'hj
  have hpt_mem : pt ∈ S.inPorts := List.getElem_mem hj
  have ⟨hre_pt, him_pt, hadm_pt⟩ := hS.inPorts_props pt hpt_mem
  have hu_norm : ‖VPort.unitFrame pt.a‖ = 1 := norm_unitFrame_eq_one hadm_pt.a_ne_zero
  -- First, `xq ∉ polyInt`:
  have hnot_in : xq ∉ (cardPolySimple S hS).polyInt := by
    intro hmem
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (cardPolySimple S hS).isOpen_polyInt xq hmem
    let ε : ℝ := min (r / 2) (1 / 100)
    have hε_pos : 0 < ε := lt_min (by linarith only [hr_pos]) (by norm_num)
    have hε_le : ε ≤ 1 / 100 := min_le_right _ _
    have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_pos])
    let q := c2p (p2c xq + VPort.unitFrame pt.a * ⟨-ε, 0⟩)
    have hsh := vportCoord_shift_add (apex := pt.apex.toComplex) (z := ⟨-ε, 0⟩) hu_norm xq
    have hq_dist : dist q xq = ε := by
      dsimp only [q]; rw [hsh.1, Complex.norm_def, Complex.normSq_apply]
      simp [Real.sqrt_mul_self (le_of_lt hε_pos)]
    have hq_in : q ∈ (cardPolySimple S hS).polyInt := hr_ball (by rw [Metric.mem_ball, hq_dist]; exact hε_lt)
    have hq_sep : q ∈ inPortOpenSep pt.apex.toComplex (VPort.unitFrame pt.a) := by
      apply Or.inl; apply Or.inr
      have hwre : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).re =
          (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq).re - ε := by
        dsimp only [q]; rw [hsh.2]; simp; ring
      have hwim : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).im =
          (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq).im := by
        dsimp only [q]; rw [hsh.2]; simp
      refine ⟨by linarith only [hwre, hre_lo, hε_le], by linarith only [hwre, hwim, heq, hε_pos],
              by linarith only [hwim, him_hi]⟩
    exact Set.disjoint_left.mp (Schoenflies.disjoint_inside_outside (C := (cardPolySimple S hS).poly.carrier))
      hq_in (cardPoly_inPort_openSep_subset_outside hS hj hq_sep)
  have hx_car : xq ∈ (cardPolySimple S hS).carrier := by
    have hu := hxq; rw [(cardPolySimple S hS).polyRegion_eq_union] at hu; exact hu.resolve_left hnot_in
  rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hx_car
  change ∃ i : ZMod (cardPolyM S + 3),
    xq ∈ segment ℝ (c2p (cardVertQ S i).toComplex) (c2p (cardVertQ S (i + 1)).toComplex) at hx_car
  rcases hx_car with ⟨i, hi⟩
  -- Bound `xq 0` and `xq 1` from `w`:
  have hpt_re1 : (-2201 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast (by linarith [hre_pt.1] : (-2201 : ℚ) ≤ pt.apex.re)
  have hpt_re2 : (pt.apex.re : ℝ) ≤ -1799 := by exact_mod_cast (by linarith [hre_pt.2] : pt.apex.re ≤ -1799)
  have hpt_im0 : (pt.apex.im : ℝ) = 0 := by exact_mod_cast him_pt
  have hpt_re_c : pt.apex.toComplex.re = (pt.apex.re : ℝ) := rfl
  have hpt_im_c : pt.apex.toComplex.im = (pt.apex.im : ℝ) := rfl
  have hrec : p2c xq - pt.apex.toComplex =
      VPort.unitFrame pt.a * vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq := by
    unfold vportCoord
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one, one_mul]
  have hu_close : ‖VPort.unitFrame pt.a - 1‖ ≤ 1 / 10 ^ 5 := by
    have h1 := norm_sub_one_le_abs_arg hu_norm
    have harg : |Complex.arg (VPort.unitFrame pt.a)| ≤ 1 / 10 ^ 6 := by
      have hpos := GaussianRat.norm_toComplex_pos hadm_pt.a_ne_zero
      have huf : VPort.unitFrame pt.a = ((‖pt.a.toComplex‖⁻¹ : ℝ) : ℂ) * pt.a.toComplex := by
        unfold VPort.unitFrame; rw [div_eq_inv_mul]; push_cast; ring
      rw [huf, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
      exact hadm_pt.arg_a_le
    linarith only [h1, harg]
  have hw_norm : ‖vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq‖ ≤ 30 := by
    have hsq : ‖vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq‖ ^ 2 ≤ 30 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hre_lo, hre_hi, him_lo, him_hi]
    nlinarith only [hsq, norm_nonneg (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq)]
  have herr_rec : ‖(p2c xq - pt.apex.toComplex) - vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq‖ ≤ 1 / 1000 := by
    rw [hrec, show VPort.unitFrame pt.a * vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq -
        vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq =
        (VPort.unitFrame pt.a - 1) * vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xq by ring, norm_mul]
    nlinarith only [mul_le_mul hu_close hw_norm (norm_nonneg _) (by norm_num)]
  have herr_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_rec)
  have herr_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) herr_rec)
  simp only [Complex.sub_re, Complex.sub_im, p2c, hpt_re_c, hpt_im_c, hpt_im0, sub_zero] at herr_re herr_im
  have hxq0_lo : (pt.apex.re : ℝ) - 9.2 ≤ xq 0 := by linarith only [herr_re.1, hre_lo]
  have hxq0_hi : xq 0 ≤ (pt.apex.re : ℝ) + 0.1 := by linarith only [herr_re.2, hre_hi]
  have hxq1_hi : xq 1 ≤ -2.8 := by linarith only [herr_im.2, him_hi]
  let b04 := cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S
  by_cases hin : b04 ≤ i.val ∧ i.val < b04 + 16 * S.inPorts.length ∧ (i.val - b04) % 16 < 15
  · rcases hin with ⟨hlo, hhi, hsub⟩
    let j' := (i.val - b04) / 16
    let sub := (i.val - b04) % 16
    have hj' : j' < S.inPorts.length := by dsimp [j']; omega
    have hi1_val : (i + 1).val = i.val + 1 := by
      have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
      have hlt : i.val + 1 < cardPolyM S + 3 := by unfold cardVertCount cardB5 at *; dsimp [b04] at *; omega
      have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt hlt]
    have hv1 : cardVertQ S i = inPortVertQ S.g (vBot0 S.g) (S.inPorts[j']'hj') ⟨sub, by omega⟩ := by
      have hcast : cardVertQ S i = cardVertQ S (i.val : ZMod (cardPolyM S + 3)) :=
        congrArg (cardVertQ S) (ZMod.natCast_zmod_val i).symm
      rw [hcast, cardVertQ_b5 (by dsimp [b04] at hlo; omega) (by unfold cardVertCount cardB5; dsimp [b04] at hhi; omega)]
    have hv2 : cardVertQ S (i + 1) = inPortVertQ S.g (vBot0 S.g) (S.inPorts[j']'hj') ⟨sub + 1, by omega⟩ := by
      have hcast : cardVertQ S (i + 1) = cardVertQ S ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
        rw [← hi1_val]; exact congrArg (cardVertQ S) (ZMod.natCast_zmod_val (i + 1)).symm
      rw [hcast, cardVertQ_b5 (by dsimp [b04] at hlo; omega) (by unfold cardVertCount cardB5; dsimp [b04] at hhi; omega)]
      have hdiv : (i.val + 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) / 16 = j' := by
        dsimp [j', b04, sub] at *; omega
      have hmod : (i.val + 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16 = sub + 1 := by
        dsimp [sub, b04] at *; omega
      simp only [hdiv, hmod]
    by_cases hjj : j' = j
    · subst hjj
      have hseg : ∀ (s : ℕ) (hs : s < 15), sub = s →
          xq ∈ segment ℝ (c2p (inPortVertQ S.g (vBot0 S.g) pt ⟨s, by omega⟩).toComplex)
                         (c2p (inPortVertQ S.g (vBot0 S.g) pt ⟨s + 1, by omega⟩).toComplex) := by
        intro s hs hse
        have hv1' : cardVertQ S i = inPortVertQ S.g (vBot0 S.g) pt ⟨s, by omega⟩ := by
          rw [hv1]; congr 1; exact Fin.ext hse
        have hv2' : cardVertQ S (i + 1) = inPortVertQ S.g (vBot0 S.g) pt ⟨s + 1, by omega⟩ := by
          rw [hv2]; congr 1; ext; dsimp; rw [hse]
        rw [hv1', hv2'] at hi; exact hi
      have hgc := vportCoord_gCoord_approx hadm_pt pt.apex xq
      have hsub_cases : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 ∨ sub = 6 ∨
          sub = 7 ∨ sub = 8 ∨ sub = 9 ∨ sub = 10 ∨ sub = 11 ∨ sub = 12 ∨ sub = 13 ∨ sub = 14 := by omega
      rcases hsub_cases with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
      · -- 0: `du ≥ 0.02`, `dv ∈ [8.998, 68.1]` → `w.re > 0`
        have hi := hseg 0 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨0, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 20 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_hi : gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) ≤ 20 / 1000 := by linarith only [hb.2.1]
        have hdv_lo : 8998 / 1000 ≤ gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_hi : gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) ≤ 68100 / 1000 := by linarith only [hb.2.2.2]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 70 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hdv_hi]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
      · -- 1: `dv ≥ 8.998` → `w.im > 0`
        have hi := hseg 1 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨1, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 8998 / 1000 ≤ gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 2: `dv ≥ 8.78` → `w.im > 0`
        have hi := hseg 2 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨2, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 8780 / 1000 ≤ gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 3: `dv ≥ 2.98` → `w.im > 0`
        have hi := hseg 3 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨3, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 2980 / 1000 ≤ gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 4: `dv ≥ 3.002` → `w.im > 0`
        have hi := hseg 4 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨4, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 3002 / 1000 ≤ gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 5: `du ≥ 0.02` → `w.re > 0`
        have hi := hseg 5 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨5, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 20 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
      · -- 6: `(0.02, -3.002) → protoInLower 0`: `w.re = w.im` forces endpoint `protoInLower 0`!
        have hi := hseg 6 (by omega) hs
        simp only [inPortVertQ] at hi
        have hsub_dv : gCoordV S.g pt.apex - 3002 / 1000 = gCoordV S.g pt.apex + (-3002 / 1000) := by ring
        rw [hsub_dv] at hi
        have h1 := vportCoord_gPt_approx hadm_pt pt.apex (2 / 100) (-3002 / 1000)
        push_cast at h1
        have h1' : |((vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).re) - 2 / 100| ≤ 1 / 100 ∧
            |((vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).im) - (-3002 / 1000)| ≤ 1 / 100 :=
          ⟨le_trans h1.1 (by norm_num), le_trans h1.2 (by norm_num)⟩
        have hd1 : 2 < (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).re -
            (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).im := by
          have ha := abs_le.mp h1'.1; have hb' := abs_le.mp h1'.2
          norm_num at ha hb'; linarith only [ha.1, hb'.2]
        have hd2 : (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).im = 0 := by
          have hdn_desig : VPort.protoInLower.desigIdx = ⟨0, by decide⟩ := by decide
          have hdn_sup : (VPort.protoInLower.supports ⟨0, by decide⟩).n = (-1, 1) := by decide
          have hdn_n : VPort.unitFrameNormal VPort.protoInLower pt.a S.g ⟨0, by omega⟩ = ⟨-1, 1⟩ := by
            unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
          have hdn_r : (VPort.tunedRhs VPort.protoInLower ⟨0, by omega⟩ : ℝ) = 0 := by
            unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
          have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoInLower hadm_pt ⟨0, by omega⟩
          rw [hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
        rw [segment_eq_image] at hi
        rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hre_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).toComplex)).re =
            (1 - t) * (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
              (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).re +
            t * (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).re := by
          rw [← vportCoord_tunedVert]; simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
        have him_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).toComplex)).im =
            (1 - t) * (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
              (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).im +
            t * (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).im := by
          rw [← vportCoord_tunedVert]; simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring
        rw [hre_lin, him_lin] at heq
        have hprod : (1 - t) * ((vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).re -
            (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + 2 / 100) (gCoordV S.g pt.apex + -3002 / 1000)).toComplex)).im) = 0 := by
          linear_combination heq - t * hd2
        have ht_eq : 1 - t = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith only [hd1])
        have ht1' : t = 1 := by linarith only [ht_eq]
        subst ht1'
        simp only [sub_self, zero_smul, zero_add, one_smul]
        exact left_mem_segment ℝ _ _
      · -- 7: lower designated facet!
        have hi := hseg 7 (by omega) hs
        dsimp only [inPortVertQ] at hi
        exact hi
      · -- 8: `protoInLower 1 → protoInLower 2`: `w.re = w.im` forces endpoint `protoInLower 1`!
        have hi := hseg 8 (by omega) hs
        simp only [inPortVertQ] at hi
        have hp_k := VPort.tuned_vertex_perturbation VPort.protoInLower hadm_pt ⟨2, by omega⟩
        have hre2 := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp_k)
        have him2 := le_trans (Complex.abs_im_le_norm _) (le_of_lt hp_k)
        simp only [Complex.sub_re, Complex.sub_im, VPort.intPairToComplex] at hre2 him2
        have hv2 : VPort.protoInLower.verts ⟨2, by decide⟩ = (-87, -90) := by decide
        rw [hv2] at hre2 him2
        have hr2' := abs_le.mp hre2; have hi2' := abs_le.mp him2
        have hd2 : (1 / 10 : ℝ) < (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).im := by
          rw [unitFrameVert_eq_tenth, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
          simp only [Int.cast_neg, Int.cast_ofNat] at hr2' hi2'; linarith only [hr2'.1, hi2'.2]
        have hd1 : (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).im = 0 := by
          have hdn_desig : VPort.protoInLower.desigIdx = ⟨0, by decide⟩ := by decide
          have hdn_sup : (VPort.protoInLower.supports ⟨0, by decide⟩).n = (-1, 1) := by decide
          have hdn_n : VPort.unitFrameNormal VPort.protoInLower pt.a S.g ⟨0, by omega⟩ = ⟨-1, 1⟩ := by
            unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
          have hdn_r : (VPort.tunedRhs VPort.protoInLower ⟨0, by omega⟩ : ℝ) = 0 := by
            unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
          have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoInLower hadm_pt ⟨1, by omega⟩
          have hprev : VPort.prev7 ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
          rw [hprev, hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
        rw [segment_eq_image] at hi
        rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hre_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).toComplex)).re =
            (1 - t) * (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).re +
            t * (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).re := by
          rw [← vportCoord_tunedVert, ← vportCoord_tunedVert]
          simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
        have him_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).toComplex)).im =
            (1 - t) * (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).im +
            t * (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).im := by
          rw [← vportCoord_tunedVert, ← vportCoord_tunedVert]
          simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring
        rw [hre_lin, him_lin] at heq
        have hprod : t * ((VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoInLower pt.a S.g ⟨2, by omega⟩).im) = 0 := by
          linear_combination heq - (1 - t) * hd1
        have ht0' : t = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith only [hd2])
        subst ht0'
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact right_mem_segment ℝ _ _
      · -- 9: `dv ≤ -8.998`, `du ≥ -8.72` → `w.re - w.im ≥ 0.25 > 0`
        have hi := hseg 9 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨9, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : -8720 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_hi : gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ) ≤ -8998 / 1000 := by linarith only [hb.2.2.2]
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 10 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hdv_hi]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, h2, hdu_lo, hdv_hi, heq]
      · -- 10: `du ≥ 0.02` → `w.re > 0`
        have hi := hseg 10 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨10, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 20 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 21 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
      · -- 11: `du ≥ 0.02` → `w.re > 0`
        have hi := hseg 11 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨11, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 20 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 21 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
      · -- 12: `du ≥ 0.022` → `w.re > 0`
        have hi := hseg 12 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨12, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 22 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 31 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 21 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
      · -- 13: `du ≥ 29.978` → `w.re > 0`
        have hi := hseg 13 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨13, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 29978 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 31 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 21 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
      · -- 14: `du ≥ 29.98` → `w.re > 0`
        have hi := hseg 14 (by omega) hs
        have hb := (inPort_module_simple hadm_pt (validCardSpec_inPort_hvBot hS hpt_mem)).1 ⟨14, by omega⟩ xq hi
        dsimp only [inPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_lo : 29980 / 1000 ≤ gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ) := by linarith only [hb.1]
        have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt.apex : ℝ)| ≤ 31 := abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hb.2.1]⟩
        have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt.apex : ℝ)| ≤ 70 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, hdu_lo, hre_hi]
    · -- Different input port `j' ≠ j`: separated by `≥ 199` in `x`!
      exfalso
      rw [hv1, hv2] at hi
      let pt' := S.inPorts[j']'hj'
      have hpt'_mem : pt' ∈ S.inPorts := List.getElem_mem hj'
      have ⟨_, _, hadm_pt'⟩ := hS.inPorts_props pt' hpt'_mem
      have hsep_x : (pt'.apex.re : ℝ) + 199 ≤ (pt.apex.re : ℝ) ∨ (pt.apex.re : ℝ) + 199 ≤ (pt'.apex.re : ℝ) := by
        have hp := List.pairwise_iff_getElem.mp hS.inPorts_sorted
        rcases lt_or_gt_of_ne hjj with hlt | hgt
        · left; exact_mod_cast hp j' j hj' hj hlt
        · right; exact_mod_cast hp j j' hj hj' hgt
      have hb := (inPort_module_simple hadm_pt' (validCardSpec_inPort_hvBot hS hpt'_mem)).1 ⟨sub, hsub⟩ xq hi
      have hu_r := inPortEdgeBoxZ_u_range ⟨sub, hsub⟩
      have hv_r := inPortEdgeBoxZ_v_range ⟨sub, hsub⟩
      have hdu_lo : (-8820 : ℝ) ≤ 1000 * (gCoordULin S.g xq - (gCoordU S.g pt'.apex : ℝ)) := by
        have : (-8820 : ℝ) ≤ ((inPortEdgeBoxZ ⟨sub, hsub⟩).1 : ℝ) := by exact_mod_cast hu_r.1
        linarith only [this, hb.1]
      have hdu_hi : 1000 * (gCoordULin S.g xq - (gCoordU S.g pt'.apex : ℝ)) ≤ 29980 := by
        have : ((inPortEdgeBoxZ ⟨sub, hsub⟩).2.1 : ℝ) ≤ 29980 := by exact_mod_cast hu_r.2
        linarith only [this, hb.2.1]
      have hdv_lo : (-20000 : ℝ) ≤ 1000 * (gCoordVLin S.g xq - (gCoordV S.g pt'.apex : ℝ)) := by
        have : (-20000 : ℝ) ≤ ((inPortEdgeBoxZ ⟨sub, hsub⟩).2.2.1 : ℝ) := by exact_mod_cast hv_r.1
        linarith only [this, hb.2.2.1]
      have hdv_hi : 1000 * (gCoordVLin S.g xq - (gCoordV S.g pt'.apex : ℝ)) ≤ 70100 := by
        have : ((inPortEdgeBoxZ ⟨sub, hsub⟩).2.2.2 : ℝ) ≤ 70100 := by exact_mod_cast hv_r.2
        linarith only [this, hb.2.2.2]
      have ⟨hx_a, _⟩ := xy_approx_of_gCoord_diff hS pt'.apex xq
      have hdu_abs : |gCoordULin S.g xq - (gCoordU S.g pt'.apex : ℝ)| ≤ 31 :=
        abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin S.g xq - (gCoordV S.g pt'.apex : ℝ)| ≤ 71 :=
        abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hdv_hi]⟩
      have hx' := abs_le.mp (le_trans hx_a (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
      rcases hsep_x with hlt | hgt
      · linarith only [hxq0_lo, hx'.2, hdu_hi, hlt]
      · linarith only [hxq0_hi, hx'.1, hdu_lo, hgt]
  · -- Non-inPort edge: `xq 1 ≥ 67.95`, contradicting `xq 1 ≤ -2.8`!
    exfalso
    have hv_non : ∀ m : ZMod (cardPolyM S + 3),
        ¬(b04 ≤ m.val ∧ m.val < b04 + 16 * S.inPorts.length ∧
          1 ≤ (m.val - b04) % 16 ∧ (m.val - b04) % 16 ≤ 14) →
        (vBot0 S.g : ℝ) ≤ gCoordVLin S.g (c2p (cardVertQ S m).toComplex) := by
      intro m hm
      have hm_lt : m.val < cardVertCount S := by have := m.val_lt; have := cardPolyM_add_three S; omega
      have hcardP : c2p (cardVertQ S m).toComplex = cardVertP S m.val := by
        unfold cardVertP; exact congrArg (fun z : ZMod (cardPolyM S + 3) => c2p (cardVertQ S z).toComplex)
          (ZMod.natCast_zmod_val m).symm
      by_cases hrc : m.val ≤ cardB0 S + cardB1 S
      · rw [hcardP]; linarith only [(cardVert_rightChain_bounds hS hrc).2.1]
      · by_cases htop : m.val < cardB0 S + cardB1 S + cardB2 S
        · rw [hcardP]
          have htb := cardVert_topChain_bounds hS (by omega) htop
          have h1 := vBot0_bounds hS; have h2 := vTopEv0_bounds hS
          have h3 := @vTopLast_sub_vTopEv_ge S hS 0 (by have := hS.M_ge; omega)
          simp only [mul_zero] at h3
          linarith only [htb.1, h1.2, h2.1, h3]
        · by_cases hlc : m.val ≤ b04 - 1
          · rw [hcardP]
            have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
            have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
            linarith only [(cardVert_leftChain_bounds (k := m.val) hS (by omega) (by dsimp [b04] at hlc; omega)).2.1]
          · have hge : b04 ≤ m.val := by
              have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
              dsimp [b04] at *; omega
            have hlt_b5 : m.val < b04 + 16 * S.inPorts.length := by
              unfold cardVertCount cardB5 at hm_lt; dsimp [b04]; omega
            have hsub_eq : (m.val - b04) % 16 = 0 ∨ (m.val - b04) % 16 = 15 := by
              have hlt16 := Nat.mod_lt (m.val - b04) (by omega : 0 < 16)
              by_contra hnot; push Not at hnot
              exact hm ⟨hge, hlt_b5, by omega, by omega⟩
            rw [← ZMod.natCast_zmod_val m, cardVertQ_b5 (by dsimp [b04] at hge; omega) (by unfold cardVertCount cardB5; dsimp [b04] at hlt_b5; omega)]
            have h1 : m.val - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S) = m.val - b04 := rfl
            rcases hsub_eq with h0 | h15
            · simp only [inPortVertQ, h1, h0, gCoordVLin_gPt hS.g_unit]; exact le_rfl
            · simp only [inPortVertQ, h1, h15, gCoordVLin_gPt hS.g_unit]; exact le_rfl
    have hm1 : ¬(b04 ≤ i.val ∧ i.val < b04 + 16 * S.inPorts.length ∧
        1 ≤ (i.val - b04) % 16 ∧ (i.val - b04) % 16 ≤ 14) := fun h => hin ⟨h.1, h.2.1, by omega⟩
    have hm2 : ¬(b04 ≤ (i + 1).val ∧ (i + 1).val < b04 + 16 * S.inPorts.length ∧
        1 ≤ ((i + 1).val - b04) % 16 ∧ ((i + 1).val - b04) % 16 ≤ 14) := by
      intro h
      have hi_ne_last : i.val + 1 < cardVertCount S := by
        by_contra hge
        have hlast : i.val + 1 = cardVertCount S := by have := i.val_lt; have := cardPolyM_add_three S; omega
        have h0 : (i + 1).val = 0 := by
          have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
          have h1 : i + 1 = ((cardPolyM S + 3 : ℕ) : ZMod (cardPolyM S + 3)) := by
            rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hlast, ← hm3]
          rw [h1, ZMod.natCast_self, ZMod.val_zero]
        have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
        dsimp [b04] at h; omega
      have hi1_val : (i + 1).val = i.val + 1 := by
        have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
        have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hi1_val] at h; exact hin ⟨by omega, by omega, by omega⟩
    have hgv_x : (vBot0 S.g : ℝ) ≤ gCoordVLin S.g xq :=
      le_trans (le_min (hv_non i hm1) (hv_non (i + 1) hm2)) (seg_lin_bounds (gCoordVLin S.g) hi).1
    have hx_abs : |xq 0| ≤ 3212 := abs_le.mpr ⟨by linarith only [hxq0_lo, hpt_re1], by linarith only [hxq0_hi, hpt_re2]⟩
    have hy_ge := y_ge_of_gCoordV_ge_vBot0' hS hx_abs hgv_x
    linarith only [hy_ge, hxq1_hi]

private lemma outPort_carrier_lower_desig_of_w {S : CardSpec} (hS : ValidCardSpec S)
    (hterm : S.isTerminal = false) {j : ℕ} (hj : j < S.outPorts.length) {xp : Plane}
    (hxp : xp ∈ (cardPolySimple S hS).polyRegion)
    (hre_lo : -9.1 ≤ (vportCoord (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) xp).re)
    (hre_hi : (vportCoord (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) xp).re < 0)
    (him_lo : -20.1 ≤ (vportCoord (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) xp).im)
    (him_hi : (vportCoord (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) xp).im < 0)
    (heq : (vportCoord (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) xp).re =
           (vportCoord (S.outPorts[j]'hj).apex.toComplex (VPort.unitFrame (S.outPorts[j]'hj).a) xp).im) :
    xp ∈ segment ℝ
      (c2p ((S.outPorts[j]'hj).apex + VPort.tunedVert VPort.protoOutLower (S.outPorts[j]'hj).a S.g ⟨4, by omega⟩).toComplex)
      (c2p ((S.outPorts[j]'hj).apex + VPort.tunedVert VPort.protoOutLower (S.outPorts[j]'hj).a S.g ⟨5, by omega⟩).toComplex) := by
  let pt := S.outPorts[j]'hj
  have hpt_mem : pt ∈ S.outPorts := List.getElem_mem hj
  have ⟨hre_pt, him_pt, hadm_pt⟩ := hS.outPorts_props pt hpt_mem
  have hu_norm : ‖VPort.unitFrame pt.a‖ = 1 := norm_unitFrame_eq_one hadm_pt.a_ne_zero
  -- First, `xp ∉ polyInt`:
  have hnot_in : xp ∉ (cardPolySimple S hS).polyInt := by
    intro hmem
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (cardPolySimple S hS).isOpen_polyInt xp hmem
    let ε : ℝ := min (r / 2) (1 / 100)
    have hε_pos : 0 < ε := lt_min (by linarith only [hr_pos]) (by norm_num)
    have hε_le : ε ≤ 1 / 100 := min_le_right _ _
    have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_pos])
    let q := c2p (p2c xp + VPort.unitFrame pt.a * ⟨ε, 0⟩)
    have hsh := vportCoord_shift_add (apex := pt.apex.toComplex) (z := ⟨ε, 0⟩) hu_norm xp
    have hq_dist : dist q xp = ε := by
      dsimp only [q]; rw [hsh.1, Complex.norm_def, Complex.normSq_apply]
      simp [Real.sqrt_mul_self (le_of_lt hε_pos)]
    have hq_in : q ∈ (cardPolySimple S hS).polyInt := hr_ball (by rw [Metric.mem_ball, hq_dist]; exact hε_lt)
    have hwre : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).re =
        (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp).re + ε := by
      dsimp only [q]; rw [hsh.2]; simp
    have hwim : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).im =
        (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp).im := by
      dsimp only [q]; rw [hsh.2]; simp
    have hq_sep : q ∈ vportOpenSep pt.apex.toComplex (VPort.unitFrame pt.a) := by
      apply vportOpenSep_mem_of_sep'
      · linarith only [hwre, hre_lo, hε_pos]
      · linarith only [hwre, hre_hi, hε_le]
      · linarith only [hwim, him_lo]
      · by_cases h11 : 11 ≤ |(vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) q).im|
        · rw [min_eq_right h11]; linarith only [hwre, hre_lo, hε_pos]
        · rw [min_eq_left (le_of_not_ge h11), abs_of_neg (by linarith only [hwim, him_hi])]
          linarith only [hwre, hwim, heq, hε_pos]
    exact Set.disjoint_left.mp (Schoenflies.disjoint_inside_outside (C := (cardPolySimple S hS).poly.carrier))
      hq_in (cardPoly_outPort_vportOpenSep_subset_outside hS hterm hj hq_sep)
  have hx_car : xp ∈ (cardPolySimple S hS).carrier := by
    have hu := hxp; rw [(cardPolySimple S hS).polyRegion_eq_union] at hu; exact hu.resolve_left hnot_in
  rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hx_car
  change ∃ i : ZMod (cardPolyM S + 3),
    xp ∈ segment ℝ (c2p (cardVertQ S i).toComplex) (c2p (cardVertQ S (i + 1)).toComplex) at hx_car
  rcases hx_car with ⟨i, hi⟩
  have hpt_re1 : (-2201 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hre_pt.1
  have hpt_re2 : (pt.apex.re : ℝ) ≤ -1799 := by exact_mod_cast hre_pt.2
  have hpt_im' := abs_le.mp him_pt
  have hpt_re_c : pt.apex.toComplex.re = (pt.apex.re : ℝ) := rfl
  have hpt_im_c : pt.apex.toComplex.im = (pt.apex.im : ℝ) := rfl
  have hrec : p2c xp - pt.apex.toComplex =
      VPort.unitFrame pt.a * vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp := by
    unfold vportCoord
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one, one_mul]
  have hu_close : ‖VPort.unitFrame pt.a - 1‖ ≤ 1 / 10 ^ 5 := by
    have h1 := norm_sub_one_le_abs_arg hu_norm
    have harg : |Complex.arg (VPort.unitFrame pt.a)| ≤ 1 / 10 ^ 6 := by
      have hpos := GaussianRat.norm_toComplex_pos hadm_pt.a_ne_zero
      have huf : VPort.unitFrame pt.a = ((‖pt.a.toComplex‖⁻¹ : ℝ) : ℂ) * pt.a.toComplex := by
        unfold VPort.unitFrame; rw [div_eq_inv_mul]; push_cast; ring
      rw [huf, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
      exact hadm_pt.arg_a_le
    linarith only [h1, harg]
  have hw_norm : ‖vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp‖ ≤ 30 := by
    have hsq : ‖vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp‖ ^ 2 ≤ 30 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hre_lo, hre_hi, him_lo, him_hi]
    nlinarith only [hsq, norm_nonneg (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp)]
  have herr_rec : ‖(p2c xp - pt.apex.toComplex) - vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp‖ ≤ 1 / 1000 := by
    rw [hrec, show VPort.unitFrame pt.a * vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp -
        vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp =
        (VPort.unitFrame pt.a - 1) * vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) xp by ring, norm_mul]
    nlinarith only [mul_le_mul hu_close hw_norm (norm_nonneg _) (by norm_num)]
  have herr_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_rec)
  have herr_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) herr_rec)
  simp only [Complex.sub_re, Complex.sub_im, p2c, hpt_re_c, hpt_im_c] at herr_re herr_im
  have hxp0_lo : (pt.apex.re : ℝ) - 9.2 ≤ xp 0 := by linarith only [herr_re.1, hre_lo]
  have hxp0_hi : xp 0 ≤ (pt.apex.re : ℝ) + 0.1 := by linarith only [herr_re.2, hre_hi]
  have hxp1_lo : (pt.apex.im : ℝ) - 20.2 ≤ xp 1 := by linarith only [herr_im.1, him_lo]
  let b01 := cardB0 S + cardB1 S
  by_cases hin_out : b01 + 2 ≤ i.val ∧ i.val < b01 + 2 + 16 * S.outPorts.length ∧
      (i.val - (b01 + 2)) % 16 < 15
  · rcases hin_out with ⟨hlo, hhi, hsub⟩
    let j' := (i.val - (b01 + 2)) / 16
    let sub := (i.val - (b01 + 2)) % 16
    have hj' : j' < S.outPorts.length := by dsimp [j']; omega
    have hi1_val : (i + 1).val = i.val + 1 := by
      have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
      have hlt : i.val + 1 < cardPolyM S + 3 := by unfold cardVertCount cardB2 at *; dsimp [b01] at *; omega
      have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt hlt]
    have hv1 : cardVertQ S i = outPortVertQ S.g (vTopLast S) (S.outPorts[j']'hj') ⟨sub, by omega⟩ := by
      have hcast : cardVertQ S i = cardVertQ S (i.val : ZMod (cardPolyM S + 3)) :=
        congrArg (cardVertQ S) (ZMod.natCast_zmod_val i).symm
      rw [hcast, cardVertQ_b2 (by dsimp [b01] at hlo; omega) (by unfold cardB2; dsimp [b01] at hhi; omega)]
      rw [dif_neg (by dsimp [b01] at hlo; omega), dif_neg (by dsimp [b01] at hlo; omega),
          dif_pos (by dsimp [b01] at hhi; omega)]
      rfl
    have hv2 : cardVertQ S (i + 1) = outPortVertQ S.g (vTopLast S) (S.outPorts[j']'hj') ⟨sub + 1, by omega⟩ := by
      have hcast : cardVertQ S (i + 1) = cardVertQ S ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
        rw [← hi1_val]; exact congrArg (cardVertQ S) (ZMod.natCast_zmod_val (i + 1)).symm
      rw [hcast, cardVertQ_b2 (by dsimp [b01] at hlo; omega) (by unfold cardB2; dsimp [b01] at hhi; omega)]
      rw [dif_neg (by dsimp [b01] at hlo; omega), dif_neg (by dsimp [b01] at hlo; omega),
          dif_pos (by dsimp [b01] at hhi; omega)]
      have hdiv : (i.val + 1 - (cardB0 S + cardB1 S) - 2) / 16 = j' := by dsimp [j', b01, sub] at *; omega
      have hmod : (i.val + 1 - (cardB0 S + cardB1 S) - 2) % 16 = sub + 1 := by dsimp [sub, b01] at *; omega
      simp only [hdiv, hmod]
    by_cases hjj : j' = j
    · subst hjj
      have hseg : ∀ (s : ℕ) (hs : s < 15), sub = s →
          xp ∈ segment ℝ (c2p (outPortVertQ S.g (vTopLast S) pt ⟨s, by omega⟩).toComplex)
                         (c2p (outPortVertQ S.g (vTopLast S) pt ⟨s + 1, by omega⟩).toComplex) := by
        intro s hs hse
        have hv1' : cardVertQ S i = outPortVertQ S.g (vTopLast S) pt ⟨s, by omega⟩ := by
          rw [hv1]; congr 1; exact Fin.ext hse
        have hv2' : cardVertQ S (i + 1) = outPortVertQ S.g (vTopLast S) pt ⟨s + 1, by omega⟩ := by
          rw [hv2]; congr 1; ext; dsimp; rw [hse]
        rw [hv1', hv2'] at hi; exact hi
      have hgc := vportCoord_gCoord_approx hadm_pt pt.apex xp
      have hsub_cases : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 ∨ sub = 6 ∨
          sub = 7 ∨ sub = 8 ∨ sub = 9 ∨ sub = 10 ∨ sub = 11 ∨ sub = 12 ∨ sub = 13 ∨ sub = 14 := by omega
      rcases hsub_cases with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
      · -- 0: `du ≤ -12.02` → `w.re < -9.1`
        have hi := hseg 0 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨0, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 23 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
      · -- 1: `(-12.02, -7.998) → protoOutLower 4`: `w.re = w.im` forces `protoOutLower 4`!
        have hi := hseg 1 (by omega) hs
        simp only [outPortVertQ] at hi
        have hsub_uR : gCoordU S.g pt.apex - 1202 / 100 = gCoordU S.g pt.apex + (-1202 / 100) := by ring
        have hvm8 : gCoordV S.g pt.apex - 7998 / 1000 = gCoordV S.g pt.apex + (-7998 / 1000) := by ring
        rw [hsub_uR, hvm8] at hi
        have h1 := vportCoord_gPt_approx hadm_pt pt.apex (-1202 / 100) (-7998 / 1000)
        push_cast at h1
        have h1' : |((vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).re) - (-1202 / 100)| ≤ 1 / 100 ∧
            |((vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).im) - (-7998 / 1000)| ≤ 1 / 100 :=
          ⟨le_trans h1.1 (by norm_num), le_trans h1.2 (by norm_num)⟩
        have hd1 : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).re -
            (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).im < -2 := by
          have ha := abs_le.mp h1'.1; have hb' := abs_le.mp h1'.2
          norm_num at ha hb'; linarith only [ha.2, hb'.1]
        have hd4 : (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).im = 0 := by
          have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by decide⟩ := by decide
          have hdn_sup : (VPort.protoOutLower.supports ⟨4, by decide⟩).n = (1, -1) := by decide
          have hdn_n : VPort.unitFrameNormal VPort.protoOutLower pt.a S.g ⟨4, by omega⟩ = ⟨1, -1⟩ := by
            unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
          have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
            unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
          have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoOutLower hadm_pt ⟨4, by omega⟩
          rw [hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
        rw [segment_eq_image] at hi
        rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hre_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).toComplex)).re =
            (1 - t) * (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
              (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).re +
            t * (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).re := by
          rw [← vportCoord_tunedVert]; simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
        have him_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).toComplex)).im =
            (1 - t) * (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
              (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).im +
            t * (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).im := by
          rw [← vportCoord_tunedVert]; simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring
        rw [hre_lin, him_lin] at heq
        have hprod : (1 - t) * ((vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).re -
            (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            (c2p (gPt S.g (gCoordU S.g pt.apex + -1202 / 100) (gCoordV S.g pt.apex + -7998 / 1000)).toComplex)).im) = 0 := by
          linear_combination heq - t * hd4
        have ht_eq : 1 - t = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith only [hd1])
        have ht1' : t = 1 := by linarith only [ht_eq]
        subst ht1'
        simp only [sub_self, zero_smul, zero_add, one_smul]
        exact left_mem_segment ℝ _ _
      · -- 2: lower designated facet!
        have hi := hseg 2 (by omega) hs
        dsimp only [outPortVertQ] at hi
        exact hi
      · -- 3: `protoOutLower 5 → protoOutLower 6`: `w.re = w.im` forces `protoOutLower 5`!
        have hi := hseg 3 (by omega) hs
        simp only [outPortVertQ] at hi
        have hp_k := VPort.tuned_vertex_perturbation VPort.protoOutLower hadm_pt ⟨6, by omega⟩
        have hre6 := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp_k)
        have him6 := le_trans (Complex.abs_im_le_norm _) (le_of_lt hp_k)
        simp only [Complex.sub_re, Complex.sub_im, VPort.intPairToComplex] at hre6 him6
        have hv6 : VPort.protoOutLower.verts ⟨6, by decide⟩ = (-23, -20) := by decide
        rw [hv6] at hre6 him6
        have hr6' := abs_le.mp hre6; have hi6' := abs_le.mp him6
        have hd6 : (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).im < -(1 / 10 : ℝ) := by
          rw [unitFrameVert_eq_tenth, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
          simp only [Int.cast_neg, Int.cast_ofNat] at hr6' hi6'; linarith only [hr6'.2, hi6'.1]
        have hd5 : (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).im = 0 := by
          have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by decide⟩ := by decide
          have hdn_sup : (VPort.protoOutLower.supports ⟨4, by decide⟩).n = (1, -1) := by decide
          have hdn_n : VPort.unitFrameNormal VPort.protoOutLower pt.a S.g ⟨4, by omega⟩ = ⟨1, -1⟩ := by
            unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
          have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
            unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
          have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoOutLower hadm_pt ⟨5, by omega⟩
          have hprev : VPort.prev7 ⟨5, by decide⟩ = ⟨4, by decide⟩ := by decide
          rw [hprev, hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
        rw [segment_eq_image] at hi
        rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hre_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).toComplex)).re =
            (1 - t) * (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).re +
            t * (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).re := by
          rw [← vportCoord_tunedVert, ← vportCoord_tunedVert]
          simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
        have him_lin : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a)
            ((1 - t) • c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).toComplex +
             t • c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).toComplex)).im =
            (1 - t) * (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).im +
            t * (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).im := by
          rw [← vportCoord_tunedVert, ← vportCoord_tunedVert]
          simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring
        rw [hre_lin, him_lin] at heq
        have hprod : t * ((VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).re -
            (VPort.unitFrameVert VPort.protoOutLower pt.a S.g ⟨6, by omega⟩).im) = 0 := by
          linear_combination heq - (1 - t) * hd5
        have ht0' : t = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith only [hd6])
        subst ht0'
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact right_mem_segment ℝ _ _
      · -- 4: `du ≤ -2.28`, `dv ≥ -2.002` → `w.re - w.im ≤ -0.25 < 0`
        have hi := hseg 4 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨4, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -2280 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_lo : -2002 / 1000 ≤ gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h1, h2, hdu_hi, hdv_lo, heq]
      · -- 5: `du ≤ -12.02` → `w.re < -9.1`
        have hi := hseg 5 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨5, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
      · -- 6: `dv ≥ 2.002` → `w.im > 0`
        have hi := hseg 6 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨6, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 2002 / 1000 ≤ gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 7: `dv ≥ 2.002` → `w.im > 0`
        have hi := hseg 7 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨7, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 2002 / 1000 ≤ gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 8: `dv ≥ 2.18` → `w.im > 0`
        have hi := hseg 8 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨8, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 2180 / 1000 ≤ gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 9: `dv ≥ 7.998` → `w.im > 0`
        have hi := hseg 9 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨9, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
        have hdv_lo : 7998 / 1000 ≤ gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ) := by linarith only [hb.2.2.1]
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
        have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
        linarith only [h2, hdv_lo, him_hi]
      · -- 10: `du ≤ -12.02` → `w.re < -9.1`
        have hi := hseg 10 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨10, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
      · -- 11: `du ≤ -12.02` → `w.re < -9.1`
        have hi := hseg 11 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨11, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
      · -- 12: `du ≤ -12.022` → `w.re < -9.1`
        have hi := hseg 12 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨12, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -12022 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 30 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
      · -- 13: `du ≤ -29.978` → `w.re < -9.1`
        have hi := hseg 13 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨13, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -29978 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 30 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
      · -- 14: `du ≤ -29.98` → `w.re < -9.1`
        have hi := hseg 14 (by omega) hs
        have hb := (outPort_module_simple hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem)).1 ⟨14, by omega⟩ xp hi
        dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
        have hdu_hi : gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ) ≤ -29980 / 1000 := by linarith only [hb.2.1]
        have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt.apex : ℝ)| ≤ 30 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt.apex : ℝ)| ≤ 23 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
        have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
        linarith only [h1, hdu_hi, hre_lo]
    · -- Different output port `j' ≠ j`: separated by `≥ 199` in `x`!
      exfalso
      rw [hv1, hv2] at hi
      let pt' := S.outPorts[j']'hj'
      have hpt'_mem : pt' ∈ S.outPorts := List.getElem_mem hj'
      have ⟨_, _, hadm_pt'⟩ := hS.outPorts_props pt' hpt'_mem
      have hsep_x : (pt'.apex.re : ℝ) + 199 ≤ (pt.apex.re : ℝ) ∨ (pt.apex.re : ℝ) + 199 ≤ (pt'.apex.re : ℝ) := by
        have hp := List.pairwise_iff_getElem.mp hS.outPorts_sorted
        rcases lt_or_gt_of_ne hjj with hlt | hgt
        · right; exact_mod_cast hp j' j hj' hj hlt
        · left; exact_mod_cast hp j j' hj hj' hgt
      have hb := (outPort_module_simple hadm_pt' (validCardSpec_outPort_hvTop hS hpt'_mem)).1 ⟨sub, hsub⟩ xp hi
      have hu_r := outPortEdgeBoxZ_u_range ⟨sub, hsub⟩
      have hv_r := outPortEdgeBoxZ_v_range ⟨sub, hsub⟩
      have hdu_lo : (-29980 : ℝ) ≤ 1000 * (gCoordULin S.g xp - (gCoordU S.g pt'.apex : ℝ)) := by
        have : (-29980 : ℝ) ≤ ((outPortEdgeBoxZ ⟨sub, hsub⟩).1 : ℝ) := by exact_mod_cast hu_r.1
        linarith only [this, hb.1]
      have hdu_hi : 1000 * (gCoordULin S.g xp - (gCoordU S.g pt'.apex : ℝ)) ≤ -2180 := by
        have : ((outPortEdgeBoxZ ⟨sub, hsub⟩).2.1 : ℝ) ≤ -2180 := by exact_mod_cast hu_r.2
        linarith only [this, hb.2.1]
      have hdv_lo : (-22100 : ℝ) ≤ 1000 * (gCoordVLin S.g xp - (gCoordV S.g pt'.apex : ℝ)) := by
        have : (-22100 : ℝ) ≤ ((outPortEdgeBoxZ ⟨sub, hsub⟩).2.2.1 : ℝ) := by exact_mod_cast hv_r.1
        linarith only [this, hb.2.2.1]
      have hdv_hi : 1000 * (gCoordVLin S.g xp - (gCoordV S.g pt'.apex : ℝ)) ≤ 18000 := by
        have : ((outPortEdgeBoxZ ⟨sub, hsub⟩).2.2.2 : ℝ) ≤ 18000 := by exact_mod_cast hv_r.2
        linarith only [this, hb.2.2.2]
      have ⟨hx_a, _⟩ := xy_approx_of_gCoord_diff hS pt'.apex xp
      have hdu_abs : |gCoordULin S.g xp - (gCoordU S.g pt'.apex : ℝ)| ≤ 30 :=
        abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin S.g xp - (gCoordV S.g pt'.apex : ℝ)| ≤ 23 :=
        abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hdv_hi]⟩
      have hx' := abs_le.mp (le_trans hx_a (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
      rcases hsep_x with hlt | hgt
      · linarith only [hxp0_lo, hx'.2, hdu_hi, hlt]
      · linarith only [hxp0_hi, hx'.1, hdu_lo, hgt]
  · -- Non-outPort edge: `xp 1 ≤ 8000 * S.M - 21.95`, contradicting `xp 1 ≥ pt.apex.im - 20.2`!
    exfalso
    have hv_non : ∀ m : ZMod (cardPolyM S + 3),
        ¬(b01 + 2 ≤ m.val ∧ m.val < b01 + 2 + 16 * S.outPorts.length ∧
          1 ≤ (m.val - (b01 + 2)) % 16 ∧ (m.val - (b01 + 2)) % 16 ≤ 14) →
        gCoordVLin S.g (c2p (cardVertQ S m).toComplex) ≤ (vTopLast S : ℝ) := by
      intro m hm
      have hm_lt : m.val < cardVertCount S := by have := m.val_lt; have := cardPolyM_add_three S; omega
      have hcardP : c2p (cardVertQ S m).toComplex = cardVertP S m.val := by
        unfold cardVertP; exact congrArg (fun z : ZMod (cardPolyM S + 3) => c2p (cardVertQ S z).toComplex)
          (ZMod.natCast_zmod_val m).symm
      by_cases hrc : m.val ≤ b01
      · rw [hcardP]; linarith only [(cardVert_rightChain_bounds hS hrc).2.2.1]
      · by_cases htop : m.val < b01 + cardB2 S
        · rw [← ZMod.natCast_zmod_val m, cardVertQ_b2 (by dsimp [b01] at hrc; omega) (by dsimp [b01] at htop; omega)]
          dsimp only
          split_ifs with ha hb hpo hc
          · rw [gCoordVLin_gPt hS.g_unit]; push_cast; linarith only []
          · rw [gCoordVLin_gPt hS.g_unit]
          · have hsub_eq : (m.val - (b01 + 2)) % 16 = 0 ∨ (m.val - (b01 + 2)) % 16 = 15 := by
              have hlt16 := Nat.mod_lt (m.val - (b01 + 2)) (by omega : 0 < 16)
              by_contra hnot; push Not at hnot
              exact hm ⟨by dsimp [b01] at *; omega, by dsimp [b01] at *; omega, by omega, by omega⟩
            have h1 : m.val - (cardB0 S + cardB1 S) - 2 = m.val - (b01 + 2) := by dsimp [b01]; omega
            rcases hsub_eq with h0 | h15
            · simp only [outPortVertQ, h1, h0, gCoordVLin_gPt hS.g_unit]; exact le_rfl
            · simp only [outPortVertQ, h1, h15, gCoordVLin_gPt hS.g_unit]; exact le_rfl
          · rw [gCoordVLin_gPt hS.g_unit]
          · rw [gCoordVLin_gPt hS.g_unit]; push_cast; linarith only []
        · by_cases hlc : m.val ≤ b01 + cardB2 S + cardB3 S + cardB4 S - 1
          · rw [hcardP]
            have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
            have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
            linarith only [(cardVert_leftChain_bounds (k := m.val) hS (by dsimp [b01] at htop; omega) (by dsimp [b01] at hlc; omega)).2.2.1]
          · rw [hcardP]
            have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
            have hbot := (cardVert_botChain_bounds hS (Or.inr ⟨by dsimp [b01] at hlc; omega, hm_lt⟩)).1
            have h1 := vBot0_bounds hS; have h2 := vTopEv0_bounds hS
            have h3 := @vTopLast_sub_vTopEv_ge S hS 0 (by have := hS.M_ge; omega)
            simp only [mul_zero] at h3
            linarith only [hbot, h1.2, h2.1, h3]
    have hm1 : ¬(b01 + 2 ≤ i.val ∧ i.val < b01 + 2 + 16 * S.outPorts.length ∧
        1 ≤ (i.val - (b01 + 2)) % 16 ∧ (i.val - (b01 + 2)) % 16 ≤ 14) := fun h => hin_out ⟨h.1, h.2.1, by omega⟩
    have hm2 : ¬(b01 + 2 ≤ (i + 1).val ∧ (i + 1).val < b01 + 2 + 16 * S.outPorts.length ∧
        1 ≤ ((i + 1).val - (b01 + 2)) % 16 ∧ ((i + 1).val - (b01 + 2)) % 16 ≤ 14) := by
      intro h
      have hi_ne_last : i.val + 1 < cardVertCount S := by
        by_contra hge
        have hlast : i.val + 1 = cardVertCount S := by have := i.val_lt; have := cardPolyM_add_three S; omega
        have h0 : (i + 1).val = 0 := by
          have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
          have h1 : i + 1 = ((cardPolyM S + 3 : ℕ) : ZMod (cardPolyM S + 3)) := by
            rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hlast, ← hm3]
          rw [h1, ZMod.natCast_self, ZMod.val_zero]
        omega
      have hi1_val : (i + 1).val = i.val + 1 := by
        have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
        have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hi1_val] at h; exact hin_out ⟨by omega, by omega, by omega⟩
    have hgv_x : gCoordVLin S.g xp ≤ (vTopLast S : ℝ) :=
      le_trans (seg_lin_bounds (gCoordVLin S.g) hi).2 (max_le (hv_non i hm1) (hv_non (i + 1) hm2))
    have hx_abs : |xp 0| ≤ 3212 := abs_le.mpr ⟨by linarith only [hxp0_lo, hpt_re1], by linarith only [hxp0_hi, hpt_re2]⟩
    have hy_hi := y_le_of_gCoordV_le_vTopLast hS hterm hx_abs hgv_x
    have him_a := (abs_le.mp him_pt).1
    linarith only [hy_hi, hxp1_lo, him_a]

private lemma frameChamberVertsQ_eq_rootOutPort' (W : PairedReturnWord) (sub : Fin 16) :
    frameChamberVertsQ W ⟨4 + sub.1, by omega⟩ =
      outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ sub := by
  rcases sub with ⟨sv, hsv⟩
  interval_cases sv
  all_goals
    try rfl
    try (simp only [frameChamberVertsQ, frameChamberList, outPortVertQ, gCoordU, gCoordV, gPt,
      VPort.qdot, rootApexQ, rootOutDnVertQ, rootOutUpVertQ, List.getElem_cons_succ, List.getElem_cons_zero]
         ext <;> norm_num)

private lemma frameChamber_carrier_lower_desig_of_w (W : PairedReturnWord)
    (k : Fin 21) {xp : Plane}
    (hx0_lo : -2010 < xp 0) (hx0_hi : xp 0 < -1999)
    (hx1_lo : -20.5 < xp 1) (hx1_hi : xp 1 < 1)
    (hre_lo : -9.1 ≤ (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re)
    (hre_hi : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re < 0)
    (him_lo : -20.1 ≤ (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im)
    (him_hi : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im < 0)
    (heq : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re =
           (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im)
    (hi : xp ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex)
                         (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex)) :
    xp ∈ segment ℝ
      (c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).toComplex)
      (c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).toComplex) := by
  have hadm := admissible_root W
  have hHtop : (32021 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
    have h2 : (2 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * W.n + 2)
    have hH : (16000 : ℝ) ≤ (heightNat W : ℝ) := by
      have hP1 : (1 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * W.n + 2)
      have heq_H : (heightNat W : ℝ) = 10 ^ 8 * (10 ^ 7 * ((2 * W.n + 2 : ℕ) : ℝ)) := by
        unfold heightNat; push_cast; ring
      nlinarith only [hP1, heq_H]
    nlinarith only [h2, hH]
  by_cases hport : 4 ≤ k.1 ∧ k.1 < 19
  · let sub : ℕ := k.1 - 4
    have hsub : sub < 15 := by dsimp [sub]; omega
    have hv1 : frameChamberVertsQ W ⟨k.1, by omega⟩ =
        outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨sub, by omega⟩ := by
      have h1 := frameChamberVertsQ_eq_rootOutPort' W ⟨sub, by omega⟩
      convert h1 using 2; ext; dsimp [sub]; omega
    have hv2 : frameChamberVertsQ W ⟨k.1 + 1, by omega⟩ =
        outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨sub + 1, by omega⟩ := by
      have h2 := frameChamberVertsQ_eq_rootOutPort' W ⟨sub + 1, by omega⟩
      convert h2 using 2; ext; dsimp [sub]; omega
    have hseg : ∀ (s : ℕ) (hs : s < 15), sub = s →
        xp ∈ segment ℝ (c2p (outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨s, by omega⟩).toComplex)
                       (c2p (outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨s + 1, by omega⟩).toComplex) := by
      intro s hs hse
      have hv1' : frameChamberVertsQ W ⟨k.1, by omega⟩ =
          outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨s, by omega⟩ := by
        rw [hv1]; congr 1; exact Fin.ext hse
      have hv2' : frameChamberVertsQ W ⟨k.1 + 1, by omega⟩ =
          outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨s + 1, by omega⟩ := by
        rw [hv2]; congr 1; ext; dsimp; rw [hse]
      rw [hv1', hv2'] at hi; exact hi
    have hmid_eq : ∀ (s : ℕ) (hs : s < 16), 1 ≤ s → s ≤ 14 →
        outPortVertQ 1 (-21) ⟨rootApexQ, tagRotQ W 1⟩ ⟨s, hs⟩ =
          outPortVertQ 1 (-22) ⟨rootApexQ, tagRotQ W 1⟩ ⟨s, hs⟩ := by
      intro s hs h1 h2; interval_cases s <;> rfl
    let pt0 : CardPortSpec := ⟨rootApexQ, tagRotQ W 1⟩
    have hvTop_root : (-22100 : ℝ) ≤ 1000 * (((-22 : ℚ) : ℝ) - (gCoordV 1 pt0.apex : ℝ)) ∧
        1000 * (((-22 : ℚ) : ℝ) - (gCoordV 1 pt0.apex : ℝ)) ≤ -21900 := by
      dsimp [pt0]; unfold gCoordV VPort.qdot rootApexQ; norm_num
    have hgc := vportCoord_gCoord_approx hadm rootApexQ xp
    have hsub_cases : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 ∨ sub = 6 ∨
        sub = 7 ∨ sub = 8 ∨ sub = 9 ∨ sub = 10 ∨ sub = 11 ∨ sub = 12 ∨ sub = 13 ∨ sub = 14 := by omega
    rcases hsub_cases with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    · -- 0: `(uR, -21) → (uR, -7.998)`: `w.re ≤ -12 < -9.1`
      exfalso
      have hi := hseg 0 (by omega) hs
      have h1 := vportCoord_gPt_approx hadm rootApexQ (-1202 / 100) (-21)
      have h2 := vportCoord_gPt_approx hadm rootApexQ (-1202 / 100) (-7998 / 1000)
      have h1' := (abs_le.mp (le_trans h1.1 (by norm_num : (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100))).2
      have h2' := (abs_le.mp (le_trans h2.1 (by norm_num : (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100))).2
      simp only [outPortVertQ] at hi
      have hsub_uR : gCoordU 1 rootApexQ - 1202 / 100 = gCoordU 1 rootApexQ + (-1202 / 100) := by ring
      have hv21 : (-21 : ℚ) = gCoordV 1 rootApexQ + (-21) := by unfold gCoordV VPort.qdot rootApexQ; norm_num
      have hvm8 : gCoordV 1 rootApexQ - 7998 / 1000 = gCoordV 1 rootApexQ + (-7998 / 1000) := by ring
      rw [hsub_uR, hv21, hvm8] at hi
      obtain ⟨t, ht0, ht1, hre, _⟩ := vportCoord_mem_segment (apex := rootApexQ.toComplex) (u := VPort.unitFrame (tagRotQ W 1)) hi
      norm_num at h1' h2'; nlinarith only [ht0, ht1, hre, h1', h2', hre_lo]
    · -- 1: `(-12.02, -7.998) → protoOutLower 4`
      have hi := hseg 1 (by omega) hs
      rw [hmid_eq 1 (by omega) (by omega) (by omega), hmid_eq 2 (by omega) (by omega) (by omega)] at hi
      simp only [outPortVertQ] at hi
      have hsub_uR : gCoordU 1 rootApexQ - 1202 / 100 = gCoordU 1 rootApexQ + (-1202 / 100) := by ring
      have hvm8 : gCoordV 1 rootApexQ - 7998 / 1000 = gCoordV 1 rootApexQ + (-7998 / 1000) := by ring
      rw [hsub_uR, hvm8] at hi
      have h1 := vportCoord_gPt_approx hadm rootApexQ (-1202 / 100) (-7998 / 1000)
      push_cast at h1
      have h1' : |((vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).re) - (-1202 / 100)| ≤ 1 / 100 ∧
          |((vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).im) - (-7998 / 1000)| ≤ 1 / 100 :=
        ⟨le_trans h1.1 (by norm_num), le_trans h1.2 (by norm_num)⟩
      have hd1 : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).re -
          (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).im < -2 := by
        have ha := abs_le.mp h1'.1; have hb' := abs_le.mp h1'.2
        norm_num at ha hb'; linarith only [ha.2, hb'.1]
      have hd4 : (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).re -
          (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).im = 0 := by
        have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by decide⟩ := by decide
        have hdn_sup : (VPort.protoOutLower.supports ⟨4, by decide⟩).n = (1, -1) := by decide
        have hdn_n : VPort.unitFrameNormal VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩ = ⟨1, -1⟩ := by
          unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
        have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
          unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
        have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoOutLower hadm ⟨4, by omega⟩
        rw [hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
      rw [segment_eq_image] at hi
      rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hre_lin : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          ((1 - t) • c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex +
           t • c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).toComplex)).re =
          (1 - t) * (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
            (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).re +
          t * (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).re := by
        rw [← vportCoord_tunedVert]; simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
      have him_lin : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          ((1 - t) • c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex +
           t • c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).toComplex)).im =
          (1 - t) * (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
            (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).im +
          t * (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).im := by
        rw [← vportCoord_tunedVert]; simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring
      rw [hre_lin, him_lin] at heq
      have hprod : (1 - t) * ((vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).re -
          (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          (c2p (gPt 1 (gCoordU 1 rootApexQ + -1202 / 100) (gCoordV 1 rootApexQ + -7998 / 1000)).toComplex)).im) = 0 := by
        linear_combination heq - t * hd4
      have ht_eq : 1 - t = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith only [hd1])
      have ht1' : t = 1 := by linarith only [ht_eq]
      subst ht1'; simp only [sub_self, zero_smul, zero_add, one_smul]; exact left_mem_segment ℝ _ _
    · -- 2: lower designated facet!
      have hi := hseg 2 (by omega) hs
      rw [hmid_eq 2 (by omega) (by omega) (by omega), hmid_eq 3 (by omega) (by omega) (by omega)] at hi
      dsimp only [outPortVertQ] at hi
      exact hi
    · -- 3: `protoOutLower 5 → protoOutLower 6`
      have hi := hseg 3 (by omega) hs
      rw [hmid_eq 3 (by omega) (by omega) (by omega), hmid_eq 4 (by omega) (by omega) (by omega)] at hi
      simp only [outPortVertQ] at hi
      have hp_k := VPort.tuned_vertex_perturbation VPort.protoOutLower hadm ⟨6, by omega⟩
      have hre6 := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp_k)
      have him6 := le_trans (Complex.abs_im_le_norm _) (le_of_lt hp_k)
      simp only [Complex.sub_re, Complex.sub_im, VPort.intPairToComplex] at hre6 him6
      have hv6 : VPort.protoOutLower.verts ⟨6, by decide⟩ = (-23, -20) := by decide
      rw [hv6] at hre6 him6
      have hr6' := abs_le.mp hre6; have hi6' := abs_le.mp him6
      have hd6 : (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).re -
          (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).im < -(1 / 10 : ℝ) := by
        rw [unitFrameVert_eq_tenth, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
        simp only [Int.cast_neg, Int.cast_ofNat] at hr6' hi6'; linarith only [hr6'.2, hi6'.1]
      have hd5 : (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).re -
          (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).im = 0 := by
        have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by decide⟩ := by decide
        have hdn_sup : (VPort.protoOutLower.supports ⟨4, by decide⟩).n = (1, -1) := by decide
        have hdn_n : VPort.unitFrameNormal VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩ = ⟨1, -1⟩ := by
          unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
        have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
          unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
        have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoOutLower hadm ⟨5, by omega⟩
        have hprev : VPort.prev7 ⟨5, by decide⟩ = ⟨4, by decide⟩ := by decide
        rw [hprev, hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
      rw [segment_eq_image] at hi
      rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hre_lin : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          ((1 - t) • c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).toComplex +
           t • c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).toComplex)).re =
          (1 - t) * (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).re +
          t * (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).re := by
        rw [← vportCoord_tunedVert, ← vportCoord_tunedVert]
        simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
      have him_lin : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1))
          ((1 - t) • c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).toComplex +
           t • c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).toComplex)).im =
          (1 - t) * (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).im +
          t * (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).im := by
        rw [← vportCoord_tunedVert, ← vportCoord_tunedVert]
        simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring
      rw [hre_lin, him_lin] at heq
      have hprod : t * ((VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).re -
          (VPort.unitFrameVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).im) = 0 := by
        linear_combination heq - (1 - t) * hd5
      have ht0' : t = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith only [hd6])
      subst ht0'; simp only [sub_zero, one_smul, zero_smul, add_zero]; exact right_mem_segment ℝ _ _
    · -- 4:
      exfalso
      have hi := hseg 4 (by omega) hs
      rw [hmid_eq 4 (by omega) (by omega) (by omega), hmid_eq 5 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨4, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_hi : gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ) ≤ -2280 / 1000 := by linarith only [hb.2.1]
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
      have hdv_lo : -2002 / 1000 ≤ gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ) := by linarith only [hb.2.2.1]
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
      have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
      have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
      linarith only [h1, h2, hdu_hi, hdv_lo, heq]
    · -- 5:
      exfalso
      have hi := hseg 5 (by omega) hs
      rw [hmid_eq 5 (by omega) (by omega) (by omega), hmid_eq 6 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨5, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_hi : gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
      have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
      linarith only [h1, hdu_hi, hre_lo]
    · -- 6:
      exfalso
      have hi := hseg 6 (by omega) hs
      rw [hmid_eq 6 (by omega) (by omega) (by omega), hmid_eq 7 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨6, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
      have hdv_lo : 2002 / 1000 ≤ gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ) := by linarith only [hb.2.2.1]
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
      have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
      linarith only [h2, hdv_lo, him_hi]
    · -- 7:
      exfalso
      have hi := hseg 7 (by omega) hs
      rw [hmid_eq 7 (by omega) (by omega) (by omega), hmid_eq 8 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨7, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
      have hdv_lo : 2002 / 1000 ≤ gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ) := by linarith only [hb.2.2.1]
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
      have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
      linarith only [h2, hdv_lo, him_hi]
    · -- 8:
      exfalso
      have hi := hseg 8 (by omega) hs
      rw [hmid_eq 8 (by omega) (by omega) (by omega), hmid_eq 9 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨8, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
      have hdv_lo : 2180 / 1000 ≤ gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ) := by linarith only [hb.2.2.1]
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
      have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
      linarith only [h2, hdv_lo, him_hi]
    · -- 9:
      exfalso
      have hi := hseg 9 (by omega) hs
      rw [hmid_eq 9 (by omega) (by omega) (by omega), hmid_eq 10 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨9, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2.1]⟩
      have hdv_lo : 7998 / 1000 ≤ gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ) := by linarith only [hb.2.2.1]
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hb.2.2.2]⟩
      have h2 := (abs_le.mp (le_trans hgc.2 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).1
      linarith only [h2, hdv_lo, him_hi]
    · -- 10:
      exfalso
      have hi := hseg 10 (by omega) hs
      rw [hmid_eq 10 (by omega) (by omega) (by omega), hmid_eq 11 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨10, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_hi : gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
      have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
      linarith only [h1, hdu_hi, hre_lo]
    · -- 11:
      exfalso
      have hi := hseg 11 (by omega) hs
      rw [hmid_eq 11 (by omega) (by omega) (by omega), hmid_eq 12 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨11, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_hi : gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ) ≤ -12020 / 1000 := by linarith only [hb.2.1]
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
      have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
      linarith only [h1, hdu_hi, hre_lo]
    · -- 12:
      exfalso
      have hi := hseg 12 (by omega) hs
      rw [hmid_eq 12 (by omega) (by omega) (by omega), hmid_eq 13 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨12, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_hi : gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ) ≤ -12022 / 1000 := by linarith only [hb.2.1]
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 30 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
      have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
      linarith only [h1, hdu_hi, hre_lo]
    · -- 13:
      exfalso
      have hi := hseg 13 (by omega) hs
      rw [hmid_eq 13 (by omega) (by omega) (by omega), hmid_eq 14 (by omega) (by omega) (by omega)] at hi
      have hb := (outPort_module_simple hadm hvTop_root).1 ⟨13, by omega⟩ xp hi
      dsimp only [outPortEdgeBoxZ] at hb; norm_num at hb
      have hdu_hi : gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ) ≤ -29978 / 1000 := by linarith only [hb.2.1]
      have hdu_abs : |gCoordULin 1 xp - (gCoordU 1 rootApexQ : ℝ)| ≤ 30 := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hdu_hi]⟩
      have hdv_abs : |gCoordVLin 1 xp - (gCoordV 1 rootApexQ : ℝ)| ≤ 18 := abs_le.mpr ⟨by linarith only [hb.2.2.1], by linarith only [hb.2.2.2]⟩
      have h1 := (abs_le.mp (le_trans hgc.1 (show (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 1000 by linarith only [hdu_abs, hdv_abs]))).2
      linarith only [h1, hdu_hi, hre_lo]
    · -- 14: `(uL, 17.978) → (uL, -21)`: `w.re ≤ -29.9`
      exfalso
      have hi := hseg 14 (by omega) hs
      have h1 := vportCoord_gPt_approx hadm rootApexQ (-2998 / 100) (17978 / 1000)
      have h2 := vportCoord_gPt_approx hadm rootApexQ (-2998 / 100) (-21)
      have h1' := (abs_le.mp (le_trans h1.1 (by norm_num : (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100))).2
      have h2' := (abs_le.mp (le_trans h2.1 (by norm_num : (3 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100))).2
      simp only [outPortVertQ] at hi
      have hsub_uL : gCoordU 1 rootApexQ - 2998 / 100 = gCoordU 1 rootApexQ + (-2998 / 100) := by ring
      have hv21 : (-21 : ℚ) = gCoordV 1 rootApexQ + (-21) := by unfold gCoordV VPort.qdot rootApexQ; norm_num
      rw [hsub_uL, hv21] at hi
      obtain ⟨t, ht0, ht1, hre, _⟩ := vportCoord_mem_segment (apex := rootApexQ.toComplex) (u := VPort.unitFrame (tagRotQ W 1)) hi
      norm_num at h1' h2'; nlinarith only [ht0, ht1, hre, h1', h2', hre_lo]
  · exfalso
    rw [segment_eq_image] at hi; rcases hi with ⟨t, ⟨ht0, ht1⟩, htx⟩
    rcases k with ⟨kv, hkv⟩
    have hk_cases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 19 ∨ kv = 20 := by dsimp at hport; omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hx_eq : xp 0 = -3210 := by
        rw [← htx]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : (c2p (frameChamberVertsQ W ⟨0, by omega⟩).toComplex) 0 = -3210 := by change ((-3210 : ℚ) : ℝ) = -3210; norm_num
        have h1 : (c2p (frameChamberVertsQ W ⟨1, by omega⟩).toComplex) 0 = -3210 := by change ((-3210 : ℚ) : ℝ) = -3210; norm_num
        rw [h0, h1]; ring
      linarith only [hx_eq, hx0_lo]
    · have hy_eq : xp 1 = ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
        rw [← htx]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : (c2p (frameChamberVertsQ W ⟨1, by omega⟩).toComplex) 1 =
            ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
          change ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = _; push_cast; ring
        have h1 : (c2p (frameChamberVertsQ W ⟨2, by omega⟩).toComplex) 1 =
            ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
          change ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = _; push_cast; ring
        rw [h0, h1]; ring
      linarith only [hy_eq, hHtop, hx1_hi]
    · have hx_eq : xp 0 = 3210 := by
        rw [← htx]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : (c2p (frameChamberVertsQ W ⟨2, by omega⟩).toComplex) 0 = 3210 := by change ((3210 : ℚ) : ℝ) = 3210; norm_num
        have h1 : (c2p (frameChamberVertsQ W ⟨3, by omega⟩).toComplex) 0 = 3210 := by change ((3210 : ℚ) : ℝ) = 3210; norm_num
        rw [h0, h1]; ring
      linarith only [hx_eq, hx0_hi]
    · have hy_eq : xp 1 = -21 := by
        rw [← htx]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : (c2p (frameChamberVertsQ W ⟨3, by omega⟩).toComplex) 1 = -21 := by change ((-21 : ℚ) : ℝ) = -21; norm_num
        have h1 : (c2p (frameChamberVertsQ W ⟨4, by omega⟩).toComplex) 1 = -21 := by change ((-21 : ℚ) : ℝ) = -21; norm_num
        rw [h0, h1]; ring
      linarith only [hy_eq, hx1_lo]
    · have hy_eq : xp 1 = -21 := by
        rw [← htx]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : (c2p (frameChamberVertsQ W ⟨19, by omega⟩).toComplex) 1 = -21 := by change ((-21 : ℚ) : ℝ) = -21; norm_num
        have h1 : (c2p (frameChamberVertsQ W ⟨20, by omega⟩).toComplex) 1 = -21 := by change ((-21 : ℚ) : ℝ) = -21; norm_num
        rw [h0, h1]; ring
      linarith only [hy_eq, hx1_lo]
    · have hx_eq : xp 0 = -3210 := by
        rw [← htx]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : (c2p (frameChamberVertsQ W ⟨20, by omega⟩).toComplex) 0 = -3210 := by change ((-3210 : ℚ) : ℝ) = -3210; norm_num
        have h1 : (c2p (frameChamberVertsQ W ⟨21, by omega⟩).toComplex) 0 = -3210 := by change ((-3210 : ℚ) : ℝ) = -3210; norm_num
        rw [h0, h1]; ring
      linarith only [hx_eq, hx0_lo]

private lemma frame_carrier_lower_desig_of_w (W : PairedReturnWord) (hW : PairedDataSetting W)
    {xp : Plane} (hxp : xp ∈ (framePoly W hW).toSimplePolygon.polyRegion)
    (hre_lo : -9.1 ≤ (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re)
    (hre_hi : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re < 0)
    (him_lo : -20.1 ≤ (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im)
    (him_hi : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im < 0)
    (heq : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re =
           (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im) :
    xp ∈ segment ℝ
      (c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).toComplex)
      (c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).toComplex) := by
  have hadm := admissible_root W
  have hu_norm : ‖VPort.unitFrame (tagRotQ W 1)‖ = 1 := norm_unitFrame_eq_one hadm.a_ne_zero
  -- First, `xp ∉ polyInt`:
  have hnot_in : xp ∉ (framePoly W hW).toSimplePolygon.polyInt := by
    intro hmem
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (framePoly W hW).toSimplePolygon.isOpen_polyInt xp hmem
    let ε : ℝ := min (r / 2) (1 / 100)
    have hε_pos : 0 < ε := lt_min (by linarith only [hr_pos]) (by norm_num)
    have hε_le : ε ≤ 1 / 100 := min_le_right _ _
    have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_pos])
    let q := c2p (p2c xp + VPort.unitFrame (tagRotQ W 1) * ⟨ε, 0⟩)
    have hsh := vportCoord_shift_add (apex := rootApexQ.toComplex) (z := ⟨ε, 0⟩) hu_norm xp
    have hq_dist : dist q xp = ε := by
      dsimp only [q]; rw [hsh.1, Complex.norm_def, Complex.normSq_apply]
      simp [Real.sqrt_mul_self (le_of_lt hε_pos)]
    have hq_in : q ∈ (framePoly W hW).toSimplePolygon.polyInt :=
      hr_ball (by rw [Metric.mem_ball, hq_dist]; exact hε_lt)
    have hwre : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) q).re =
        (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).re + ε := by
      dsimp only [q]; rw [hsh.2]; simp
    have hwim : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) q).im =
        (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp).im := by
      dsimp only [q]; rw [hsh.2]; simp
    have hq_sep : q ∈ frameRootOpenSep rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) := by
      apply frameRootOpenSep_mem_of_sep
      · linarith only [hwre, hre_lo, hε_pos]
      · linarith only [hwre, hre_hi, hε_le]
      · linarith only [hwim, him_lo]
      · linarith only [hwim, him_hi]
      · by_cases h11 : 11 ≤ |(vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) q).im|
        · rw [min_eq_right h11]; linarith only [hwre, hre_lo, hε_pos]
        · rw [min_eq_left (le_of_not_ge h11), abs_of_neg (by linarith only [hwim, him_hi])]
          linarith only [hwre, hwim, heq, hε_pos]
    exact Set.disjoint_left.mp (Schoenflies.disjoint_inside_outside (C := (framePoly W hW).poly.carrier))
      hq_in (framePoly_rootPort_vportOpenSep_subset_outside W hW hq_sep)
  have hx_car : xp ∈ (framePoly W hW).toSimplePolygon.carrier := by
    have hu := hxp; rw [(framePoly W hW).toSimplePolygon.polyRegion_eq_union] at hu; exact hu.resolve_left hnot_in
  -- Bound `xp` from `w`:
  have hrec : p2c xp - rootApexQ.toComplex =
      VPort.unitFrame (tagRotQ W 1) * vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp := by
    unfold vportCoord
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one, one_mul]
  have hu_close : ‖VPort.unitFrame (tagRotQ W 1) - 1‖ ≤ 1 / 10 ^ 5 := by
    have h1 := norm_sub_one_le_abs_arg hu_norm
    have harg : |Complex.arg (VPort.unitFrame (tagRotQ W 1))| ≤ 1 / 10 ^ 6 := by
      have hpos := GaussianRat.norm_toComplex_pos hadm.a_ne_zero
      have huf : VPort.unitFrame (tagRotQ W 1) = ((‖(tagRotQ W 1).toComplex‖⁻¹ : ℝ) : ℂ) * (tagRotQ W 1).toComplex := by
        unfold VPort.unitFrame; rw [div_eq_inv_mul]; push_cast; ring
      rw [huf, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
      exact hadm.arg_a_le
    linarith only [h1, harg]
  have hw_norm : ‖vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp‖ ≤ 30 := by
    have hsq : ‖vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp‖ ^ 2 ≤ 30 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith only [hre_lo, hre_hi, him_lo, him_hi]
    nlinarith only [hsq, norm_nonneg (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp)]
  have herr_rec : ‖(p2c xp - rootApexQ.toComplex) - vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp‖ ≤ 1 / 1000 := by
    rw [hrec, show VPort.unitFrame (tagRotQ W 1) * vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp -
        vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp =
        (VPort.unitFrame (tagRotQ W 1) - 1) * vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xp by ring, norm_mul]
    nlinarith only [mul_le_mul hu_close hw_norm (norm_nonneg _) (by norm_num)]
  have herr_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_rec)
  have herr_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) herr_rec)
  have hrx : rootApexQ.toComplex.re = -2000 := by unfold rootApexQ; change ((-2000 : ℚ) : ℝ) = -2000; norm_num
  have hry : rootApexQ.toComplex.im = 0 := by unfold rootApexQ; change ((0 : ℚ) : ℝ) = 0; norm_num
  simp only [Complex.sub_re, Complex.sub_im, p2c, hrx, hry, sub_zero] at herr_re herr_im
  have hx0_lo : -2010 < xp 0 := by linarith only [herr_re.1, hre_lo]
  have hx0_hi : xp 0 < -1999 := by linarith only [herr_re.2, hre_hi]
  have hx1_lo : -20.5 < xp 1 := by linarith only [herr_im.1, him_lo]
  have hx1_hi : xp 1 < 1 := by linarith only [herr_im.2, him_hi]
  let R := gearRadiusNat W
  let K := gearQuarterCount (gearRadiusNat W)
  have hK_eq : K = gearQuarterCount (gearRadiusNat W) := rfl
  have hM_eq : framePolyM W = 4 * K + 20 := rfl
  have hR1 : 1 ≤ R := gearRadiusNat_ge_one W
  have hKpos : 0 < K := gearQuarterCount_pos hR1
  have hHtop : (32021 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
    have h2 : (2 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * W.n + 2)
    have hH : (16000 : ℝ) ≤ (heightNat W : ℝ) := by
      have hP1 : (1 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * W.n + 2)
      have heq : (heightNat W : ℝ) = 10 ^ 8 * (10 ^ 7 * ((2 * W.n + 2 : ℕ) : ℝ)) := by
        unfold heightNat; push_cast; ring
      nlinarith only [hP1, heq]
    nlinarith only [h2, hH]
  have hR_big : 15 * (((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21) ≤ (gearRadiusNat W : ℝ) := by
    have hR_eq : (gearRadiusNat W : ℝ) = 16 * ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) := by
      unfold gearRadiusNat; push_cast; ring
    linarith only [hR_eq, hHtop]
  rw [SimplePolygon.carrier, RatSimplePolygon.toSimplePolygon, framePoly_poly,
    Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hx_car
  change ∃ i : ZMod (framePolyM W + 3),
    xp ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex) at hx_car
  rcases hx_car with ⟨i, hi⟩
  by_cases hgear : i.val < 4 * K
  · exfalso
    have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
    rw [frameVert_gear_eq' W i (by omega), frameVert_gear_eq' W (i + 1) (by omega), hi1] at hi
    have hnorm := frameGear_norm_edge W hgear hi
    have hc0 : (c2p gearCenterQ.toComplex) 0 = 0 := by unfold gearCenterQ; change ((0 : ℚ) : ℝ) = 0; norm_num
    have hc1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by unfold gearCenterQ; change ((-41 / 2 : ℚ) : ℝ) = _; norm_num
    have hsq : ‖xp - c2p gearCenterQ.toComplex‖ ^ 2 ≤ 2031 ^ 2 + 41 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc0, hc1]
      nlinarith only [hx0_lo, hx0_hi, hx1_lo, hx1_hi]
    have hd : d_tooth ≤ 1 := by unfold d_tooth; norm_num
    have hlt_sq : ‖xp - c2p gearCenterQ.toComplex‖ ^ 2 < ((gearRadiusNat W : ℝ) - d_tooth) ^ 2 := by
      nlinarith only [hsq, hHtop, hR_big, hd]
    nlinarith only [hlt_sq, hnorm, norm_nonneg (xp - c2p gearCenterQ.toComplex), hHtop, hR_big, hd]
  · by_cases hts : i.val = 4 * K
    · exfalso; obtain ⟨hx0, _⟩ := frameTopSlit_props W hts hi; linarith only [hx0, hx0_lo]
    · by_cases hch : i.val < 4 * K + 22
      · have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
        rw [frameVert_chamber_eq W i (by omega), frameVert_chamber_eq W (i + 1) (by omega)] at hi
        have hk1 : (i + 1).val - (4 * K + 1) = (i.val - (4 * K + 1)) + 1 := by omega
        have he2 : frameChamberVertsQ W ⟨(i + 1).val - (4 * K + 1), by omega⟩ =
            frameChamberVertsQ W ⟨(i.val - (4 * K + 1)) + 1, by omega⟩ :=
          congrArg (frameChamberVertsQ W) (Fin.ext hk1)
        rw [he2] at hi
        let k : Fin 21 := ⟨i.val - (4 * K + 1), by omega⟩
        change xp ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex)
                              (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex) at hi
        exact frameChamber_carrier_lower_desig_of_w W k hx0_lo hx0_hi hx1_lo hx1_hi
          hre_lo hre_hi him_lo him_hi heq hi
      · exfalso
        have hbs : i.val = 4 * K + 22 := by have := i.val_lt; omega
        obtain ⟨hx0, _⟩ := frameBotSlit_props W hbs hi; linarith only [hx0, hx0_lo]

/-- Helper: exact algebraic characterization of the overlap segment of two aligned lower
designated facet edges with slide `0 < t ≤ 1.01`. -/
private lemma lower_desig_edges_inter_eq_segment
    {P_out P_in : SimplePolygon}
    {m_out m_in : Forcing.RigidMotion}
    {apex_out apex_in a_out g_out a_in g_in : GaussianRat}
    (hout_adm : VPort.AdmissibleParams a_out g_out)
    (hin_adm : VPort.AdmissibleParams a_in g_in)
    (hout_edge : segment ℝ
      (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex)
      (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex) ⊆ P_out.carrier)
    (hin_edge : segment ℝ
      (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex)
      (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex) ⊆ P_in.carrier)
    (hrot_align : m_out.r * VPort.unitFrame a_out = m_in.r * VPort.unitFrame a_in)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1.01)
    (hapx : m_in.apply apex_in.toComplex - m_out.apply apex_out.toComplex =
      (m_out.r * VPort.unitFrame a_out) * ⟨t, t⟩) :
    ∃ a b : Plane, a ≠ b ∧
      segment ℝ a b ⊆
        (m_out.toPlaneRigid.mapSimplePolygon P_out).polyRegion ∩
        (m_in.toPlaneRigid.mapSimplePolygon P_in).polyRegion ∧
      ∀ x : Plane,
        m_out.toPlaneRigid.inv.apply x ∈ segment ℝ
          (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex)
          (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex) →
        m_in.toPlaneRigid.inv.apply x ∈ segment ℝ
          (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex)
          (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex) →
        x ∈ segment ℝ a b := by
  let u_out := VPort.unitFrame a_out
  let u_in := VPort.unitFrame a_in
  let u : ℂ := m_out.r * u_out
  have hu_out_norm : ‖u_out‖ = 1 := norm_unitFrame_eq_one hout_adm.a_ne_zero
  have hu_in_norm : ‖u_in‖ = 1 := norm_unitFrame_eq_one hin_adm.a_ne_zero
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [norm_mul, m_out.norm_r, one_mul, hu_out_norm]
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  let v4 := VPort.unitFrameVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩
  let v5 := VPort.unitFrameVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩
  let v0 := VPort.unitFrameVert VPort.protoInLower a_in g_in ⟨0, by omega⟩
  let v1 := VPort.unitFrameVert VPort.protoInLower a_in g_in ⟨1, by omega⟩
  -- Exact diagonal property `re = im` for `v4, v5, v0, v1`:
  have hv4_eq : v4.re = v4.im := by
    have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by omega⟩ := by decide
    have hdn_sup : (VPort.protoOutLower.supports ⟨4, by omega⟩).n = (1, -1) := by decide
    have hdn_n : VPort.unitFrameNormal VPort.protoOutLower a_out g_out ⟨4, by omega⟩ = ⟨1, -1⟩ := by
      unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
    have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
      unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
    have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoOutLower hout_adm ⟨4, by omega⟩
    rw [hdn_n, hdn_r] at hd; dsimp [v4]; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have hv5_eq : v5.re = v5.im := by
    have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by omega⟩ := by decide
    have hdn_sup : (VPort.protoOutLower.supports ⟨4, by omega⟩).n = (1, -1) := by decide
    have hdn_n : VPort.unitFrameNormal VPort.protoOutLower a_out g_out ⟨4, by omega⟩ = ⟨1, -1⟩ := by
      unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
    have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
      unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
    have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoOutLower hout_adm ⟨5, by omega⟩
    have hprev : VPort.prev7 ⟨5, by omega⟩ = ⟨4, by omega⟩ := by decide
    rw [hprev, hdn_n, hdn_r] at hd; dsimp [v5]; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have hv0_eq : v0.re = v0.im := by
    have hdn_desig : VPort.protoInLower.desigIdx = ⟨0, by omega⟩ := by decide
    have hdn_sup : (VPort.protoInLower.supports ⟨0, by omega⟩).n = (-1, 1) := by decide
    have hdn_n : VPort.unitFrameNormal VPort.protoInLower a_in g_in ⟨0, by omega⟩ = ⟨-1, 1⟩ := by
      unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
    have hdn_r : (VPort.tunedRhs VPort.protoInLower ⟨0, by omega⟩ : ℝ) = 0 := by
      unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
    have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoInLower hin_adm ⟨0, by omega⟩
    rw [hdn_n, hdn_r] at hd; dsimp [v0]; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have hv1_eq : v1.re = v1.im := by
    have hdn_desig : VPort.protoInLower.desigIdx = ⟨0, by omega⟩ := by decide
    have hdn_sup : (VPort.protoInLower.supports ⟨0, by omega⟩).n = (-1, 1) := by decide
    have hdn_n : VPort.unitFrameNormal VPort.protoInLower a_in g_in ⟨0, by omega⟩ = ⟨-1, 1⟩ := by
      unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
    have hdn_r : (VPort.tunedRhs VPort.protoInLower ⟨0, by omega⟩ : ℝ) = 0 := by
      unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
    have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoInLower hin_adm ⟨1, by omega⟩
    have hprev : VPort.prev7 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by decide
    rw [hprev, hdn_n, hdn_r] at hd; dsimp [v1]; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  -- Numerical bounds on `v4.re, v5.re, v0.re, v1.re`:
  have hpert_out : ∀ k : Fin 7, |((VPort.unitFrameVert VPort.protoOutLower a_out g_out k).re) -
      ((VPort.protoOutLower.verts k).1 : ℝ) / 10| ≤ 1 / 100 := by
    intro k
    have hp_k := VPort.tuned_vertex_perturbation VPort.protoOutLower hout_adm k
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp_k)
    rw [unitFrameVert_eq_tenth, Complex.smul_re, smul_eq_mul]
    simp only [Complex.sub_re, VPort.intPairToComplex] at hre
    have hr' := abs_le.mp hre
    exact abs_le.mpr ⟨by linarith only [hr'.1], by linarith only [hr'.2]⟩
  have hpert_in : ∀ k : Fin 7, |((VPort.unitFrameVert VPort.protoInLower a_in g_in k).re) -
      ((VPort.protoInLower.verts k).1 : ℝ) / 10| ≤ 1 / 100 := by
    intro k
    have hp_k := VPort.tuned_vertex_perturbation VPort.protoInLower hin_adm k
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp_k)
    rw [unitFrameVert_eq_tenth, Complex.smul_re, smul_eq_mul]
    simp only [Complex.sub_re, VPort.intPairToComplex] at hre
    have hr' := abs_le.mp hre
    exact abs_le.mpr ⟨by linarith only [hr'.1], by linarith only [hr'.2]⟩
  have hv4_b : -801 / 100 ≤ v4.re ∧ v4.re ≤ -799 / 100 := by
    have h := hpert_out ⟨4, by omega⟩
    have hv : VPort.protoOutLower.verts ⟨4, by decide⟩ = (-80, -80) := by decide
    rw [hv] at h; have := abs_le.mp h; norm_num at this; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hv5_b : -221 / 100 ≤ v5.re ∧ v5.re ≤ -219 / 100 := by
    have h := hpert_out ⟨5, by omega⟩
    have hv : VPort.protoOutLower.verts ⟨5, by decide⟩ = (-22, -22) := by decide
    rw [hv] at h; have := abs_le.mp h; norm_num at this; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hv0_b : -301 / 100 ≤ v0.re ∧ v0.re ≤ -299 / 100 := by
    have hv : VPort.protoInLower.verts ⟨0, by decide⟩ = (-30, -30) := by decide
    have h : |v0.re - ((-30 : ℤ) : ℝ) / 10| ≤ 1 / 100 := by
      simpa only [hv, v0] using hpert_in ⟨0, by omega⟩
    have h' := abs_le.mp h
    exact ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
  have hv1_b : -881 / 100 ≤ v1.re ∧ v1.re ≤ -879 / 100 := by
    have hv : VPort.protoInLower.verts ⟨1, by decide⟩ = (-88, -88) := by decide
    have h : |v1.re - ((-88 : ℤ) : ℝ) / 10| ≤ 1 / 100 := by
      simpa only [hv, v1] using hpert_in ⟨1, by omega⟩
    have h' := abs_le.mp h
    exact ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
  let s_lo : ℝ := max v4.re (v1.re + t)
  let s_hi : ℝ := min v5.re (v0.re + t)
  have hs_lt : s_lo < s_hi := by
    dsimp [s_lo, s_hi]
    have hlo_ub : max v4.re (v1.re + t) ≤ -778 / 100 := max_le (by linarith only [hv4_b.2]) (by linarith only [hv1_b.2, ht1])
    have hhi_lb : -301 / 100 ≤ min v5.re (v0.re + t) := le_min (by linarith only [hv5_b.1]) (by linarith only [hv0_b.1, ht0])
    linarith only [hlo_ub, hhi_lb]
  let A : ℂ := m_out.apply apex_out.toComplex
  let a : Plane := c2p (A + u * ⟨s_lo, s_lo⟩)
  let b : Plane := c2p (A + u * ⟨s_hi, s_hi⟩)
  have hab : a ≠ b := by
    intro heq
    have h1 : A + u * ⟨s_lo, s_lo⟩ = A + u * ⟨s_hi, s_hi⟩ := by
      have h0 := congrArg p2c heq; simpa [a, b] using h0
    have h2 : u * (⟨s_lo, s_lo⟩ - ⟨s_hi, s_hi⟩) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (add_left_cancel h1)
    rcases mul_eq_zero.mp h2 with hu0 | hd0
    · exact hu_ne hu0
    · have := congrArg Complex.re hd0; simp only [Complex.sub_re, Complex.zero_re] at this; linarith only [this, hs_lt]
  have huf_mul : ∀ (a0 : GaussianRat) (ha0 : a0 ≠ 0) (z : ℂ),
      VPort.unitFrame a0 * (starRingEnd ℂ (VPort.unitFrame a0) * z) = z := by
    intro a0 ha0 z
    have hpos := GaussianRat.norm_toComplex_pos ha0
    have hnorm : ‖VPort.unitFrame a0‖ = 1 := norm_unitFrame_eq_one ha0
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  -- (⊇): every point on `segment ℝ a b` lies in `Q_out.carrier ∩ Q_in.carrier ⊆ Q_out.polyRegion ∩ Q_in.polyRegion`:
  have hsub : segment ℝ a b ⊆
      (m_out.toPlaneRigid.mapSimplePolygon P_out).polyRegion ∩
      (m_in.toPlaneRigid.mapSimplePolygon P_in).polyRegion := by
    intro x hx
    rw [segment_eq_image] at hx; rcases hx with ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
    let s : ℝ := (1 - lam) * s_lo + lam * s_hi
    have hx_eq : (1 - lam) • a + lam • b = c2p (A + u * ⟨s, s⟩) := by
      have h1 : (1 - lam) • (A + u * ⟨s_lo, s_lo⟩) + lam • (A + u * ⟨s_hi, s_hi⟩) = A + u * ⟨s, s⟩ := by
        have hc : ((1 - lam : ℝ) : ℂ) * ⟨s_lo, s_lo⟩ + (lam : ℂ) * ⟨s_hi, s_hi⟩ = ⟨s, s⟩ := by
          apply Complex.ext <;> simp [s]
        simp only [Complex.real_smul]
        calc (↑(1 - lam) : ℂ) * (A + u * ⟨s_lo, s_lo⟩) + ↑lam * (A + u * ⟨s_hi, s_hi⟩)
            = (↑(1 - lam) + ↑lam) * A + u * (↑(1 - lam) * ⟨s_lo, s_lo⟩ + ↑lam * ⟨s_hi, s_hi⟩) := by ring
          _ = A + u * ⟨s, s⟩ := by rw [hc]; push_cast; ring
      rw [← h1]; ext j; fin_cases j <;> simp [a, b, c2p]
    dsimp only; rw [hx_eq]
    have hs_lo : s_lo ≤ s := by dsimp [s]; nlinarith only [hlam0, hlam1, hs_lt]
    have hs_hi : s ≤ s_hi := by dsimp [s]; nlinarith only [hlam0, hlam1, hs_lt]
    have hs_out : v4.re ≤ s ∧ s ≤ v5.re := ⟨le_trans (le_max_left _ _) hs_lo, le_trans hs_hi (min_le_left _ _)⟩
    have hs_in : v1.re ≤ s - t ∧ s - t ≤ v0.re :=
      ⟨by linarith only [le_trans (le_max_right _ _) hs_lo], by linarith only [le_trans hs_hi (min_le_right _ _)]⟩
    have hmem_out : c2p (A + u * ⟨s, s⟩) ∈ (m_out.toPlaneRigid.mapSimplePolygon P_out).polyRegion := by
      apply SimplePolygon.carrier_subset_polyRegion
      rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
      have hseg_loc : c2p (apex_out.toComplex + u_out * ⟨s, s⟩) ∈
          segment ℝ (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex)
                    (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex) := by
        rw [segment_eq_image]
        let α := (s - v4.re) / (v5.re - v4.re)
        have hden : 0 < v5.re - v4.re := by linarith only [hv4_b.2, hv5_b.1]
        refine ⟨α, ⟨div_nonneg (by linarith only [hs_out.1]) (le_of_lt hden),
                    (div_le_one hden).mpr (by linarith only [hs_out.2])⟩, ?_⟩
        have hv4_c : (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex =
            apex_out.toComplex + u_out * v4 := by
          rw [GaussianRat.toComplex_add]; dsimp [v4, u_out]; rw [VPort.unitFrameVert, huf_mul _ hout_adm.a_ne_zero]
        have hv5_c : (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex =
            apex_out.toComplex + u_out * v5 := by
          rw [GaussianRat.toComplex_add]; dsimp [v5, u_out]; rw [VPort.unitFrameVert, huf_mul _ hout_adm.a_ne_zero]
        have hcomb : (1 - α) • v4 + α • v5 = ⟨s, s⟩ := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, α]; field_simp [ne_of_gt hden]; ring
          · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, ← hv4_eq, ← hv5_eq, α]; field_simp [ne_of_gt hden]; ring
        have hc : (1 - α) • (apex_out.toComplex + u_out * v4) + α • (apex_out.toComplex + u_out * v5) =
            apex_out.toComplex + u_out * ⟨s, s⟩ := by
          simp only [Complex.real_smul]
          calc (↑(1 - α) : ℂ) * (apex_out.toComplex + u_out * v4) + ↑α * (apex_out.toComplex + u_out * v5)
              = (↑(1 - α) + ↑α) * apex_out.toComplex + u_out * ((↑(1 - α) : ℂ) * v4 + ↑α * v5) := by ring
            _ = apex_out.toComplex + u_out * ⟨s, s⟩ := by
                have hcomb' : (↑(1 - α) : ℂ) * v4 + ↑α * v5 = ⟨s, s⟩ := by simpa [Complex.real_smul] using hcomb
                rw [hcomb']; push_cast; ring
        rw [← hc, hv4_c, hv5_c]
        ext j; fin_cases j <;> simp [c2p] <;> ring
      refine ⟨c2p (apex_out.toComplex + u_out * ⟨s, s⟩), hout_edge hseg_loc, ?_⟩
      rw [Forcing.RigidMotion.toPlaneRigid_apply]; congr 1
      simp only [A, u, u_out, Forcing.RigidMotion.apply]; ring
    have hmem_in : c2p (A + u * ⟨s, s⟩) ∈ (m_in.toPlaneRigid.mapSimplePolygon P_in).polyRegion := by
      apply SimplePolygon.carrier_subset_polyRegion
      rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
      have hseg_loc : c2p (apex_in.toComplex + u_in * ⟨s - t, s - t⟩) ∈
          segment ℝ (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex)
                    (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex) := by
        rw [segment_eq_image]
        let α := (v0.re - (s - t)) / (v0.re - v1.re)
        have hden : 0 < v0.re - v1.re := by linarith only [hv0_b.1, hv1_b.2]
        refine ⟨α, ⟨div_nonneg (by linarith only [hs_in.2]) (le_of_lt hden),
                    (div_le_one hden).mpr (by linarith only [hs_in.1])⟩, ?_⟩
        have hv0_c : (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex =
            apex_in.toComplex + u_in * v0 := by
          rw [GaussianRat.toComplex_add]; dsimp [v0, u_in]; rw [VPort.unitFrameVert, huf_mul _ hin_adm.a_ne_zero]
        have hv1_c : (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex =
            apex_in.toComplex + u_in * v1 := by
          rw [GaussianRat.toComplex_add]; dsimp [v1, u_in]; rw [VPort.unitFrameVert, huf_mul _ hin_adm.a_ne_zero]
        have hcomb : (1 - α) • v0 + α • v1 = ⟨s - t, s - t⟩ := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, α]; field_simp [ne_of_gt hden]; ring
          · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, ← hv0_eq, ← hv1_eq, α]; field_simp [ne_of_gt hden]; ring
        have hc : (1 - α) • (apex_in.toComplex + u_in * v0) + α • (apex_in.toComplex + u_in * v1) =
            apex_in.toComplex + u_in * ⟨s - t, s - t⟩ := by
          simp only [Complex.real_smul]
          calc (↑(1 - α) : ℂ) * (apex_in.toComplex + u_in * v0) + ↑α * (apex_in.toComplex + u_in * v1)
              = (↑(1 - α) + ↑α) * apex_in.toComplex + u_in * ((↑(1 - α) : ℂ) * v0 + ↑α * v1) := by ring
            _ = apex_in.toComplex + u_in * ⟨s - t, s - t⟩ := by
                have hcomb' : (↑(1 - α) : ℂ) * v0 + ↑α * v1 = ⟨s - t, s - t⟩ := by simpa [Complex.real_smul] using hcomb
                rw [hcomb']; push_cast; ring
        rw [← hc, hv0_c, hv1_c]
        ext j; fin_cases j <;> simp [c2p] <;> ring
      refine ⟨c2p (apex_in.toComplex + u_in * ⟨s - t, s - t⟩), hin_edge hseg_loc, ?_⟩
      rw [Forcing.RigidMotion.toPlaneRigid_apply]; congr 1
      have h1 : m_in.apply (apex_in.toComplex + u_in * ⟨s - t, s - t⟩) =
          m_in.apply apex_in.toComplex + u * ⟨s - t, s - t⟩ := by
        simp only [Forcing.RigidMotion.apply, u, u_in, u_out, hrot_align]; ring
      rw [h1]
      have h2 : m_in.apply apex_in.toComplex = A + u * ⟨t, t⟩ := eq_add_of_sub_eq' hapx
      have hsub_c : (⟨s - t, s - t⟩ : ℂ) + ⟨t, t⟩ = ⟨s, s⟩ := by apply Complex.ext <;> simp
      rw [h2, add_assoc, ← mul_add, add_comm (⟨t, t⟩ : ℂ), hsub_c]
    exact ⟨hmem_out, hmem_in⟩
  refine ⟨a, b, hab, hsub, ?_⟩
  -- (⊆): any `x` on BOTH lower designated edges lies in `segment ℝ a b`:
  intro x hseg_out hseg_in
  let xp := m_out.toPlaneRigid.inv.apply x
  let xq := m_in.toPlaneRigid.inv.apply x
  have hxp_eq : m_out.toPlaneRigid.apply xp = x := m_out.toPlaneRigid.right_inv x
  have hxq_eq : m_in.toPlaneRigid.apply xq = x := m_in.toPlaneRigid.right_inv x
  have hmp_eq : m_out.apply (p2c xp) = m_in.apply (p2c xq) := by
    have h1 : m_out.toPlaneRigid.apply xp = c2p (m_out.apply (p2c xp)) := by
      rw [← c2p_p2c xp, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
    have h2 : m_in.toPlaneRigid.apply xq = c2p (m_in.apply (p2c xq)) := by
      rw [← c2p_p2c xq, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
    have h3 : c2p (m_out.apply (p2c xp)) = c2p (m_in.apply (p2c xq)) := by rw [← h1, ← h2, hxp_eq, hxq_eq]
    have h4 := congrArg p2c h3; rwa [p2c_c2p, p2c_c2p] at h4
  -- Extract `w_out` on `[v4, v5]` and `w_in` on `[v0, v1]`:
  have hw_out_seg : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      vportCoord apex_out.toComplex u_out xp = (1 - α) • v4 + α • v5 := by
    rw [segment_eq_image] at hseg_out
    rcases hseg_out with ⟨α, ⟨h0, h1⟩, hval⟩
    have hxp_seg : xp = (1 - α) • c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex +
        α • c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex := hval.symm
    refine ⟨α, h0, h1, ?_⟩
    have hvc : vportCoord apex_out.toComplex u_out xp =
        (1 - α) • vportCoord apex_out.toComplex u_out
            (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex) +
        α • vportCoord apex_out.toComplex u_out
            (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex) := by
      apply Complex.ext
      · rw [hxp_seg]; simp only [vportCoord_re, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.smul_re]; ring
      · rw [hxp_seg]; simp only [vportCoord_im, map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.smul_im]; ring
    rw [hvc, vportCoord_tunedVert, vportCoord_tunedVert]
  have hw_in_seg : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      vportCoord apex_in.toComplex u_in xq = (1 - β) • v0 + β • v1 := by
    rw [segment_eq_image] at hseg_in
    rcases hseg_in with ⟨β, ⟨h0, h1⟩, hval⟩
    have hxq_seg : xq = (1 - β) • c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex +
        β • c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex := hval.symm
    refine ⟨β, h0, h1, ?_⟩
    have hvc : vportCoord apex_in.toComplex u_in xq =
        (1 - β) • vportCoord apex_in.toComplex u_in
            (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex) +
        β • vportCoord apex_in.toComplex u_in
            (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex) := by
      apply Complex.ext
      · rw [hxq_seg]; simp only [vportCoord_re, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.smul_re]; ring
      · rw [hxq_seg]; simp only [vportCoord_im, map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.smul_im]; ring
    rw [hvc, vportCoord_tunedVert, vportCoord_tunedVert]
  rcases hw_out_seg with ⟨α, hα0, hα1, hw_out_eq⟩
  rcases hw_in_seg with ⟨β, hβ0, hβ1, hw_in_eq⟩
  -- Relate `w_out` and `w_in` via `w_out = w_in + ⟨t, t⟩`:
  have hvc_rel : vportCoord apex_out.toComplex u_out xp =
      vportCoord apex_in.toComplex u_in xq + ⟨t, t⟩ := by
    have hconj_m : starRingEnd ℂ m_out.r * m_out.r = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, m_out.norm_r, one_pow, Complex.ofReal_one]
    have hconj_u : starRingEnd ℂ u_out * u_out = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_out_norm, one_pow, Complex.ofReal_one]
    have hrel_m : p2c xp - apex_out.toComplex =
        (starRingEnd ℂ m_out.r * m_in.r) * (p2c xq - apex_in.toComplex) + u_out * ⟨t, t⟩ := by
      have hdiff : m_out.r * (p2c xp - apex_out.toComplex) =
          m_in.r * (p2c xq - apex_in.toComplex) + u * ⟨t, t⟩ := by
        have h1 : m_out.apply (p2c xp) - m_out.apply apex_out.toComplex = m_out.r * (p2c xp - apex_out.toComplex) := by
          unfold Forcing.RigidMotion.apply; ring
        have h2 : m_in.apply (p2c xq) - m_in.apply apex_in.toComplex = m_in.r * (p2c xq - apex_in.toComplex) := by
          unfold Forcing.RigidMotion.apply; ring
        calc m_out.r * (p2c xp - apex_out.toComplex)
            = m_out.apply (p2c xp) - m_out.apply apex_out.toComplex := h1.symm
          _ = (m_in.apply (p2c xq) - m_in.apply apex_in.toComplex) +
              (m_in.apply apex_in.toComplex - m_out.apply apex_out.toComplex) := by rw [hmp_eq]; ring
          _ = m_in.r * (p2c xq - apex_in.toComplex) + u * ⟨t, t⟩ := by rw [h2, hapx]
      have hmul := congrArg (fun z => starRingEnd ℂ m_out.r * z) hdiff
      calc p2c xp - apex_out.toComplex
          = (starRingEnd ℂ m_out.r * m_out.r) * (p2c xp - apex_out.toComplex) := by rw [hconj_m, one_mul]
        _ = starRingEnd ℂ m_out.r * (m_out.r * (p2c xp - apex_out.toComplex)) := by ring
        _ = starRingEnd ℂ m_out.r * (m_in.r * (p2c xq - apex_in.toComplex) + u * ⟨t, t⟩) := hmul
        _ = (starRingEnd ℂ m_out.r * m_in.r) * (p2c xq - apex_in.toComplex) +
            (starRingEnd ℂ m_out.r * m_out.r) * (u_out * ⟨t, t⟩) := by dsimp [u]; ring
        _ = (starRingEnd ℂ m_out.r * m_in.r) * (p2c xq - apex_in.toComplex) + u_out * ⟨t, t⟩ := by rw [hconj_m, one_mul]
    have halign_rel : starRingEnd ℂ u_out * (starRingEnd ℂ m_out.r * m_in.r) = starRingEnd ℂ u_in := by
      have h1 : u_out = (starRingEnd ℂ m_out.r * m_in.r) * u_in := by
        have := congrArg (fun z => starRingEnd ℂ m_out.r * z) hrot_align
        calc u_out
            = (starRingEnd ℂ m_out.r * m_out.r) * u_out := by rw [hconj_m, one_mul]
          _ = starRingEnd ℂ m_out.r * (m_out.r * u_out) := by ring
          _ = starRingEnd ℂ m_out.r * (m_in.r * u_in) := this
          _ = (starRingEnd ℂ m_out.r * m_in.r) * u_in := by ring
      have h2 := congrArg (starRingEnd ℂ) h1
      simp only [map_mul] at h2
      have hr_norm : ‖starRingEnd ℂ m_out.r * m_in.r‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, m_out.norm_r, m_in.norm_r, mul_one]
      have hr_conj : starRingEnd ℂ (starRingEnd ℂ m_out.r * m_in.r) * (starRingEnd ℂ m_out.r * m_in.r) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr_norm, one_pow, Complex.ofReal_one]
      simp only [map_mul] at hr_conj
      calc starRingEnd ℂ u_out * (starRingEnd ℂ m_out.r * m_in.r)
          = (starRingEnd ℂ (starRingEnd ℂ m_out.r) * starRingEnd ℂ m_in.r * starRingEnd ℂ u_in) *
              (starRingEnd ℂ m_out.r * m_in.r) := by rw [h2]
        _ = (starRingEnd ℂ (starRingEnd ℂ m_out.r) * starRingEnd ℂ m_in.r * (starRingEnd ℂ m_out.r * m_in.r)) *
              starRingEnd ℂ u_in := by ring
        _ = starRingEnd ℂ u_in := by rw [hr_conj, one_mul]
    unfold vportCoord
    rw [hrel_m, mul_add]
    calc starRingEnd ℂ u_out * ((starRingEnd ℂ m_out.r * m_in.r) * (p2c xq - apex_in.toComplex)) +
          starRingEnd ℂ u_out * (u_out * ⟨t, t⟩)
        = (starRingEnd ℂ u_out * (starRingEnd ℂ m_out.r * m_in.r)) * (p2c xq - apex_in.toComplex) +
          (starRingEnd ℂ u_out * u_out) * ⟨t, t⟩ := by ring
      _ = starRingEnd ℂ u_in * (p2c xq - apex_in.toComplex) + ⟨t, t⟩ := by
          rw [halign_rel, hconj_u, one_mul]
  let s : ℝ := (vportCoord apex_out.toComplex u_out xp).re
  have hs_out_bounds : v4.re ≤ s ∧ s ≤ v5.re := by
    dsimp [s]; rw [hw_out_eq]
    have hlt : v4.re ≤ v5.re := by linarith only [hv4_b.2, hv5_b.1]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact ⟨by nlinarith only [hα0, hα1, hlt], by nlinarith only [hα0, hα1, hlt]⟩
  have hs_in_bounds : v1.re ≤ s - t ∧ s - t ≤ v0.re := by
    have hre_rel : s - t = (vportCoord apex_in.toComplex u_in xq).re := by
      dsimp [s]; rw [hvc_rel]; simp
    rw [hre_rel, hw_in_eq]
    have hlt : v1.re ≤ v0.re := by linarith only [hv1_b.2, hv0_b.1]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact ⟨by nlinarith only [hβ0, hβ1, hlt], by nlinarith only [hβ0, hβ1, hlt]⟩
  have hs_lo : s_lo ≤ s := max_le hs_out_bounds.1 (by linarith only [hs_in_bounds.1])
  have hs_hi : s ≤ s_hi := le_min hs_out_bounds.2 (by linarith only [hs_in_bounds.2])
  have hw_diag : vportCoord apex_out.toComplex u_out xp = ⟨s, s⟩ := by
    apply Complex.ext
    · rfl
    · dsimp [s]; rw [hw_out_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, hv4_eq, hv5_eq]
  have hx_eq_s : x = c2p (A + u * ⟨s, s⟩) := by
    have hrec : p2c xp - apex_out.toComplex = u_out * ⟨s, s⟩ := by
      rw [← hw_diag]; unfold vportCoord
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_out_norm, one_pow, Complex.ofReal_one, one_mul]
    have h1 : p2c xp = apex_out.toComplex + u_out * ⟨s, s⟩ := by
      calc p2c xp = (p2c xp - apex_out.toComplex) + apex_out.toComplex := (sub_add_cancel _ _).symm
        _ = apex_out.toComplex + u_out * ⟨s, s⟩ := by rw [hrec, add_comm]
    rw [← hxp_eq, ← c2p_p2c xp, Forcing.RigidMotion.toPlaneRigid_apply, h1]
    congr 1; simp only [A, u, Forcing.RigidMotion.apply]; ring
  rw [hx_eq_s, segment_eq_image]
  let lam := (s - s_lo) / (s_hi - s_lo)
  have hden : 0 < s_hi - s_lo := by linarith only [hs_lt]
  refine ⟨lam, ⟨div_nonneg (by linarith only [hs_lo]) (le_of_lt hden),
                (div_le_one hden).mpr (by linarith only [hs_hi])⟩, ?_⟩
  have h1 : (1 - lam) • (A + u * ⟨s_lo, s_lo⟩) + lam • (A + u * ⟨s_hi, s_hi⟩) = A + u * ⟨s, s⟩ := by
    have hc : ((1 - lam : ℝ) : ℂ) * ⟨s_lo, s_lo⟩ + (lam : ℂ) * ⟨s_hi, s_hi⟩ = ⟨s, s⟩ := by
      apply Complex.ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, lam]; field_simp [ne_of_gt hden]; ring)
    simp only [Complex.real_smul]
    calc (↑(1 - lam) : ℂ) * (A + u * ⟨s_lo, s_lo⟩) + ↑lam * (A + u * ⟨s_hi, s_hi⟩)
        = (↑(1 - lam) + ↑lam) * A + u * (↑(1 - lam) * ⟨s_lo, s_lo⟩ + ↑lam * ⟨s_hi, s_hi⟩) := by ring
      _ = A + u * ⟨s, s⟩ := by rw [hc]; push_cast; ring
  rw [← h1]; ext j; fin_cases j <;> simp [a, b, c2p]

/-- Generic adjacent-cards exact-segment intersection lemma for `0 < t ≤ 1.01`. -/
lemma adj_cards_inter_eq_segment {S_p S_q : CardSpec}
    (hSp : ValidCardSpec S_p) (hSq : ValidCardSpec S_q)
    (hterm : S_p.isTerminal = false) (hM_eq : S_p.M = S_q.M)
    (m_p m_q : Forcing.RigidMotion)
    {j_out : ℕ} (hj_out : j_out < S_p.outPorts.length)
    {j_in : ℕ} (hj_in : j_in < S_q.inPorts.length)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1.01)
    (hrot_rel : ‖starRingEnd ℂ m_p.r * m_q.r - 1‖ ≤ 1 / 10 ^ 10)
    (hrot_M : ‖starRingEnd ℂ m_p.r * m_q.r - 1‖ * ((8000 * S_p.M : ℝ) + 6000) ≤ 1 / 100)
    (hrot_align : m_p.r * VPort.unitFrame (S_p.outPorts[j_out]'hj_out).a =
                  m_q.r * VPort.unitFrame (S_q.inPorts[j_in]'hj_in).a)
    (hapx : m_q.apply (S_q.inPorts[j_in]'hj_in).apex.toComplex -
            m_p.apply (S_p.outPorts[j_out]'hj_out).apex.toComplex =
            (m_p.r * VPort.unitFrame (S_p.outPorts[j_out]'hj_out).a) * ⟨t, t⟩)
    (hnonmatch : ∀ (j' : ℕ) (hj' : j' < S_q.inPorts.length), j' ≠ j_in →
      ∀ (k' : ℕ) (hk' : k' < S_p.outPorts.length),
        150 ≤ |(((S_p.outPorts[j_out]'hj_out).apex.re : ℝ) +
                ((S_q.inPorts[j']'hj').apex.re : ℝ) -
                ((S_q.inPorts[j_in]'hj_in).apex.re : ℝ)) -
               ((S_p.outPorts[k']'hk').apex.re : ℝ)|) :
    ∃ a b : Plane, a ≠ b ∧
      (m_p.toPlaneRigid.mapSimplePolygon (cardPolySimple S_p hSp)).polyRegion ∩
      (m_q.toPlaneRigid.mapSimplePolygon (cardPolySimple S_q hSq)).polyRegion = segment ℝ a b := by
  let pt_out := S_p.outPorts[j_out]'hj_out
  let pt_in := S_q.inPorts[j_in]'hj_in
  have hpt_out_props := hSp.outPorts_props pt_out (List.getElem_mem hj_out)
  have hpt_in_props := hSq.inPorts_props pt_in (List.getElem_mem hj_in)
  obtain ⟨a, b, hab, hsub, hchar⟩ := lower_desig_edges_inter_eq_segment
    hpt_out_props.2.2 hpt_in_props.2.2
    (cardPoly_outPort_lower_edge hSp hj_out)
    (cardPoly_inPort_lower_edge hSq hj_in)
    hrot_align ht0 ht1 hapx
  refine ⟨a, b, hab, Set.Subset.antisymm ?_ hsub⟩
  rintro x ⟨hxP, hxQ⟩
  rw [PlaneRigidMotion.polyRegion_mapSimplePolygon] at hxP hxQ
  let xp := m_p.toPlaneRigid.inv.apply x
  let xq := m_q.toPlaneRigid.inv.apply x
  have hxp_reg : xp ∈ (cardPolySimple S_p hSp).polyRegion := by
    rcases hxP with ⟨y, hy, rfl⟩
    dsimp [xp]; rwa [m_p.toPlaneRigid.left_inv]
  have hxq_reg : xq ∈ (cardPolySimple S_q hSq).polyRegion := by
    rcases hxQ with ⟨y, hy, rfl⟩
    dsimp [xq]; rwa [m_q.toPlaneRigid.left_inv]
  have hxp_eq : m_p.toPlaneRigid.apply xp = x := m_p.toPlaneRigid.right_inv x
  have hxq_eq : m_q.toPlaneRigid.apply xq = x := m_q.toPlaneRigid.right_inv x
  have hmp_eq : m_p.apply (p2c xp) = m_q.apply (p2c xq) := by
    have h1 : m_p.toPlaneRigid.apply xp = c2p (m_p.apply (p2c xp)) := by
      rw [← c2p_p2c xp, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
    have h2 : m_q.toPlaneRigid.apply xq = c2p (m_q.apply (p2c xq)) := by
      rw [← c2p_p2c xq, Forcing.RigidMotion.toPlaneRigid_apply, p2c_c2p]
    have h3 : c2p (m_p.apply (p2c xp)) = c2p (m_q.apply (p2c xq)) := by rw [← h1, ← h2, hxp_eq, hxq_eq]
    have h4 := congrArg p2c h3; rwa [p2c_c2p, p2c_c2p] at h4
  set r_rel : ℂ := starRingEnd ℂ m_p.r * m_q.r
  have hmp_conj : starRingEnd ℂ m_p.r * m_p.r = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, m_p.norm_r, one_pow, Complex.ofReal_one]
  have hrel_eq : p2c xp - pt_out.apex.toComplex =
      r_rel * (p2c xq - pt_in.apex.toComplex) + VPort.unitFrame pt_out.a * ⟨t, t⟩ := by
    have hdiff : m_p.r * (p2c xp - pt_out.apex.toComplex) =
        m_q.r * (p2c xq - pt_in.apex.toComplex) + (m_p.r * VPort.unitFrame pt_out.a) * ⟨t, t⟩ := by
      have h1 : m_p.apply (p2c xp) - m_p.apply pt_out.apex.toComplex = m_p.r * (p2c xp - pt_out.apex.toComplex) := by
        unfold Forcing.RigidMotion.apply; ring
      have h2 : m_q.apply (p2c xq) - m_q.apply pt_in.apex.toComplex = m_q.r * (p2c xq - pt_in.apex.toComplex) := by
        unfold Forcing.RigidMotion.apply; ring
      calc m_p.r * (p2c xp - pt_out.apex.toComplex)
          = m_p.apply (p2c xp) - m_p.apply pt_out.apex.toComplex := h1.symm
        _ = (m_q.apply (p2c xq) - m_q.apply pt_in.apex.toComplex) +
            (m_q.apply pt_in.apex.toComplex - m_p.apply pt_out.apex.toComplex) := by rw [hmp_eq]; ring
        _ = m_q.r * (p2c xq - pt_in.apex.toComplex) + (m_p.r * VPort.unitFrame pt_out.a) * ⟨t, t⟩ := by
            rw [h2, hapx]
    have hmul := congrArg (fun z => starRingEnd ℂ m_p.r * z) hdiff
    calc p2c xp - pt_out.apex.toComplex
        = (starRingEnd ℂ m_p.r * m_p.r) * (p2c xp - pt_out.apex.toComplex) := by rw [hmp_conj, one_mul]
      _ = starRingEnd ℂ m_p.r * (m_p.r * (p2c xp - pt_out.apex.toComplex)) := by ring
      _ = starRingEnd ℂ m_p.r * (m_q.r * (p2c xq - pt_in.apex.toComplex) + (m_p.r * VPort.unitFrame pt_out.a) * ⟨t, t⟩) := hmul
      _ = (starRingEnd ℂ m_p.r * m_q.r) * (p2c xq - pt_in.apex.toComplex) +
          (starRingEnd ℂ m_p.r * m_p.r) * (VPort.unitFrame pt_out.a * ⟨t, t⟩) := by ring
      _ = r_rel * (p2c xq - pt_in.apex.toComplex) + VPort.unitFrame pt_out.a * ⟨t, t⟩ := by rw [hmp_conj, one_mul]
  have hxp_b := (cardPoly_xy_bounds hSp).1 xp hxp_reg
  have hxq_b := (cardPoly_xy_bounds hSq).1 xq hxq_reg
  have hM1 : (1 : ℝ) ≤ (S_p.M : ℝ) := by exact_mod_cast hSp.M_ge
  have hpt_out_im' := abs_le.mp hpt_out_props.2.1
  have hpt_in_im0 : (pt_in.apex.im : ℝ) = 0 := by exact_mod_cast hpt_in_props.2.1
  have hu_out_norm : ‖VPort.unitFrame pt_out.a‖ = 1 := norm_unitFrame_eq_one hpt_out_props.2.2.a_ne_zero
  have hu_out_close : ‖VPort.unitFrame pt_out.a - 1‖ ≤ 1 / 10 ^ 5 := by
    have h1 := norm_sub_one_le_abs_arg hu_out_norm
    have harg : |Complex.arg (VPort.unitFrame pt_out.a)| ≤ 1 / 10 ^ 6 := by
      have hpos := GaussianRat.norm_toComplex_pos hpt_out_props.2.2.a_ne_zero
      have huf : VPort.unitFrame pt_out.a = ((‖pt_out.a.toComplex‖⁻¹ : ℝ) : ℂ) * pt_out.a.toComplex := by
        unfold VPort.unitFrame; rw [div_eq_inv_mul]; push_cast; ring
      rw [huf, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
      exact hpt_out_props.2.2.arg_a_le
    linarith only [h1, harg]
  have hslide_re : |(VPort.unitFrame pt_out.a * ⟨t, t⟩).re - t| ≤ 1 / 1000 := by
    have hsub' : VPort.unitFrame pt_out.a * ⟨t, t⟩ - ⟨t, t⟩ = (VPort.unitFrame pt_out.a - 1) * ⟨t, t⟩ := by ring
    have htn : ‖(⟨t, t⟩ : ℂ)‖ ≤ 2 := by
      have hsq : ‖(⟨t, t⟩ : ℂ)‖ ^ 2 ≤ 2 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [ht0, ht1]
      nlinarith only [hsq, norm_nonneg (⟨t, t⟩ : ℂ)]
    have hn : ‖VPort.unitFrame pt_out.a * ⟨t, t⟩ - ⟨t, t⟩‖ ≤ 1 / 1000 := by
      rw [hsub', norm_mul]; nlinarith only [mul_le_mul hu_out_close htn (norm_nonneg _) (by norm_num)]
    simpa only [Complex.sub_re] using le_trans (Complex.abs_re_le_norm _) hn
  have hslide_im : |(VPort.unitFrame pt_out.a * ⟨t, t⟩).im - t| ≤ 1 / 1000 := by
    have hsub' : VPort.unitFrame pt_out.a * ⟨t, t⟩ - ⟨t, t⟩ = (VPort.unitFrame pt_out.a - 1) * ⟨t, t⟩ := by ring
    have htn : ‖(⟨t, t⟩ : ℂ)‖ ≤ 2 := by
      have hsq : ‖(⟨t, t⟩ : ℂ)‖ ^ 2 ≤ 2 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [ht0, ht1]
      nlinarith only [hsq, norm_nonneg (⟨t, t⟩ : ℂ)]
    have hn : ‖VPort.unitFrame pt_out.a * ⟨t, t⟩ - ⟨t, t⟩‖ ≤ 1 / 1000 := by
      rw [hsub', norm_mul]; nlinarith only [mul_le_mul hu_out_close htn (norm_nonneg _) (by norm_num)]
    simpa only [Complex.sub_im] using le_trans (Complex.abs_im_le_norm _) hn
  -- First rule out `66 ≤ xq 1`:
  have hy66 : xq 1 < 66 := by
    by_contra hge; push Not at hge
    have hxq_x_abs : |xq 0 - (pt_in.apex.re : ℝ)| ≤ 5500 := by
      have htx_hi : (S_q.rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hSq.rightProbeX_bounds.2
      have hxlo : (-3211 : ℝ) ≤ xq 0 := by
        have : (-3211 : ℝ) ≤ (if S_q.leftProbes.isEmpty then -3003 else -3211 : ℝ) := by split_ifs <;> norm_num
        linarith only [this, hxq_b.1]
      have hxhi : xq 0 ≤ 3210 := by
        have : (if S_q.rightProbes.isEmpty then 3003 else (S_q.rightProbeX : ℝ)) ≤ 3210 := by split_ifs <;> linarith only [htx_hi]
        linarith only [this, hxq_b.2.1]
      have hre1 : (-2200 : ℝ) ≤ (pt_in.apex.re : ℝ) := by exact_mod_cast hpt_in_props.1.1
      have hre2 : (pt_in.apex.re : ℝ) ≤ -1800 := by exact_mod_cast hpt_in_props.1.2
      exact abs_le.mpr ⟨by linarith only [hxlo, hre2], by linarith only [hxhi, hre1]⟩
    have hxq_y_abs : |xq 1 - (pt_in.apex.im : ℝ)| ≤ (8000 * S_p.M : ℝ) + 25 := by
      rw [hpt_in_im0, sub_zero, hM_eq]
      exact abs_le.mpr ⟨by linarith only [hxq_b.2.2.1, hM1, hM_eq], by linarith only [hxq_b.2.2.2]⟩
    have hd_norm : ‖p2c xq - pt_in.apex.toComplex‖ ≤ 5500 + ((8000 * S_p.M : ℝ) + 25) := by
      have h1 : ‖p2c xq - pt_in.apex.toComplex‖ ≤ |(p2c xq - pt_in.apex.toComplex).re| + |(p2c xq - pt_in.apex.toComplex).im| := by
        have hsq : ‖p2c xq - pt_in.apex.toComplex‖ ^ 2 ≤
            (|(p2c xq - pt_in.apex.toComplex).re| + |(p2c xq - pt_in.apex.toComplex).im|) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith only [abs_nonneg (p2c xq - pt_in.apex.toComplex).re, abs_nonneg (p2c xq - pt_in.apex.toComplex).im,
            sq_abs (p2c xq - pt_in.apex.toComplex).re, sq_abs (p2c xq - pt_in.apex.toComplex).im]
        nlinarith only [hsq, norm_nonneg (p2c xq - pt_in.apex.toComplex),
          abs_nonneg (p2c xq - pt_in.apex.toComplex).re, abs_nonneg (p2c xq - pt_in.apex.toComplex).im]
      have hre_c : (p2c xq - pt_in.apex.toComplex).re = xq 0 - (pt_in.apex.re : ℝ) := rfl
      have him_c : (p2c xq - pt_in.apex.toComplex).im = xq 1 - (pt_in.apex.im : ℝ) := rfl
      rw [hre_c, him_c] at h1; linarith only [h1, hxq_x_abs, hxq_y_abs]
    have hrot_err : ‖(r_rel - 1) * (p2c xq - pt_in.apex.toComplex)‖ ≤ 1 / 100 := by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hd_norm]) (norm_nonneg _)) hrot_M
    have herr_im := (abs_le.mp (le_trans (Complex.abs_im_le_norm _) hrot_err)).1
    have hsi := (abs_le.mp hslide_im).1
    have hxp_im_eq : xp 1 - (pt_out.apex.im : ℝ) =
        (xq 1 - (pt_in.apex.im : ℝ)) + ((r_rel - 1) * (p2c xq - pt_in.apex.toComplex)).im +
        (VPort.unitFrame pt_out.a * ⟨t, t⟩).im := by
      have h := congrArg Complex.im hrel_eq
      have h1 : (r_rel * (p2c xq - pt_in.apex.toComplex)).im =
          (p2c xq - pt_in.apex.toComplex).im + ((r_rel - 1) * (p2c xq - pt_in.apex.toComplex)).im := by
        have : r_rel * (p2c xq - pt_in.apex.toComplex) =
            (p2c xq - pt_in.apex.toComplex) + (r_rel - 1) * (p2c xq - pt_in.apex.toComplex) := by ring
        rw [this, Complex.add_im]
      rw [Complex.add_im, h1] at h; exact h
    rw [hpt_in_im0] at hxp_im_eq
    linarith only [hxp_im_eq, hpt_out_im'.1, hge, herr_im, hsi, ht0, hxp_b.2.2.2]
  obtain ⟨j', hj', hre_lo, hre_hi, him_lo, hsep⟩ := cardPoly_inPort_sep_of_below_polyRegion hSq hxq_reg hy66
  have hjj : j' = j_in := by
    by_contra hne
    let pt' := S_q.inPorts[j']'hj'
    have hpt'_props := hSq.inPorts_props pt' (List.getElem_mem hj')
    have hpt'_im0 : (pt'.apex.im : ℝ) = 0 := by exact_mod_cast hpt'_props.2.1
    have ⟨hwx, _⟩ := vportCoord_xy_approx hpt'_props.2.2.a_ne_zero hpt'_props.2.2.arg_a_le pt'.apex.toComplex xq
    have hre_c : pt'.apex.toComplex.re = (pt'.apex.re : ℝ) := rfl
    have him_c : pt'.apex.toComplex.im = (pt'.apex.im : ℝ) := rfl
    rw [hre_c, him_c, hpt'_im0] at hwx
    have htx_hi : (S_q.rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hSq.rightProbeX_bounds.2
    have hxlo : (-3211 : ℝ) ≤ xq 0 := by
      have : (-3211 : ℝ) ≤ (if S_q.leftProbes.isEmpty then -3003 else -3211 : ℝ) := by split_ifs <;> norm_num
      linarith only [this, hxq_b.1]
    have hxhi : xq 0 ≤ 3210 := by
      have : (if S_q.rightProbes.isEmpty then 3003 else (S_q.rightProbeX : ℝ)) ≤ 3210 := by split_ifs <;> linarith only [htx_hi]
      linarith only [this, hxq_b.2.1]
    have hpt'_re1 : (-2200 : ℝ) ≤ (pt'.apex.re : ℝ) := by exact_mod_cast hpt'_props.1.1
    have hpt'_re2 : (pt'.apex.re : ℝ) ≤ -1800 := by exact_mod_cast hpt'_props.1.2
    have hdx_q : |xq 0 - (pt'.apex.re : ℝ)| ≤ 5500 := abs_le.mpr ⟨by linarith only [hxlo, hpt'_re2], by linarith only [hxhi, hpt'_re1]⟩
    have hdy_q : |xq 1 - 0| ≤ 70 := abs_le.mpr ⟨by linarith only [hxq_b.2.2.1], by linarith only [hy66]⟩
    have hwx' := abs_le.mp (le_trans hwx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx_q, hdy_q]))
    have hxq0_lo : (pt'.apex.re : ℝ) - 9.2 ≤ xq 0 := by linarith only [hwx'.2, hre_lo]
    have hxq0_hi : xq 0 ≤ (pt'.apex.re : ℝ) + 30.2 := by linarith only [hwx'.1, hre_hi]
    have hpt_in_re1 : (-2200 : ℝ) ≤ (pt_in.apex.re : ℝ) := by exact_mod_cast hpt_in_props.1.1
    have hpt_in_re2 : (pt_in.apex.re : ℝ) ≤ -1800 := by exact_mod_cast hpt_in_props.1.2
    have hd_re : |xq 0 - (pt_in.apex.re : ℝ)| ≤ 500 :=
      abs_le.mpr ⟨by linarith only [hxq0_lo, hpt'_re1, hpt_in_re2], by linarith only [hxq0_hi, hpt'_re2, hpt_in_re1]⟩
    have hd_im : |xq 1 - (pt_in.apex.im : ℝ)| ≤ 70 := by rw [hpt_in_im0]; exact hdy_q
    have hd_norm : ‖p2c xq - pt_in.apex.toComplex‖ ≤ 570 := by
      have h1 : ‖p2c xq - pt_in.apex.toComplex‖ ≤ |(p2c xq - pt_in.apex.toComplex).re| + |(p2c xq - pt_in.apex.toComplex).im| := by
        have hsq : ‖p2c xq - pt_in.apex.toComplex‖ ^ 2 ≤
            (|(p2c xq - pt_in.apex.toComplex).re| + |(p2c xq - pt_in.apex.toComplex).im|) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith only [abs_nonneg (p2c xq - pt_in.apex.toComplex).re, abs_nonneg (p2c xq - pt_in.apex.toComplex).im,
            sq_abs (p2c xq - pt_in.apex.toComplex).re, sq_abs (p2c xq - pt_in.apex.toComplex).im]
        nlinarith only [hsq, norm_nonneg (p2c xq - pt_in.apex.toComplex),
          abs_nonneg (p2c xq - pt_in.apex.toComplex).re, abs_nonneg (p2c xq - pt_in.apex.toComplex).im]
      have hre_c' : (p2c xq - pt_in.apex.toComplex).re = xq 0 - (pt_in.apex.re : ℝ) := rfl
      have him_c' : (p2c xq - pt_in.apex.toComplex).im = xq 1 - (pt_in.apex.im : ℝ) := rfl
      rw [hre_c', him_c'] at h1; linarith only [h1, hd_re, hd_im]
    have herr_rot : ‖(r_rel - 1) * (p2c xq - pt_in.apex.toComplex)‖ ≤ 1 / 1000 := by
      rw [norm_mul]; nlinarith only [mul_le_mul hrot_rel hd_norm (norm_nonneg _) (by norm_num)]
    have herr_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr_rot)
    have herr_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) herr_rot)
    have hxp_re_eq : xp 0 - (pt_out.apex.re : ℝ) =
        (xq 0 - (pt_in.apex.re : ℝ)) + ((r_rel - 1) * (p2c xq - pt_in.apex.toComplex)).re +
        (VPort.unitFrame pt_out.a * ⟨t, t⟩).re := by
      have h := congrArg Complex.re hrel_eq
      have h1 : (r_rel * (p2c xq - pt_in.apex.toComplex)).re =
          (p2c xq - pt_in.apex.toComplex).re + ((r_rel - 1) * (p2c xq - pt_in.apex.toComplex)).re := by
        have : r_rel * (p2c xq - pt_in.apex.toComplex) =
            (p2c xq - pt_in.apex.toComplex) + (r_rel - 1) * (p2c xq - pt_in.apex.toComplex) := by ring
        rw [this, Complex.add_re]
      rw [Complex.add_re, h1] at h; exact h
    have hxp_im_eq : xp 1 - (pt_out.apex.im : ℝ) =
        (xq 1 - (pt_in.apex.im : ℝ)) + ((r_rel - 1) * (p2c xq - pt_in.apex.toComplex)).im +
        (VPort.unitFrame pt_out.a * ⟨t, t⟩).im := by
      have h := congrArg Complex.im hrel_eq
      have h1 : (r_rel * (p2c xq - pt_in.apex.toComplex)).im =
          (p2c xq - pt_in.apex.toComplex).im + ((r_rel - 1) * (p2c xq - pt_in.apex.toComplex)).im := by
        have : r_rel * (p2c xq - pt_in.apex.toComplex) =
            (p2c xq - pt_in.apex.toComplex) + (r_rel - 1) * (p2c xq - pt_in.apex.toComplex) := by ring
        rw [this, Complex.add_im]
      rw [Complex.add_im, h1] at h; exact h
    have hsr := abs_le.mp hslide_re; have hsi := abs_le.mp hslide_im
    have hxp_y_gt : (8000 * S_p.M : ℝ) - 21.9 < xp 1 := by
      rw [hpt_in_im0] at hxp_im_eq
      linarith only [hxp_im_eq, hpt_out_im'.1, hxq_b.2.2.1, herr_im.1, hsi.1, ht0]
    obtain ⟨k', hk', hk_lo, hk_hi⟩ := cardPoly_outPort_box_of_above_polyRegion hSp hterm hxp_reg hxp_y_gt
    have hsep_k := hnonmatch j' hj' hne k' hk'
    have hdist_x : |xp 0 - ((pt_out.apex.re : ℝ) + ((pt'.apex.re : ℝ) - (pt_in.apex.re : ℝ)))| ≤ 32 :=
      abs_le.mpr ⟨by linarith only [hxp_re_eq, hxq0_lo, herr_re.1, hsr.1, ht0],
                  by linarith only [hxp_re_eq, hxq0_hi, herr_re.2, hsr.2, ht1]⟩
    have hdist_k : |xp 0 - ((S_p.outPorts[k']'hk').apex.re : ℝ)| ≤ 31 :=
      abs_le.mpr ⟨by linarith only [hk_lo], by linarith only [hk_hi]⟩
    have htri : |((pt_out.apex.re : ℝ) + (pt'.apex.re : ℝ) - (pt_in.apex.re : ℝ)) - ((S_p.outPorts[k']'hk').apex.re : ℝ)| ≤ 63 := by
      have h1 := abs_le.mp hdist_x; have h2 := abs_le.mp hdist_k
      exact abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
    linarith only [hsep_k, htri]
  subst hjj
  -- Active port `j_in`: `w_out = w_in + ⟨t, t⟩`!
  have hvc_eq : vportCoord pt_out.apex.toComplex (VPort.unitFrame pt_out.a) xp =
      vportCoord pt_in.apex.toComplex (VPort.unitFrame pt_in.a) xq + ⟨t, t⟩ := by
    unfold vportCoord
    rw [hrel_eq, mul_add]
    have hu_out_conj : starRingEnd ℂ (VPort.unitFrame pt_out.a) * VPort.unitFrame pt_out.a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_out_norm, one_pow, Complex.ofReal_one]
    have halign_rel : starRingEnd ℂ (VPort.unitFrame pt_out.a) * r_rel = starRingEnd ℂ (VPort.unitFrame pt_in.a) := by
      have h1 : VPort.unitFrame pt_out.a = r_rel * VPort.unitFrame pt_in.a := by
        have := congrArg (fun z => starRingEnd ℂ m_p.r * z) hrot_align
        calc VPort.unitFrame pt_out.a
            = (starRingEnd ℂ m_p.r * m_p.r) * VPort.unitFrame pt_out.a := by rw [hmp_conj, one_mul]
          _ = starRingEnd ℂ m_p.r * (m_p.r * VPort.unitFrame pt_out.a) := by ring
          _ = starRingEnd ℂ m_p.r * (m_q.r * VPort.unitFrame pt_in.a) := this
          _ = r_rel * VPort.unitFrame pt_in.a := by ring
      have h2 := congrArg (starRingEnd ℂ) h1
      simp only [map_mul] at h2
      have hr_norm : ‖r_rel‖ = 1 := by
        dsimp [r_rel]; rw [norm_mul, Complex.norm_conj, m_p.norm_r, m_q.norm_r, mul_one]
      have hr_conj : starRingEnd ℂ r_rel * r_rel = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr_norm, one_pow, Complex.ofReal_one]
      calc starRingEnd ℂ (VPort.unitFrame pt_out.a) * r_rel
          = (starRingEnd ℂ r_rel * starRingEnd ℂ (VPort.unitFrame pt_in.a)) * r_rel := by rw [h2]
        _ = (starRingEnd ℂ r_rel * r_rel) * starRingEnd ℂ (VPort.unitFrame pt_in.a) := by ring
        _ = starRingEnd ℂ (VPort.unitFrame pt_in.a) := by rw [hr_conj, one_mul]
    calc starRingEnd ℂ (VPort.unitFrame pt_out.a) * (r_rel * (p2c xq - pt_in.apex.toComplex)) +
          starRingEnd ℂ (VPort.unitFrame pt_out.a) * (VPort.unitFrame pt_out.a * ⟨t, t⟩)
        = (starRingEnd ℂ (VPort.unitFrame pt_out.a) * r_rel) * (p2c xq - pt_in.apex.toComplex) +
          (starRingEnd ℂ (VPort.unitFrame pt_out.a) * VPort.unitFrame pt_out.a) * ⟨t, t⟩ := by ring
      _ = starRingEnd ℂ (VPort.unitFrame pt_in.a) * (p2c xq - pt_in.apex.toComplex) + ⟨t, t⟩ := by
          rw [halign_rel, hu_out_conj, one_mul]
  set w_in := vportCoord pt_in.apex.toComplex (VPort.unitFrame pt_in.a) xq
  set w_out := vportCoord pt_out.apex.toComplex (VPort.unitFrame pt_out.a) xp
  have hw_nout : xp ∉ vportOpenSep pt_out.apex.toComplex (VPort.unitFrame pt_out.a) :=
    not_mem_vportOpenSep_of_mem_polyRegion hSp hterm hj_out hxp_reg
  have hw_nin : xq ∉ inPortOpenSep pt_in.apex.toComplex (VPort.unitFrame pt_in.a) :=
    not_mem_inPortOpenSep_of_mem_polyRegion hSq hj_in hxq_reg
  have hw_out_le : w_out.re + min |w_out.im| 11 ≤ 0 := by
    by_contra hgt; push Not at hgt
    exact hw_nout (vportOpenSep_mem_of_sep'
      (by have : w_out.re = w_in.re + t := by rw [hvc_eq]; rfl
          linarith only [this, hre_lo, ht0])
      (by have : w_out.re = w_in.re + t := by rw [hvc_eq]; rfl
          linarith only [this, hre_hi, ht1])
      (by have : w_out.im = w_in.im + t := by rw [hvc_eq]; rfl
          linarith only [this, him_lo, ht0])
      hgt)
  have hre_out_eq : w_out.re = w_in.re + t := by rw [hvc_eq]; rfl
  have him_out_eq : w_out.im = w_in.im + t := by rw [hvc_eq]; rfl
  have hlt11 : |w_out.im| < 11 := by
    by_contra h11; push Not at h11
    rw [min_eq_right h11] at hw_out_le
    linarith only [hw_out_le, hre_out_eq, hre_lo, ht0]
  rw [min_eq_left (le_of_lt hlt11)] at hw_out_le
  have hwin_neg : w_in.im < 0 := by
    by_contra hnn; push Not at hnn
    have hwout_nn : 0 ≤ w_out.im := by linarith only [him_out_eq, hnn, ht0]
    rw [abs_of_nonneg hwout_nn] at hw_out_le
    have hmin_le : min |w_in.im| 11 ≤ w_in.im := le_trans (min_le_left _ _) (le_of_eq (abs_of_nonneg hnn))
    linarith only [hw_out_le, hre_out_eq, him_out_eq, hsep, hmin_le, ht0]
  have hwout_neg : w_out.im < 0 := by
    rcases lt_trichotomy w_out.im 0 with hneg | hzero | hpos
    · exact hneg
    · exfalso
      rw [hzero, abs_zero, add_zero] at hw_out_le
      have hwin_re_lt : w_in.re < 0 := by linarith only [hw_out_le, hre_out_eq, ht0]
      have hwin_im_gt : -2.9 < w_in.im := by linarith only [him_out_eq, hzero, ht1]
      have hwin_im_lt : w_in.im < 2.9 := by linarith only [hwin_neg]
      exact hw_nin (Or.inl (Or.inl (Or.inr ⟨by linarith only [hre_lo], hwin_re_lt, hwin_im_gt, hwin_im_lt⟩)))
    · exfalso
      rw [abs_of_pos hpos] at hw_out_le
      have hmin_le : min |w_in.im| 11 ≤ -w_in.im := le_trans (min_le_left _ _) (le_of_eq (abs_of_neg hwin_neg))
      linarith only [hw_out_le, hre_out_eq, him_out_eq, hsep, hmin_le, hpos]
  have hw_eq_in : w_in.re = w_in.im := by
    rw [abs_of_neg hwout_neg] at hw_out_le
    have hmin_le : min |w_in.im| 11 ≤ -w_in.im := le_trans (min_le_left _ _) (le_of_eq (abs_of_neg hwin_neg))
    linarith only [hw_out_le, hre_out_eq, him_out_eq, hsep, hmin_le]
  have hw_eq_out : w_out.re = w_out.im := by linarith only [hre_out_eq, him_out_eq, hw_eq_in]
  have hwin_re_neg : w_in.re < 0 := by linarith only [hw_eq_in, hwin_neg]
  have hwout_re_neg : w_out.re < 0 := by linarith only [hw_eq_out, hwout_neg]
  have hwin_im_29 : w_in.im ≤ -2.9 := by
    by_contra hgt; push Not at hgt
    exact hw_nin (Or.inl (Or.inl (Or.inr ⟨by linarith only [hre_lo], hwin_re_neg, hgt, by linarith only [hwin_neg]⟩)))
  have hwout_re_lo : -9.1 ≤ w_out.re := by linarith only [hre_out_eq, hre_lo, ht0]
  have hwout_im_lo : -20.1 ≤ w_out.im := by linarith only [him_out_eq, him_lo, ht0]
  have hin_seg := inPort_carrier_lower_desig_of_w hSq hj_in hxq_reg hre_lo hwin_re_neg him_lo hwin_im_29 hw_eq_in
  have hout_seg := outPort_carrier_lower_desig_of_w hSp hterm hj_out hxp_reg hwout_re_lo hwout_re_neg hwout_im_lo hwout_neg hw_eq_out
  exact hchar x hout_seg hin_seg

/-! ## Section 4: Joint Verification (`k = 0 .. 2*W.n+1`), Inductive Gluing & Main Theorems -/

private lemma compState_step_rel_rot' (W : PairedReturnWord) (hW : PairedDataSetting W)
    (b : Fin W.n → Bool) {k : ℕ} (hk : k < (W.fullSeq b).length) :
    let r_rel : ℂ := starRingEnd ℂ (compState W b k).2 * (compState W b (k + 1)).2
    ‖r_rel - 1‖ ≤ 1 / 10 ^ 10 ∧
    ‖r_rel - 1‖ * ((8000 * (halfSlabCount W : ℝ)) + 6000) ≤ 1 / 100 := by
  intro r_rel
  set m := (W.fullSeq b)[k]'hk
  have hm_mem : m ∈ W.fullSeq b := List.getElem_mem hk
  have hstep := compState_succ W b hk
  have hr_eq : r_rel = m.v.toComplex / ‖m.v.toComplex‖ := by
    dsimp only [r_rel]; rw [hstep]; simp only [RatMotion.act]
    have hconj : starRingEnd ℂ (compState W b k).2 * (compState W b k).2 = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, compState_snd_norm W b k, one_pow, Complex.ofReal_one]
    calc starRingEnd ℂ (compState W b k).2 * ((compState W b k).2 * (m.v.toComplex / ↑‖m.v.toComplex‖))
        = (starRingEnd ℂ (compState W b k).2 * (compState W b k).2) * (m.v.toComplex / ↑‖m.v.toComplex‖) := by ring
      _ = m.v.toComplex / ↑‖m.v.toComplex‖ := by rw [hconj, one_mul]
  have hnorm_r : ‖r_rel‖ = 1 := by
    rw [hr_eq]
    have hpos : 0 < ‖m.v.toComplex‖ := GaussianRat.norm_toComplex_pos m.v_ne_zero
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), div_self (ne_of_gt hpos)]
  have harg_m : |Complex.arg m.v.toComplex| ≤ 4 * W.eps ^ 4 := hW.motion_angle_le b hm_mem
  have harg_r : |Complex.arg r_rel| ≤ 4 * W.eps ^ 4 := by
    rw [hr_eq]
    have hpos : 0 < ‖m.v.toComplex‖ := GaussianRat.norm_toComplex_pos m.v_ne_zero
    have heq : m.v.toComplex / (‖m.v.toComplex‖ : ℂ) = ((‖m.v.toComplex‖⁻¹ : ℝ) : ℂ) * m.v.toComplex := by
      rw [div_eq_inv_mul]; push_cast; ring
    rw [heq, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
    exact harg_m
  have hrm : ‖r_rel - 1‖ ≤ 4 * W.eps ^ 4 := le_trans (norm_sub_one_le_abs_arg hnorm_r) harg_r
  have heps_pos : 0 < W.eps := Forcing.eps_pos W
  have heps_lt : W.eps < 1 / 10 ^ 7 := by
    have := Forcing.eps_lt_inv_1e7 W; norm_num at this ⊢; exact this
  have h4 : W.eps ^ 4 ≤ (1 / 10 ^ 7) ^ 4 := pow_le_pow_left₀ (le_of_lt heps_pos) (le_of_lt heps_lt) 4
  have h3 : W.eps ^ 3 ≤ (1 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (le_of_lt heps_pos) (le_of_lt heps_lt) 3
  have hH_eq : (8000 * (halfSlabCount W : ℝ)) = W.height := cardSpec_height_eq W
  have hW_eps_H : W.eps * W.height = 10 ^ 8 := by
    unfold PairedReturnWord.height PairedReturnWord.eps
    have hL : 0 < W.Lambda := W.Lambda_pos
    field_simp [hL.ne']
  constructor
  · nlinarith only [hrm, h4]
  · rw [hH_eq]
    have h1 : 4 * W.eps ^ 4 * (W.height + 6000) = 4 * W.eps ^ 3 * (W.eps * W.height) + 24000 * W.eps ^ 4 := by ring
    have h2 : ‖r_rel - 1‖ * (W.height + 6000) ≤ 4 * W.eps ^ 4 * (W.height + 6000) :=
      mul_le_mul_of_nonneg_right hrm (by linarith only [Forcing.height_ge_8000 W])
    rw [h1, hW_eps_H] at h2
    nlinarith only [h2, h3, h4]

private lemma sShiftQ_succ' (k : ℕ) : sShiftQ (k + 1) = -sShiftQ k := by
  unfold sShiftQ
  have : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases this with h | h <;> simp [Nat.add_mod, h]

/-- Joint `k = 0` (`.frame` vs `.card 0 (b 0)`) interior disjointness AND exact single-segment
`polyRegion` intersection for `0 < δ ≤ 1 / 500`. -/
lemma motionEta_frame_card0_joint (W : PairedReturnWord) (hW : PairedDataSetting W)
    (b : Fin W.n → Bool) (_hacc : W.AcceptsChoice W.height b)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 500) :
    let q : Forcing.PieceId W := .card ⟨0, W.hn⟩ (b ⟨0, W.hn⟩)
    let Q0 := (motionEta W b δ .frame).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW .frame)
    let Q1 := (motionEta W b δ q).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW q)
    Disjoint Q0.polyInt Q1.polyInt ∧ ∃ a b : Plane, a ≠ b ∧ Q0.polyRegion ∩ Q1.polyRegion = segment ℝ a b := by
  intro q Q0 Q1
  have hq_ne : q ≠ .frame := by simp [q]
  have hSq := validCardSpec_ofPieceEta W hW q hq_ne
  have hstep_q : compStep W b q = 1 := by simp [compStep, q]
  have hshift1 : jointShiftVec W b δ (compStep W b q) = jointUnitFrame W b ⟨0, by omega⟩ * ⟨δ, δ⟩ := by
    have h := jointShiftVec_succ W b δ (by omega : 0 < 2 * W.n + 1)
    rw [jointShiftVec_zero, sub_zero] at h
    rwa [hstep_q]
  have hu0_eq : jointUnitFrame W b ⟨0, by omega⟩ = VPort.unitFrame (tagRotQ W 1) := by
    unfold jointUnitFrame; simp [compState_zero]
  have hadm_root := admissible_root W
  have hu0_norm : ‖VPort.unitFrame (tagRotQ W 1)‖ = 1 := norm_unitFrame_eq_one hadm_root.a_ne_zero
  have hm1_eq : ∀ y : Plane, (motionEta W b δ q).toPlaneRigid.apply y =
      y + c2p (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩) := by
    intro y
    rw [motionEta_apply_eq, hshift1, hu0_eq]
    have hm0 : (compMotionEta0 W b q).toPlaneRigid.apply y = y := by
      rw [← c2p_p2c y, Forcing.RigidMotion.toPlaneRigid_apply]
      conv_rhs => rw [← c2p_p2c y]
      congr 1; simp [compMotionEta0, compMotion, q, compState_zero, Forcing.RigidMotion.apply]
    rw [hm0]
  have hm1_inv_eq : ∀ x : Plane, (motionEta W b δ q).toPlaneRigid.inv.apply x =
      x - c2p (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩) := by
    intro x
    have h1 := (motionEta W b δ q).toPlaneRigid.right_inv x
    rw [hm1_eq] at h1
    exact eq_sub_of_add_eq h1
  have hzero_not_mk : ⟨0, W.hn⟩ ∉ W.marked := by
    intro hmem
    have hlt := hmark_strict ⟨0, W.hn⟩ hmem
    have h0 : (W.fwdState W.height b 0 (Nat.le_of_lt W.hn)).1.re = 0 := by
      simp [PairedReturnWord.fwdState, execMotions]
    linarith
  have hshift_small : ‖VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩‖ ≤ 1 / 100 := by
    rw [norm_mul, hu0_norm, one_mul]
    have hsq : ‖(⟨δ, δ⟩ : ℂ)‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hδ0, hδ1]
    nlinarith only [hsq, norm_nonneg (⟨δ, δ⟩ : ℂ)]
  have hshift_re := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hshift_small)
  have hshift_im := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hshift_small)
  have hHtop_eq : ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 =
      ((2 * W.n + 2 : ℕ) : ℝ) * W.height + 21 := by rw [heightNat_eq_word_height]
  have hH : 8000 ≤ W.height := Forcing.height_ge_8000 W
  have hH_eq : (8000 * ((cardSpecOfPieceEta W q).M : ℝ)) = W.height := by
    rw [cardSpecOfPieceEta_M]; exact cardSpec_height_eq W
  have hin_eq : (cardSpecOfPieceEta W q).inPorts =
      [⟨⟨-2000 + sShiftQ 1, 0⟩, tagRotQ W (W.n + 3)⟩, ⟨⟨-2000, 0⟩, tagRotQ W 1⟩] := by
    simp [cardSpecOfPieceEta, cardSpecOfPiece, q]
  have hj_in : 1 < (cardSpecOfPieceEta W q).inPorts.length := by rw [hin_eq]; simp
  have hin_eq' : (cardSpecOfPieceEta W q).inPorts =
      [⟨⟨-2200, 0⟩, tagRotQ W (W.n + 3)⟩, ⟨⟨-2000, 0⟩, tagRotQ W 1⟩] := by
    rw [hin_eq]
    have hs1 : sShiftQ 1 = -200 := by decide
    rw [hs1]
    congr 2
    apply GaussianRat.ext <;> norm_num
  have hpt0_of_eq : ∀ {l : List CardPortSpec} {x y : CardPortSpec},
      l = [x, y] → ∀ (h : 0 < l.length), l[0]'h = x := by
    rintro l x y rfl h; rfl
  have hpt1 : (cardSpecOfPieceEta W q).inPorts[1]'hj_in = ⟨rootApexQ, tagRotQ W 1⟩ := by
    simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, q]
    rfl
  -- Part 1: Disjointness of `Q0.polyInt` and `Q1.polyInt`:
  have hdisj : Disjoint Q0.polyInt Q1.polyInt := by
    dsimp [Q0, Q1]
    rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
    rw [Set.disjoint_left]
    intro x hxF hxQ
    simp only [pieceSimplePolyEta, ↓reduceDIte] at hxF
    simp only [pieceSimplePolyEta, dif_neg hq_ne] at hxQ
    have hxF' : x ∈ (framePoly W hW).toSimplePolygon.polyInt := by
      simpa [motionEta_frame_apply] using hxF
    rcases hxQ with ⟨xq, hxq_in, hxq_eq⟩
    have hxq_sub : xq = x - c2p (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩) := by
      rw [← hxq_eq, hm1_eq]; simp
    have hxb := (cardPoly_xy_bounds hSq).2 xq hxq_in
    have hxq_x : -3003 < xq 0 ∧ xq 0 < 3003 := by
      have hm_false : (!(b ⟨0, W.hn⟩) && decide (⟨0, W.hn⟩ ∈ W.marked)) = false := by
        simp [hzero_not_mk]
      have hx_b := hxb.1; have hx_t := hxb.2.1
      simp only [cardSpecOfPieceEta, cardSpecOfPiece, q, hm_false, Bool.false_eq_true, ↓reduceIte] at hx_b hx_t
      exact ⟨hx_b, hx_t⟩
    have hx_x : -3210 < x 0 ∧ x 0 < 3210 := by
      have hx0 : x 0 = xq 0 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).re := by rw [← hxq_eq, hm1_eq]; rfl
      rw [hx0]; exact ⟨by linarith only [hxq_x.1, hshift_re.1], by linarith only [hxq_x.2, hshift_re.2]⟩
    have hx_top : x 1 < ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
      have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
      rw [hx1, hHtop_eq]
      have hqt : xq 1 < W.height + 18.05 := by rw [← hH_eq]; exact hxb.2.2.2
      have h2n : (2 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * W.n + 2)
      nlinarith only [hqt, hshift_im.2, h2n, hH]
    have hxq_bot : -20.05 < xq 1 := hxb.2.2.1
    by_cases hy19 : 18.8 < x 1
    · have hmem : x ∈ frameOpenVoid W :=
        Or.inl (Or.inl (Or.inl ⟨hx_x.1, hx_x.2, by linarith only [hy19], hx_top⟩))
      exact Set.disjoint_left.mp (Schoenflies.disjoint_inside_outside (C := (framePoly W hW).poly.carrier))
        hxF' (frameOpenVoid_subset_outside W hW hmem)
    · have hy19' : xq 1 < 19 := by
        have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
        linarith only [hy19, hx1, hshift_im.1]
      obtain ⟨j, hj, hre_lo, hre_hi, him_lo, hsep⟩ := cardPoly_inPort_sep_of_below hSq hxq_in (by linarith only [hy19'])
      have hj2 : j < 2 := by rw [hin_eq] at hj; simpa using hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have hpt0 : (cardSpecOfPieceEta W q).inPorts[0]'hj = ⟨⟨-2200, 0⟩, tagRotQ W (W.n + 3)⟩ :=
          hpt0_of_eq hin_eq' hj
        rw [hpt0] at hre_lo hre_hi him_lo
        have hadm0 : VPort.AdmissibleParams (tagRotQ W (W.n + 3)) (cardSpecOfPieceEta W q).g := by
          have := (hSq.inPorts_props _ (List.getElem_mem hj)).2.2
          rwa [hpt0] at this
        have ⟨hwx, _⟩ := vportCoord_xy_approx hadm0.a_ne_zero hadm0.arg_a_le (⟨-2200, 0⟩ : GaussianRat).toComplex xq
        have hrx : (⟨-2200, 0⟩ : GaussianRat).toComplex.re = -2200 := by change ((-2200 : ℚ) : ℝ) = -2200; norm_num
        have hry : (⟨-2200, 0⟩ : GaussianRat).toComplex.im = 0 := by change ((0 : ℚ) : ℝ) = 0; norm_num
        rw [hrx, hry] at hwx
        have hdx : |xq 0 - (-2200)| ≤ 5500 := abs_le.mpr ⟨by linarith only [hxq_x.1], by linarith only [hxq_x.2]⟩
        have hdy : |xq 1 - 0| ≤ 25 := abs_le.mpr ⟨by linarith only [hxq_bot], by linarith only [hy19']⟩
        have hwx' := abs_le.mp (le_trans hwx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx, hdy]))
        have hx0_hi : x 0 < -2030.5 := by
          have hx0 : x 0 = xq 0 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).re := by rw [← hxq_eq, hm1_eq]; rfl
          linarith only [hwx'.1, hre_hi, hx0, hshift_re.2]
        have hx1_bot : -21 < x 1 := by
          have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
          linarith only [hxq_bot, hx1, hshift_im.1]
        have hmem : x ∈ frameOpenVoid W :=
          Or.inl (Or.inl (Or.inr ⟨hx_x.1, hx0_hi, hx1_bot, by linarith only [hy19]⟩))
        exact Set.disjoint_left.mp (Schoenflies.disjoint_inside_outside (C := (framePoly W hW).poly.carrier))
          hxF' (frameOpenVoid_subset_outside W hW hmem)
      · rw [hpt1] at hre_lo hre_hi him_lo hsep
        have hvc_eq : vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x =
            vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq + ⟨δ, δ⟩ := by
          have hx_c : p2c x = p2c xq + VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩ := by
            rw [← hxq_eq, hm1_eq]; apply Complex.ext <;> simp [p2c, c2p]
          unfold vportCoord; rw [hx_c]
          have hcu : starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) * VPort.unitFrame (tagRotQ W 1) = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu0_norm, one_pow, Complex.ofReal_one]
          calc starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) *
                (p2c xq + VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩ - rootApexQ.toComplex)
              = starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) * (p2c xq - rootApexQ.toComplex) +
                (starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) * VPort.unitFrame (tagRotQ W 1)) * ⟨δ, δ⟩ := by ring
            _ = vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq + ⟨δ, δ⟩ := by
                rw [hcu, one_mul]; rfl
        have hsep' := vport_slide_preserves_sep (le_of_lt hδ0) (by linarith only [hδ1]) hre_lo hre_hi him_lo hsep
        have ⟨_, hwy⟩ := vportCoord_xy_approx hadm_root.a_ne_zero hadm_root.arg_a_le rootApexQ.toComplex x
        have hrx : rootApexQ.toComplex.re = -2000 := by unfold rootApexQ; change ((-2000 : ℚ) : ℝ) = -2000; norm_num
        have hry : rootApexQ.toComplex.im = 0 := by unfold rootApexQ; change ((0 : ℚ) : ℝ) = 0; norm_num
        rw [hrx, hry] at hwy
        have hdx : |x 0 - (-2000)| ≤ 5500 := abs_le.mpr ⟨by linarith only [hx_x.1], by linarith only [hx_x.2]⟩
        have hdy : |x 1 - 0| ≤ 25 := by
          have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
          exact abs_le.mpr ⟨by linarith only [hxq_bot, hx1, hshift_im.1], by linarith only [hy19]⟩
        have hwy' := abs_le.mp (le_trans hwy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx, hdy]))
        have him_hi : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x).im < 19.5 := by
          linarith only [hwy'.2, hy19]
        have hre_hi' : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x).re < 30.5 := by
          have hre_eq : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x).re =
              (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq).re + δ := by
            rw [hvc_eq]; rfl
          linarith only [hre_eq, hre_hi, hδ1]
        have him_lo' : -20.5 < (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x).im := by
          have him_eq : (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x).im =
              (vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq).im + δ := by
            rw [hvc_eq]; rfl
          linarith only [him_eq, him_lo, hδ0]
        have hmem : x ∈ frameRootOpenSep rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) :=
          frameRootOpenSep_mem_of_sep (by rw [← hvc_eq] at hsep'; exact hsep'.1) hre_hi'
            him_lo' him_hi (by rw [← hvc_eq] at hsep'; exact hsep'.2.2.2)
        exact Set.disjoint_left.mp (Schoenflies.disjoint_inside_outside (C := (framePoly W hW).poly.carrier))
          hxF' (framePoly_rootPort_vportOpenSep_subset_outside W hW hmem)
  -- Part 2: Exact single-segment `Q0.polyRegion ∩ Q1.polyRegion = segment ℝ a b`:
  refine ⟨hdisj, ?_⟩
  have hInEdge := cardPoly_inPort_lower_edge hSq hj_in
  rw [hpt1] at hInEdge
  have hral : (motionEta W b δ .frame).r * VPort.unitFrame (tagRotQ W 1) =
      (motionEta W b δ q).r * VPort.unitFrame (tagRotQ W 1) := by
    simp [motionEta, compMotionEta0, compMotion, q, compState_zero]
  have hapx : (motionEta W b δ q).apply rootApexQ.toComplex -
      (motionEta W b δ .frame).apply rootApexQ.toComplex =
      ((motionEta W b δ .frame).r * VPort.unitFrame (tagRotQ W 1)) * ⟨δ, δ⟩ := by
    have hm_f : (motionEta W b δ .frame).t = 0 ∧ (motionEta W b δ .frame).r = 1 := by
      simp [motionEta, compMotionEta0, compMotion, compStep, jointShiftVec_zero]
    have hm_q : (motionEta W b δ q).t = (compMotionEta0 W b q).t + jointShiftVec W b δ (compStep W b q) := by
      simp [motionEta, q]
    have hm0_q : (compMotionEta0 W b q).t = 0 ∧ (compMotionEta0 W b q).r = 1 := by
      simp [compMotionEta0, compMotion, q, compState_zero]
    have hm_qr : (motionEta W b δ q).r = 1 := by simp [motionEta, hm0_q.2]
    rw [Forcing.RigidMotion.apply, Forcing.RigidMotion.apply, hm_f.1, hm_f.2, hm_q, hm_qr, hm0_q.1, hshift1, hu0_eq]
    ring
  obtain ⟨a, b_pt, hab, hsub_seg, hchar⟩ := lower_desig_edges_inter_eq_segment
    hadm_root (by have := (hSq.inPorts_props _ (List.getElem_mem hj_in)).2.2; rwa [hpt1] at this)
    (framePoly_rootOutLower_edge W hW) hInEdge hral hδ0 (by linarith only [hδ1]) hapx
  refine ⟨a, b_pt, hab, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxF, hxQ⟩
    dsimp [Q0, Q1] at hxF hxQ
    rw [PlaneRigidMotion.polyRegion_mapSimplePolygon] at hxF hxQ
    simp only [pieceSimplePolyEta, ↓reduceDIte] at hxF
    simp only [pieceSimplePolyEta, dif_neg hq_ne] at hxQ
    have hxF' : x ∈ (framePoly W hW).toSimplePolygon.polyRegion := by
      simpa [motionEta_frame_apply] using hxF
    rcases hxQ with ⟨xq, hxq_reg, hxq_eq⟩
    have hxq_b := (cardPoly_xy_bounds hSq).1 xq hxq_reg
    have hxq_x : -3003 ≤ xq 0 ∧ xq 0 ≤ 3003 := by
      have hm_false : (!(b ⟨0, W.hn⟩) && decide (⟨0, W.hn⟩ ∈ W.marked)) = false := by
        simp [hzero_not_mk]
      have hx_b := hxq_b.1; have hx_t := hxq_b.2.1
      simp only [cardSpecOfPieceEta, cardSpecOfPiece, q, hm_false, Bool.false_eq_true, ↓reduceIte] at hx_b hx_t
      exact ⟨hx_b, hx_t⟩
    have hx_x : -3210 < x 0 ∧ x 0 < 3210 := by
      have hx0 : x 0 = xq 0 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).re := by rw [← hxq_eq, hm1_eq]; rfl
      rw [hx0]; exact ⟨by linarith only [hxq_x.1, hshift_re.1], by linarith only [hxq_x.2, hshift_re.2]⟩
    have hx_top : x 1 < ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
      have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
      rw [hx1, hHtop_eq]
      have hqt : xq 1 ≤ W.height + 18.05 := by rw [← hH_eq]; exact hxq_b.2.2.2
      have h2n : (2 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * W.n + 2)
      nlinarith only [hqt, hshift_im.2, h2n, hH]
    have hxq_bot : -20.05 ≤ xq 1 := hxq_b.2.2.1
    have hy188 : x 1 ≤ 18.8 := by
      by_contra hgt; push Not at hgt
      have hmem : x ∈ frameOpenVoid W :=
        Or.inl (Or.inl (Or.inl ⟨hx_x.1, hx_x.2, by linarith only [hgt], hx_top⟩))
      have hout := frameOpenVoid_subset_outside W hW hmem
      have hcompl : x ∈ ((framePoly W hW).toSimplePolygon.polyRegion)ᶜ := by
        rw [SimplePolygon.compl_polyRegion_eq_outside]; exact hout
      exact hcompl hxF'
    have hy19' : xq 1 < 19 := by
      have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
      linarith only [hy188, hx1, hshift_im.1]
    obtain ⟨j, hj, hre_lo, hre_hi, him_lo, hsep⟩ :=
      cardPoly_inPort_sep_of_below_polyRegion hSq hxq_reg (by linarith only [hy19'])
    have hj2 : j < 2 := by rw [hin_eq] at hj; simpa using hj
    have hj1 : j = 1 := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exfalso
        have hpt0 : (cardSpecOfPieceEta W q).inPorts[0]'hj = ⟨⟨-2200, 0⟩, tagRotQ W (W.n + 3)⟩ :=
          hpt0_of_eq hin_eq' hj
        rw [hpt0] at hre_lo hre_hi him_lo
        have hadm0 : VPort.AdmissibleParams (tagRotQ W (W.n + 3)) (cardSpecOfPieceEta W q).g := by
          have := (hSq.inPorts_props _ (List.getElem_mem hj)).2.2
          rwa [hpt0] at this
        have ⟨hwx, _⟩ := vportCoord_xy_approx hadm0.a_ne_zero hadm0.arg_a_le (⟨-2200, 0⟩ : GaussianRat).toComplex xq
        have hrx : (⟨-2200, 0⟩ : GaussianRat).toComplex.re = -2200 := by change ((-2200 : ℚ) : ℝ) = -2200; norm_num
        have hry : (⟨-2200, 0⟩ : GaussianRat).toComplex.im = 0 := by change ((0 : ℚ) : ℝ) = 0; norm_num
        rw [hrx, hry] at hwx
        have hdx : |xq 0 - (-2200)| ≤ 5500 := abs_le.mpr ⟨by linarith only [hxq_x.1], by linarith only [hxq_x.2]⟩
        have hdy : |xq 1 - 0| ≤ 25 := abs_le.mpr ⟨by linarith only [hxq_bot], by linarith only [hy19']⟩
        have hwx' := abs_le.mp (le_trans hwx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx, hdy]))
        have hx0_hi : x 0 < -2030.5 := by
          have hx0 : x 0 = xq 0 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).re := by rw [← hxq_eq, hm1_eq]; rfl
          linarith only [hwx'.1, hre_hi, hx0, hshift_re.2]
        have hx1_bot : -21 < x 1 := by
          have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
          linarith only [hxq_bot, hx1, hshift_im.1]
        have hmem : x ∈ frameOpenVoid W :=
          Or.inl (Or.inl (Or.inr ⟨hx_x.1, hx0_hi, hx1_bot, by linarith only [hy188]⟩))
        have hcompl : x ∈ ((framePoly W hW).toSimplePolygon.polyRegion)ᶜ := by
          rw [SimplePolygon.compl_polyRegion_eq_outside]; exact frameOpenVoid_subset_outside W hW hmem
        exact hcompl hxF'
      · rfl
    subst hj1
    rw [hpt1] at hre_lo hre_hi him_lo hsep
    have hvc_eq : vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x =
        vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq + ⟨δ, δ⟩ := by
      have hx_c : p2c x = p2c xq + VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩ := by
        rw [← hxq_eq, hm1_eq]; apply Complex.ext <;> simp [p2c, c2p]
      unfold vportCoord; rw [hx_c]
      have hcu : starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) * VPort.unitFrame (tagRotQ W 1) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu0_norm, one_pow, Complex.ofReal_one]
      calc starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) *
            (p2c xq + VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩ - rootApexQ.toComplex)
          = starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) * (p2c xq - rootApexQ.toComplex) +
            (starRingEnd ℂ (VPort.unitFrame (tagRotQ W 1)) * VPort.unitFrame (tagRotQ W 1)) * ⟨δ, δ⟩ := by ring
        _ = vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq + ⟨δ, δ⟩ := by
            rw [hcu, one_mul]; rfl
    set w_in := vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) xq
    set w_out := vportCoord rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) x
    have hre_out_eq : w_out.re = w_in.re + δ := by rw [hvc_eq]; rfl
    have him_out_eq : w_out.im = w_in.im + δ := by rw [hvc_eq]; rfl
    have hw_nout : x ∉ frameRootOpenSep rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) :=
      not_mem_frameRootOpenSep_of_mem_polyRegion W hW hxF'
    have hw_nin : xq ∉ inPortOpenSep rootApexQ.toComplex (VPort.unitFrame (tagRotQ W 1)) := by
      have h := not_mem_inPortOpenSep_of_mem_polyRegion hSq hj_in hxq_reg
      rwa [hpt1] at h
    have ⟨_, hwy⟩ := vportCoord_xy_approx hadm_root.a_ne_zero hadm_root.arg_a_le rootApexQ.toComplex x
    have hrx : rootApexQ.toComplex.re = -2000 := by unfold rootApexQ; change ((-2000 : ℚ) : ℝ) = -2000; norm_num
    have hry : rootApexQ.toComplex.im = 0 := by unfold rootApexQ; change ((0 : ℚ) : ℝ) = 0; norm_num
    rw [hrx, hry] at hwy
    have hdx : |x 0 - (-2000)| ≤ 5500 := abs_le.mpr ⟨by linarith only [hx_x.1], by linarith only [hx_x.2]⟩
    have hdy : |x 1 - 0| ≤ 25 := by
      have hx1 : x 1 = xq 1 + (VPort.unitFrame (tagRotQ W 1) * ⟨δ, δ⟩).im := by rw [← hxq_eq, hm1_eq]; rfl
      exact abs_le.mpr ⟨by linarith only [hxq_bot, hx1, hshift_im.1], by linarith only [hy188]⟩
    have hwy' := abs_le.mp (le_trans hwy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx, hdy]))
    have him_hi_out : w_out.im < 19.5 := by linarith only [hwy'.2, hy188]
    have hw_out_le : w_out.re + min |w_out.im| 11 ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hw_nout (frameRootOpenSep_mem_of_sep
        (by linarith only [hre_out_eq, hre_lo, hδ0])
        (by linarith only [hre_out_eq, hre_hi, hδ1])
        (by linarith only [him_out_eq, him_lo, hδ0])
        him_hi_out hgt)
    have hlt11 : |w_out.im| < 11 := by
      by_contra h11; push Not at h11
      rw [min_eq_right h11] at hw_out_le
      linarith only [hw_out_le, hre_out_eq, hre_lo, hδ0]
    rw [min_eq_left (le_of_lt hlt11)] at hw_out_le
    have hwin_neg : w_in.im < 0 := by
      by_contra hnn; push Not at hnn
      have hwout_nn : 0 ≤ w_out.im := by linarith only [him_out_eq, hnn, hδ0]
      rw [abs_of_nonneg hwout_nn] at hw_out_le
      have hmin_le : min |w_in.im| 11 ≤ w_in.im := le_trans (min_le_left _ _) (le_of_eq (abs_of_nonneg hnn))
      linarith only [hw_out_le, hre_out_eq, him_out_eq, hsep, hmin_le, hδ0]
    have hwout_neg : w_out.im < 0 := by
      rcases lt_trichotomy w_out.im 0 with hneg | hzero | hpos
      · exact hneg
      · exfalso
        rw [hzero, abs_zero, add_zero] at hw_out_le
        have hwin_re_lt : w_in.re < 0 := by linarith only [hw_out_le, hre_out_eq, hδ0]
        have hwin_im_gt : -2.9 < w_in.im := by linarith only [him_out_eq, hzero, hδ1]
        have hwin_im_lt : w_in.im < 2.9 := by linarith only [hwin_neg]
        exact hw_nin (Or.inl (Or.inl (Or.inr ⟨by linarith only [hre_lo], hwin_re_lt, hwin_im_gt, hwin_im_lt⟩)))
      · exfalso
        rw [abs_of_pos hpos] at hw_out_le
        have hmin_le : min |w_in.im| 11 ≤ -w_in.im := le_trans (min_le_left _ _) (le_of_eq (abs_of_neg hwin_neg))
        linarith only [hw_out_le, hre_out_eq, him_out_eq, hsep, hmin_le, hpos]
    have hw_eq_in : w_in.re = w_in.im := by
      rw [abs_of_neg hwout_neg] at hw_out_le
      have hmin_le : min |w_in.im| 11 ≤ -w_in.im := le_trans (min_le_left _ _) (le_of_eq (abs_of_neg hwin_neg))
      linarith only [hw_out_le, hre_out_eq, him_out_eq, hsep, hmin_le]
    have hw_eq_out : w_out.re = w_out.im := by linarith only [hre_out_eq, him_out_eq, hw_eq_in]
    have hwin_re_neg : w_in.re < 0 := by linarith only [hw_eq_in, hwin_neg]
    have hwout_re_neg : w_out.re < 0 := by linarith only [hw_eq_out, hwout_neg]
    have hwin_im_29 : w_in.im ≤ -2.9 := by
      by_contra hgt; push Not at hgt
      exact hw_nin (Or.inl (Or.inl (Or.inr ⟨by linarith only [hre_lo], hwin_re_neg, hgt, by linarith only [hwin_neg]⟩)))
    have hwout_re_lo : -9.1 ≤ w_out.re := by linarith only [hre_out_eq, hre_lo, hδ0]
    have hwout_im_lo : -20.1 ≤ w_out.im := by linarith only [him_out_eq, him_lo, hδ0]
    have hin_seg := inPort_carrier_lower_desig_of_w hSq hj_in hxq_reg hre_lo hwin_re_neg him_lo hwin_im_29 hw_eq_in
    rw [hpt1] at hin_seg
    have hout_seg := frame_carrier_lower_desig_of_w W hW hxF' hwout_re_lo hwout_re_neg hwout_im_lo hwout_neg hw_eq_out
    have hxp_inv : (motionEta W b δ .frame).toPlaneRigid.inv.apply x = x := by
      have h2 : (motionEta W b δ .frame).toPlaneRigid.inv.apply ((motionEta W b δ .frame).toPlaneRigid.apply x) = x :=
        (motionEta W b δ .frame).toPlaneRigid.left_inv x
      rwa [motionEta_frame_apply] at h2
    have hxq_inv : (motionEta W b δ q).toPlaneRigid.inv.apply x = xq := by
      rw [← hxq_eq, (motionEta W b δ q).toPlaneRigid.left_inv]
    exact hchar x (by rwa [hxp_inv]) (by rwa [hxq_inv])
  · dsimp [Q0, Q1]
    simp only [pieceSimplePolyEta, ↓reduceDIte, dif_neg hq_ne]
    exact hsub_seg

/-- Joint `k` (`0 ≤ k ≤ 2 * W.n + 1`) interior disjointness AND exact single-segment
`polyRegion` intersection under `motionEta W b δ`. -/
lemma motionEta_adj_joint (W : PairedReturnWord) (hW : PairedDataSetting W)
    (b : Fin W.n → Bool) (hacc : W.AcceptsChoice W.height b)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 500)
    (k : ℕ) (hk : k + 1 < 2 * W.n + 3) :
    let p := compPiece W b ⟨k, by omega⟩
    let q := compPiece W b ⟨k + 1, hk⟩
    let Qp := (motionEta W b δ p).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW p)
    let Qq := (motionEta W b δ q).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW q)
    Disjoint Qp.polyInt Qq.polyInt ∧ ∃ a b : Plane, a ≠ b ∧ Qp.polyRegion ∩ Qq.polyRegion = segment ℝ a b := by
  intro p q Qp Qq
  have hd_re : ∀ i a, |((W.fwd i a).d.re : ℝ)| < 1 / 10 ^ 6 := fun i a => by
    have hsum := hW.offset_sum
    have hle : max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ ≤
        ∑ j : Fin W.n, max ‖(W.fwd j false).d.toComplex‖ ‖(W.fwd j true).d.toComplex‖ :=
      Finset.single_le_sum (f := fun j : Fin W.n => max ‖(W.fwd j false).d.toComplex‖ ‖(W.fwd j true).d.toComplex‖)
        (fun j _ => le_trans (norm_nonneg _) (le_max_left _ _)) (Finset.mem_univ i)
    have ha_le : ‖(W.fwd i a).d.toComplex‖ ≤ max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ := by
      cases a <;> [exact le_max_left _ _; exact le_max_right _ _]
    have heps := Forcing.eps_lt_inv_1e7 W
    have hn : ‖(W.fwd i a).d.toComplex‖ < 1 / 10 ^ 6 := by
      linarith [show (10 ^ 7 : ℝ)⁻¹ < 1 / 10 ^ 6 by norm_num]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm (W.fwd i a).d.toComplex) hn
  have hH_cast : ((heightNat W : ℚ) : ℝ) = W.height := by exact_mod_cast heightNat_eq_word_height W
  have hcard_card_joint : ∀ (p0 q0 : Forcing.PieceId W) (hp0 : p0 ≠ .frame) (hq0 : q0 ≠ .frame)
      (hp0_nt : p0 ≠ .terminal)
      (j_out : ℕ) (hj_out : j_out < (cardSpecOfPieceEta W p0).outPorts.length)
      (j_in : ℕ) (hj_in : j_in < (cardSpecOfPieceEta W q0).inPorts.length)
      (t : ℝ), 0 < t → t ≤ 1.01 →
      ‖starRingEnd ℂ (motionEta W b δ p0).r * (motionEta W b δ q0).r - 1‖ ≤ 1 / 10 ^ 10 →
      ‖starRingEnd ℂ (motionEta W b δ p0).r * (motionEta W b δ q0).r - 1‖ *
          ((8000 * (cardSpecOfPieceEta W p0).M : ℝ) + 6000) ≤ 1 / 100 →
      (motionEta W b δ p0).r * VPort.unitFrame ((cardSpecOfPieceEta W p0).outPorts[j_out]'hj_out).a =
        (motionEta W b δ q0).r * VPort.unitFrame ((cardSpecOfPieceEta W q0).inPorts[j_in]'hj_in).a →
      (motionEta W b δ q0).apply ((cardSpecOfPieceEta W q0).inPorts[j_in]'hj_in).apex.toComplex -
        (motionEta W b δ p0).apply ((cardSpecOfPieceEta W p0).outPorts[j_out]'hj_out).apex.toComplex =
        ((motionEta W b δ p0).r * VPort.unitFrame ((cardSpecOfPieceEta W p0).outPorts[j_out]'hj_out).a) * ⟨t, t⟩ →
      (∀ (j' : ℕ) (hj' : j' < (cardSpecOfPieceEta W q0).inPorts.length), j' ≠ j_in →
        ∀ (k' : ℕ) (hk' : k' < (cardSpecOfPieceEta W p0).outPorts.length),
          150 ≤ |((((cardSpecOfPieceEta W p0).outPorts[j_out]'hj_out).apex.re : ℝ) +
                  (((cardSpecOfPieceEta W q0).inPorts[j']'hj').apex.re : ℝ) -
                  (((cardSpecOfPieceEta W q0).inPorts[j_in]'hj_in).apex.re : ℝ)) -
                 (((cardSpecOfPieceEta W p0).outPorts[k']'hk').apex.re : ℝ)|) →
      Disjoint
        ((motionEta W b δ p0).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW p0)).polyInt
        ((motionEta W b δ q0).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW q0)).polyInt ∧
      ∃ a b_pt : Plane, a ≠ b_pt ∧
        ((motionEta W b δ p0).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW p0)).polyRegion ∩
        ((motionEta W b δ q0).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW q0)).polyRegion = segment ℝ a b_pt := by
    intro p0 q0 hp0 hq0 hp0_nt j_out hj_out j_in hj_in t ht0 ht1 hrr hrM hral hapx hnm
    simp only [pieceSimplePolyEta, dif_neg hp0, dif_neg hq0]
    have hSp := validCardSpec_ofPieceEta W hW p0 hp0
    have hSq := validCardSpec_ofPieceEta W hW q0 hq0
    have hterm : (cardSpecOfPieceEta W p0).isTerminal = false := by
      rw [cardSpecOfPieceEta_isTerminal]
      cases p0 with
      | frame => exact absurd rfl hp0
      | card _ _ => rfl
      | turn => rfl
      | terminal => exact absurd rfl hp0_nt
    have hM_eq : (cardSpecOfPieceEta W p0).M = (cardSpecOfPieceEta W q0).M := by
      rw [cardSpecOfPieceEta_M, cardSpecOfPieceEta_M]
      cases p0 <;> cases q0 <;> rfl
    refine ⟨adj_cards_disjoint_of_aligned_vport hSp hSq hterm hM_eq _ _ hj_out hj_in (le_of_lt ht0) ht1
              hrr hrM hral hapx hnm,
            adj_cards_inter_eq_segment hSp hSq hterm hM_eq _ _ hj_out hj_in ht0 ht1 hrr hrM hral hapx hnm⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hp_eq : p = .frame := by simp [p, compPiece]
    have hq_eq : q = .card ⟨0, W.hn⟩ (b ⟨0, W.hn⟩) := by
      have h1 : (1 : ℕ) ≤ W.n := W.hn
      simp [q, compPiece, h1]
    dsimp only [Qp, Qq]
    rw [hp_eq, hq_eq]
    exact motionEta_frame_card0_joint W hW b hacc hmark_strict hδ0 hδ1
  · by_cases hk_fwd : k < W.n
    · -- Regime 1: `1 ≤ k < W.n`: `card (k-1) (b (k-1))` → `card k (b k)`
      let i0 : Fin W.n := ⟨k - 1, by omega⟩
      let i1 : Fin W.n := ⟨k, hk_fwd⟩
      have hp_eq : p = .card i0 (b i0) := by
        simp only [p, compPiece, hk0, ↓reduceDIte, show k ≤ W.n by omega, i0]
      have hq_eq : q = .card i1 (b i1) := by
        simp only [q, compPiece, show k + 1 ≠ 0 by omega, ↓reduceDIte, show k + 1 ≤ W.n by omega, i1]
        simp only [Nat.add_sub_cancel]
      dsimp only [Qp, Qq]
      rw [hp_eq, hq_eq]
      have hp_ne : Forcing.PieceId.card i0 (b i0) ≠ .frame := by simp
      have hq_ne : Forcing.PieceId.card i1 (b i1) ≠ .frame := by simp
      have hp_nt : Forcing.PieceId.card i0 (b i0) ≠ .terminal := by simp
      let j_out : ℕ := if (i0.1 + 1) % 2 = 0 then 1 else 0
      let j_in : ℕ := if (i1.1 + 1) % 2 = 0 then 0 else 1
      have hj_out : j_out < (cardSpecOfPieceEta W (.card i0 (b i0))).outPorts.length := by
        simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, j_out]; split_ifs <;> simp
      have hj_in : j_in < (cardSpecOfPieceEta W (.card i1 (b i1))).inPorts.length := by
        simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in]; split_ifs <;> simp
      have hpt_out : (cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out =
          ⟨⟨-2000, (heightNat W : ℚ)⟩ + (W.fwd i0 (b i0)).d, (W.fwd i0 (b i0)).v * tagRotQ W (i0.1 + 2)⟩ := by
        simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, j_out]; split_ifs <;> rfl
      have hpt_in : (cardSpecOfPieceEta W (.card i1 (b i1))).inPorts[j_in]'hj_in =
          ⟨⟨-2000, 0⟩, tagRotQ W (i0.1 + 2)⟩ := by
        have hidx : i1.1 + 1 = i0.1 + 2 := by dsimp [i0, i1]; omega
        simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in]; split_ifs <;> simp [hidx]
      have hstep := compState_succ W b (k := i0.1) (by rw [W.fullSeq_length]; omega)
      rw [fullSeq_getElem_fwd W b i0] at hstep
      have hi1_eq : i0.1 + 1 = i1.1 := by dsimp [i0, i1]; omega
      rw [hi1_eq] at hstep
      have hm_p_r : (motionEta W b δ (.card i0 (b i0))).r = (compState W b i0.1).2 := by
        simp [motionEta, compMotionEta0, compMotion]
      have hm_q_r : (motionEta W b δ (.card i1 (b i1))).r = (compState W b i1.1).2 := by
        simp [motionEta, compMotionEta0, compMotion]
      have hral : (motionEta W b δ (.card i0 (b i0))).r *
            VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out).a =
          (motionEta W b δ (.card i1 (b i1))).r *
            VPort.unitFrame ((cardSpecOfPieceEta W (.card i1 (b i1))).inPorts[j_in]'hj_in).a := by
        rw [hpt_out, hpt_in, unitFrame_mul_ratMotion, hm_p_r, hm_q_r, hstep]
        simp only [RatMotion.act]; ring
      have hstep_p : compStep W b (.card i0 (b i0)) = i1.1 := by simp [compStep, i0, i1]; omega
      have hstep_q : compStep W b (.card i1 (b i1)) = i1.1 + 1 := by simp [compStep]
      have hshift_diff : jointShiftVec W b δ (compStep W b (.card i1 (b i1))) -
          jointShiftVec W b δ (compStep W b (.card i0 (b i0))) =
          jointUnitFrame W b ⟨i1.1, by omega⟩ * ⟨δ, δ⟩ := by
        rw [hstep_p, hstep_q]
        exact jointShiftVec_succ W b δ (by omega)
      have huj_eq : jointUnitFrame W b ⟨i1.1, by omega⟩ =
          (motionEta W b δ (.card i1 (b i1))).r *
            VPort.unitFrame ((cardSpecOfPieceEta W (.card i1 (b i1))).inPorts[j_in]'hj_in).a := by
        rw [hpt_in, hm_q_r]; unfold jointUnitFrame
        have hle : i1.1 ≤ W.n := Nat.le_of_lt i1.2
        have hidx : i1.1 + 1 = i0.1 + 2 := by dsimp [i0, i1]; omega
        simp only [hle, ↓reduceIte, hidx]
      have hapx : (motionEta W b δ (.card i1 (b i1))).apply
            ((cardSpecOfPieceEta W (.card i1 (b i1))).inPorts[j_in]'hj_in).apex.toComplex -
          (motionEta W b δ (.card i0 (b i0))).apply
            ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out).apex.toComplex =
          ((motionEta W b δ (.card i0 (b i0))).r *
            VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out).a) * ⟨δ, δ⟩ := by
        have hm_p_t : (motionEta W b δ (.card i0 (b i0))).t =
            (compState W b i0.1).1 - 2000 + 2000 * (compState W b i0.1).2 +
              jointShiftVec W b δ (compStep W b (.card i0 (b i0))) := by
          simp [motionEta, compMotionEta0, compMotion]
        have hm_q_t : (motionEta W b δ (.card i1 (b i1))).t =
            (compState W b i1.1).1 - 2000 + 2000 * (compState W b i1.1).2 +
              jointShiftVec W b δ (compStep W b (.card i1 (b i1))) := by
          simp [motionEta, compMotionEta0, compMotion]
        have hst1 : (compState W b i1.1).1 =
            (compState W b i0.1).1 + (compState W b i0.1).2 * (Complex.I * W.height + (W.fwd i0 (b i0)).d.toComplex) := by
          simpa [RatMotion.act] using congrArg Prod.fst hstep
        have hst2 : (compState W b i1.1).2 =
            (compState W b i0.1).2 * ((W.fwd i0 (b i0)).v.toComplex / ↑‖(W.fwd i0 (b i0)).v.toComplex‖) := by
          simpa [RatMotion.act] using congrArg Prod.snd hstep
        have h1 : (⟨-2000, 0⟩ : GaussianRat).toComplex = -2000 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
        have h2 : (⟨-2000, (heightNat W : ℚ)⟩ : GaussianRat).toComplex = -2000 + Complex.I * W.height := by
          apply Complex.ext <;> simp [GaussianRat.toComplex, hH_cast]
        rw [hral, ← huj_eq, ← hshift_diff, hpt_out, hpt_in, Forcing.RigidMotion.apply, Forcing.RigidMotion.apply,
          hm_p_t, hm_p_r, hm_q_t, hm_q_r, GaussianRat.toComplex_add, h1, h2, hst1, hst2]
        ring
      have ⟨hrr, hrM⟩ := compState_step_rel_rot' W hW b (k := i0.1) (by rw [W.fullSeq_length]; omega)
      rw [hi1_eq] at hrr hrM
      refine hcard_card_joint _ _ hp_ne hq_ne hp_nt j_out hj_out j_in hj_in δ hδ0 (by linarith only [hδ1])
        (by simpa [motionEta, compMotionEta0, compMotion] using hrr)
        (by simpa [motionEta, compMotionEta0, compMotion, cardSpecOfPieceEta_M, cardSpecOfPiece] using hrM)
        hral hapx ?_
      intro j' hj' hjj k' hk'
      rw [hpt_out, hpt_in]
      have hj'_eq : (cardSpecOfPieceEta W (.card i1 (b i1))).inPorts[j']'hj' =
          ⟨⟨-2000 + sShiftQ (i1.1 + 1), 0⟩, tagRotQ W (W.n + 2 + i1.1 + 1)⟩ := by
        simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in] at hj' hjj ⊢
        split_ifs at hj' hjj ⊢
        · have : j' = 1 := by simp at hj'; omega
          subst this; rfl
        · have : j' = 0 := by simp at hj'; omega
          subst this; rfl
      rw [hj'_eq]
      have hk'_cases : ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[k']'hk').apex.re =
            -2000 + (W.fwd i0 (b i0)).d.re ∨
          ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[k']'hk').apex.re =
            -2000 + sShiftQ (i0.1 + 1) := by
        simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece] at hk' ⊢
        split_ifs at hk' ⊢
        · have : k' = 0 ∨ k' = 1 := by simp at hk'; omega
          rcases this with rfl | rfl <;> [right; left] <;> simp [GaussianRat.add_re]
        · have : k' = 0 ∨ k' = 1 := by simp at hk'; omega
          rcases this with rfl | rfl <;> [left; right] <;> simp [GaussianRat.add_re]
      have hs_opp : (sShiftQ (i1.1 + 1) : ℝ) = -(sShiftQ (i0.1 + 1) : ℝ) := by
        have : i1.1 + 1 = (i0.1 + 1) + 1 := by omega
        rw [this, sShiftQ_succ']; push_cast; ring
      have hs_abs : |(sShiftQ (i0.1 + 1) : ℝ)| = 200 := by unfold sShiftQ; split_ifs <;> norm_num
      have hd := abs_lt.mp (hd_re i0 (b i0))
      have hre_add : ((((⟨-2000, (heightNat W : ℚ)⟩ + (W.fwd i0 (b i0)).d : GaussianRat).re : ℚ) : ℝ)) =
          -2000 + ((W.fwd i0 (b i0)).d.re : ℝ) := by simp [GaussianRat.add_re]
      rcases hk'_cases with hkc | hkc
      · rw [hkc]; simp only [hre_add, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
        have hdiff : (-2000 + ((W.fwd i0 (b i0)).d.re : ℝ) + (-2000 + (sShiftQ (i1.1 + 1) : ℝ)) - -2000) -
            (-2000 + ((W.fwd i0 (b i0)).d.re : ℝ)) = -(sShiftQ (i0.1 + 1) : ℝ) := by linarith only [hs_opp]
        rw [hdiff, abs_neg, hs_abs]; norm_num
      · rw [hkc]; simp only [hre_add, Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
        have hdiff : (-2000 + ((W.fwd i0 (b i0)).d.re : ℝ) + (-2000 + (sShiftQ (i1.1 + 1) : ℝ)) - -2000) -
            (-2000 + (sShiftQ (i0.1 + 1) : ℝ)) = ((W.fwd i0 (b i0)).d.re : ℝ) - 2 * (sShiftQ (i0.1 + 1) : ℝ) := by
          linarith only [hs_opp]
        rw [hdiff]
        rcases abs_cases (sShiftQ (i0.1 + 1) : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [abs_of_nonpos (by linarith only [h1, hs_abs, hd.2])]; linarith only [h1, hs_abs, hd.2]
        · rw [abs_of_nonneg (by linarith only [h1, hs_abs, hd.1])]; linarith only [h1, hs_abs, hd.1]
    · by_cases hk_turn : k = W.n
      · -- Regime 2: `k = W.n`: `card (W.n - 1) (b (W.n - 1))` → `turn`
        subst hk_turn
        let i0 : Fin W.n := ⟨W.n - 1, by omega⟩
        have hp_eq : p = .card i0 (b i0) := by simp [p, compPiece, hk0, i0]
        have hq_eq : q = .turn := by simp [q, compPiece]
        dsimp only [Qp, Qq]
        rw [hp_eq, hq_eq]
        have hp_ne : Forcing.PieceId.card i0 (b i0) ≠ .frame := by simp
        have hq_ne : (Forcing.PieceId.turn : Forcing.PieceId W) ≠ .frame := by simp
        have hp_nt : Forcing.PieceId.card i0 (b i0) ≠ .terminal := by simp
        let j_out : ℕ := if (i0.1 + 1) % 2 = 0 then 1 else 0
        have hj_out : j_out < (cardSpecOfPieceEta W (.card i0 (b i0))).outPorts.length := by
          simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, j_out]; split_ifs <;> simp
        have hj_in : 0 < (cardSpecOfPieceEta W .turn).inPorts.length := by
          simp [cardSpecOfPieceEta_inPorts, cardSpecOfPiece]
        have hpt_out : (cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out =
            ⟨⟨-2000, (heightNat W : ℚ)⟩ + (W.fwd i0 (b i0)).d, (W.fwd i0 (b i0)).v * tagRotQ W (W.n + 1)⟩ := by
          have hidx : i0.1 + 2 = W.n + 1 := by dsimp [i0]; omega
          simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, j_out]; split_ifs <;> simp [hidx]
        have hpt_in : (cardSpecOfPieceEta W .turn).inPorts[0]'hj_in = ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 1)⟩ := rfl
        have hstep := compState_succ W b (k := i0.1) (by rw [W.fullSeq_length]; omega)
        rw [fullSeq_getElem_fwd W b i0] at hstep
        have hi1_eq : i0.1 + 1 = W.n := by dsimp [i0]; omega
        rw [hi1_eq] at hstep
        have hm_p_r : (motionEta W b δ (.card i0 (b i0))).r = (compState W b i0.1).2 := by
          simp [motionEta, compMotionEta0, compMotion]
        have hm_q_r : (motionEta W b δ .turn).r = (compState W b W.n).2 := by
          simp [motionEta, compMotionEta0, compMotion]
        have hral : (motionEta W b δ (.card i0 (b i0))).r *
              VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out).a =
            (motionEta W b δ .turn).r * VPort.unitFrame ((cardSpecOfPieceEta W .turn).inPorts[0]'hj_in).a := by
          rw [hpt_out, hpt_in, unitFrame_mul_ratMotion, hm_p_r, hm_q_r, hstep]
          simp only [RatMotion.act]; ring
        have hstep_p : compStep W b (.card i0 (b i0)) = W.n := by simp [compStep, i0]; omega
        have hstep_q : compStep W b .turn = W.n + 1 := by simp [compStep]
        have hshift_diff : jointShiftVec W b δ (compStep W b .turn) -
            jointShiftVec W b δ (compStep W b (.card i0 (b i0))) =
            jointUnitFrame W b ⟨W.n, by omega⟩ * ⟨δ, δ⟩ := by
          rw [hstep_p, hstep_q]; exact jointShiftVec_succ W b δ (by omega)
        have huj_eq : jointUnitFrame W b ⟨W.n, by omega⟩ =
            (motionEta W b δ .turn).r * VPort.unitFrame ((cardSpecOfPieceEta W .turn).inPorts[0]'hj_in).a := by
          rw [hpt_in, hm_q_r]; unfold jointUnitFrame; simp
        have hapx : (motionEta W b δ .turn).apply ((cardSpecOfPieceEta W .turn).inPorts[0]'hj_in).apex.toComplex -
            (motionEta W b δ (.card i0 (b i0))).apply ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out).apex.toComplex =
            ((motionEta W b δ (.card i0 (b i0))).r *
              VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (b i0))).outPorts[j_out]'hj_out).a) * ⟨δ, δ⟩ := by
          have hm_p_t : (motionEta W b δ (.card i0 (b i0))).t =
              (compState W b i0.1).1 - 2000 + 2000 * (compState W b i0.1).2 +
                jointShiftVec W b δ (compStep W b (.card i0 (b i0))) := by
            simp [motionEta, compMotionEta0, compMotion]
          have hm_q_t : (motionEta W b δ .turn).t =
              (compState W b W.n).1 - 2000 + 2000 * (compState W b W.n).2 +
                jointShiftVec W b δ (compStep W b .turn) := by
            simp [motionEta, compMotionEta0, compMotion]
          have hst1 : (compState W b W.n).1 =
              (compState W b i0.1).1 + (compState W b i0.1).2 * (Complex.I * W.height + (W.fwd i0 (b i0)).d.toComplex) := by
            simpa [RatMotion.act] using congrArg Prod.fst hstep
          have hst2 : (compState W b W.n).2 =
              (compState W b i0.1).2 * ((W.fwd i0 (b i0)).v.toComplex / ↑‖(W.fwd i0 (b i0)).v.toComplex‖) := by
            simpa [RatMotion.act] using congrArg Prod.snd hstep
          have h1 : (⟨-2000, 0⟩ : GaussianRat).toComplex = -2000 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
          have h2 : (⟨-2000, (heightNat W : ℚ)⟩ : GaussianRat).toComplex = -2000 + Complex.I * W.height := by
            apply Complex.ext <;> simp [GaussianRat.toComplex, hH_cast]
          rw [hral, ← huj_eq, ← hshift_diff, hpt_out, hpt_in, Forcing.RigidMotion.apply, Forcing.RigidMotion.apply,
            hm_p_t, hm_p_r, hm_q_t, hm_q_r, GaussianRat.toComplex_add, h1, h2, hst1, hst2]
          ring
        have ⟨hrr, hrM⟩ := compState_step_rel_rot' W hW b (k := i0.1) (by rw [W.fullSeq_length]; omega)
        rw [hi1_eq] at hrr hrM
        refine hcard_card_joint _ _ hp_ne hq_ne hp_nt j_out hj_out 0 hj_in δ hδ0 (by linarith only [hδ1])
          (by simpa [motionEta, compMotionEta0, compMotion] using hrr)
          (by simpa [motionEta, compMotionEta0, compMotion, cardSpecOfPieceEta_M, cardSpecOfPiece] using hrM)
          hral hapx ?_
        intro j' hj' hjj; simp [cardSpecOfPieceEta_inPorts, cardSpecOfPiece] at hj'; omega
      · by_cases hk_turn_out : k = W.n + 1
        · -- Regime 3: `k = W.n + 1`: `turn` → `card (W.n - 1) (!b (W.n - 1))`
          subst hk_turn_out
          have hWn : 1 ≤ W.n := W.hn
          let i1 : Fin W.n := ⟨W.n - 1, by omega⟩
          have hp_eq : p = .turn := by simp [p, compPiece]
          have hq_eq : q = .card i1 (!(b i1)) := by
            simp only [q, compPiece, show W.n + 1 + 1 ≠ 0 by omega, ↓reduceDIte,
              show ¬(W.n + 1 + 1 ≤ W.n) by omega, show W.n + 1 + 1 ≠ W.n + 1 by omega,
              show W.n + 1 + 1 ≤ 2 * W.n + 1 by omega, i1]
            have hfin : (⟨2 * W.n + 1 - (W.n + 1 + 1), by omega⟩ : Fin W.n) = ⟨W.n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]
          dsimp only [Qp, Qq]
          rw [hp_eq, hq_eq]
          have hp_ne : (Forcing.PieceId.turn : Forcing.PieceId W) ≠ .frame := by simp
          have hq_ne : Forcing.PieceId.card i1 (!(b i1)) ≠ .frame := by simp
          have hp_nt : (Forcing.PieceId.turn : Forcing.PieceId W) ≠ .terminal := by simp
          let j_in : ℕ := if (i1.1 + 1) % 2 = 0 then 1 else 0
          have hj_out : 0 < (cardSpecOfPieceEta W .turn).outPorts.length := by
            simp [cardSpecOfPieceEta_outPorts, cardSpecOfPiece]
          have hj_in : j_in < (cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts.length := by
            simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in]; split_ifs <;> simp
          have hpt_out : (cardSpecOfPieceEta W .turn).outPorts[0]'hj_out =
              ⟨⟨-2000, (heightNat W : ℚ)⟩, W.turnMotion.v * tagRotQ W (2 * W.n + 2)⟩ := rfl
          have hpt_in : (cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in =
              ⟨⟨-2000 + sShiftQ (i1.1 + 1), 0⟩, tagRotQ W (2 * W.n + 2)⟩ := by
            have hidx : W.n + 2 + i1.1 + 1 = 2 * W.n + 2 := by dsimp [i1]; omega
            simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in]; split_ifs <;> simp [hidx]
          have hstep := compState_succ W b (k := W.n) (by rw [W.fullSeq_length]; omega)
          rw [fullSeq_getElem_turn W b] at hstep
          have hi1_step : 2 * W.n - i1.1 = W.n + 1 := by dsimp [i1]; omega
          have hne_b : (!(b i1)) ≠ b i1 := by cases b i1 <;> decide
          have hm_p_r : (motionEta W b δ .turn).r = (compState W b W.n).2 := by
            simp [motionEta, compMotionEta0, compMotion]
          have hm_q_r : (motionEta W b δ (.card i1 (!(b i1)))).r = (compState W b (W.n + 1)).2 := by
            simp [motionEta, compMotionEta0, compMotion, hne_b, hi1_step]
          have hral : (motionEta W b δ .turn).r * VPort.unitFrame ((cardSpecOfPieceEta W .turn).outPorts[0]'hj_out).a =
              (motionEta W b δ (.card i1 (!(b i1)))).r *
                VPort.unitFrame ((cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in).a := by
            rw [hpt_out, hpt_in, unitFrame_mul_ratMotion, hm_p_r, hm_q_r, hstep]
            simp only [RatMotion.act]; ring
          have hstep_p : compStep W b .turn = W.n + 1 := by simp [compStep]
          have hstep_q : compStep W b (.card i1 (!(b i1))) = W.n + 2 := by
            simp [compStep, hne_b, i1]; omega
          have hshift_diff : jointShiftVec W b δ (compStep W b (.card i1 (!(b i1)))) -
              jointShiftVec W b δ (compStep W b .turn) =
              jointUnitFrame W b ⟨W.n + 1, by omega⟩ * ⟨δ, δ⟩ := by
            rw [hstep_p, hstep_q]; exact jointShiftVec_succ W b δ (by omega)
          have huj_eq : jointUnitFrame W b ⟨W.n + 1, by omega⟩ =
              (motionEta W b δ (.card i1 (!(b i1)))).r *
                VPort.unitFrame ((cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in).a := by
            rw [hpt_in, hm_q_r]; unfold jointUnitFrame
            have hnle : ¬(W.n + 1 ≤ W.n) := by omega
            have hidx : 3 * W.n + 3 - (W.n + 1) = 2 * W.n + 2 := by omega
            simp only [hnle, ↓reduceIte, hidx]
          have hapx : (motionEta W b δ (.card i1 (!(b i1)))).apply
                ((cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in).apex.toComplex -
              (motionEta W b δ .turn).apply ((cardSpecOfPieceEta W .turn).outPorts[0]'hj_out).apex.toComplex =
              ((motionEta W b δ .turn).r * VPort.unitFrame ((cardSpecOfPieceEta W .turn).outPorts[0]'hj_out).a) * ⟨δ, δ⟩ := by
            have hm_p_t : (motionEta W b δ .turn).t =
                (compState W b W.n).1 - 2000 + 2000 * (compState W b W.n).2 +
                  jointShiftVec W b δ (compStep W b .turn) := by
              simp [motionEta, compMotionEta0, compMotion]
            have hm_q_t : (motionEta W b δ (.card i1 (!(b i1)))).t =
                (compState W b (W.n + 1)).1 - 2000 -
                  (compState W b (W.n + 1)).2 * ⟨-2000 + (sShiftQ (i1.1 + 1) : ℝ), 0⟩ +
                  jointShiftVec W b δ (compStep W b (.card i1 (!(b i1)))) := by
              simp [motionEta, compMotionEta0, compMotion, hne_b, hi1_step]
            have hst1 : (compState W b (W.n + 1)).1 =
                (compState W b W.n).1 + (compState W b W.n).2 * (Complex.I * W.height) := by
              have h0 := congrArg Prod.fst hstep
              simp only [RatMotion.act, PairedReturnWord.turnMotion] at h0
              have hz : (0 : GaussianRat).toComplex = 0 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
              simpa [hz] using h0
            have hst2 : (compState W b (W.n + 1)).2 =
                (compState W b W.n).2 * (W.turnMotion.v.toComplex / ↑‖W.turnMotion.v.toComplex‖) := by
              simpa [RatMotion.act] using congrArg Prod.snd hstep
            have h1 : (⟨-2000 + sShiftQ (i1.1 + 1), 0⟩ : GaussianRat).toComplex =
                ⟨-2000 + (sShiftQ (i1.1 + 1) : ℝ), 0⟩ := by apply Complex.ext <;> simp [GaussianRat.toComplex]
            have h2 : (⟨-2000, (heightNat W : ℚ)⟩ : GaussianRat).toComplex = -2000 + Complex.I * W.height := by
              apply Complex.ext <;> simp [GaussianRat.toComplex, hH_cast]
            rw [hral, ← huj_eq, ← hshift_diff, hpt_out, hpt_in, Forcing.RigidMotion.apply, Forcing.RigidMotion.apply,
              hm_p_t, hm_p_r, hm_q_t, hm_q_r, h1, h2, hst1, hst2]
            ring
          have ⟨hrr, hrM⟩ := compState_step_rel_rot' W hW b (k := W.n) (by rw [W.fullSeq_length]; omega)
          refine hcard_card_joint _ _ hp_ne hq_ne hp_nt 0 hj_out j_in hj_in δ hδ0 (by linarith only [hδ1])
            (by simpa [motionEta, compMotionEta0, compMotion, hne_b, hi1_step] using hrr)
            (by simpa [motionEta, compMotionEta0, compMotion, hne_b, hi1_step, cardSpecOfPieceEta_M, cardSpecOfPiece] using hrM)
            hral hapx ?_
          intro j' hj' hjj k' hk'
          have hk0' : k' = 0 := by simp [cardSpecOfPieceEta_outPorts, cardSpecOfPiece] at hk'; omega
          subst hk0'
          rw [hpt_out, hpt_in]
          have hj'_eq : (cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j']'hj' =
              ⟨⟨-2000, 0⟩, tagRotQ W (i1.1 + 1)⟩ := by
            simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in] at hj' hjj ⊢
            split_ifs at hj' hjj ⊢
            · have : j' = 0 := by simp at hj'; omega
              subst this; rfl
            · have : j' = 1 := by simp at hj'; omega
              subst this; rfl
          rw [hj'_eq]
          have hs_abs : |(sShiftQ (i1.1 + 1) : ℝ)| = 200 := by unfold sShiftQ; split_ifs <;> norm_num
          simp only [Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
          have hdiff : (-2000 + (-2000) - (-2000 + (sShiftQ (i1.1 + 1) : ℝ))) - (-2000) =
              -(sShiftQ (i1.1 + 1) : ℝ) := by ring
          rw [hdiff, abs_neg, hs_abs]; norm_num
        · by_cases hk_ret : k ≤ 2 * W.n
          · -- Regime 4: `W.n + 2 ≤ k ≤ 2 * W.n`: `card i0 (!b i0)` → `card i1 (!b i1)`
            let i0 : Fin W.n := ⟨2 * W.n + 1 - k, by omega⟩
            let i1 : Fin W.n := ⟨2 * W.n - k, by omega⟩
            have hp_eq : p = .card i0 (!(b i0)) := by
              simp only [p, compPiece, hk0, ↓reduceDIte, show ¬(k ≤ W.n) by omega, hk_turn_out,
                show k ≤ 2 * W.n + 1 by omega, i0]
            have hq_eq : q = .card i1 (!(b i1)) := by
              simp only [q, compPiece, show k + 1 ≠ 0 by omega, ↓reduceDIte, show ¬(k + 1 ≤ W.n) by omega,
                show k + 1 ≠ W.n + 1 by omega, show k + 1 ≤ 2 * W.n + 1 by omega, i1]
              have hfin : (⟨2 * W.n + 1 - (k + 1), by omega⟩ : Fin W.n) = ⟨2 * W.n - k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin]
            dsimp only [Qp, Qq]
            rw [hp_eq, hq_eq]
            have hp_ne : Forcing.PieceId.card i0 (!(b i0)) ≠ .frame := by simp
            have hq_ne : Forcing.PieceId.card i1 (!(b i1)) ≠ .frame := by simp
            have hp_nt : Forcing.PieceId.card i0 (!(b i0)) ≠ .terminal := by simp
            let j_out : ℕ := if (i0.1 + 1) % 2 = 0 then 0 else 1
            let j_in : ℕ := if (i1.1 + 1) % 2 = 0 then 1 else 0
            have hj_out : j_out < (cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts.length := by
              simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, j_out]; split_ifs <;> simp
            have hj_in : j_in < (cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts.length := by
              simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in]; split_ifs <;> simp
            have hpt_out : (cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[j_out]'hj_out =
                ⟨⟨-2000 + sShiftQ (i0.1 + 1), (heightNat W : ℚ)⟩,
                  (W.retMotion i0 (!(b i0))).v * tagRotQ W (W.n + 2 + i0.1)⟩ := by
              simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, j_out]; split_ifs <;> rfl
            have hpt_in : (cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in =
                ⟨⟨-2000 + sShiftQ (i1.1 + 1), 0⟩, tagRotQ W (W.n + 2 + i0.1)⟩ := by
              have hidx : W.n + 2 + i1.1 + 1 = W.n + 2 + i0.1 := by dsimp [i0, i1]; omega
              simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in]; split_ifs <;> simp [hidx]
            have hstep := compState_succ W b (k := 2 * W.n - i0.1) (by rw [W.fullSeq_length]; omega)
            rw [fullSeq_getElem_ret W b i0] at hstep
            have hi1_step : 2 * W.n - i0.1 + 1 = 2 * W.n - i1.1 := by dsimp [i0, i1]; omega
            rw [hi1_step] at hstep
            have hne0 : (!(b i0)) ≠ b i0 := by cases b i0 <;> decide
            have hne1 : (!(b i1)) ≠ b i1 := by cases b i1 <;> decide
            have hm_p_r : (motionEta W b δ (.card i0 (!(b i0)))).r = (compState W b (2 * W.n - i0.1)).2 := by
              simp [motionEta, compMotionEta0, compMotion, hne0]
            have hm_q_r : (motionEta W b δ (.card i1 (!(b i1)))).r = (compState W b (2 * W.n - i1.1)).2 := by
              simp [motionEta, compMotionEta0, compMotion, hne1]
            have hral : (motionEta W b δ (.card i0 (!(b i0)))).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[j_out]'hj_out).a =
                (motionEta W b δ (.card i1 (!(b i1)))).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in).a := by
              rw [hpt_out, hpt_in, unitFrame_mul_ratMotion, hm_p_r, hm_q_r, hstep]
              simp only [RatMotion.act]; ring
            have hstep_p : compStep W b (.card i0 (!(b i0))) = k := by
              simp [compStep, hne0, i0]; omega
            have hstep_q : compStep W b (.card i1 (!(b i1))) = k + 1 := by
              simp [compStep, hne1, i1]; omega
            have hshift_diff : jointShiftVec W b δ (compStep W b (.card i1 (!(b i1)))) -
                jointShiftVec W b δ (compStep W b (.card i0 (!(b i0)))) =
                jointUnitFrame W b ⟨k, by omega⟩ * ⟨δ, δ⟩ := by
              rw [hstep_p, hstep_q]; exact jointShiftVec_succ W b δ (by omega)
            have huj_eq : jointUnitFrame W b ⟨k, by omega⟩ =
                (motionEta W b δ (.card i1 (!(b i1)))).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in).a := by
              rw [hpt_in, hm_q_r]; unfold jointUnitFrame
              have hnle : ¬(k ≤ W.n) := by omega
              have hidx : 3 * W.n + 3 - k = W.n + 2 + i0.1 := by dsimp [i0]; omega
              have hk_eq : k = 2 * W.n - i1.1 := by dsimp [i1]; omega
              rw [if_neg hnle, hidx, ← hk_eq]
            have hapx : (motionEta W b δ (.card i1 (!(b i1)))).apply
                  ((cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j_in]'hj_in).apex.toComplex -
                (motionEta W b δ (.card i0 (!(b i0)))).apply
                  ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[j_out]'hj_out).apex.toComplex =
                ((motionEta W b δ (.card i0 (!(b i0)))).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[j_out]'hj_out).a) * ⟨δ, δ⟩ := by
              have hm_p_t : (motionEta W b δ (.card i0 (!(b i0)))).t =
                  (compState W b (2 * W.n - i0.1)).1 - 2000 -
                    (compState W b (2 * W.n - i0.1)).2 * ⟨-2000 + (sShiftQ (i0.1 + 1) : ℝ), 0⟩ +
                    jointShiftVec W b δ (compStep W b (.card i0 (!(b i0)))) := by
                simp [motionEta, compMotionEta0, compMotion, hne0]
              have hm_q_t : (motionEta W b δ (.card i1 (!(b i1)))).t =
                  (compState W b (2 * W.n - i1.1)).1 - 2000 -
                    (compState W b (2 * W.n - i1.1)).2 * ⟨-2000 + (sShiftQ (i1.1 + 1) : ℝ), 0⟩ +
                    jointShiftVec W b δ (compStep W b (.card i1 (!(b i1)))) := by
                simp [motionEta, compMotionEta0, compMotion, hne1]
              have hst1 : (compState W b (2 * W.n - i1.1)).1 =
                  (compState W b (2 * W.n - i0.1)).1 + (compState W b (2 * W.n - i0.1)).2 * (Complex.I * W.height) := by
                have h0 := congrArg Prod.fst hstep
                simp only [RatMotion.act, PairedReturnWord.retMotion] at h0
                have hz : (0 : GaussianRat).toComplex = 0 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
                simpa [hz] using h0
              have hst2 : (compState W b (2 * W.n - i1.1)).2 =
                  (compState W b (2 * W.n - i0.1)).2 *
                    ((W.retMotion i0 (!(b i0))).v.toComplex / ↑‖(W.retMotion i0 (!(b i0))).v.toComplex‖) := by
                simpa [RatMotion.act] using congrArg Prod.snd hstep
              have h1 : (⟨-2000 + sShiftQ (i1.1 + 1), 0⟩ : GaussianRat).toComplex =
                  ⟨-2000 + (sShiftQ (i1.1 + 1) : ℝ), 0⟩ := by apply Complex.ext <;> simp [GaussianRat.toComplex]
              have h2 : (⟨-2000 + sShiftQ (i0.1 + 1), (heightNat W : ℚ)⟩ : GaussianRat).toComplex =
                  ⟨-2000 + (sShiftQ (i0.1 + 1) : ℝ), 0⟩ + Complex.I * W.height := by
                apply Complex.ext <;> simp [GaussianRat.toComplex, hH_cast]
              rw [hral, ← huj_eq, ← hshift_diff, hpt_out, hpt_in, Forcing.RigidMotion.apply, Forcing.RigidMotion.apply,
                hm_p_t, hm_p_r, hm_q_t, hm_q_r, h1, h2, hst1, hst2]
              ring
            have ⟨hrr, hrM⟩ := compState_step_rel_rot' W hW b (k := 2 * W.n - i0.1) (by rw [W.fullSeq_length]; omega)
            rw [hi1_step] at hrr hrM
            refine hcard_card_joint _ _ hp_ne hq_ne hp_nt j_out hj_out j_in hj_in δ hδ0 (by linarith only [hδ1])
              (by simpa [motionEta, compMotionEta0, compMotion, hne0, hne1] using hrr)
              (by simpa [motionEta, compMotionEta0, compMotion, hne0, hne1, cardSpecOfPieceEta_M, cardSpecOfPiece] using hrM)
              hral hapx ?_
            intro j' hj' hjj k' hk'
            rw [hpt_out, hpt_in]
            have hj'_eq : (cardSpecOfPieceEta W (.card i1 (!(b i1)))).inPorts[j']'hj' =
                ⟨⟨-2000, 0⟩, tagRotQ W (i1.1 + 1)⟩ := by
              simp only [cardSpecOfPieceEta_inPorts, cardSpecOfPiece, j_in] at hj' hjj ⊢
              split_ifs at hj' hjj ⊢
              · have : j' = 0 := by simp at hj'; omega
                subst this; rfl
              · have : j' = 1 := by simp at hj'; omega
                subst this; rfl
            rw [hj'_eq]
            have hk'_cases : ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[k']'hk').apex.re =
                  -2000 + (W.fwd i0 (!(b i0))).d.re ∨
                ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[k']'hk').apex.re =
                  -2000 + sShiftQ (i0.1 + 1) := by
              simp only [cardSpecOfPieceEta_outPorts, cardSpecOfPiece] at hk' ⊢
              split_ifs at hk' ⊢
              · have : k' = 0 ∨ k' = 1 := by simp at hk'; omega
                rcases this with rfl | rfl <;> [right; left] <;> simp [GaussianRat.add_re]
              · have : k' = 0 ∨ k' = 1 := by simp at hk'; omega
                rcases this with rfl | rfl <;> [left; right] <;> simp [GaussianRat.add_re]
            have hs_opp : (sShiftQ (i0.1 + 1) : ℝ) = -(sShiftQ (i1.1 + 1) : ℝ) := by
              have : i0.1 + 1 = (i1.1 + 1) + 1 := by dsimp [i0, i1]; omega
              rw [this, sShiftQ_succ']; push_cast; ring
            have hs_abs : |(sShiftQ (i1.1 + 1) : ℝ)| = 200 := by unfold sShiftQ; split_ifs <;> norm_num
            have hd := abs_lt.mp (hd_re i0 (!(b i0)))
            rcases hk'_cases with hkc | hkc
            · rw [hkc]; simp only [Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
              have hdiff : (-2000 + (sShiftQ (i0.1 + 1) : ℝ) + -2000 - (-2000 + (sShiftQ (i1.1 + 1) : ℝ))) -
                  (-2000 + ((W.fwd i0 (!(b i0))).d.re : ℝ)) = -2 * (sShiftQ (i1.1 + 1) : ℝ) - ((W.fwd i0 (!(b i0))).d.re : ℝ) := by
                linarith only [hs_opp]
              rw [hdiff]
              rcases abs_cases (sShiftQ (i1.1 + 1) : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [abs_of_nonpos (by linarith only [h1, hs_abs, hd.1])]; linarith only [h1, hs_abs, hd.1]
              · rw [abs_of_nonneg (by linarith only [h1, hs_abs, hd.2])]; linarith only [h1, hs_abs, hd.2]
            · rw [hkc]; simp only [Rat.cast_add, Rat.cast_neg, Rat.cast_ofNat]
              have hdiff : (-2000 + (sShiftQ (i0.1 + 1) : ℝ) + -2000 - (-2000 + (sShiftQ (i1.1 + 1) : ℝ))) -
                  (-2000 + (sShiftQ (i0.1 + 1) : ℝ)) = -(sShiftQ (i1.1 + 1) : ℝ) := by ring
              rw [hdiff, abs_neg, hs_abs]; norm_num
          · -- Regime 5: `k = 2 * W.n + 1`: `card 0 (!b 0)` → `terminal` (with slide `t_last ∈ (0.99, 1.01)`!)
            have hk_eq : k = 2 * W.n + 1 := by omega
            subst hk_eq
            let i0 : Fin W.n := ⟨0, W.hn⟩
            have hp_eq : p = .card i0 (!(b i0)) := by
              simp only [p, compPiece, show 2 * W.n + 1 ≠ 0 by omega, ↓reduceDIte,
                show ¬(2 * W.n + 1 ≤ W.n) by omega, show 2 * W.n + 1 ≠ W.n + 1 by omega, le_refl, i0]
              have hfin : (⟨2 * W.n + 1 - (2 * W.n + 1), by omega⟩ : Fin W.n) = ⟨0, W.hn⟩ := Fin.ext (by dsimp; omega)
              rw [hfin]
            have hq_eq : q = .terminal := by
              simp only [q, compPiece, show 2 * W.n + 1 + 1 ≠ 0 by omega, ↓reduceDIte,
                show ¬(2 * W.n + 1 + 1 ≤ W.n) by omega, show 2 * W.n + 1 + 1 ≠ W.n + 1 by omega,
                show ¬(2 * W.n + 1 + 1 ≤ 2 * W.n + 1) by omega]
            dsimp only [Qp, Qq]
            rw [hp_eq, hq_eq]
            have hp_ne : Forcing.PieceId.card i0 (!(b i0)) ≠ .frame := by simp
            have hq_ne : (Forcing.PieceId.terminal : Forcing.PieceId W) ≠ .frame := by simp
            have hp_nt : Forcing.PieceId.card i0 (!(b i0)) ≠ .terminal := by simp
            have hj_out : 1 < (cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts.length := by
              simp [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, i0]
            have hj_in : 0 < (cardSpecOfPieceEta W .terminal).inPorts.length := by
              simp [cardSpecOfPieceEta_inPorts, cardSpecOfPiece]
            have hpt_out : (cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[1]'hj_out =
                ⟨⟨-2000 + sShiftQ 1, (heightNat W : ℚ)⟩, (W.retMotion i0 (!(b i0))).v * tagRotQ W (W.n + 2)⟩ := by
              simp [cardSpecOfPieceEta_outPorts, cardSpecOfPiece, i0]
            have hpt_in : (cardSpecOfPieceEta W .terminal).inPorts[0]'hj_in =
                ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 2)⟩ := rfl
            have hstep := compState_succ W b (k := 2 * W.n) (by rw [W.fullSeq_length]; omega)
            have hret0 : (W.fullSeq b)[2 * W.n]'(by rw [W.fullSeq_length]; omega) = W.retMotion i0 (!(b i0)) := by
              simpa [i0] using fullSeq_getElem_ret W b i0
            rw [hret0, compState_terminal] at hstep
            have hterm_r : (W.terminalState W.height b).2 = 1 := hacc.2.2
            have hne0 : (!(b i0)) ≠ b i0 := by cases b i0 <;> decide
            have hm_p_r : (motionEta W b δ (.card i0 (!(b i0)))).r = (compState W b (2 * W.n)).2 := by
              simp [motionEta, compMotionEta0, compMotion, hne0, i0]
            have hm_q_r : (motionEta W b δ .terminal).r = 1 := by
              simp [motionEta, compMotionEta0]
            have hral : (motionEta W b δ (.card i0 (!(b i0)))).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[1]'hj_out).a =
                (motionEta W b δ .terminal).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W .terminal).inPorts[0]'hj_in).a := by
              rw [hpt_out, hpt_in, unitFrame_mul_ratMotion, hm_p_r, hm_q_r]
              have hprod : (compState W b (2 * W.n)).2 * ((W.retMotion i0 (!(b i0))).v.toComplex /
                  ↑‖(W.retMotion i0 (!(b i0))).v.toComplex‖) = 1 := by
                have := congrArg Prod.snd hstep
                simp only [RatMotion.act, hterm_r] at this
                exact this.symm
              rw [one_mul, ← mul_assoc, hprod, one_mul]
            let t_last := terminalSlideParamEta W b
            have htb := terminalSlideParamEta_bounds W hW b
            have hstep_p : compStep W b (.card i0 (!(b i0))) = 2 * W.n + 1 := by
              simp [compStep, hne0, i0]
            have hstep_q : compStep W b .terminal = 2 * W.n + 2 := by simp [compStep]
            have hshift_eq : jointShiftVec W b δ (compStep W b .terminal) =
                jointShiftVec W b δ (compStep W b (.card i0 (!(b i0)))) := by
              rw [hstep_p, hstep_q]; exact jointShiftVec_terminal W b δ
            have hapx : (motionEta W b δ .terminal).apply ((cardSpecOfPieceEta W .terminal).inPorts[0]'hj_in).apex.toComplex -
                (motionEta W b δ (.card i0 (!(b i0)))).apply
                  ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[1]'hj_out).apex.toComplex =
                ((motionEta W b δ (.card i0 (!(b i0)))).r *
                  VPort.unitFrame ((cardSpecOfPieceEta W (.card i0 (!(b i0)))).outPorts[1]'hj_out).a) * ⟨t_last, t_last⟩ := by
              have hm_p_t : (motionEta W b δ (.card i0 (!(b i0)))).t =
                  (compState W b (2 * W.n)).1 - 2000 -
                    (compState W b (2 * W.n)).2 * ⟨-2000 + (sShiftQ 1 : ℝ), 0⟩ +
                    jointShiftVec W b δ (compStep W b (.card i0 (!(b i0)))) := by
                simp [motionEta, compMotionEta0, compMotion, hne0, i0]
              have hm_q_t : (motionEta W b δ .terminal).t =
                  (W.terminalState W.height b).1 + VPort.unitFrame (tagRotQ W (W.n + 2)) * ⟨t_last, t_last⟩ +
                    jointShiftVec W b δ (compStep W b .terminal) := by
                simp [motionEta, compMotionEta0, t_last]
              have hz_eq : (W.terminalState W.height b).1 =
                  (compState W b (2 * W.n)).1 + (compState W b (2 * W.n)).2 * (Complex.I * W.height) := by
                have := congrArg Prod.fst hstep
                simp only [RatMotion.act, PairedReturnWord.retMotion] at this
                have h0 : (0 : GaussianRat).toComplex = 0 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
                rw [h0, add_zero] at this; exact this
              have h1 : (⟨-2000, 0⟩ : GaussianRat).toComplex = -2000 := by apply Complex.ext <;> simp [GaussianRat.toComplex]
              have h2 : (⟨-2000 + sShiftQ 1, (heightNat W : ℚ)⟩ : GaussianRat).toComplex =
                  ⟨-2000 + (sShiftQ 1 : ℝ), 0⟩ + Complex.I * W.height := by
                apply Complex.ext <;> simp [GaussianRat.toComplex, hH_cast]
              rw [hral, hpt_out, hpt_in, Forcing.RigidMotion.apply, Forcing.RigidMotion.apply,
                hm_p_t, hm_p_r, hm_q_t, hm_q_r, h1, h2, hz_eq, hshift_eq]
              ring
            have ⟨hrr, hrM⟩ := compState_step_rel_rot' W hW b (k := 2 * W.n) (by rw [W.fullSeq_length]; omega)
            rw [compState_terminal, hterm_r] at hrr hrM
            refine hcard_card_joint _ _ hp_ne hq_ne hp_nt 1 hj_out 0 hj_in t_last
              (by linarith only [htb.1]) (le_of_lt htb.2.1)
              (by simpa [motionEta, compMotionEta0, compMotion, hne0, i0] using hrr)
              (by simpa [motionEta, compMotionEta0, compMotion, hne0, i0, cardSpecOfPieceEta_M, cardSpecOfPiece] using hrM)
              hral hapx ?_
            intro j' hj' hjj; simp [cardSpecOfPieceEta_inPorts, cardSpecOfPiece] at hj'; omega

/-- **Disk-Gluing Completeness for `pairedWordToConnEta`**:
Under accepting choice `b` with strict negative x-drift at marked forward positions and at `turn`,
`pairedWordToConnEta W hW` admits an interior-disjoint rigid-motion placement whose pieces glue
along `ord k = finOfPiece W (compPiece W b k)` one segment at a time, so every prefix union is a
`SimplePolygon`. -/
theorem pairedWordToConnEta_diskGluing_complete
    (W : PairedReturnWord) (hW : PairedDataSetting W) (b : Fin W.n → Bool)
    (hacc : W.AcceptsChoice W.height b)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    (hturn_strict : (W.fwdState W.height b W.n le_rfl).1.re < 0) :
    ∃ (M : Fin (2 * W.n + 3) → PlaneRigidMotion)
      (ord : Fin (2 * W.n + 3) ≃ Fin (2 * W.n + 3)),
      let Q : Fin (2 * W.n + 3) → SimplePolygon := fun r =>
        (M (ord r)).mapSimplePolygon (((pairedWordToConnEta W hW).pieces (ord r)).toSimplePolygon)
      (∀ idx1 idx2 : Fin (2 * W.n + 3), idx1 ≠ idx2 →
        Disjoint ((M idx1).apply '' ((pairedWordToConnEta W hW).pieces idx1).interior)
                 ((M idx2).apply '' ((pairedWordToConnEta W hW).pieces idx2).interior)) ∧
      (∀ (k : ℕ) (_hk : k < 2 * W.n + 3),
        ∃ U : SimplePolygon,
          U.polyRegion = ⋃ (r : Fin (2 * W.n + 3)) (_ : r.1 ≤ k), (Q r).polyRegion) ∧
      (∀ (k : ℕ) (hk : k < 2 * W.n + 2),
        ∃ a b : Plane, a ≠ b ∧
          (⋃ (r : Fin (2 * W.n + 3)) (_ : r.1 ≤ k), (Q r).polyRegion) ∩
            (Q ⟨k + 1, by omega⟩).polyRegion = segment ℝ a b) := by
  let δ := etaDelta W b
  have hδ := etaDelta_bounds W b hmark_strict hturn_strict
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 / 500 := hδ.2.1
  let M : Fin (2 * W.n + 3) → PlaneRigidMotion :=
    fun idx => (motionEta W b δ (pieceOfFin W idx)).toPlaneRigid
  let ord : Fin (2 * W.n + 3) ≃ Fin (2 * W.n + 3) :=
    { toFun := fun k => finOfPiece W (compPiece W b k)
      invFun := fun idx => ⟨compStep W b (pieceOfFin W idx), compStep_lt W b (pieceOfFin W idx)⟩
      left_inv := fun k => Fin.ext (by simp [pieceOfFin_finOfPiece, compStep_compPiece])
      right_inv := fun idx => by simp [compPiece_compStep, finOfPiece_pieceOfFin] }
  refine ⟨M, ord, ?_, ?_, ?_⟩
  · -- Pairwise open-interior disjointness:
    intro idx1 idx2 hne
    change Disjoint
      ((M idx1).apply '' ((pairedWordToConnEta W hW).pieces idx1).toSimplePolygon.polyInt)
      ((M idx2).apply '' ((pairedWordToConnEta W hW).pieces idx2).toSimplePolygon.polyInt)
    rw [← PlaneRigidMotion.polyInt_mapSimplePolygon, ← PlaneRigidMotion.polyInt_mapSimplePolygon,
        pairedWordToConnEta_piece_toSimplePolygon, pairedWordToConnEta_piece_toSimplePolygon]
    let p := pieceOfFin W idx1
    let q := pieceOfFin W idx2
    have hpq : p ≠ q := fun heq => hne (by
      have := congrArg (finOfPiece W) heq
      rwa [finOfPiece_pieceOfFin, finOfPiece_pieceOfFin] at this)
    have hstep_ne : compStep W b p ≠ compStep W b q := fun heq => hpq (compStep_inj W b heq)
    have hlt_disj : ∀ u v : Forcing.PieceId W, compStep W b u < compStep W b v →
        Disjoint
          ((motionEta W b δ u).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW u)).polyInt
          ((motionEta W b δ v).toPlaneRigid.mapSimplePolygon (pieceSimplePolyEta W hW v)).polyInt := by
      intro u v hlt
      by_cases hadj : compStep W b v = compStep W b u + 1
      · have hk : compStep W b u + 1 < 2 * W.n + 3 := by have := compStep_lt W b v; omega
        have hjoint := (motionEta_adj_joint W hW b hacc hmark_strict hδ0 hδ1 (compStep W b u) hk).1
        have hu_eq : compPiece W b ⟨compStep W b u, by omega⟩ = u := compPiece_compStep W b u
        have hv_eq : compPiece W b ⟨compStep W b u + 1, hk⟩ = v := by
          have : (⟨compStep W b u + 1, hk⟩ : Fin (2 * W.n + 3)) = ⟨compStep W b v, compStep_lt W b v⟩ :=
            Fin.ext hadj.symm
          rw [this]; exact compPiece_compStep W b v
        simpa only [hu_eq, hv_eq] using hjoint
      · have hgap : compStep W b u + 2 ≤ compStep W b v := by omega
        have hreg := motionEta_polyRegion_nonadj_disjoint W hW b hacc hmark_strict hturn_strict hgap
        exact hreg.mono subset_closure subset_closure
    rcases lt_or_gt_of_ne hstep_ne with hlt | hgt
    · exact hlt_disj p q hlt
    · exact (hlt_disj q p hgt).symm
  · -- Inductive disk gluing along `Q`:
    intro k hk
    let Q : Fin (2 * W.n + 3) → SimplePolygon := fun r =>
      (M (ord r)).mapSimplePolygon (((pairedWordToConnEta W hW).pieces (ord r)).toSimplePolygon)
    have hQ_eq : ∀ (r : Fin (2 * W.n + 3)),
        Q r = (motionEta W b δ (compPiece W b r)).toPlaneRigid.mapSimplePolygon
                (pieceSimplePolyEta W hW (compPiece W b r)) := fun r => by
      dsimp only [Q, M, ord, Equiv.coe_fn_mk]
      have hpc := pairedWordToConnEta_piece_toSimplePolygon W hW (finOfPiece W (compPiece W b r))
      rw [hpc, pieceOfFin_finOfPiece]
    have hnonadj : ∀ (r : Fin (2 * W.n + 3)) (k' : ℕ) (hk' : k' + 1 < 2 * W.n + 3), r.1 < k' →
        Disjoint (Q r).polyRegion (Q ⟨k' + 1, hk'⟩).polyRegion := by
      intro r k' hk' hr
      rw [hQ_eq r, hQ_eq ⟨k' + 1, hk'⟩]
      apply motionEta_polyRegion_nonadj_disjoint W hW b hacc hmark_strict hturn_strict
      rw [compStep_compPiece, compStep_compPiece]
      dsimp; omega
    have hstep_glue : ∀ m : ℕ, m < 2 * W.n + 3 →
        ∃ U : SimplePolygon,
          U.polyRegion = ⋃ (r : Fin (2 * W.n + 3)) (_ : r.1 ≤ m), (Q r).polyRegion := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨Q ⟨0, hm⟩, ?_⟩
        ext x
        simp only [Set.mem_iUnion, Nat.le_zero]
        constructor
        · intro hx; exact ⟨⟨0, hm⟩, rfl, hx⟩
        · rintro ⟨r, hr0, hx⟩
          have : r = ⟨0, hm⟩ := Fin.ext hr0
          rwa [← this]
      | succ m ih =>
        intro hm
        obtain ⟨U_m, hU_m⟩ := ih (by omega)
        have hjoint := motionEta_adj_joint W hW b hacc hmark_strict hδ0 hδ1 m hm
        have hdisj_int : Disjoint U_m.polyInt (Q ⟨m + 1, hm⟩).polyInt := by
          rw [← U_m.interior_polyRegion_eq, hU_m]
          rw [Set.disjoint_left]
          intro x hxU hxQ
          have hxU_reg : x ∈ ⋃ (r : Fin (2 * W.n + 3)) (_ : r.1 ≤ m), (Q r).polyRegion :=
            interior_subset hxU
          rcases Set.mem_iUnion₂.mp hxU_reg with ⟨r, hr_le, hx_reg⟩
          rcases lt_or_eq_of_le hr_le with hr_lt | _
          · have hdisj_r := hnonadj r m hm hr_lt
            exact Set.disjoint_left.mp hdisj_r hx_reg (subset_closure hxQ)
          · have hV_open : IsOpen (_root_.interior (⋃ (r : Fin (2 * W.n + 3)) (_ : r.1 ≤ m), (Q r).polyRegion) ∩
                (Q ⟨m + 1, hm⟩).polyInt) :=
              isOpen_interior.inter (Q ⟨m + 1, hm⟩).isOpen_polyInt
            have hV_sub : _root_.interior (⋃ (r : Fin (2 * W.n + 3)) (_ : r.1 ≤ m), (Q r).polyRegion) ∩
                (Q ⟨m + 1, hm⟩).polyInt ⊆ (Q ⟨m, by omega⟩).polyRegion := by
              intro y ⟨hy1, hy2⟩
              rcases Set.mem_iUnion₂.mp (interior_subset hy1) with ⟨r', hr', hyr'⟩
              rcases lt_or_eq_of_le hr' with hr'_lt | hr'_eq
              · exact absurd (subset_closure hy2) (Set.disjoint_left.mp (hnonadj r' m hm hr'_lt) hyr')
              · rwa [show ⟨m, by omega⟩ = r' from Fin.ext hr'_eq.symm]
            have hx_int : x ∈ (Q ⟨m, by omega⟩).polyInt := by
              rw [← (Q ⟨m, by omega⟩).interior_polyRegion_eq]
              exact interior_maximal hV_sub hV_open ⟨hxU, hxQ⟩
            have hdisj_adj : Disjoint (Q ⟨m, by omega⟩).polyInt (Q ⟨m + 1, hm⟩).polyInt := by
              rw [hQ_eq ⟨m, by omega⟩, hQ_eq ⟨m + 1, hm⟩]; exact hjoint.1
            exact Set.disjoint_left.mp hdisj_adj hx_int hxQ
        obtain ⟨a, b_pt, hab, hinter_adj⟩ := hjoint.2
        have hinter : U_m.polyRegion ∩ (Q ⟨m + 1, hm⟩).polyRegion = segment ℝ a b_pt := by
          rw [hU_m]
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨r, hr, hxr⟩, hxQ⟩
            rcases lt_or_eq_of_le hr with hr_lt | hr_eq
            · exact absurd hxQ (Set.disjoint_left.mp (hnonadj r m hm hr_lt) hxr)
            · have hr0 : r = ⟨m, by omega⟩ := Fin.ext hr_eq
              rw [hr0] at hxr
              rw [hQ_eq ⟨m, by omega⟩] at hxr
              rw [hQ_eq ⟨m + 1, hm⟩] at hxQ
              rw [← hinter_adj]
              exact ⟨hxr, hxQ⟩
          · intro hx_seg
            have hx_pair : x ∈ (Q ⟨m, by omega⟩).polyRegion ∩ (Q ⟨m + 1, hm⟩).polyRegion := by
              rw [hQ_eq ⟨m, by omega⟩, hQ_eq ⟨m + 1, hm⟩, hinter_adj]; exact hx_seg
            exact ⟨⟨⟨m, by omega⟩, le_rfl, hx_pair.1⟩, hx_pair.2⟩
        obtain ⟨W_next, hW_reg, _⟩ := glue_simplePolygon_along_segment U_m (Q ⟨m + 1, hm⟩) hab hdisj_int hinter
        refine ⟨W_next, ?_⟩
        rw [hW_reg, hU_m]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨r, hr, hxr⟩ | hxQ)
          · exact ⟨r, by omega, hxr⟩
          · exact ⟨⟨m + 1, hm⟩, le_rfl, hxQ⟩
        · rintro ⟨r, hr, hxr⟩
          rcases lt_or_eq_of_le hr with hr_lt | hr_eq
          · exact Or.inl ⟨r, by omega, hxr⟩
          · right
            have : r = ⟨m + 1, hm⟩ := Fin.ext hr_eq
            rwa [← this]
    exact hstep_glue k hk
  · -- Single-segment intersection at every prefix step `k < 2 * W.n + 2`:
    intro k hk
    let Q : Fin (2 * W.n + 3) → SimplePolygon := fun r =>
      (M (ord r)).mapSimplePolygon (((pairedWordToConnEta W hW).pieces (ord r)).toSimplePolygon)
    have hQ_eq : ∀ (r : Fin (2 * W.n + 3)),
        Q r = (motionEta W b δ (compPiece W b r)).toPlaneRigid.mapSimplePolygon
                (pieceSimplePolyEta W hW (compPiece W b r)) := fun r => by
      dsimp only [Q, M, ord, Equiv.coe_fn_mk]
      have hpc := pairedWordToConnEta_piece_toSimplePolygon W hW (finOfPiece W (compPiece W b r))
      rw [hpc, pieceOfFin_finOfPiece]
    have hnonadj : ∀ (r : Fin (2 * W.n + 3)), r.1 < k →
        Disjoint (Q r).polyRegion (Q ⟨k + 1, by omega⟩).polyRegion := by
      intro r hr
      rw [hQ_eq r, hQ_eq ⟨k + 1, by omega⟩]
      apply motionEta_polyRegion_nonadj_disjoint W hW b hacc hmark_strict hturn_strict
      rw [compStep_compPiece, compStep_compPiece]
      dsimp; omega
    obtain ⟨a, b_pt, hab, hinter_adj⟩ :=
      (motionEta_adj_joint W hW b hacc hmark_strict hδ0 hδ1 k (by omega)).2
    refine ⟨a, b_pt, hab, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨r, hr, hxr⟩, hxQ⟩
      rcases lt_or_eq_of_le hr with hr_lt | hr_eq
      · exact absurd hxQ (Set.disjoint_left.mp (hnonadj r hr_lt) hxr)
      · have hr0 : r = ⟨k, by omega⟩ := Fin.ext hr_eq
        change x ∈ (Q r).polyRegion at hxr
        change x ∈ (Q ⟨k + 1, by omega⟩).polyRegion at hxQ
        rw [hr0] at hxr
        rw [hQ_eq ⟨k, by omega⟩] at hxr
        rw [hQ_eq ⟨k + 1, by omega⟩] at hxQ
        rw [← hinter_adj]
        exact ⟨hxr, hxQ⟩
    · intro hx_seg
      have hx_pair : x ∈ (Q ⟨k, by omega⟩).polyRegion ∩ (Q ⟨k + 1, by omega⟩).polyRegion := by
        rw [hQ_eq ⟨k, by omega⟩, hQ_eq ⟨k + 1, by omega⟩, hinter_adj]; exact hx_seg
      exact ⟨⟨⟨k, by omega⟩, le_rfl, hx_pair.1⟩, hx_pair.2⟩

/-- **Main Theorem (`CONNSimple` Completeness for `pairedWordToConnEta`)**:
Under accepting choice `b` with strict negative x-drift at marked forward positions and at `turn`,
`CONNSimple.Accepted (pairedWordToConnEta W hW)` holds. -/
theorem pairedWordToConnEta_simple_complete
    (W : PairedReturnWord) (hW : PairedDataSetting W) (b : Fin W.n → Bool)
    (hacc : W.AcceptsChoice W.height b)
    (hmark_strict : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0)
    (hturn_strict : (W.fwdState W.height b W.n le_rfl).1.re < 0) :
    CONNSimple.Accepted (pairedWordToConnEta W hW) := by
  obtain ⟨M, ord, hdisj, hpref, _⟩ :=
    pairedWordToConnEta_diskGluing_complete W hW b hacc hmark_strict hturn_strict
  obtain ⟨U, hU⟩ := hpref (2 * W.n + 2) (by omega)
  refine ⟨M, hdisj, U, ?_⟩
  rw [hU]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨r, _, hxr⟩
    refine ⟨ord r, ?_⟩
    have hreg : ((M (ord r)).mapSimplePolygon (((pairedWordToConnEta W hW).pieces (ord r)).toSimplePolygon)).polyRegion =
        (M (ord r)).apply '' ((pairedWordToConnEta W hW).pieces (ord r)).region :=
      PlaneRigidMotion.polyRegion_mapSimplePolygon (M (ord r)) (((pairedWordToConnEta W hW).pieces (ord r)).toSimplePolygon)
    rwa [← hreg]
  · rintro ⟨idx, hidx⟩
    refine ⟨ord.symm idx, Nat.le_of_lt_succ (ord.symm idx).2, ?_⟩
    have hreg : ((M (ord (ord.symm idx))).mapSimplePolygon (((pairedWordToConnEta W hW).pieces (ord (ord.symm idx))).toSimplePolygon)).polyRegion =
        (M (ord (ord.symm idx))).apply '' ((pairedWordToConnEta W hW).pieces (ord (ord.symm idx))).region :=
      PlaneRigidMotion.polyRegion_mapSimplePolygon _ _
    rw [hreg, ord.apply_symm_apply]
    exact hidx

end ConnLean
