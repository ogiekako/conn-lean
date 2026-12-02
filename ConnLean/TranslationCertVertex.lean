import ConnLean.TranslationCertDefs

namespace ConnLean

open private connTranslationAccepted_iff_rat_cert intMatInvRat from ConnLean.Section6

namespace TransCertVertex

lemma unitRot_one : (1 : GaussianInt).unitRot = 1 := by
  simp [GaussianInt.unitRot, GaussianInt.toComplex_one]

lemma triV_intTriToRaw' (Δ : IntTriangle) (k : Fin 3) :
    triV (intTriToRaw' Δ) k.1 = Δ.v k ∧
    triV (intTriToRaw' Δ) ((k.1 + 1) % 3) - triV (intTriToRaw' Δ) k.1 = Δ.sideVec k := by
  fin_cases k <;> simp [triV, intTriToRaw', IntTriangle.sideVec]

lemma toComplex_perpI (u : GaussianInt) :
    (GaussianInt.I * 1 * u).toComplex = (perpI u).toComplex := by
  apply Complex.ext <;> simp [GaussianInt.toComplex, perpI]

lemma toComplex_nrmI (u : GaussianInt) :
    -Complex.I * 1 * u.toComplex = (nrmI u).toComplex := by
  apply Complex.ext <;> simp [GaussianInt.toComplex, nrmI]

/-- Scaling the placed point by `D`. -/
lemma placePt_scale (inst : NormalizedConnInstance) (xs : ℕ → ℤ) (D : ℤ) (hD : (D : ℝ) ≠ 0)
    (x : Fin (2 * inst.n - 1) → ℝ) (hx : ∀ k, x k = (xs k.1 : ℝ) / D)
    (i : Fin inst.n) (p : GaussianInt) :
    (D : ℝ) * (placePt (vecToTrans inst x i) 1 p).re = ((scalePt D (intTrans xs i.1) p).1 : ℝ) ∧
    (D : ℝ) * (placePt (vecToTrans inst x i) 1 p).im = ((scalePt D (intTrans xs i.1) p).2 : ℝ) := by
  unfold placePt vecToTrans intTrans scalePt
  by_cases h : i.1 = 0
  · simp [h]
  · simp only [h, dif_neg, if_false, not_false_eq_true]
    simp only [Complex.add_re, Complex.add_im, one_mul, GaussianInt.toComplex_re,
      GaussianInt.toComplex_im, hx]
    push_cast
    constructor <;> field_simp <;> ring

lemma cdot_scale (inst : NormalizedConnInstance) (xs : ℕ → ℤ) (D : ℤ) (hD : (D : ℝ) ≠ 0)
    (x : Fin (2 * inst.n - 1) → ℝ) (hx : ∀ k, x k = (xs k.1 : ℝ) / D)
    (i : Fin inst.n) (g p : GaussianInt) :
    (D : ℝ) * cdot g.toComplex (placePt (vecToTrans inst x i) 1 p) =
      (dotI g (scalePt D (intTrans xs i.1) p) : ℝ) := by
  obtain ⟨h1, h2⟩ := placePt_scale inst xs D hD x hx i p
  unfold cdot dotI
  push_cast
  rw [← h1, ← h2]
  simp only [GaussianInt.toComplex_re, GaussianInt.toComplex_im]
  ring


lemma toComplex_one_mul (u : GaussianInt) : (1 * u).toComplex = u.toComplex := by
  apply Complex.ext <;> simp [GaussianInt.toComplex]

/-- Integer form of the constraints for a point of the translation polytope with all rotations
equal to `1`, given as `xs / D`. -/
lemma intCond_of_mem (inst : NormalizedConnInstance) (T : ContactTree inst)
    (sides : ChoiceOfSides inst)
    (hanti : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      isAntiparallel (T.psiEdge j).vec (T.chiEdge j).vec = true)
    (xs : ℕ → ℤ) (D : ℤ) (hDpos : 0 < D)
    (x : Fin (2 * inst.n - 1) → ℝ) (hx : ∀ k, x k = (xs k.1 : ℝ) / D)
    (hmem : x ∈ TranslationPolytope inst T (fun _ => 1) sides) (hζpos : 0 < vecToZeta inst x) :
    IntCond inst T sides xs D := by
  have hz : T.Aligns (fun _ => 1) := by
    refine ⟨fun _ => by intro h0; have := congr_arg GaussianInt.re h0; simp at this, rfl,
      fun j hj => ?_⟩
    rcases (isAntiparallel_iff _ _ (T.psiEdge j).vec_ne_zero).mp (hanti j hj) with ⟨lam, hlam, heq⟩
    exact ⟨lam, hlam, by simpa [GaussianInt.toComplex_one] using heq⟩
  obtain ⟨hcont, hsep, -, hζ1⟩ := (mem_translationPolytope_iff inst T _ hz sides x).mp hmem
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
  have hζ : vecToZeta inst x = (xs (2 * inst.n - 2) : ℝ) / D := hx _
  have hDζ : (D : ℝ) * vecToZeta inst x = xs (2 * inst.n - 2) := by
    rw [hζ]; field_simp
  have hcd := cdot_scale inst xs D hDne x hx
  refine ⟨hDpos, ?_, ?_, ?_, ?_⟩
  · have := mul_pos hDR hζpos
    rw [hDζ] at this; exact_mod_cast this
  · have := mul_le_mul_of_nonneg_left hζ1 hDR.le
    rw [hDζ, mul_one] at this; exact_mod_cast this
  · intro j hj
    have h := hcont j hj
    simp only [unitRot_one, toComplex_perpI, toComplex_one_mul] at h
    obtain ⟨e1, e2, e3⟩ := h
    unfold contactInt
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hanti j hj, ?_, ?_, ?_⟩
    · have := congrArg (fun r => (D : ℝ) * r) e1
      simp only [hcd] at this
      exact_mod_cast this
    · have := mul_le_mul_of_nonneg_left e2 hDR.le
      rw [mul_add, hDζ, hcd, hcd] at this
      exact_mod_cast this
    · have := mul_le_mul_of_nonneg_left e3 hDR.le
      rw [mul_add, hDζ, hcd, hcd] at this
      exact_mod_cast this
  · intro pIdx
    have h := hsep pIdx
    dsimp only at h ⊢
    rcases hs : sides pIdx with ⟨owner, k⟩
    rw [hs] at h
    have key : ∀ (Δ₁ Δ₂ : IntTriangle) (i₁ i₂ : Fin inst.n),
        SideSeparates Δ₁ (vecToTrans inst x i₁) (1 : GaussianInt).unitRot k
          Δ₂ (vecToTrans inst x i₂) (1 : GaussianInt).unitRot →
        sepInt D (intTriToRaw' Δ₁) (intTrans xs i₁.1) k.1 (intTriToRaw' Δ₂)
          (intTrans xs i₂.1) = true := by
      intro Δ₁ Δ₂ i₁ i₂ hS
      unfold SideSeparates at hS
      simp only [unitRot_one, toComplex_nrmI] at hS
      unfold sepInt
      rw [(triV_intTriToRaw' Δ₁ k).2, (triV_intTriToRaw' Δ₁ k).1]
      have hv : ∀ q : Fin 3, triV (intTriToRaw' Δ₂) q.1 = Δ₂.v q := fun q =>
        (triV_intTriToRaw' Δ₂ q).1
      have h0 := hv 0
      have h1 := hv 1
      have h2 := hv 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, h0, h1, h2]
      refine ⟨?_, ?_, ?_⟩ <;>
      · first
        | (have := mul_le_mul_of_nonneg_left (hS 0) hDR.le
           rw [hcd, hcd] at this; exact_mod_cast this)
        | (have := mul_le_mul_of_nonneg_left (hS 1) hDR.le
           rw [hcd, hcd] at this; exact_mod_cast this)
        | (have := mul_le_mul_of_nonneg_left (hS 2) hDR.le
           rw [hcd, hcd] at this; exact_mod_cast this)
    cases owner
    · simp only [Bool.not_false, if_true] at h
      simp only [Bool.false_eq_true, if_false]
      exact key _ _ _ _ h
    · simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [if_true]
      exact key _ _ _ _ h

/-- Bit size of the instance is linear in the encoding length. -/
lemma normConnBitSize_le_enc (inst : NormalizedConnInstance) :
    normConnBitSize inst ≤ 10 * (encodeNormalizedConn inst).length + 1 := by
  have h1 := rawNormConnBitSize_le_enc (normConnToRaw inst).2
  rw [rawNormConnBitSize_eq] at h1
  have h2 : (encList encRawNormPoly (normConnToRaw inst).2).length ≤
      (encodeNormalizedConn inst).length := by
    rw [encodeNormalizedConn_eq_raw]; unfold encRawNormConn; rw [List.length_append]; omega
  omega

lemma n_le_normConnBitSize (inst : NormalizedConnInstance) : inst.n ≤ normConnBitSize inst := by
  unfold normConnBitSize; omega

/-- The exponent bound, as a polynomial in the bit size. -/
lemma exponent_le (inst : NormalizedConnInstance) :
    (2 * inst.n - 1) + ((2 * inst.n - 1) * (2 * inst.n - 1) + (2 * inst.n - 1) * BaOf inst + 1) +
      inst.n + BbOf inst + 1 ≤ 100 * (normConnBitSize inst + 1) ^ 3 := by
  set N := normConnBitSize inst
  have hn : inst.n ≤ N := n_le_normConnBitSize inst
  set d := 2 * inst.n - 1
  have hd : d ≤ 2 * N := by omega
  have hBz : BzOf inst ≤ 4 * N * N + 6 * N + 2 := by
    unfold BzOf
    have : 2 * inst.n * (2 * N + 3) ≤ 2 * N * (2 * N + 3) := Nat.mul_le_mul (by omega) le_rfl
    nlinarith
  have hBa : BaOf inst ≤ 4 * N * N + 10 * N + 12 := by unfold BaOf; omega
  have hBb : BbOf inst ≤ 8 * N * N + 16 * N + 14 := by
    have : 8 * N * N = 2 * (4 * N * N) := by ring
    unfold BbOf; omega
  have hdd : d * d ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hd hd
  have hdBa : d * BaOf inst ≤ (2 * N) * (4 * N * N + 10 * N + 12) := Nat.mul_le_mul hd hBa
  nlinarith

lemma prod_lt_two_pow (d E n b : ℕ) :
    ((d : ℕ) : ℤ) * (2 ^ E * ((n : ℤ) * 2 ^ b)) < 2 ^ (d + E + n + b + 1) := by
  have h1 : ((d : ℕ) : ℤ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc ((d : ℕ) : ℤ) * (2 ^ E * ((n : ℤ) * 2 ^ b))
      ≤ 2 ^ d * (2 ^ E * (2 ^ n * 2 ^ b)) := by gcongr
    _ = 2 ^ (d + E + n + b) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    _ < 2 ^ (d + E + n + b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)

end TransCertVertex

open TransCertVertex in
/-- From acceptance of translation-only `CONN`, an integer certificate of polynomial bit size:
a contact tree of depth `< n`, a choice of sides, numerators `xs` and a common denominator `D`
satisfying `IntCond`. -/
theorem transAccepted_intCert :
    ∃ Q : Polynomial ℕ, ∀ inst : NormalizedConnInstance, ConnTranslationAccepted inst →
      ∃ (T : ContactTree inst) (sides : ChoiceOfSides inst) (xs : ℕ → ℤ) (D : ℤ),
        IntCond inst T sides xs D ∧ (∀ j : Fin inst.n, T.depth j < inst.n) ∧
        (∀ k, (xs k).natAbs < 2 ^ Q.eval (encodeNormalizedConn inst).length) ∧
        D.natAbs < 2 ^ Q.eval (encodeNormalizedConn inst).length := by
  refine ⟨Polynomial.C 100 * (Polynomial.C 10 * Polynomial.X + Polynomial.C 2) ^ 3,
    fun inst hacc => ?_⟩
  obtain ⟨T, sides, I, hdep, hanti, hdet, hrows, hpos⟩ :=
    (connTranslationAccepted_iff_rat_cert inst).mp hacc
  let z : Fin inst.n → GaussianInt := fun _ => 1
  let A := polytopeA inst T z sides
  let B := polytopeB inst T z sides
  let AI := A.submatrix I id
  let Bint := polytopeBint inst T z sides
  let bvec : Fin (2 * inst.n - 1) → ℤ := fun c => ∑ m, Bint (I c) m
  let num : Fin (2 * inst.n - 1) → ℤ := AI.adjugate.mulVec bvec
  let δ : ℤ := AI.det
  let xs : ℕ → ℤ := fun k => if h : k < 2 * inst.n - 1 then δ.sign * num ⟨k, h⟩ else 0
  let D : ℤ := |δ|
  let xr : Fin (2 * inst.n - 1) → ℚ := (intMatInvRat AI * B.submatrix I id).mulVec (fun _ => 1)
  have hB : ∀ r m, B r m = (Bint r m : ℚ) := fun r m => by
    have := polytopeB_eq_polytopeBint_div inst T z rfl sides r m
    simpa [z, GaussianInt.normSq] using this
  have hxr : ∀ k, xr k = (num k : ℚ) / δ := fun k => by
    simp only [xr, num, bvec, δ, intMatInvRat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, hB, smul_eq_mul, mul_one, id]
    push_cast
    rw [div_eq_inv_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hδ0 : δ ≠ 0 := hdet
  have hDpos : 0 < D := abs_pos.mpr hδ0
  have hxs_div : ∀ k : Fin (2 * inst.n - 1), (num k : ℚ) / δ = (xs k.1 : ℚ) / D := fun k => by
    simp only [xs, D, dif_pos k.2]
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos'
    · rw [Int.sign_eq_neg_one_of_neg hneg, abs_of_neg hneg]
      push_cast; rw [neg_one_mul, neg_div, div_neg, neg_neg]
    · rw [Int.sign_eq_one_of_pos hpos', abs_of_pos hpos']
      push_cast; rw [one_mul]
  let x : Fin (2 * inst.n - 1) → ℝ := fun k => (xr k : ℝ)
  have hx : ∀ k, x k = (xs k.1 : ℝ) / D := fun k => by
    simp only [x, hxr, hxs_div]; push_cast; rfl
  have hmu : ContactTree.muVec z = fun _ => (1 : ℝ) := by
    funext i; simp [ContactTree.muVec, z, GaussianInt.toComplex_one]
  have hmem : x ∈ TranslationPolytope inst T z sides := by
    intro r
    have hB_eq : ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)) r =
        ((B.mulVec (fun _ => 1) r : ℚ) : ℝ) := by
      simp only [hmu, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, mul_one]
    have hA_eq : ((A.map (Int.cast (R := ℝ))).mulVec x) r =
        (((A.map (Int.cast (R := ℚ))).mulVec xr r : ℚ) : ℝ) := by
      simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_intCast]
    change ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)) r ≤
      ((A.map (Int.cast (R := ℝ))).mulVec x) r
    rw [hB_eq, hA_eq]
    exact_mod_cast hrows r
  have hζpos : 0 < vecToZeta inst x := by
    show (0 : ℝ) < (xr _ : ℝ)
    exact_mod_cast hpos
  -- Bit-size bounds.
  have hz1 : ∀ j, (z j).re.natAbs < 2 ^ BzOf inst ∧ (z j).im.natAbs < 2 ^ BzOf inst := fun j => by
    have h1 : 1 < 2 ^ BzOf inst := Nat.one_lt_two_pow (by unfold BzOf; omega)
    exact ⟨by simpa [z] using h1, by simp [z]⟩
  have hent := polytopeA_Bint_entry_bounds inst T z hz1 sides
  have hAI : ∀ r c, (AI r c).natAbs < 2 ^ BaOf inst := fun r c => hent.1 (I r) c
  have hBa1 : 1 ≤ BaOf inst := by unfold BaOf; omega
  have habs : ∀ {a : ℤ} {b : ℕ}, a.natAbs < 2 ^ b → |a| < (2 : ℤ) ^ b := fun h => by
    rw [← Int.natCast_natAbs]; exact_mod_cast h
  have hδb := det_natAbs_lt_of_entry_lt AI hAI
  have hadj := adjugate_natAbs_lt_of_entry_lt hBa1 AI hAI
  obtain ⟨E, hE⟩ : ∃ E, E = (2 * inst.n - 1) * (2 * inst.n - 1) + (2 * inst.n - 1) * BaOf inst + 1 :=
    ⟨_, rfl⟩
  rw [← hE] at hδb hadj
  have hbv : ∀ c, |bvec c| ≤ (inst.n : ℤ) * 2 ^ BbOf inst := fun c => by
    calc |bvec c| ≤ ∑ m, |Bint (I c) m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin inst.n, (2 : ℤ) ^ BbOf inst :=
          Finset.sum_le_sum fun m _ => le_of_lt (habs (hent.2 (I c) m))
      _ = (inst.n : ℤ) * 2 ^ BbOf inst := by simp
  have hnum : ∀ k, |num k| ≤ ((2 * inst.n - 1 : ℕ) : ℤ) * (2 ^ E * ((inst.n : ℤ) * 2 ^ BbOf inst)) :=
    fun k => by
      have hk : num k = ∑ c, AI.adjugate k c * bvec c := by
        simp only [num, Matrix.mulVec, dotProduct]
      rw [hk]
      calc |∑ c, AI.adjugate k c * bvec c| ≤ ∑ c, |AI.adjugate k c * bvec c| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin (2 * inst.n - 1), (2 : ℤ) ^ E * ((inst.n : ℤ) * 2 ^ BbOf inst) :=
            Finset.sum_le_sum fun c _ => by
              rw [abs_mul]
              exact mul_le_mul (le_of_lt (habs (hadj k c))) (hbv c) (abs_nonneg _) (by positivity)
        _ = _ := by simp
  have hprod := prod_lt_two_pow (2 * inst.n - 1) E inst.n (BbOf inst)
  set F := (2 * inst.n - 1) + E + inst.n + BbOf inst + 1 with hF
  have hFQ : F ≤ (Polynomial.C 100 * (Polynomial.C 10 * Polynomial.X + Polynomial.C 2) ^ 3 :
      Polynomial ℕ).eval (encodeNormalizedConn inst).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 := exponent_le inst
    have h2 := normConnBitSize_le_enc inst
    have h3 : (normConnBitSize inst + 1) ^ 3 ≤ (10 * (encodeNormalizedConn inst).length + 2) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    omega
  have hpowQ := Nat.pow_le_pow_right (n := 2) (by norm_num) hFQ
  refine ⟨T, sides, xs, D, intCond_of_mem inst T sides hanti xs D hDpos x hx hmem hζpos, hdep,
    ?_, ?_⟩
  · intro k
    have hk : |xs k| < 2 ^ F := by
      by_cases h : k < 2 * inst.n - 1
      · have : |xs k| ≤ |num ⟨k, h⟩| := by
          simp only [xs, dif_pos h, abs_mul]
          rcases lt_or_gt_of_ne hδ0 with hneg | hpos'
          · rw [Int.sign_eq_neg_one_of_neg hneg]; simp
          · rw [Int.sign_eq_one_of_pos hpos']; simp
        exact lt_of_le_of_lt (this.trans (hnum _)) hprod
      · simp only [xs, dif_neg h, abs_zero]; positivity
    have : (xs k).natAbs < 2 ^ F := by
      have : ((xs k).natAbs : ℤ) < 2 ^ F := by rw [Int.natCast_natAbs]; exact hk
      exact_mod_cast this
    exact lt_of_lt_of_le this hpowQ
  · have hDle : D.natAbs < 2 ^ F := by
      have : D.natAbs = δ.natAbs := Int.natAbs_abs δ
      rw [this]
      exact lt_of_lt_of_le hδb (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact lt_of_lt_of_le hDle hpowQ

end ConnLean

#print axioms ConnLean.transAccepted_intCert
