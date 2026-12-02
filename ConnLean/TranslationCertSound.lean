import ConnLean.TranslationCertDefs

/-!
# Soundness of the translation-only `CONN` certificate check

* `intCond_accepted`: the integer constraints `IntCond` (the constraints of
  `mem_translationPolytope_iff` with all rotations `1`, multiplied by the common denominator `D`)
  imply translation-only acceptance.
* `transCheckRaw_sound`: if the raw verifier accepts a certificate, the instance is accepted.
-/

namespace ConnLean

namespace TransCertSound

/-- The translation `T / D` as a complex number. -/
noncomputable def trC (D : ℤ) (t : ℤ × ℤ) : ℂ := ⟨(t.1 : ℝ) / D, (t.2 : ℝ) / D⟩

lemma cdot_trC (D : ℤ) (hD : 0 < D) (g : GaussianInt) (t : ℤ × ℤ) (p : GaussianInt) :
    cdot g.toComplex (placePt (trC D t) 1 p) = (dotI g (scalePt D t p) : ℝ) / D := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [cdot, placePt, trC, dotI, scalePt, one_mul, Complex.add_re, Complex.add_im,
    GaussianInt.toComplex_re, GaussianInt.toComplex_im]
  push_cast
  field_simp
  ring

lemma div_le_div_of_int {D a b : ℤ} (hD : 0 < D) (h : a ≤ b) : (a : ℝ) / D ≤ (b : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hD'.le

lemma unitRot_one : (1 : GaussianInt).unitRot = 1 := by
  simp [GaussianInt.unitRot, GaussianInt.toComplex_one]

lemma I_one_mul (v : GaussianInt) : GaussianInt.I * 1 * v = perpI v := by
  ext <;> simp [perpI]

lemma one_mul' (v : GaussianInt) : (1 : GaussianInt) * v = v := by
  ext <;> simp

lemma negI_toComplex (v : GaussianInt) :
    -Complex.I * 1 * v.toComplex = (nrmI v).toComplex := by
  apply Complex.ext <;> simp [nrmI, GaussianInt.toComplex]

lemma triV_raw (Δ : IntTriangle) (k : Fin 3) : triV (intTriToRaw' Δ) k.1 = Δ.v k := by
  fin_cases k <;> rfl

lemma sideVec_raw (Δ : IntTriangle) (k : Fin 3) :
    Δ.sideVec k = triV (intTriToRaw' Δ) ((k.1 + 1) % 3) - triV (intTriToRaw' Δ) k.1 := by
  fin_cases k <;> rfl

lemma sepInt_sound (D : ℤ) (hD : 0 < D) (Δ₁ Δ₂ : IntTriangle) (T₁ T₂ : ℤ × ℤ) (k : Fin 3)
    (h : sepInt D (intTriToRaw' Δ₁) T₁ k.1 (intTriToRaw' Δ₂) T₂ = true) :
    SideSeparates Δ₁ (trC D T₁) 1 k Δ₂ (trC D T₂) 1 := by
  unfold sepInt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  intro q
  rw [negI_toComplex, sideVec_raw, cdot_trC D hD, cdot_trC D hD]
  apply div_le_div_of_int hD
  rw [← triV_raw Δ₁ k, ← triV_raw Δ₂ q]
  fin_cases q
  · exact h0
  · exact h1
  · exact h2

lemma contactInt_sound (D Z : ℤ) (hD : 0 < D) (eP eC : IntEdge) (Ti Tj : ℤ × ℤ)
    (h : contactInt D Z (intEdgeToRaw eP) Ti (intEdgeToRaw eC) Tj = true) :
    isAntiparallel eP.vec eC.vec = true ∧
    cdot (perpI eP.vec).toComplex (placePt (trC D Ti) 1 eP.a) =
      cdot (perpI eP.vec).toComplex (placePt (trC D Tj) 1 eC.a) ∧
    cdot eP.vec.toComplex (placePt (trC D Ti) 1 eP.a) + (Z : ℝ) / D ≤
      cdot eP.vec.toComplex (placePt (trC D Tj) 1 eC.a) ∧
    cdot eP.vec.toComplex (placePt (trC D Tj) 1 eC.b) + (Z : ℝ) / D ≤
      cdot eP.vec.toComplex (placePt (trC D Ti) 1 eP.b) := by
  unfold contactInt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, he, h1, h2⟩ := h
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [cdot_trC D hD, cdot_trC D hD]
    exact congrArg (fun a : ℤ => (a : ℝ) / D) he
  · rw [cdot_trC D hD, cdot_trC D hD, ← add_div]
    have := div_le_div_of_int hD h1
    push_cast at this
    exact this
  · rw [cdot_trC D hD, cdot_trC D hD, ← add_div]
    have := div_le_div_of_int hD h2
    push_cast at this
    exact this

end TransCertSound

open TransCertSound in
/-- The integer constraints `IntCond` imply translation-only acceptance. -/
theorem intCond_accepted (inst : NormalizedConnInstance) (T : ContactTree inst)
    (sides : ChoiceOfSides inst) (xs : ℕ → ℤ) (D : ℤ)
    (h : IntCond inst T sides xs D) : ConnTranslationAccepted inst := by
  obtain ⟨hD, hZpos, hZle, hcon, hsep⟩ := h
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let z : Fin inst.n → GaussianInt := fun _ => 1
  let x : Fin (2 * inst.n - 1) → ℝ := fun k => (xs k : ℝ) / D
  have hvt : ∀ i : Fin inst.n, vecToTrans inst x i = trC D (intTrans xs i.1) := by
    intro i
    by_cases hi : i.1 = 0
    · simp only [vecToTrans, dif_pos hi, trC, intTrans, if_pos hi]
      apply Complex.ext <;> simp
    · simp only [vecToTrans, dif_neg hi, trC, intTrans, if_neg hi, x]
  have hzeta : vecToZeta inst x = (xs (2 * inst.n - 2) : ℝ) / D := rfl
  have halign : T.Aligns z := by
    refine ⟨fun _ => by intro h0; have := congr_arg GaussianInt.re h0; simp [z] at this,
      rfl, fun j hj => ?_⟩
    have hanti := (contactInt_sound D _ hD _ _ _ _ (hcon j hj)).1
    rcases (isAntiparallel_iff _ _ (T.psiEdge j).vec_ne_zero).mp hanti with ⟨lam, hlam, heq⟩
    exact ⟨lam, hlam, by simpa [z, GaussianInt.toComplex_one] using heq⟩
  have hx : x ∈ TranslationPolytope inst T z (sides) := by
    rw [mem_translationPolytope_iff inst T z halign sides x]
    refine ⟨fun j hj => ?_, fun pIdx => ?_, ?_, ?_⟩
    · obtain ⟨_, he, h1, h2⟩ := contactInt_sound D _ hD _ _ _ _ (hcon j hj)
      simp only [z, unitRot_one, hvt, I_one_mul, one_mul', hzeta]
      exact ⟨he, h1, h2⟩
    · have hs := hsep pIdx
      simp only at hs
      rcases hsd : sides pIdx with ⟨owner, sideIdx⟩
      rw [hsd] at hs
      simp only [z, unitRot_one, hvt]
      cases owner
      · simp only [Bool.not_false, if_true]
        simp only [Bool.false_eq_true, if_false] at hs
        exact sepInt_sound D hD _ _ _ _ _ hs
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        simp only [if_true] at hs
        exact sepInt_sound D hD _ _ _ _ _ hs
    · rw [hzeta]; exact div_nonneg (by exact_mod_cast hZpos.le) hDR.le
    · rw [hzeta, div_le_one hDR]; exact_mod_cast hZle
  have hzpos : 0 < vecToZeta inst x := by
    rw [hzeta]; exact div_pos (by exact_mod_cast hZpos) hDR
  have hsound := lemma_2_7_sound inst T z halign sides hx hzpos
  refine ⟨vecToTrans inst x, ?_⟩
  convert hsound using 2
  funext i; exact unitRot_one.symm

namespace TransCertSound

lemma raw_piece (inst : NormalizedConnInstance) (i : ℕ) (hi : i < inst.n) :
    (normConnToRaw inst).2.getD i ([], []) = normPolyToRaw (inst.pieces ⟨i, hi⟩) := by
  unfold normConnToRaw
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

lemma raw_edge (P : NormalizedPolygon) (k : ℕ) (hk : k < P.edges.length) (d : RawIntEdge) :
    (normPolyToRaw P).1.getD k d = intEdgeToRaw (P.edges.get ⟨k, hk⟩) := by
  unfold normPolyToRaw
  rw [List.getD_eq_getElem _ _ (by simp [hk])]
  simp

lemma raw_tri (P : NormalizedPolygon) (k : ℕ) (hk : k < P.triangles.length) (d : RawIntTri) :
    (normPolyToRaw P).2.getD k d = intTriToRaw' (P.triangles.get ⟨k, hk⟩) := by
  unfold normPolyToRaw
  rw [List.getD_eq_getElem _ _ (by simp [hk])]
  simp

lemma edge_raw (inst : NormalizedConnInstance) (i : Fin inst.n)
    (k : Fin (inst.pieces i).edges.length) (a b : ℕ) (ha : i.1 = a) (hb : k.1 = b) (d : RawIntEdge) :
    ((normConnToRaw inst).2.getD a ([], [])).1.getD b d = intEdgeToRaw ((inst.pieces i).edges.get k) := by
  subst ha hb
  rw [raw_piece inst i.1 i.2, raw_edge _ _ k.2]

lemma tri_raw (inst : NormalizedConnInstance) (i : Fin inst.n)
    (k : Fin (inst.pieces i).triangles.length) (d : RawIntTri) :
    ((normConnToRaw inst).2.getD i.1 ([], [])).2.getD k.1 d =
      intTriToRaw' ((inst.pieces i).triangles.get k) := by
  rw [raw_piece inst i.1 i.2, raw_tri _ _ k.2]

lemma raw_edges_length (P : NormalizedPolygon) : (normPolyToRaw P).1.length = P.edges.length := by
  simp [normPolyToRaw]

/-- The contact tree read from a certificate. -/
def certTree (inst : NormalizedConnInstance) (ws : List ℤ) (hroot : wNat ws inst.n = 0)
    (hpar : ∀ j : Fin inst.n, j.1 ≠ 0 →
      wNat ws j.1 < inst.n ∧ wNat ws (inst.n + wNat ws j.1) < wNat ws (inst.n + j.1)) :
    ContactTree inst where
  parent j := if h : wNat ws j.1 < inst.n then ⟨wNat ws j.1, h⟩ else ⟨0, inst.hn⟩
  depth j := wNat ws (inst.n + j.1)
  depth_root := by simpa using hroot
  depth_parent_lt j hj := by
    have hj' : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
    obtain ⟨hlt, hd⟩ := hpar j hj'
    simp only [dif_pos hlt]
    exact hd
  parentEdge j :=
    if h : wNat ws (2 * inst.n + j.1) <
        (inst.pieces (if h : wNat ws j.1 < inst.n then ⟨wNat ws j.1, h⟩ else ⟨0, inst.hn⟩)).edges.length
    then ⟨_, h⟩ else ⟨0, NormalizedPolygon.edges_nonempty _⟩
  childEdge j :=
    if h : wNat ws (3 * inst.n + j.1) < (inst.pieces j).edges.length
    then ⟨_, h⟩ else ⟨0, NormalizedPolygon.edges_nonempty _⟩

end TransCertSound

open TransCertSound in
/-- Soundness of the raw verifier of translation-only `CONN`. -/
theorem transCheckRaw_sound (inst : NormalizedConnInstance) (ws : List ℤ)
    (h : transCheckRaw (normConnToRaw inst) ws = true) : ConnTranslationAccepted inst := by
  unfold transCheckRaw at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hD, hZ, hZD, hroot, hJ, hP⟩ := h
  have hn := inst.hn
  have hJ' : ∀ j : Fin inst.n, j.1 ≠ 0 → transCheckJ (normConnToRaw inst) ws j.1 = true := by
    intro j hj
    rcases hJ j.1 j.2 with h0 | h1
    · exact absurd h0 hj
    · exact h1
  have hpar : ∀ j : Fin inst.n, j.1 ≠ 0 →
      wNat ws j.1 < inst.n ∧ wNat ws (inst.n + wNat ws j.1) < wNat ws (inst.n + j.1) := by
    intro j hj
    have := hJ' j hj
    unfold transCheckJ at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, this.2.1⟩
  let T := certTree inst ws hroot hpar
  let sides : ChoiceOfSides inst := fun pIdx =>
    (decide (3 ≤ wNat ws (6 * inst.n + pIdx.1)),
      ⟨wNat ws (6 * inst.n + pIdx.1) % 3, Nat.mod_lt _ (by norm_num)⟩)
  have hxs : wXs inst.n ws (2 * inst.n - 2) = ws.getD (6 * inst.n - 2) 0 := by
    unfold wXs; congr 1; omega
  apply intCond_accepted inst T sides (wXs inst.n ws) (ws.getD (6 * inst.n - 1) 0)
  refine ⟨hD, hxs ▸ hZ, hxs ▸ hZD, fun j hj => ?_, fun pIdx => ?_⟩
  · have hj' : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
    have hc := hJ' j hj'
    unfold transCheckJ at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hi, _, hpe, hce, hc⟩ := hc
    have hi : wNat ws j.1 < inst.n := hi
    have hparent : T.parent j = ⟨wNat ws j.1, hi⟩ := dif_pos hi
    have hpe' : wNat ws (2 * inst.n + j.1) < (inst.pieces (T.parent j)).edges.length := by
      rw [hparent]; rwa [raw_piece inst _ hi, raw_edges_length] at hpe
    have hce' : wNat ws (3 * inst.n + j.1) < (inst.pieces j).edges.length := by
      rwa [raw_piece inst _ j.2, raw_edges_length] at hce
    have hpeEq : T.parentEdge j = ⟨_, hpe'⟩ := dif_pos hpe'
    have hceEq : T.childEdge j = ⟨_, hce'⟩ := dif_pos hce'
    have hpeVal : (T.parentEdge j).1 = wNat ws (2 * inst.n + j.1) := by rw [hpeEq]
    have hceVal : (T.childEdge j).1 = wNat ws (3 * inst.n + j.1) := by rw [hceEq]
    have hpsi := edge_raw inst (T.parent j) (T.parentEdge j) _ _ (by rw [hparent]) hpeVal
      (⟨0, 0⟩, ⟨0, 0⟩)
    have hchi := edge_raw inst j (T.childEdge j) _ _ rfl hceVal (⟨0, 0⟩, ⟨0, 0⟩)
    have hpv : (T.parent j).1 = wNat ws j.1 := by rw [hparent]
    rw [hxs, ContactTree.psiEdge, ContactTree.chiEdge, ← hpsi, ← hchi, hpv]
    exact hc
  · have hP' : ∀ s < (inst.triPairs.map
        (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1)))).length,
        transCheckPair (normConnToRaw inst) ws (inst.triPairs.map
          (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1)))) s = true := by
      rw [← rawTriPairs_eq]; exact hP
    have hc := hP' pIdx.1 (by simp)
    unfold transCheckPair at hc
    have hget : (inst.triPairs.map (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1)))).getD pIdx.1
        ((0, 0), (0, 0)) =
        (((inst.triPairs.get pIdx).i.1, (inst.triPairs.get pIdx).ti.1),
          ((inst.triPairs.get pIdx).j.1, (inst.triPairs.get pIdx).tj.1)) := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    have hr1 : (normConnToRaw inst).1 = inst.n := rfl
    simp only [hget, tri_raw, hr1] at hc
    simp only [sides]
    by_cases h3 : 3 ≤ wNat ws (6 * inst.n + pIdx.1)
    · rw [if_pos h3] at hc
      simp only [h3, decide_true, if_true]
      exact hc
    · rw [if_neg h3] at hc
      simp only [h3, decide_false, if_false, Bool.false_eq_true]
      exact hc

end ConnLean

#print axioms ConnLean.intCond_accepted
#print axioms ConnLean.transCheckRaw_sound
