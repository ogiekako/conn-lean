import ConnLean.TranslationCertDefs

/-!
# Encoding an integer certificate of translation-only `CONN` as a bit-string

From a contact tree `T`, a choice of sides, numerators `xs` and a denominator `D` satisfying
`IntCond`, we build an integer certificate `ws` following the layout of
`ConnLean/TranslationCertDefs.lean`, show that `transCheckRaw` accepts it, and encode it as a
bit-string of polynomial length (in the instance encoding length plus the bit size `B` of the
numbers) that `transVerify` accepts.
-/

namespace ConnLean

namespace TransCertEnc

/-! ## The integer certificate -/

/-- Parent of piece `i` as a natural number (`0` out of range). -/
def pN {inst : NormalizedConnInstance} (T : ContactTree inst) (i : ℕ) : ℕ :=
  if h : i < inst.n then (T.parent ⟨i, h⟩).1 else 0

/-- Depth of piece `i` (`0` out of range). -/
def dN {inst : NormalizedConnInstance} (T : ContactTree inst) (i : ℕ) : ℕ :=
  if h : i < inst.n then T.depth ⟨i, h⟩ else 0

/-- Parent-edge index of piece `i` (`0` out of range). -/
def peN {inst : NormalizedConnInstance} (T : ContactTree inst) (i : ℕ) : ℕ :=
  if h : i < inst.n then (T.parentEdge ⟨i, h⟩).1 else 0

/-- Child-edge index of piece `i` (`0` out of range). -/
def ceN {inst : NormalizedConnInstance} (T : ContactTree inst) (i : ℕ) : ℕ :=
  if h : i < inst.n then (T.childEdge ⟨i, h⟩).1 else 0

/-- Side code of the `s`-th triangle pair (`0` out of range). -/
def sN {inst : NormalizedConnInstance} (sides : ChoiceOfSides inst) (s : ℕ) : ℕ :=
  if h : s < inst.triPairs.length then
    (if (sides ⟨s, h⟩).1 then 3 else 0) + (sides ⟨s, h⟩).2.1
  else 0

/-- Entry `i` of the integer certificate. -/
def entry (inst : NormalizedConnInstance) (T : ContactTree inst) (sides : ChoiceOfSides inst)
    (xs : ℕ → ℤ) (D : ℤ) (i : ℕ) : ℤ :=
  if i < inst.n then (pN T i : ℤ)
  else if i < 2 * inst.n then (dN T (i - inst.n) : ℤ)
  else if i < 3 * inst.n then (peN T (i - 2 * inst.n) : ℤ)
  else if i < 4 * inst.n then (ceN T (i - 3 * inst.n) : ℤ)
  else if i < 6 * inst.n - 1 then xs (i - 4 * inst.n)
  else if i < 6 * inst.n then D
  else (sN sides (i - 6 * inst.n) : ℤ)

/-- Number of entries of the certificate. -/
def numEntries (inst : NormalizedConnInstance) : ℕ := 6 * inst.n + inst.triPairs.length

/-- The integer certificate. -/
def certInts (inst : NormalizedConnInstance) (T : ContactTree inst) (sides : ChoiceOfSides inst)
    (xs : ℕ → ℤ) (D : ℤ) : List ℤ :=
  List.ofFn (fun i : Fin (numEntries inst) => entry inst T sides xs D i.1)

section

variable {inst : NormalizedConnInstance} {T : ContactTree inst} {sides : ChoiceOfSides inst}
  {xs : ℕ → ℤ} {D : ℤ}

lemma certInts_getD {i : ℕ} (hi : i < numEntries inst) :
    (certInts inst T sides xs D).getD i 0 = entry inst T sides xs D i := by
  unfold certInts
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma entry_p {j : ℕ} (hj : j < inst.n) : entry inst T sides xs D j = (pN T j : ℤ) := by
  unfold entry; rw [if_pos hj]

lemma entry_d {j : ℕ} (hj : j < inst.n) :
    entry inst T sides xs D (inst.n + j) = (dN T j : ℤ) := by
  unfold entry
  rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega

lemma entry_pe {j : ℕ} (hj : j < inst.n) :
    entry inst T sides xs D (2 * inst.n + j) = (peN T j : ℤ) := by
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega

lemma entry_ce {j : ℕ} (hj : j < inst.n) :
    entry inst T sides xs D (3 * inst.n + j) = (ceN T j : ℤ) := by
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega

lemma entry_x {k : ℕ} (hk : k < 2 * inst.n - 1) :
    entry inst T sides xs D (4 * inst.n + k) = xs k := by
  have := inst.hn
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]; congr 1; omega

lemma entry_D : entry inst T sides xs D (6 * inst.n - 1) = D := by
  have := inst.hn
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]

lemma entry_s (s : ℕ) :
    entry inst T sides xs D (6 * inst.n + s) = (sN sides s : ℤ) := by
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]; congr 2; omega

lemma raw_getD {i : ℕ} (hi : i < inst.n) :
    (normConnToRaw inst).2.getD i ([], []) = normPolyToRaw (inst.pieces ⟨i, hi⟩) := by
  unfold normConnToRaw
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma intTrans_wXs {i : ℕ} (hi : i < inst.n) :
    intTrans (wXs inst.n (certInts inst T sides xs D)) i = intTrans xs i := by
  unfold intTrans
  split_ifs with h0
  · rfl
  · have hN : ∀ k, k < 2 * inst.n - 1 → wXs inst.n (certInts inst T sides xs D) k = xs k := by
      intro k hk
      unfold wXs
      rw [certInts_getD (by unfold numEntries; omega), entry_x hk]
    rw [hN _ (by omega), hN _ (by omega)]

lemma wNat_eq {i : ℕ} (hi : i < numEntries inst) :
    wNat (certInts inst T sides xs D) i = (entry inst T sides xs D i).natAbs := by
  unfold wNat; rw [certInts_getD hi]

lemma raw_tri (i : Fin inst.n) (ti : Fin (inst.pieces i).triangles.length) :
    ((normConnToRaw inst).2.getD i.1 ([], [])).2.getD ti.1
      (⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩)) = intTriToRaw' ((inst.pieces i).triangles.get ti) := by
  rw [raw_getD i.2]
  unfold normPolyToRaw
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem certInts_check (h : IntCond inst T sides xs D) :
    transCheckRaw (normConnToRaw inst) (certInts inst T sides xs D) = true := by
  obtain ⟨hD, hZ, hZD, hJ, hP⟩ := h
  have hn1 := inst.hn
  have hr1 : (normConnToRaw inst).1 = inst.n := rfl
  have hNE : 6 * inst.n ≤ numEntries inst := by unfold numEntries; omega
  have hDget : (certInts inst T sides xs D).getD (6 * inst.n - 1) 0 = D := by
    rw [certInts_getD (by omega), entry_D]
  have hZget : (certInts inst T sides xs D).getD (6 * inst.n - 2) 0 = xs (2 * inst.n - 2) := by
    rw [certInts_getD (by omega), show 6 * inst.n - 2 = 4 * inst.n + (2 * inst.n - 2) by omega,
      entry_x (by omega)]
  unfold transCheckRaw
  simp only [hr1, hDget, hZget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq]
  refine ⟨hD, hZ, hZD, ?_, ?_, ?_⟩
  · rw [wNat_eq (by omega), show inst.n = inst.n + 0 by rfl, entry_d hn1]
    simp [dN, T.depth_root]
  · intro j hj
    by_cases hj0 : j = 0
    · left; exact hj0
    right
    let jf : Fin inst.n := ⟨j, hj⟩
    have hjf : jf ≠ ⟨0, inst.hn⟩ := fun h => hj0 (congrArg Fin.val h)
    have hc := hJ jf hjf
    have hpar : wNat (certInts inst T sides xs D) j = (T.parent jf).1 := by
      rw [wNat_eq (by omega), entry_p hj]; simp [pN, hj, jf]
    have hpi : (T.parent jf).1 < inst.n := (T.parent jf).2
    unfold transCheckJ
    simp only [hr1, hpar, Bool.and_eq_true, decide_eq_true_eq]
    have hdp : wNat (certInts inst T sides xs D) (inst.n + (T.parent jf).1) = T.depth (T.parent jf) := by
      rw [wNat_eq (by omega), entry_d hpi]; simp [dN, hpi]
    have hdj : wNat (certInts inst T sides xs D) (inst.n + j) = T.depth jf := by
      rw [wNat_eq (by omega), entry_d hj]; simp [dN, hj, jf]
    have hpe : wNat (certInts inst T sides xs D) (2 * inst.n + j) = (T.parentEdge jf).1 := by
      rw [wNat_eq (by omega), entry_pe hj]; simp [peN, hj, jf]
    have hce : wNat (certInts inst T sides xs D) (3 * inst.n + j) = (T.childEdge jf).1 := by
      rw [wNat_eq (by omega), entry_ce hj]; simp [ceN, hj, jf]
    have hrp : (normConnToRaw inst).2.getD (T.parent jf).1 ([], []) =
        normPolyToRaw (inst.pieces (T.parent jf)) := raw_getD hpi
    have hrj : (normConnToRaw inst).2.getD j ([], []) = normPolyToRaw (inst.pieces jf) := raw_getD hj
    have hpeL := (T.parentEdge jf).2
    have hceL := (T.childEdge jf).2
    rw [hdp, hdj, hpe, hce, hrp, hrj, hDget, hZget, intTrans_wXs hpi, intTrans_wXs hj]
    refine ⟨hpi, T.depth_parent_lt jf hjf, by simp [normPolyToRaw],
      by simp [normPolyToRaw], ?_⟩
    have e1 : (normPolyToRaw (inst.pieces (T.parent jf))).1.getD (T.parentEdge jf).1
        ({ re := 0, im := 0 }, { re := 0, im := 0 }) = intEdgeToRaw (T.psiEdge jf) := by
      unfold normPolyToRaw ContactTree.psiEdge
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    have e2 : (normPolyToRaw (inst.pieces jf)).1.getD (T.childEdge jf).1
        ({ re := 0, im := 0 }, { re := 0, im := 0 }) = intEdgeToRaw (T.chiEdge jf) := by
      unfold normPolyToRaw ContactTree.chiEdge
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [e1, e2]
    exact hc
  · intro s hs
    have htps := rawTriPairs_eq inst
    rw [htps] at hs ⊢
    rw [List.length_map] at hs
    let sf : Fin inst.triPairs.length := ⟨s, hs⟩
    have hp := hP sf
    unfold transCheckPair
    simp only [hr1]
    have htp : (inst.triPairs.map (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1)))).getD s
        ((0, 0), (0, 0)) = (((inst.triPairs.get sf).i.1, (inst.triPairs.get sf).ti.1),
          ((inst.triPairs.get sf).j.1, (inst.triPairs.get sf).tj.1)) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hs)]
      simp [sf]
    rw [htp]
    have hv : wNat (certInts inst T sides xs D) (6 * inst.n + s) =
        (if (sides sf).1 then 3 else 0) + (sides sf).2.1 := by
      rw [wNat_eq (by unfold numEntries; omega), entry_s, Int.natAbs_natCast]
      simp only [sN, dif_pos hs, sf]
    have hi := (inst.triPairs.get sf).i.2
    have hj := (inst.triPairs.get sf).j.2
    simp only [hv, hDget, intTrans_wXs hi, intTrans_wXs hj, raw_tri]
    have h2 := (sides sf).2.2
    by_cases hb : (sides sf).1 = true
    · rw [if_pos (by rw [hb]; simp)]
      have hp' := hp
      simp only [hb, if_true] at hp'
      have hm : (3 + (sides sf).2.1) % 3 = (sides sf).2.1 := by omega
      simp only [hb, if_true, hm]
      exact hp'
    · rw [if_neg (by simp [hb])]
      have hp' := hp
      simp only [hb, Bool.false_eq_true, if_false] at hp'
      have hm : (0 + (sides sf).2.1) % 3 = (sides sf).2.1 := by omega
      simp only [hb, Bool.false_eq_true, if_false, hm]
      exact hp'

end

/-! ## Bits of the integers -/

/-- Two's complement bits of `a` in width `W`, most significant bit first. -/
def bitsOf (W : ℕ) (a : ℤ) : List Bool := (List.ofFn (intToTwosComp W a)).reverse

lemma bitsOf_length (W : ℕ) (a : ℤ) : (bitsOf W a).length = W := by simp [bitsOf]

lemma twosRev_bitsOf {K : ℕ} {a : ℤ} (ha : a.natAbs < 2 ^ K) :
    WeakRowNP.twosRev (bitsOf (K + 1) a) = a := by
  unfold bitsOf
  rw [WeakRowNP.twosRev_ofFn]
  have h : (a.natAbs : ℤ) < (2 : ℤ) ^ K := by exact_mod_cast ha
  apply twosComplement_intToTwosComp (by omega)
  · simp only [Nat.add_sub_cancel]
    have h2 : -(a.natAbs : ℤ) ≤ a := by omega
    linarith
  · simp only [Nat.add_sub_cancel]
    have : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
    linarith

lemma encChunks_length_map (W : ℕ) (l : List ℤ) :
    (encChunks (l.map (bitsOf W))).length = l.length * (2 * W + 1) := by
  induction l with
  | nil => simp [encChunks]
  | cons a t ih =>
    rw [List.map_cons, encChunks_length_cons, ih, bitsOf_length]
    simp only [List.length_cons]; ring

lemma parseInts_encChunks {K : ℕ} (l : List ℤ) (hl : ∀ a ∈ l, a.natAbs < 2 ^ K) :
    parseInts (encChunks (l.map (bitsOf (K + 1)))) = l := by
  unfold parseInts
  rw [parseChunks_encChunks, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a ha
  exact twosRev_bitsOf (hl a ha)

/-! ## Size bounds -/

lemma encList_length_ge_mem {α : Type} (e : α → List Bool) :
    ∀ (l : List α) (a : α), a ∈ l → (e a).length ≤ (encList e l).length
  | [], _, h => by simp at h
  | b :: t, a, h => by
    simp only [encList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := encList_length_ge_mem e t a h; omega

lemma n_le_enc (inst : NormalizedConnInstance) :
    inst.n ≤ (encodeNormalizedConn inst).length := by
  unfold encodeNormalizedConn encFinFun
  have := encList_length_ge encNormalizedPolygon (List.ofFn inst.pieces)
  simp only [List.length_ofFn] at this
  simp only [List.length_append]; omega

lemma edges_le_enc (inst : NormalizedConnInstance) (i : Fin inst.n) :
    (inst.pieces i).edges.length ≤ (encodeNormalizedConn inst).length := by
  have hmem : inst.pieces i ∈ List.ofFn inst.pieces := List.mem_ofFn' _ _ |>.mpr ⟨i, rfl⟩
  have h1 := encList_length_ge_mem encNormalizedPolygon _ _ hmem
  have h2 := encList_length_ge encIntEdge (inst.pieces i).edges
  have h3 : (encList encIntEdge (inst.pieces i).edges).length ≤
      (encNormalizedPolygon (inst.pieces i)).length := by
    unfold encNormalizedPolygon; simp only [List.length_append]; omega
  unfold encodeNormalizedConn encFinFun
  simp only [List.length_append]; omega

lemma triPairs_poly : ∃ Q : Polynomial ℕ, ∀ inst : NormalizedConnInstance,
    inst.triPairs.length ≤ Q.eval (encodeNormalizedConn inst).length := by
  have hpolys : PolyTM encRawNormConn (encList encRawNormPoly) Prod.snd :=
    splitEncNat.snd_concat (eb := encList encRawNormPoly)
  have hn : PolyTM encRawNormConn encNat (fun r => r.2.length) :=
    PolyTM.comp hpolys (PolyTM.listLen splitEncRawNormPoly)
  have hn_le : ∀ r : RawNormConn, r.2.length ≤ (encRawNormConn r).length := fun r => by
    have h1 := encList_length_ge encRawNormPoly r.2
    have h2 : (encList encRawNormPoly r.2).length ≤ (encRawNormConn r).length := by
      unfold encRawNormConn; rw [List.length_append]; omega
    omega
  have hnRange : PolyTM encRawNormConn (encList encNat) (fun r => List.range r.2.length) :=
    PolyTM.listRange hn Polynomial.X (fun r => by simpa using hn_le r)
  have htriPairs : PolyTM encRawNormConn (encList encRawTriPair)
      (fun r => rawTriPairs r.2 (List.range r.2.length)) := by
    have h := PolyTM.comp (PolyTM.pair hpolys hnRange) rawTriPairs_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  obtain ⟨Qp, hQp⟩ := PolyTM.output_poly htriPairs
  refine ⟨Qp, fun inst => ?_⟩
  have h1 := encList_length_ge encRawTriPair
    (rawTriPairs (normConnToRaw inst).2 (List.range (normConnToRaw inst).2.length))
  have h2 := hQp (normConnToRaw inst)
  have hlen : (normConnToRaw inst).2.length = inst.n := by simp [normConnToRaw]
  rw [hlen, rawTriPairs_eq, List.length_map] at h1
  rw [hlen, rawTriPairs_eq] at h2
  rw [encodeNormalizedConn_eq_raw]
  omega

section

variable {inst : NormalizedConnInstance} {T : ContactTree inst} {sides : ChoiceOfSides inst}
  {xs : ℕ → ℤ} {D : ℤ}

lemma entry_natAbs_lt {B : ℕ} (hdep : ∀ j : Fin inst.n, T.depth j < inst.n)
    (hxs : ∀ k, (xs k).natAbs < 2 ^ B) (hD : D.natAbs < 2 ^ B) (i : ℕ) :
    (entry inst T sides xs D i).natAbs < 2 ^ (B + (encodeNormalizedConn inst).length + 3) := by
  set L := (encodeNormalizedConn inst).length
  have hnL := n_le_enc inst
  have hn1 := inst.hn
  have hLK : L < 2 ^ (B + L + 3) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hBK : 2 ^ B ≤ 2 ^ (B + L + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8K : 2 ^ 3 ≤ 2 ^ (B + L + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmall : ∀ m : ℕ, m ≤ L → ((m : ℤ)).natAbs < 2 ^ (B + L + 3) := fun m hm => by
    rw [Int.natAbs_natCast]; omega
  unfold entry
  split_ifs
  · apply hsmall; unfold pN; split_ifs; omega
  · apply hsmall; unfold dN; split_ifs with h
    · have := hdep ⟨_, h⟩; omega
    · omega
  · apply hsmall; unfold peN; split_ifs with h
    · have := (T.parentEdge ⟨_, h⟩).2
      have := edges_le_enc inst (T.parent ⟨_, h⟩); omega
    · omega
  · apply hsmall; unfold ceN; split_ifs with h
    · have := (T.childEdge ⟨_, h⟩).2
      have := edges_le_enc inst ⟨_, h⟩; omega
    · omega
  · exact lt_of_lt_of_le (hxs _) hBK
  · exact lt_of_lt_of_le hD hBK
  · rw [Int.natAbs_natCast]
    have : sN sides (i - 6 * inst.n) ≤ 5 := by
      unfold sN; split
      · rename_i h
        have := (sides ⟨_, h⟩).2.2; split <;> omega
      · omega
    have : (8 : ℕ) ≤ 2 ^ (B + L + 3) := by simpa using h8K
    omega

end

end TransCertEnc

open TransCertEnc in
theorem intCert_witness :
    ∃ R : Polynomial ℕ, ∀ (inst : NormalizedConnInstance) (T : ContactTree inst)
      (sides : ChoiceOfSides inst) (xs : ℕ → ℤ) (D : ℤ) (B : ℕ),
      IntCond inst T sides xs D → (∀ j : Fin inst.n, T.depth j < inst.n) →
      (∀ k, (xs k).natAbs < 2 ^ B) → D.natAbs < 2 ^ B →
      ∃ w : List Bool, w.length ≤ R.eval ((encodeNormalizedConn inst).length + B) ∧
        transVerify (inst, w) = true := by
  obtain ⟨Q, hQ⟩ := triPairs_poly
  refine ⟨(Polynomial.C 6 * Polynomial.X + Q) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 9),
    fun inst T sides xs D B hcond hdep hxs hD => ?_⟩
  set L := (encodeNormalizedConn inst).length with hL
  let ws := certInts inst T sides xs D
  have hbound : ∀ a ∈ ws, a.natAbs < 2 ^ (B + L + 3) := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact entry_natAbs_lt hdep hxs hD i.1
  refine ⟨encChunks (ws.map (bitsOf (B + L + 3 + 1))), ?_, ?_⟩
  · rw [encChunks_length_map]
    have hws : ws.length = 6 * inst.n + inst.triPairs.length := by
      simp [ws, certInts, numEntries]
    rw [hws]
    have hn := n_le_enc inst
    have hP := hQ inst
    have hQm : Q.eval L ≤ Q.eval (L + B) := poly_eval_mono Q (by omega)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [← hL] at hn hP
    apply Nat.mul_le_mul
    · omega
    · omega
  · unfold transVerify
    simp only
    rw [parseInts_encChunks ws hbound]
    exact certInts_check hcond

end ConnLean

#print axioms ConnLean.intCert_witness
