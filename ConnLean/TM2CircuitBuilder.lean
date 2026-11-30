import ConnLean.TM2RowToPLLETR
import ConnLean.UpperPoly

/-!
# Polynomial-Time `TM2` Library for `CircuitBuilder` Combinators

Represents a `CircuitBuilder numInputs` as `RawCB := (ℕ × ℕ) × List RawGate`
(`((numInputs, numGates), gates.toList.reverse)`), so `pushGate` is `O(1)` `List.cons`.
Proves `PolyTM`, `ExtLen` bounds, and exact simulation lemmas (`ofCB`) for every
`CircuitBuilder` combinator used in `ConnLean.UpperPoly`.
-/

namespace ConnLean

/-! ## Section 1: `RawCB`, `ExtLen`, and `ofCB` -/

/-- Erased `CircuitBuilder`: `((numInputs, numGates), gatesRev)`. -/
abbrev RawCB := (ℕ × ℕ) × List RawGate

abbrev encRawCB (r : RawCB) : List Bool :=
  encProd (encProd encNat encNat) (encList encUpRawGate) r

lemma natBitLen_add_le_up (a b : ℕ) : natBitLen (a + b) ≤ natBitLen a + natBitLen b + 1 := by
  unfold natBitLen
  by_cases h0 : a + b = 0
  · simp [h0]
  · have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
    have h1 : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum : a + b < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1) + 1) := by
      rw [pow_succ']; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hsum
    omega

lemma encNat_add_le (a b : ℕ) : (encNat (a + b)).length ≤ 2 * (encNat a).length + 2 * b + 6 := by
  have h1 := encNat_length_le (a + b)
  have h2 := natBitLen_add_le_up a b
  have h3 := natBitLen_le_encNat_length a
  have h4 : natBitLen b ≤ b + 1 := by unfold natBitLen; have := Nat.log_le_self 2 b; omega
  omega

lemma encRawGate_length_const (b : Bool) : (encUpRawGate (.const b)).length = 2 := rfl
lemma encRawGate_length_not (s : ℕ) : (encUpRawGate (.not s)).length = 2 + (encNat s).length := by
  simp [encUpRawGate]; omega
lemma encRawGate_length_and (s₁ s₂ : ℕ) :
    (encUpRawGate (.and s₁ s₂)).length = 2 + (encNat s₁).length + (encNat s₂).length := by
  simp [encUpRawGate]; omega

/-- `cb.ExtLen cb' k L` means `cb'` is obtained from `cb` by pushing `≤ k` gates, each of
encoded bit-length `≤ L` (and preserving `numInputs`). -/
def RawCB.ExtLen (cb cb' : RawCB) (k L : ℕ) : Prop :=
  cb'.1.1 = cb.1.1 ∧ ∃ d ≤ k, cb'.1.2 = cb.1.2 + d ∧
  ∃ gs : List RawGate, gs.length = d ∧ cb'.2 = gs ++ cb.2 ∧ ∀ g ∈ gs, (encUpRawGate g).length ≤ L

lemma RawCB.ExtLen.length_le {cb cb' : RawCB} {k L : ℕ} (h : cb.ExtLen cb' k L) :
    (encRawCB cb').length ≤ 2 * (encRawCB cb).length + 4 * k + 14 + k * (L + 1) := by
  rcases h with ⟨hni, d, hd, hng, gs, hlen, hgs, hmax⟩
  unfold encRawCB
  rw [encProd_length, encProd_length, encProd_length, encProd_length, hni, hng, hgs]
  have h1 := encList_append_len encUpRawGate gs cb.2
  have h2 := encList_length_le_of_bound encUpRawGate gs L hmax
  rw [hlen] at h2
  have h3 := encNat_add_le cb.1.2 d
  have hmul : d * (L + 1) ≤ k * (L + 1) := Nat.mul_le_mul_right (L + 1) hd
  omega

lemma RawCB.ExtLen.refl (cb : RawCB) (L : ℕ) : cb.ExtLen cb 0 L :=
  ⟨rfl, 0, le_rfl, by simp, [], rfl, rfl, fun _ h => by cases h⟩

lemma RawCB.ExtLen.mono {cb cb' : RawCB} {k₁ k₂ L₁ L₂ : ℕ}
    (h : cb.ExtLen cb' k₁ L₁) (hk : k₁ ≤ k₂) (hL : L₁ ≤ L₂) : cb.ExtLen cb' k₂ L₂ := by
  rcases h with ⟨hni, d, hd, hng, gs, hlen, hgs, hmax⟩
  exact ⟨hni, d, le_trans hd hk, hng, gs, hlen, hgs, fun g hg => le_trans (hmax g hg) hL⟩

lemma RawCB.ExtLen.trans {cb₁ cb₂ cb₃ : RawCB} {k₁ k₂ L : ℕ}
    (h1 : cb₁.ExtLen cb₂ k₁ L) (h2 : cb₂.ExtLen cb₃ k₂ L) :
    cb₁.ExtLen cb₃ (k₁ + k₂) L := by
  rcases h1 with ⟨a1, d1, hd1, b1, gs1, l1, e1, m1⟩
  rcases h2 with ⟨a2, d2, hd2, b2, gs2, l2, e2, m2⟩
  refine ⟨a2.trans a1, d1 + d2, by omega, by omega, gs2 ++ gs1, by simp [l1, l2]; omega,
    by rw [e2, e1, List.append_assoc],
    fun g hg => by rcases List.mem_append.mp hg with h | h; exact m2 g h; exact m1 g h⟩

lemma RawCB.ExtLen.fresh_shift {cb₀ cb : RawCB} {d L B Wlen : ℕ}
    (h : cb₀.ExtLen cb d L) (hw : ∀ j ≤ d + B, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) :
    ∀ j ≤ B, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen := by
  rcases h with ⟨hni, d', hd', hng, _⟩
  intro j hj
  rw [hni, hng, show cb₀.1.1 + (cb₀.1.2 + d') + j = cb₀.1.1 + cb₀.1.2 + (d' + j) by omega]
  exact hw (d' + j) (by omega)

lemma cb_fresh_wire_le (cb₀ : RawCB) (j : ℕ) :
    (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ 4 * (encRawCB cb₀).length + 2 * j + 10 := by
  have h1 := encNat_length_le (cb₀.1.1 + cb₀.1.2 + j)
  have h2 := natBitLen_add_le_up (cb₀.1.1 + cb₀.1.2) j
  have h3 := natBitLen_add_le_up cb₀.1.1 cb₀.1.2
  have h4 : natBitLen cb₀.1.1 ≤ (encRawCB cb₀).length :=
    le_trans (natBitLen_le_encNat_length cb₀.1.1)
      (le_trans (left_le_encProd_length encNat encNat cb₀.1) (left_le_encProd_length _ _ cb₀))
  have h5 : natBitLen cb₀.1.2 ≤ (encRawCB cb₀).length :=
    le_trans (natBitLen_le_encNat_length cb₀.1.2)
      (le_trans (right_le_encProd_length encNat encNat cb₀.1) (left_le_encProd_length _ _ cb₀))
  have h6 : natBitLen j ≤ j + 1 := by unfold natBitLen; have := Nat.log_le_self 2 j; omega
  omega

lemma cb_fresh_wire_le_log (cb₀ : RawCB) (j : ℕ) :
    (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ 4 * (encRawCB cb₀).length + 2 * natBitLen j + 8 := by
  have h1 := encNat_length_le (cb₀.1.1 + cb₀.1.2 + j)
  have h2 := natBitLen_add_le_up (cb₀.1.1 + cb₀.1.2) j
  have h3 := natBitLen_add_le_up cb₀.1.1 cb₀.1.2
  have h4 : natBitLen cb₀.1.1 ≤ (encRawCB cb₀).length :=
    le_trans (natBitLen_le_encNat_length cb₀.1.1)
      (le_trans (left_le_encProd_length encNat encNat cb₀.1) (left_le_encProd_length _ _ cb₀))
  have h5 : natBitLen cb₀.1.2 ≤ (encRawCB cb₀).length :=
    le_trans (natBitLen_le_encNat_length cb₀.1.2)
      (le_trans (right_le_encProd_length encNat encNat cb₀.1) (left_le_encProd_length _ _ cb₀))
  omega

lemma natBitLen_le_of_lt_pow {a b : ℕ} (h : a < 2 ^ b) : natBitLen a ≤ b + 1 := by
  unfold natBitLen
  by_cases ha : a = 0
  · subst ha; simp
  · have := Nat.log_lt_of_lt_pow ha h; omega

/-- Canonical erasure of a `CircuitBuilder n` into `RawCB`. -/
def ofCB {n : ℕ} (cb : CircuitBuilder n) : RawCB :=
  ((n, cb.gates.size), cb.gates.toList.reverse)

/-- Convert a `Fin W → ℕ` wire vector into `List ℕ`. -/
def vecToList {W : ℕ} (ws : Fin W → ℕ) : List ℕ :=
  (List.finRange W).map ws

lemma vecToList_length {W : ℕ} (ws : Fin W → ℕ) : (vecToList ws).length = W := by
  simp [vecToList]

lemma vecToList_getD {W : ℕ} (ws : Fin W → ℕ) (i : Fin W) :
    (vecToList ws).getD i.1 0 = ws i := by
  unfold vecToList
  rw [List.getD_eq_getElem _ _ (by simp [i.2])]
  simp only [List.getElem_map]
  have hi : (List.finRange W)[i.1]'(by simp [i.2]) = i := by ext; simp
  rw [hi]

lemma vecToList_snoc {k : ℕ} (f : Fin k → ℕ) (x : ℕ) :
    vecToList (fun i : Fin (k + 1) => if h : i.1 < k then f ⟨i.1, h⟩ else x) = vecToList f ++ [x] := by
  apply List.ext_getElem
  · simp [vecToList]
  · intro i h1 h2
    simp only [vecToList, List.length_map, List.length_finRange] at h1
    by_cases hik : i < k
    · have hl : i < (vecToList f).length := by simp [vecToList, hik]
      rw [List.getElem_append_left hl]
      simp [vecToList, hik]
    · have heq : i = k := by omega
      subst heq
      simp [vecToList]

lemma encList_nat_getD_le (l : List ℕ) (i : ℕ) :
    (encNat (l.getD i 0)).length ≤ max (encList encNat l).length 1 := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact le_trans (encA_le_encList encNat (List.getElem_mem h)) (le_max_left _ _)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [encNat, natBitsLSB]

/-! ## Section 2: `rcbPushGate` & Basic Gate Combinators -/

def rcbPushGate (cb : RawCB) (g : RawGate) : RawCB × ℕ :=
  (((cb.1.1, cb.1.2 + 1), g :: cb.2), cb.1.1 + cb.1.2)

lemma RawCB.ExtLen.pushGate (cb : RawCB) (g : RawGate) {L : ℕ} (hg : (encUpRawGate g).length ≤ L) :
    cb.ExtLen (rcbPushGate cb g).1 1 L :=
  ⟨rfl, 1, le_rfl, rfl, [g], rfl, rfl, fun g' hg' => by simp at hg'; subst hg'; exact hg⟩

lemma rcbPushGate_ofCB {n : ℕ} (cb : CircuitBuilder n) (g : RawGate) (hg) :
    rcbPushGate (ofCB cb) g = (ofCB (cb.pushGate g hg).1, (cb.pushGate g hg).2) := by
  simp [rcbPushGate, ofCB, CircuitBuilder.pushGate, CircuitBuilder.numWires]

lemma rcbPushGate_polyTM :
    PolyTM (encProd encRawCB encUpRawGate) (encProd encRawCB encNat)
      (fun p => rcbPushGate p.1 p.2) := by
  let E := encProd encRawCB encUpRawGate
  have hni : PolyTM E encNat (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hng : PolyTM E encNat (fun p => p.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hgs : PolyTM E (encList encUpRawGate) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hg : PolyTM E encUpRawGate Prod.snd := PolyTM.snd
  exact PolyTM.pair
    (PolyTM.pair (PolyTM.pair hni (PolyTM.comp hng PolyTM.natSucc))
      (PolyTM.comp₂ hg hgs (PolyTM.listCons encUpRawGate)))
    (PolyTM.comp₂ hni hng PolyTM.natAdd)

def rcbConst (cb : RawCB) (b : Bool) : RawCB × ℕ := rcbPushGate cb (.const b)
def rcbNot (cb : RawCB) (s : ℕ) : RawCB × ℕ := rcbPushGate cb (.not s)
def rcbAnd (cb : RawCB) (s₁ s₂ : ℕ) : RawCB × ℕ := rcbPushGate cb (.and s₁ s₂)

def rcbOr (cb : RawCB) (s₁ s₂ : ℕ) : RawCB × ℕ :=
  let n₁ := rcbNot cb s₁
  let n₂ := rcbNot n₁.1 s₂
  let a := rcbAnd n₂.1 n₁.2 n₂.2
  rcbNot a.1 a.2

def rcbXor (cb : RawCB) (s₁ s₂ : ℕ) : RawCB × ℕ :=
  let o := rcbOr cb s₁ s₂
  let a := rcbAnd o.1 s₁ s₂
  let na := rcbNot a.1 a.2
  rcbAnd na.1 o.2 na.2

def rcbIff (cb : RawCB) (s₁ s₂ : ℕ) : RawCB × ℕ :=
  let x := rcbXor cb s₁ s₂
  rcbNot x.1 x.2

def rcbMux (cb : RawCB) (c t f : ℕ) : RawCB × ℕ :=
  let nc := rcbNot cb c
  let ct := rcbAnd nc.1 c t
  let ncf := rcbAnd ct.1 nc.2 f
  rcbOr ncf.1 ct.2 ncf.2

def rcbFullAdder (cb : RawCB) (a b cin : ℕ) : RawCB × ℕ × ℕ :=
  let r1 := rcbXor cb a b
  let r2 := rcbXor r1.1 r1.2 cin
  let r3 := rcbAnd r2.1 a b
  let r4 := rcbAnd r3.1 r1.2 cin
  let r5 := rcbOr r4.1 r3.2 r4.2
  (r5.1, r2.2, r5.2)

lemma rcbConst_polyTM : PolyTM (encProd encRawCB encBool) (encProd encRawCB encNat) (fun p => rcbConst p.1 p.2) := by
  have hg : PolyTM (encProd encRawCB encBool) encUpRawGate (fun p => RawGate.const p.2) := by
    have h := PolyTM.cons_bits false
      (PolyTM.comp (PolyTM.snd (eb := encRawCB) (ec := encBool))
        (PolyTM.reindex (ea := encBool) (eb := _root_.id) (f := encBool) (fun _ => rfl)))
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encUpRawGate, encBool, encProd] using m.outputsFun p⟩⟩
  exact PolyTM.comp₂ PolyTM.fst hg rcbPushGate_polyTM

lemma rcbNot_polyTM : PolyTM (encProd encRawCB encNat) (encProd encRawCB encNat) (fun p => rcbNot p.1 p.2) := by
  have hg : PolyTM (encProd encRawCB encNat) encUpRawGate (fun p => RawGate.not p.2) := by
    have h := PolyTM.cons_bits true (PolyTM.cons_bits false
      (PolyTM.comp (PolyTM.snd (eb := encRawCB) (ec := encNat))
        (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))))
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encUpRawGate, encProd] using m.outputsFun p⟩⟩
  exact PolyTM.comp₂ PolyTM.fst hg rcbPushGate_polyTM

lemma rcbAnd_polyTM :
    PolyTM (encProd encRawCB (encProd encNat encNat)) (encProd encRawCB encNat) (fun p => rcbAnd p.1 p.2.1 p.2.2) := by
  have hg : PolyTM (encProd encRawCB (encProd encNat encNat)) encUpRawGate (fun p => RawGate.and p.2.1 p.2.2) := by
    have hs1 := PolyTM.comp (PolyTM.fst_of (PolyTM.snd (eb := encRawCB) (ec := encProd encNat encNat)))
      (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
    have hs2 := PolyTM.comp (PolyTM.snd_of (PolyTM.snd (eb := encRawCB) (ec := encProd encNat encNat)))
      (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl))
    have h := PolyTM.cons_bits true (PolyTM.cons_bits true (PolyTM.append_bits hs1 hs2))
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encUpRawGate, encProd] using m.outputsFun p⟩⟩
  exact PolyTM.comp₂ PolyTM.fst hg rcbPushGate_polyTM

lemma rcbOr_polyTM :
    PolyTM (encProd encRawCB (encProd encNat encNat)) (encProd encRawCB encNat) (fun p => rcbOr p.1 p.2.1 p.2.2) := by
  let E := encProd encRawCB (encProd encNat encNat)
  have hcb : PolyTM E encRawCB Prod.fst := PolyTM.fst
  have hs1 : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hs2 : PolyTM E encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hn1 := PolyTM.comp₂ hcb hs1 rcbNot_polyTM
  have hn2 := PolyTM.comp₂ (PolyTM.fst_of hn1) hs2 rcbNot_polyTM
  have ha := PolyTM.comp₂ (PolyTM.fst_of hn2) (PolyTM.pair (PolyTM.snd_of hn1) (PolyTM.snd_of hn2)) rcbAnd_polyTM
  exact PolyTM.comp₂ (PolyTM.fst_of ha) (PolyTM.snd_of ha) rcbNot_polyTM

lemma rcbXor_polyTM :
    PolyTM (encProd encRawCB (encProd encNat encNat)) (encProd encRawCB encNat) (fun p => rcbXor p.1 p.2.1 p.2.2) := by
  have ho := rcbOr_polyTM
  have ha := PolyTM.comp₂ (PolyTM.fst_of ho) (PolyTM.snd (eb := encRawCB) (ec := encProd encNat encNat)) rcbAnd_polyTM
  have hna := PolyTM.comp₂ (PolyTM.fst_of ha) (PolyTM.snd_of ha) rcbNot_polyTM
  exact PolyTM.comp₂ (PolyTM.fst_of hna) (PolyTM.pair (PolyTM.snd_of ho) (PolyTM.snd_of hna)) rcbAnd_polyTM

lemma rcbIff_polyTM :
    PolyTM (encProd encRawCB (encProd encNat encNat)) (encProd encRawCB encNat) (fun p => rcbIff p.1 p.2.1 p.2.2) :=
  PolyTM.comp rcbXor_polyTM rcbNot_polyTM

lemma rcbMux_polyTM :
    PolyTM (encProd encRawCB (encProd encNat (encProd encNat encNat))) (encProd encRawCB encNat)
      (fun p => rcbMux p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := encProd encRawCB (encProd encNat (encProd encNat encNat))
  have hc : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have ht : PolyTM E encNat (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hf : PolyTM E encNat (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hnc := PolyTM.comp₂ PolyTM.fst hc rcbNot_polyTM
  have hct := PolyTM.comp₂ (PolyTM.fst_of hnc) (PolyTM.pair hc ht) rcbAnd_polyTM
  have hncf := PolyTM.comp₂ (PolyTM.fst_of hct) (PolyTM.pair (PolyTM.snd_of hnc) hf) rcbAnd_polyTM
  exact PolyTM.comp₂ (PolyTM.fst_of hncf) (PolyTM.pair (PolyTM.snd_of hct) (PolyTM.snd_of hncf)) rcbOr_polyTM

lemma rcbFullAdder_polyTM :
    PolyTM (encProd encRawCB (encProd encNat (encProd encNat encNat)))
      (encProd encRawCB (encProd encNat encNat))
      (fun p => rcbFullAdder p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := encProd encRawCB (encProd encNat (encProd encNat encNat))
  have ha : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM E encNat (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hcin : PolyTM E encNat (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hr1 := PolyTM.comp₂ PolyTM.fst (PolyTM.pair ha hb) rcbXor_polyTM
  have hr2 := PolyTM.comp₂ (PolyTM.fst_of hr1) (PolyTM.pair (PolyTM.snd_of hr1) hcin) rcbXor_polyTM
  have hr3 := PolyTM.comp₂ (PolyTM.fst_of hr2) (PolyTM.pair ha hb) rcbAnd_polyTM
  have hr4 := PolyTM.comp₂ (PolyTM.fst_of hr3) (PolyTM.pair (PolyTM.snd_of hr1) hcin) rcbAnd_polyTM
  have hr5 := PolyTM.comp₂ (PolyTM.fst_of hr4) (PolyTM.pair (PolyTM.snd_of hr3) (PolyTM.snd_of hr4)) rcbOr_polyTM
  exact PolyTM.pair (PolyTM.fst_of hr5) (PolyTM.pair (PolyTM.snd_of hr2) (PolyTM.snd_of hr5))

-- Exact `ofCB` simulation lemmas
lemma rcbConst_ofCB {n : ℕ} (cb : CircuitBuilder n) (b : Bool) :
    rcbConst (ofCB cb) b = (ofCB (cb.mkConst b).cb', (cb.mkConst b).wire) :=
  rcbPushGate_ofCB cb (.const b) trivial

lemma rcbNot_ofCB {n : ℕ} (cb : CircuitBuilder n) (s : ℕ) (hs) {spec} (hspec) :
    rcbNot (ofCB cb) s = (ofCB (cb.mkNot s hs (spec := spec) hspec).cb', (cb.mkNot s hs hspec).wire) :=
  rcbPushGate_ofCB cb (.not s) hs

lemma rcbAnd_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    rcbAnd (ofCB cb) s₁ s₂ =
      (ofCB (cb.mkAnd s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb',
       (cb.mkAnd s₁ s₂ hs₁ hs₂ h₁ h₂).wire) :=
  rcbPushGate_ofCB cb (.and s₁ s₂) ⟨hs₁, hs₂⟩

lemma rcbOr_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    rcbOr (ofCB cb) s₁ s₂ =
      (ofCB (cb.mkOr s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb',
       (cb.mkOr s₁ s₂ hs₁ hs₂ h₁ h₂).wire) := by
  unfold rcbOr CircuitBuilder.mkOr; dsimp only
  rw [rcbNot_ofCB, rcbNot_ofCB, rcbAnd_ofCB, rcbNot_ofCB]

lemma rcbXor_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    rcbXor (ofCB cb) s₁ s₂ =
      (ofCB (cb.mkXor s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb',
       (cb.mkXor s₁ s₂ hs₁ hs₂ h₁ h₂).wire) := by
  unfold rcbXor CircuitBuilder.mkXor; dsimp only
  rw [rcbOr_ofCB, rcbAnd_ofCB, rcbNot_ofCB, rcbAnd_ofCB]

lemma rcbIff_ofCB {n : ℕ} (cb : CircuitBuilder n) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    rcbIff (ofCB cb) s₁ s₂ =
      (ofCB (cb.mkIff s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb',
       (cb.mkIff s₁ s₂ hs₁ hs₂ h₁ h₂).wire) := by
  unfold rcbIff CircuitBuilder.mkIff; dsimp only
  rw [rcbXor_ofCB, rcbNot_ofCB]

lemma rcbMux_ofCB {n : ℕ} (cb : CircuitBuilder n) (c t f : ℕ) (hc ht hf) {sc st sf} (hsc hst hsf) :
    rcbMux (ofCB cb) c t f =
      (ofCB (cb.mkMux c t f hc ht hf (sc := sc) (st := st) (sf := sf) hsc hst hsf).cb',
       (cb.mkMux c t f hc ht hf hsc hst hsf).wire) := by
  unfold rcbMux CircuitBuilder.mkMux; dsimp only
  rw [rcbNot_ofCB, rcbAnd_ofCB, rcbAnd_ofCB, rcbOr_ofCB]

lemma rcbFullAdder_ofCB {n : ℕ} (cb : CircuitBuilder n) (a b cin : ℕ) (ha hb hcin)
    {sa sb sc} (hsa hsb hsc) :
    let r := cb.mkFullAdder a b cin ha hb hcin (sa := sa) (sb := sb) (sc := sc) hsa hsb hsc
    rcbFullAdder (ofCB cb) a b cin = (ofCB r.1.1, r.1.2.1, r.1.2.2) := by
  unfold rcbFullAdder CircuitBuilder.mkFullAdder; dsimp only
  rw [rcbXor_ofCB, rcbXor_ofCB, rcbAnd_ofCB, rcbAnd_ofCB, rcbOr_ofCB]

-- `ExtLen` + output-wire-length specs for basic gate combinators
lemma rcbConst_extLen (cb : RawCB) (b : Bool) {Wlen : ℕ}
    (hw : ∀ j ≤ 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbConst cb b).1 1 (2 * Wlen + 2) ∧ (encNat (rcbConst cb b).2).length ≤ Wlen :=
  ⟨RawCB.ExtLen.pushGate cb (.const b) (by simp [encUpRawGate]),
   by simpa [rcbConst, rcbPushGate] using hw 0 (by omega)⟩

lemma rcbNot_extLen (cb : RawCB) (s : ℕ) {Wlen : ℕ} (hs : (encNat s).length ≤ Wlen)
    (hw : ∀ j ≤ 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbNot cb s).1 1 (2 * Wlen + 2) ∧ (encNat (rcbNot cb s).2).length ≤ Wlen :=
  ⟨RawCB.ExtLen.pushGate cb (.not s) (by simp [encUpRawGate]; omega),
   by simpa [rcbNot, rcbPushGate] using hw 0 (by omega)⟩

lemma rcbAnd_extLen (cb : RawCB) (s₁ s₂ : ℕ) {Wlen : ℕ}
    (h1 : (encNat s₁).length ≤ Wlen) (h2 : (encNat s₂).length ≤ Wlen)
    (hw : ∀ j ≤ 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbAnd cb s₁ s₂).1 1 (2 * Wlen + 2) ∧ (encNat (rcbAnd cb s₁ s₂).2).length ≤ Wlen :=
  ⟨RawCB.ExtLen.pushGate cb (.and s₁ s₂) (by simp [encUpRawGate]; omega),
   by simpa [rcbAnd, rcbPushGate] using hw 0 (by omega)⟩

lemma rcbOr_extLen (cb : RawCB) (s₁ s₂ : ℕ) {Wlen : ℕ}
    (h1 : (encNat s₁).length ≤ Wlen) (h2 : (encNat s₂).length ≤ Wlen)
    (hw : ∀ j ≤ 4, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbOr cb s₁ s₂).1 4 (2 * Wlen + 2) ∧ (encNat (rcbOr cb s₁ s₂).2).length ≤ Wlen := by
  unfold rcbOr
  set n₁ := rcbNot cb s₁
  obtain ⟨e1, w1⟩ := rcbNot_extLen cb s₁ h1 (fun j hj => hw j (by omega))
  set n₂ := rcbNot n₁.1 s₂
  obtain ⟨e2, w2⟩ := rcbNot_extLen n₁.1 s₂ h2 (e1.fresh_shift (fun j hj => hw j (by omega)))
  set a := rcbAnd n₂.1 n₁.2 n₂.2
  obtain ⟨e3, w3⟩ := rcbAnd_extLen n₂.1 n₁.2 n₂.2 w1 w2 ((e1.trans e2).fresh_shift (fun j hj => hw j (by omega)))
  obtain ⟨e4, w4⟩ := rcbNot_extLen a.1 a.2 w3 (((e1.trans e2).trans e3).fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨((e1.trans e2).trans e3).trans e4, w4⟩

lemma rcbXor_extLen (cb : RawCB) (s₁ s₂ : ℕ) {Wlen : ℕ}
    (h1 : (encNat s₁).length ≤ Wlen) (h2 : (encNat s₂).length ≤ Wlen)
    (hw : ∀ j ≤ 7, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbXor cb s₁ s₂).1 7 (2 * Wlen + 2) ∧ (encNat (rcbXor cb s₁ s₂).2).length ≤ Wlen := by
  unfold rcbXor
  set o := rcbOr cb s₁ s₂
  obtain ⟨e1, w1⟩ := rcbOr_extLen cb s₁ s₂ h1 h2 (fun j hj => hw j (by omega))
  set a := rcbAnd o.1 s₁ s₂
  obtain ⟨e2, w2⟩ := rcbAnd_extLen o.1 s₁ s₂ h1 h2 (e1.fresh_shift (fun j hj => hw j (by omega)))
  set na := rcbNot a.1 a.2
  obtain ⟨e3, w3⟩ := rcbNot_extLen a.1 a.2 w2 ((e1.trans e2).fresh_shift (fun j hj => hw j (by omega)))
  obtain ⟨e4, w4⟩ := rcbAnd_extLen na.1 o.2 na.2 w1 w3 (((e1.trans e2).trans e3).fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨((e1.trans e2).trans e3).trans e4, w4⟩

lemma rcbIff_extLen (cb : RawCB) (s₁ s₂ : ℕ) {Wlen : ℕ}
    (h1 : (encNat s₁).length ≤ Wlen) (h2 : (encNat s₂).length ≤ Wlen)
    (hw : ∀ j ≤ 8, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIff cb s₁ s₂).1 8 (2 * Wlen + 2) ∧ (encNat (rcbIff cb s₁ s₂).2).length ≤ Wlen := by
  unfold rcbIff
  set x := rcbXor cb s₁ s₂
  obtain ⟨e1, w1⟩ := rcbXor_extLen cb s₁ s₂ h1 h2 (fun j hj => hw j (by omega))
  obtain ⟨e2, w2⟩ := rcbNot_extLen x.1 x.2 w1 (e1.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨e1.trans e2, w2⟩

lemma rcbMux_extLen (cb : RawCB) (c t f : ℕ) {Wlen : ℕ}
    (hc : (encNat c).length ≤ Wlen) (ht : (encNat t).length ≤ Wlen) (hf : (encNat f).length ≤ Wlen)
    (hw : ∀ j ≤ 7, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbMux cb c t f).1 7 (2 * Wlen + 2) ∧ (encNat (rcbMux cb c t f).2).length ≤ Wlen := by
  unfold rcbMux
  set nc := rcbNot cb c
  obtain ⟨e1, w1⟩ := rcbNot_extLen cb c hc (fun j hj => hw j (by omega))
  set ct := rcbAnd nc.1 c t
  obtain ⟨e2, w2⟩ := rcbAnd_extLen nc.1 c t hc ht (e1.fresh_shift (fun j hj => hw j (by omega)))
  set ncf := rcbAnd ct.1 nc.2 f
  obtain ⟨e3, w3⟩ := rcbAnd_extLen ct.1 nc.2 f w1 hf ((e1.trans e2).fresh_shift (fun j hj => hw j (by omega)))
  obtain ⟨e4, w4⟩ := rcbOr_extLen ncf.1 ct.2 ncf.2 w2 w3 (((e1.trans e2).trans e3).fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨((e1.trans e2).trans e3).trans e4, w4⟩

lemma rcbFullAdder_extLen (cb : RawCB) (a b cin : ℕ) {Wlen : ℕ}
    (ha : (encNat a).length ≤ Wlen) (hb : (encNat b).length ≤ Wlen) (hcin : (encNat cin).length ≤ Wlen)
    (hw : ∀ j ≤ 20, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbFullAdder cb a b cin).1 20 (2 * Wlen + 2) ∧
    (encNat (rcbFullAdder cb a b cin).2.1).length ≤ Wlen ∧
    (encNat (rcbFullAdder cb a b cin).2.2).length ≤ Wlen := by
  unfold rcbFullAdder
  set r1 := rcbXor cb a b
  obtain ⟨e1, w1⟩ := rcbXor_extLen cb a b ha hb (fun j hj => hw j (by omega))
  set r2 := rcbXor r1.1 r1.2 cin
  obtain ⟨e2, w2⟩ := rcbXor_extLen r1.1 r1.2 cin w1 hcin (e1.fresh_shift (fun j hj => hw j (by omega)))
  set r3 := rcbAnd r2.1 a b
  obtain ⟨e3, w3⟩ := rcbAnd_extLen r2.1 a b ha hb ((e1.trans e2).fresh_shift (fun j hj => hw j (by omega)))
  set r4 := rcbAnd r3.1 r1.2 cin
  obtain ⟨e4, w4⟩ := rcbAnd_extLen r3.1 r1.2 cin w1 hcin (((e1.trans e2).trans e3).fresh_shift (fun j hj => hw j (by omega)))
  set r5 := rcbOr r4.1 r3.2 r4.2
  obtain ⟨e5, w5⟩ := rcbOr_extLen r4.1 r3.2 r4.2 w3 w4 ((((e1.trans e2).trans e3).trans e4).fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨(((e1.trans e2).trans e3).trans e4).trans e5, w2, w5⟩

/-! ## Section 3: Generic `RawCB` Fold-with-State Lemma -/

lemma rcbFoldl_polyTM {α σ β : Type}
    {ea : α → List Bool} {es : σ → List Bool} {encB : β → List Bool}
    (hB : HasPolySplitter encB)
    {step : α × (RawCB × σ) × β → RawCB × σ}
    (hstep : PolyTM (encProd ea (encProd (encProd encRawCB es) encB)) (encProd encRawCB es) step)
    (G L S : Polynomial ℕ)
    (hInv : ∀ (a : α) (cb₀ : RawCB) (s₀ : σ) (l : List β) (k : ℕ), k ≤ l.length →
      let N := (encProd ea (encProd (encProd encRawCB es) (encList encB)) (a, (cb₀, s₀), l)).length
      let st := (l.take k).foldl (fun st b => step (a, st, b)) (cb₀, s₀)
      cb₀.ExtLen st.1 (G.eval N) (L.eval N) ∧ (es st.2).length ≤ S.eval N) :
    PolyTM (encProd ea (encProd (encProd encRawCB es) (encList encB))) (encProd encRawCB es)
      (fun p => p.2.2.foldl (fun st b => step (p.1, st, b)) p.2.1) := by
  refine PolyTM.listFoldl hB hstep
    (Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * G + Polynomial.C 14 + G * (L + Polynomial.C 1)) +
     Polynomial.C 1 + S)
    (fun a st₀ l k hk => ?_)
  rcases st₀ with ⟨cb₀, s₀⟩
  obtain ⟨hext, hs⟩ := hInv a cb₀ s₀ l k hk
  set N := (encProd ea (encProd (encProd encRawCB es) (encList encB)) (a, (cb₀, s₀), l)).length
  have hcb_le := hext.length_le
  have hcb0 : (encRawCB cb₀).length ≤ N :=
    le_trans (left_le_encProd_length encRawCB es (cb₀, s₀))
      (le_trans (left_le_encProd_length (encProd encRawCB es) (encList encB) ((cb₀, s₀), l))
        (right_le_encProd_length ea _ (a, (cb₀, s₀), l)))
  rw [encProd_length]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- General `rcbBuildVec` helper: fold over `l : List β` building `(cb, ws.reverse)` where each step
adds `≤ B` gates and produces one wire of length `≤ Wlen`. -/
lemma rcbBuildWires_inv {β : Type} (step : RawCB → β → RawCB × ℕ) (B Wlen : ℕ)
    (hstep : ∀ (cb : RawCB) (b : β),
      (∀ j ≤ B, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) →
      cb.ExtLen (step cb b).1 B (2 * Wlen + 2) ∧ (encNat (step cb b).2).length ≤ Wlen) :
    ∀ (l : List β) (cb₀ : RawCB) (acc : List ℕ),
      (∀ j ≤ l.length * B, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List ℕ) b => let s := step st.1 b; (s.1, s.2 :: st.2)) (cb₀, acc)
      cb₀.ExtLen r.1 (l.length * B) (2 * Wlen + 2) ∧
      r.2.length = acc.length + l.length ∧
      (encList encNat r.2).length ≤ (encList encNat acc).length + l.length * (Wlen + 1) ∧
      (∀ w ∈ r.2, w ∈ acc ∨ (encNat w).length ≤ Wlen) := by
  intro l
  induction l with
  | nil =>
    intro cb₀ acc _
    exact ⟨by simpa using RawCB.ExtLen.refl cb₀ (2 * Wlen + 2), by simp, by simp, fun w hw => Or.inl hw⟩
  | cons b t ih =>
    intro cb₀ acc hw
    simp only [List.foldl_cons, List.length_cons] at hw ⊢
    have hmul : (t.length + 1) * B = B + t.length * B := by ring
    obtain ⟨e1, w1⟩ := hstep cb₀ b (fun j hj => hw j (by omega))
    obtain ⟨e2, hlen, hlist, hmem⟩ := ih (step cb₀ b).1 ((step cb₀ b).2 :: acc)
      (e1.fresh_shift (fun j hj => hw j (by omega)))
    refine ⟨?_, by simp only [List.length_cons] at hlen; omega, ?_, ?_⟩
    · have := e1.trans e2; rwa [← hmul] at this
    · have hcons : (encList encNat ((step cb₀ b).2 :: acc)).length ≤ (encList encNat acc).length + (Wlen + 1) := by
        simp only [encList, List.length_cons, List.length_append]; omega
      have hmul2 : (t.length + 1) * (Wlen + 1) = t.length * (Wlen + 1) + (Wlen + 1) := by ring
      dsimp only at hlist ⊢
      omega
    · intro w hw'
      rcases hmem w hw' with hm | hm
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr w1
        · exact Or.inl hm'
      · exact Or.inr hm

/-! ## Section 4: Vector & Arithmetic Combinators on `RawCB` -/

/-- `rcbConstVec cb wRange v`: pushes `wRange.length` const gates for `v.testBit i`. -/
def rcbConstVec (cb : RawCB) (wRange : List ℕ) (v : ℕ) : RawCB × List ℕ :=
  let r := wRange.foldl (fun (st : RawCB × List ℕ) i =>
    let res := rcbConst st.1 (v.testBit i)
    (res.1, res.2 :: st.2)) (cb, [])
  (r.1, r.2.reverse)

lemma rcbConstVec_extLen (cb : RawCB) (wRange : List ℕ) (v : ℕ) {Wlen : ℕ}
    (hw : ∀ j ≤ wRange.length, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbConstVec cb wRange v).1 wRange.length (2 * Wlen + 2) ∧
    (rcbConstVec cb wRange v).2.length = wRange.length ∧
    ∀ w ∈ (rcbConstVec cb wRange v).2, (encNat w).length ≤ Wlen := by
  have h := rcbBuildWires_inv (fun c i => rcbConst c (v.testBit i)) 1 Wlen
    (fun c i hwi => rcbConst_extLen c (v.testBit i) hwi) wRange cb [] (by simpa using hw)
  simp only [mul_one, List.length_nil, Nat.zero_add] at h
  exact ⟨h.1, by simp [rcbConstVec, h.2.1], fun w hw' => by
    rcases h.2.2.2 w (by simpa [rcbConstVec] using hw') with hm | hm
    · cases hm
    · exact hm⟩

lemma rcbConstVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) encNat) (encProd encRawCB (encList encNat))
      (fun p => rcbConstVec p.1.1 p.1.2 p.2) := by
  let E := encProd encNat (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : ℕ × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    let res := rcbConst t.2.1.1 (t.1.testBit t.2.2)
    (res.1, res.2 :: t.2.1.2)
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have hv : PolyTM E encNat Prod.fst := PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hres := PolyTM.comp₂ hcb (PolyTM.comp₂ hv hi PolyTM.natTestBit) rcbConst_polyTM
    exact PolyTM.pair (PolyTM.fst_of hres) (PolyTM.comp₂ (PolyTM.snd_of hres) hacc (PolyTM.listCons encNat))
  have hfold := rcbFoldl_polyTM splitEncNat hstep Polynomial.X
    (Polynomial.C 12 * Polynomial.X + Polynomial.C 22)
    (Polynomial.C 6 * Polynomial.X * Polynomial.X + Polynomial.C 14 * Polynomial.X + Polynomial.C 4)
    (fun v cb₀ s₀ l k hk => by
      set N := (encProd encNat (encProd (encProd encRawCB (encList encNat)) (encList encNat)) (v, (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length encNat _ (v, (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length encNat _ (v, (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length encNat _ (v, (cb₀, s₀), l)))
      have h := rcbBuildWires_inv (fun c i => rcbConst c (v.testBit i)) 1 (6 * N + 10)
        (fun c i hwi => rcbConst_extLen c (v.testBit i) hwi) (l.take k) cb₀ s₀
        (fun j hj => by
          have := cb_fresh_wire_le cb₀ j
          simp only [List.length_take, mul_one] at hj
          omega)
      simp only [List.length_take, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at h ⊢
      refine ⟨h.1.mono (by omega) (by omega), ?_⟩
      have hmul : min k l.length * (6 * N + 10 + 1) ≤ N * (6 * N + 11) := Nat.mul_le_mul_right _ (by omega)
      nlinarith [h.2.2.1])
  have hprep : PolyTM (encProd (encProd encRawCB (encList encNat)) encNat)
      (encProd encNat (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => (p.2, ((p.1.1, []), p.1.2))) :=
    PolyTM.pair PolyTM.snd (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.listNil _ encNat))
      (PolyTM.snd_of PolyTM.fst))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.listReverse splitEncNat)))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbConstVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W v : ℕ) :
    rcbConstVec (ofCB cb) (List.range W) v =
      (ofCB (cb.mkConstVec W v).cb', vecToList (cb.mkConstVec W v).wires) := by
  have hgen : ∀ k,
      let r := (List.range k).foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbConst st.1 (v.testBit i); (res.1, res.2 :: st.2)) (ofCB cb, [])
      let m := CircuitBuilder.mkVecOfBits cb k (fun i _ => v.testBit i.1) (fun i c => c.mkConst (v.testBit i.1))
      r = (ofCB m.1.1, (vecToList m.1.2).reverse) := by
    intro k
    induction k with
    | zero => simp [CircuitBuilder.mkVecOfBits, vecToList]
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      dsimp only [CircuitBuilder.mkVecOfBits]
      rw [rcbConst_ofCB]
      congr 1
      have hsnoc := vecToList_snoc
        (CircuitBuilder.mkVecOfBits cb k (fun i _ => v.testBit i.1) (fun i c => c.mkConst (v.testBit i.1))).1.2
        ((CircuitBuilder.mkVecOfBits cb k (fun i _ => v.testBit i.1) (fun i c => c.mkConst (v.testBit i.1))).1.1.mkConst (v.testBit k)).wire
      simp only [Fin.val_castSucc]
      rw [hsnoc, List.reverse_append]; rfl
  unfold rcbConstVec CircuitBuilder.mkConstVec
  dsimp only
  rw [hgen W, List.reverse_reverse]

/-- `intToTwosNat` in `PolyTM` when `W = wRange.length`. -/
lemma intToTwosNat_polyTM :
    PolyTM (encProd (encList encNat) encInt) encNat (fun p => CircuitBuilder.intToTwosNat p.1.length p.2) := by
  let E := encProd (encList encNat) encInt
  have hW : PolyTM E encNat (fun p => p.1.length) := PolyTM.comp PolyTM.fst (PolyTM.listLen splitEncNat)
  have hz : PolyTM E encInt Prod.snd := PolyTM.snd
  have hpow : PolyTM E encNat (fun p => 2 ^ p.1.length) :=
    pow2_polyTM hW Polynomial.X (fun p => by
      have h1 := encList_length_ge encNat p.1
      have h2 := left_le_encProd_length (encList encNat) encInt p
      dsimp only [E]
      simp only [Polynomial.eval_X]; omega)
  have hnn := PolyTM.comp₂ (PolyTM.const E encInt 0) hz PolyTM.intBle
  have habs := PolyTM.comp hz PolyTM.intNatAbs
  have hpos := PolyTM.comp₂ habs hpow PolyTM.natMod
  have hneg := PolyTM.comp₂ (PolyTM.comp₂ hpow hpos PolyTM.natSub) hpow PolyTM.natMod
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hnn hpos hneg)
  unfold CircuitBuilder.intToTwosNat
  by_cases h : 0 ≤ p.2
  · have h1 : p.2.toNat = p.2.natAbs := by omega
    simp [h, h1]
  · have h1 : (-p.2).toNat = p.2.natAbs := by omega
    simp [h, h1]

def rcbIntConst (cb : RawCB) (wRange : List ℕ) (z : ℤ) : RawCB × List ℕ :=
  rcbConstVec cb wRange (CircuitBuilder.intToTwosNat wRange.length z)

lemma rcbIntConst_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) encInt) (encProd encRawCB (encList encNat))
      (fun p => rcbIntConst p.1.1 p.1.2 p.2) :=
  PolyTM.comp₂ PolyTM.fst (PolyTM.comp (PolyTM.pair (PolyTM.snd_of PolyTM.fst) PolyTM.snd) intToTwosNat_polyTM)
    rcbConstVec_polyTM

lemma rcbIntConst_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (z : ℤ) :
    rcbIntConst (ofCB cb) (List.range W) z =
      (ofCB (cb.sIntConst W z).cb', vecToList (cb.sIntConst W z).wires) := by
  unfold rcbIntConst CircuitBuilder.sIntConst CircuitBuilder.sConstVec
  simp only [List.length_range]
  exact rcbConstVec_ofCB cb W _

lemma rcbIntConst_extLen (cb : RawCB) (wRange : List ℕ) (z : ℤ) {Wlen : ℕ}
    (hw : ∀ j ≤ wRange.length, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIntConst cb wRange z).1 wRange.length (2 * Wlen + 2) ∧
    (rcbIntConst cb wRange z).2.length = wRange.length ∧
    ∀ w ∈ (rcbIntConst cb wRange z).2, (encNat w).length ≤ Wlen :=
  rcbConstVec_extLen cb wRange _ hw

/-- `rcbMuxVec cb wRange c a b`. -/
def rcbMuxVec (cb : RawCB) (wRange : List ℕ) (c : ℕ) (a b : List ℕ) : RawCB × List ℕ :=
  let r := wRange.foldl (fun (st : RawCB × List ℕ) i =>
    let res := rcbMux st.1 c (a.getD i 0) (b.getD i 0)
    (res.1, res.2 :: st.2)) (cb, [])
  (r.1, r.2.reverse)

lemma rcbMuxVec_extLen (cb : RawCB) (wRange : List ℕ) (c : ℕ) (a b : List ℕ) {Wlen : ℕ}
    (hc : (encNat c).length ≤ Wlen)
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 7, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbMuxVec cb wRange c a b).1 (wRange.length * 7) (2 * Wlen + 2) ∧
    (rcbMuxVec cb wRange c a b).2.length = wRange.length ∧
    ∀ w ∈ (rcbMuxVec cb wRange c a b).2, (encNat w).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (cb₀ : RawCB) (acc : List ℕ),
      (∀ i ∈ l, (encNat (a.getD i 0)).length ≤ Wlen) →
      (∀ i ∈ l, (encNat (b.getD i 0)).length ≤ Wlen) →
      (∀ j ≤ l.length * 7, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbMux st.1 c (a.getD i 0) (b.getD i 0); (res.1, res.2 :: st.2)) (cb₀, acc)
      cb₀.ExtLen r.1 (l.length * 7) (2 * Wlen + 2) ∧
      r.2.length = acc.length + l.length ∧
      (∀ w ∈ r.2, w ∈ acc ∨ (encNat w).length ≤ Wlen) := by
    intro l
    induction l with
    | nil => intro cb₀ acc _ _ _; exact ⟨RawCB.ExtLen.refl cb₀ _, by simp, fun w h => Or.inl h⟩
    | cons i t ih =>
      intro cb₀ acc ha' hb' hw'
      simp only [List.foldl_cons, List.length_cons] at hw' ⊢
      have hmul : (t.length + 1) * 7 = 7 + t.length * 7 := by ring
      obtain ⟨e1, w1⟩ := rcbMux_extLen cb₀ c (a.getD i 0) (b.getD i 0) hc
        (ha' i List.mem_cons_self) (hb' i List.mem_cons_self) (fun j hj => hw' j (by omega))
      obtain ⟨e2, hl, hm⟩ := ih _ _ (fun x hx => ha' x (List.mem_cons_of_mem i hx))
        (fun x hx => hb' x (List.mem_cons_of_mem i hx)) (e1.fresh_shift (fun j hj => hw' j (by omega)))
      refine ⟨by have := e1.trans e2; rwa [← hmul] at this, by simp only [List.length_cons] at hl; omega,
        fun w hw'' => by
          rcases hm w hw'' with h | h
          · rcases List.mem_cons.mp h with rfl | h'; exact Or.inr w1; exact Or.inl h'
          · exact Or.inr h⟩
  obtain ⟨e, hl, hm⟩ := hgen wRange cb [] ha hb hw
  dsimp only at hl
  exact ⟨e, by simp only [rcbMuxVec, List.length_reverse, List.length_nil] at hl ⊢; omega, fun w hw' => by
    have hw'' : w ∈ (wRange.foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbMux st.1 c (a.getD i 0) (b.getD i 0); (res.1, res.2 :: st.2)) (cb, [])).2 := by
      simpa [rcbMuxVec] using hw'
    rcases hm w hw'' with h | h; cases h; exact h⟩

lemma rcbMuxVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd encNat (encProd (encList encNat) (encList encNat))))
      (encProd encRawCB (encList encNat))
      (fun p => rcbMuxVec p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let Ctx := ℕ × (List ℕ × List ℕ)
  let eCtx : Ctx → List Bool := encProd encNat (encProd (encList encNat) (encList encNat))
  let E := encProd eCtx (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : Ctx × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    let res := rcbMux t.2.1.1 t.1.1 (t.1.2.1.getD t.2.2 0) (t.1.2.2.getD t.2.2 0)
    (res.1, res.2 :: t.2.1.2)
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have hc : PolyTM E encNat (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have ha : PolyTM E (encList encNat) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hb : PolyTM E (encList encNat) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hai := PolyTM.comp₂ ha hi (PolyTM.listGetD splitEncNat 0)
    have hbi := PolyTM.comp₂ hb hi (PolyTM.listGetD splitEncNat 0)
    have hres := PolyTM.comp₂ hcb (PolyTM.pair hc (PolyTM.pair hai hbi)) rcbMux_polyTM
    exact PolyTM.pair (PolyTM.fst_of hres) (PolyTM.comp₂ (PolyTM.snd_of hres) hacc (PolyTM.listCons encNat))
  have hfold := rcbFoldl_polyTM splitEncNat hstep (Polynomial.C 7 * Polynomial.X)
    (Polynomial.C 36 * Polynomial.X + Polynomial.C 22)
    (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 14 * Polynomial.X + Polynomial.C 4)
    (fun ctx cb₀ s₀ l k hk => by
      set N := (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)) (ctx, (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hc_le : (encNat ctx.1).length ≤ N :=
        le_trans (left_le_encProd_length encNat _ ctx) (left_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l))
      have ha_le : (encList encNat ctx.2.1).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) (encList encNat) ctx.2)
          (le_trans (right_le_encProd_length encNat _ ctx) (left_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have hb_le : (encList encNat ctx.2.2).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) (encList encNat) ctx.2)
          (le_trans (right_le_encProd_length encNat _ ctx) (left_le_encProd_length eCtx _ (ctx, (cb₀, s₀), l)))
      have h := rcbBuildWires_inv (fun c i => rcbMux c ctx.1 (ctx.2.1.getD i 0) (ctx.2.2.getD i 0)) 7 (18 * N + 10)
        (fun c i hwi => rcbMux_extLen c ctx.1 (ctx.2.1.getD i 0) (ctx.2.2.getD i 0) (by omega)
          (by have := encList_nat_getD_le ctx.2.1 i; omega)
          (by have := encList_nat_getD_le ctx.2.2 i; omega) hwi)
        (l.take k) cb₀ s₀
        (fun j hj => by
          have := cb_fresh_wire_le cb₀ j
          simp only [List.length_take] at hj
          omega)
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at h ⊢
      refine ⟨h.1.mono (by omega) (by omega), ?_⟩
      have hmul : min k l.length * (18 * N + 10 + 1) ≤ N * (18 * N + 11) := Nat.mul_le_mul_right _ (by omega)
      nlinarith [h.2.2.1])
  have hprep : PolyTM
      (encProd (encProd encRawCB (encList encNat)) (encProd encNat (encProd (encList encNat) (encList encNat))))
      (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => (p.2, ((p.1.1, []), p.1.2))) :=
    PolyTM.pair PolyTM.snd (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.listNil _ encNat))
      (PolyTM.snd_of PolyTM.fst))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.listReverse splitEncNat)))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbMuxVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (c : ℕ) (hc) {sc} (hsc) (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.mkMuxVec W c hc (sc := sc) hsc a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbMuxVec (ofCB cb) (List.range W) c (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ W),
      let r := (List.range k).foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbMux st.1 c ((vecToList a).getD i 0) ((vecToList b).getD i 0); (res.1, res.2 :: st.2)) (ofCB cb, [])
      let g := CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb k hk
      r = (ofCB g.1.1, (vecToList g.1.2).reverse) := by
    intro k
    induction k with
    | zero => intro _; simp [CircuitBuilder.mkMuxVec.go, vecToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      rw [CircuitBuilder.mkMuxVec.go]
      rcases hg : CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb k (by omega) with ⟨⟨cb1, ws1⟩, ext1, lt1, cor1⟩
      rw [hg] at hprev
      dsimp only at hprev ⊢
      rw [hprev, vecToList_getD a ⟨k, hk⟩, vecToList_getD b ⟨k, hk⟩]
      have hm := rcbMux_ofCB cb1 c (a ⟨k, hk⟩) (b ⟨k, hk⟩)
        (Nat.lt_of_lt_of_le hc ext1.1) (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1)
        (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1)
        (sc := sc) (st := fun w => cb.eval w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (sf := fun w => cb.eval w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
        (fun w => by rw [ext1.2 w c hc, hsc])
        (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
      rw [hm]
      congr 1
      rw [vecToList_snoc, List.reverse_append]; rfl
  unfold rcbMuxVec CircuitBuilder.mkMuxVec
  have hW := hgen W le_rfl
  rcases hg : CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb W le_rfl with ⟨⟨cbF, wsF⟩, extF, ltF, corF⟩
  rw [hg] at hW
  dsimp only at hW ⊢
  rw [hW, List.reverse_reverse]

/-- `rcbAddVecWithCarry cb wRange a b cin`. -/
def rcbAddVecWithCarry (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) (cin : ℕ) :
    RawCB × List ℕ × ℕ :=
  let r := wRange.foldl (fun (st : RawCB × List ℕ × ℕ) i =>
    let fa := rcbFullAdder st.1 (a.getD i 0) (b.getD i 0) st.2.2
    (fa.1, fa.2.1 :: st.2.1, fa.2.2)) (cb, [], cin)
  (r.1, r.2.1.reverse, r.2.2)

lemma rcbAddVecWithCarry_extLen (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) (cin : ℕ) {Wlen : ℕ}
    (hcin : (encNat cin).length ≤ Wlen)
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 20, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    let r := rcbAddVecWithCarry cb wRange a b cin
    cb.ExtLen r.1 (wRange.length * 20) (2 * Wlen + 2) ∧
    r.2.1.length = wRange.length ∧
    (∀ w ∈ r.2.1, (encNat w).length ≤ Wlen) ∧
    (encNat r.2.2).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (cb₀ : RawCB) (acc : List ℕ) (c : ℕ),
      (encNat c).length ≤ Wlen →
      (∀ i ∈ l, (encNat (a.getD i 0)).length ≤ Wlen) →
      (∀ i ∈ l, (encNat (b.getD i 0)).length ≤ Wlen) →
      (∀ j ≤ l.length * 20, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List ℕ × ℕ) i =>
        let fa := rcbFullAdder st.1 (a.getD i 0) (b.getD i 0) st.2.2
        (fa.1, fa.2.1 :: st.2.1, fa.2.2)) (cb₀, acc, c)
      cb₀.ExtLen r.1 (l.length * 20) (2 * Wlen + 2) ∧
      r.2.1.length = acc.length + l.length ∧
      (encList encNat r.2.1).length ≤ (encList encNat acc).length + l.length * (Wlen + 1) ∧
      (∀ w ∈ r.2.1, w ∈ acc ∨ (encNat w).length ≤ Wlen) ∧
      (encNat r.2.2).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro cb₀ acc c hc _ _ _; exact ⟨RawCB.ExtLen.refl cb₀ _, by simp, by simp, fun w h => Or.inl h, hc⟩
    | cons i t ih =>
      intro cb₀ acc c hc ha' hb' hw'
      simp only [List.foldl_cons, List.length_cons] at hw' ⊢
      have hmul : (t.length + 1) * 20 = 20 + t.length * 20 := by ring
      obtain ⟨e1, ws1, wc1⟩ := rcbFullAdder_extLen cb₀ (a.getD i 0) (b.getD i 0) c
        (ha' i List.mem_cons_self) (hb' i List.mem_cons_self) hc (fun j hj => hw' j (by omega))
      obtain ⟨e2, hl, hlist, hm, hcf⟩ := ih _ _ _ wc1
        (fun x hx => ha' x (List.mem_cons_of_mem i hx))
        (fun x hx => hb' x (List.mem_cons_of_mem i hx))
        (e1.fresh_shift (fun j hj => hw' j (by omega)))
      have hcons : (encList encNat ((rcbFullAdder cb₀ (a.getD i 0) (b.getD i 0) c).2.1 :: acc)).length ≤
          (encList encNat acc).length + (Wlen + 1) := by
        simp only [encList, List.length_cons, List.length_append]; omega
      have hmul2 : (t.length + 1) * (Wlen + 1) = t.length * (Wlen + 1) + (Wlen + 1) := by ring
      dsimp only at hlist ⊢
      refine ⟨by have := e1.trans e2; rwa [← hmul] at this, by simp only [List.length_cons] at hl; omega,
        by omega, fun w hw'' => by
          rcases hm w hw'' with h | h
          · rcases List.mem_cons.mp h with rfl | h'; exact Or.inr ws1; exact Or.inl h'
          · exact Or.inr h, hcf⟩
  obtain ⟨e, hl, _, hm, hcf⟩ := hgen wRange cb [] cin hcin ha hb hw
  dsimp only at hl
  exact ⟨e, by simp only [rcbAddVecWithCarry, List.length_reverse, List.length_nil] at hl ⊢; omega, fun w hw' => by
    have hw'' : w ∈ (wRange.foldl (fun (st : RawCB × List ℕ × ℕ) i =>
        let fa := rcbFullAdder st.1 (a.getD i 0) (b.getD i 0) st.2.2
        (fa.1, fa.2.1 :: st.2.1, fa.2.2)) (cb, [], cin)).2.1 := by
      simpa [rcbAddVecWithCarry] using hw'
    rcases hm w hw'' with h | h; cases h; exact h, hcf⟩

lemma rcbAddVecWithCarry_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encProd (encList encNat) (encList encNat)) encNat))
      (encProd encRawCB (encProd (encList encNat) encNat))
      (fun p => rcbAddVecWithCarry p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let Ctx := List ℕ × List ℕ
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encList encNat)
  let S := List ℕ × ℕ
  let eS : S → List Bool := encProd (encList encNat) encNat
  let E := encProd eCtx (encProd (encProd encRawCB eS) encNat)
  let step : Ctx × (RawCB × S) × ℕ → RawCB × S := fun t =>
    let fa := rcbFullAdder t.2.1.1 (t.1.1.getD t.2.2 0) (t.1.2.getD t.2.2 0) t.2.1.2.2
    (fa.1, (fa.2.1 :: t.2.1.2.1, fa.2.2))
  have hstep : PolyTM E (encProd encRawCB eS) step := by
    have ha : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hb : PolyTM E (encList encNat) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
    have hcin : PolyTM E encNat (fun t => t.2.1.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hai := PolyTM.comp₂ ha hi (PolyTM.listGetD splitEncNat 0)
    have hbi := PolyTM.comp₂ hb hi (PolyTM.listGetD splitEncNat 0)
    have hfa := PolyTM.comp₂ hcb (PolyTM.pair hai (PolyTM.pair hbi hcin)) rcbFullAdder_polyTM
    exact PolyTM.pair (PolyTM.fst_of hfa)
      (PolyTM.pair (PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of hfa)) hacc (PolyTM.listCons encNat))
        (PolyTM.snd_of (PolyTM.snd_of hfa)))
  have hfold := rcbFoldl_polyTM splitEncNat hstep (Polynomial.C 20 * Polynomial.X)
    (Polynomial.C 88 * Polynomial.X + Polynomial.C 22)
    (Polynomial.C 90 * Polynomial.X * Polynomial.X + Polynomial.C 80 * Polynomial.X + Polynomial.C 20)
    (fun ctx cb₀ s₀ l k hk => by
      rcases s₀ with ⟨s₀1, s₀2⟩
      set N := (encProd eCtx (encProd (encProd encRawCB eS) (encList encNat)) (ctx, (cb₀, (s₀1, s₀2)), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length (encProd encRawCB eS) (encList encNat) ((cb₀, (s₀1, s₀2)), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, (s₀1, s₀2)), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB eS (cb₀, (s₀1, s₀2)))
          (le_trans (left_le_encProd_length (encProd encRawCB eS) (encList encNat) ((cb₀, (s₀1, s₀2)), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, (s₀1, s₀2)), l)))
      have hs01 : (encList encNat s₀1).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) encNat (s₀1, s₀2))
          (le_trans (right_le_encProd_length encRawCB eS (cb₀, (s₀1, s₀2)))
            (le_trans (left_le_encProd_length (encProd encRawCB eS) (encList encNat) ((cb₀, (s₀1, s₀2)), l))
              (right_le_encProd_length eCtx _ (ctx, (cb₀, (s₀1, s₀2)), l))))
      have hs02 : (encNat s₀2).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) encNat (s₀1, s₀2))
          (le_trans (right_le_encProd_length encRawCB eS (cb₀, (s₀1, s₀2)))
            (le_trans (left_le_encProd_length (encProd encRawCB eS) (encList encNat) ((cb₀, (s₀1, s₀2)), l))
              (right_le_encProd_length eCtx _ (ctx, (cb₀, (s₀1, s₀2)), l))))
      have ha_le : (encList encNat ctx.1).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) (encList encNat) ctx)
          (left_le_encProd_length eCtx _ (ctx, (cb₀, (s₀1, s₀2)), l))
      have hb_le : (encList encNat ctx.2).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) (encList encNat) ctx)
          (left_le_encProd_length eCtx _ (ctx, (cb₀, (s₀1, s₀2)), l))
      set Wlen := 44 * N + 10
      have hgen : ∀ (xs : List ℕ) (cb : RawCB) (acc : List ℕ) (c : ℕ),
          (encNat c).length ≤ Wlen →
          (∀ j ≤ xs.length * 20, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun st i => step (ctx, st, i)) (cb, (acc, c))
          cb.ExtLen r.1 (xs.length * 20) (2 * Wlen + 2) ∧
          (encList encNat r.2.1).length ≤ (encList encNat acc).length + xs.length * (Wlen + 1) ∧
          (encNat r.2.2).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro cb acc c hc _; exact ⟨RawCB.ExtLen.refl cb _, by simp, hc⟩
        | cons i t ih =>
          intro cb acc c hc hw'
          simp only [List.foldl_cons, List.length_cons] at hw' ⊢
          have hmul : (t.length + 1) * 20 = 20 + t.length * 20 := by ring
          obtain ⟨e1, ws1, wc1⟩ := rcbFullAdder_extLen cb (ctx.1.getD i 0) (ctx.2.getD i 0) c
            (by have := encList_nat_getD_le ctx.1 i; omega)
            (by have := encList_nat_getD_le ctx.2 i; omega)
            hc (fun j hj => hw' j (by omega))
          obtain ⟨e2, hlist, hcf⟩ := ih _ _ _ wc1 (e1.fresh_shift (fun j hj => hw' j (by omega)))
          have hcons : (encList encNat ((rcbFullAdder cb (ctx.1.getD i 0) (ctx.2.getD i 0) c).2.1 :: acc)).length ≤
              (encList encNat acc).length + (Wlen + 1) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul2 : (t.length + 1) * (Wlen + 1) = t.length * (Wlen + 1) + (Wlen + 1) := by ring
          dsimp only [step] at hlist ⊢
          exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega, hcf⟩
      obtain ⟨e, hlist, hcf⟩ := hgen (l.take k) cb₀ s₀1 s₀2 (by omega)
        (fun j hj => by
          have := cb_fresh_wire_le cb₀ j
          simp only [List.length_take] at hj
          omega)
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e hlist hcf ⊢
      refine ⟨e.mono (by omega) (by omega), ?_⟩
      dsimp only [eS]
      rw [encProd_length]
      have hmul : min k l.length * (Wlen + 1) ≤ N * (44 * N + 11) := Nat.mul_le_mul_right _ (by omega)
      have hWlen : Wlen = 44 * N + 10 := rfl
      nlinarith [hlist, hcf, hWlen])
  have hprep : PolyTM
      (encProd (encProd encRawCB (encList encNat)) (encProd (encProd (encList encNat) (encList encNat)) encNat))
      (encProd eCtx (encProd (encProd encRawCB eS) (encList encNat)))
      (fun p => (p.2.1, ((p.1.1, ([], p.2.2)), p.1.2))) :=
    PolyTM.pair (PolyTM.fst_of PolyTM.snd)
      (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.listNil _ encNat) (PolyTM.snd_of PolyTM.snd)))
        (PolyTM.snd_of PolyTM.fst))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.comp (PolyTM.fst_of PolyTM.snd) (PolyTM.listReverse splitEncNat))
      (PolyTM.snd_of PolyTM.snd)))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbAddVecWithCarry_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) (cin : ℕ) (hcin) {scin} (hscin) :
    let r := cb.mkAddVecWithCarry W a b ha hb (sa := sa) (sb := sb) hsa hsb cin hcin (scin := scin) hscin
    rcbAddVecWithCarry (ofCB cb) (List.range W) (vecToList a) (vecToList b) cin =
      (ofCB r.1.1, vecToList r.1.2.1, r.1.2.2) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ W),
      let r := (List.range k).foldl (fun (st : RawCB × List ℕ × ℕ) i =>
        let fa := rcbFullAdder st.1 ((vecToList a).getD i 0) ((vecToList b).getD i 0) st.2.2
        (fa.1, fa.2.1 :: st.2.1, fa.2.2)) (ofCB cb, [], cin)
      let g := CircuitBuilder.mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k hk
      r = (ofCB g.1.1, (vecToList g.1.2.1).reverse, g.1.2.2) := by
    intro k
    induction k with
    | zero => intro _; simp [CircuitBuilder.mkAddVecWithCarry.go, vecToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      rw [CircuitBuilder.mkAddVecWithCarry.go]
      rcases hg : CircuitBuilder.mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k (by omega) with
        ⟨⟨cb1, ws1, c1⟩, ext1, lt1, ltc1, cor1⟩
      rw [hg] at hprev
      dsimp only at hprev ⊢
      rw [hprev, vecToList_getD a ⟨k, hk⟩, vecToList_getD b ⟨k, hk⟩]
      have hfa := rcbFullAdder_ofCB cb1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) c1
        (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1)
        (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1)
        ltc1
        (sa := fun w => cb.eval w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (sb := fun w => cb.eval w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
        (sc := fun w => cb1.eval w c1 ltc1)
        (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
        (fun _ => rfl)
      rcases hfa_eq : cb1.mkFullAdder (a ⟨k, hk⟩) (b ⟨k, hk⟩) c1
        (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1)
        (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1)
        ltc1
        (sa := fun w => cb.eval w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (sb := fun w => cb.eval w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
        (sc := fun w => cb1.eval w c1 ltc1)
        (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩))
        (fun _ => rfl) with ⟨⟨cb2, sw, cw⟩, ext2, lts, ltc, corfa⟩
      rw [hfa_eq] at hfa
      dsimp only at hfa ⊢
      rw [hfa]
      congr 1; congr 1
      rw [vecToList_snoc, List.reverse_append]; rfl
  unfold rcbAddVecWithCarry CircuitBuilder.mkAddVecWithCarry
  dsimp only
  rw [hgen W le_rfl, List.reverse_reverse]

/-- `rcbAddVec cb wRange a b`. -/
def rcbAddVec (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) : RawCB × List ℕ :=
  let c0 := rcbConst cb false
  let res := rcbAddVecWithCarry c0.1 wRange a b c0.2
  (res.1, res.2.1)

lemma rcbAddVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB (encList encNat))
      (fun p => rcbAddVec p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat))
  have hc0 := PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst) (PolyTM.const E encBool false) rcbConst_polyTM
  have hadd := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hc0) (PolyTM.snd_of PolyTM.fst))
    (PolyTM.pair PolyTM.snd (PolyTM.snd_of hc0))) rcbAddVecWithCarry_polyTM
  exact PolyTM.pair (PolyTM.fst_of hadd) (PolyTM.fst_of (PolyTM.snd_of hadd))

lemma rcbAddVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.mkAddVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbAddVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) := by
  unfold rcbAddVec CircuitBuilder.mkAddVec; dsimp only
  rw [rcbConst_ofCB, rcbAddVecWithCarry_ofCB]

lemma rcbAddVec_extLen (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) {Wlen : ℕ}
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 20 + 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbAddVec cb wRange a b).1 (wRange.length * 20 + 1) (2 * Wlen + 2) ∧
    (rcbAddVec cb wRange a b).2.length = wRange.length ∧
    ∀ w ∈ (rcbAddVec cb wRange a b).2, (encNat w).length ≤ Wlen := by
  unfold rcbAddVec
  obtain ⟨e1, w1⟩ := rcbConst_extLen cb false (fun j hj => hw j (by omega))
  obtain ⟨e2, hl, hm, _⟩ := rcbAddVecWithCarry_extLen (rcbConst cb false).1 wRange a b (rcbConst cb false).2
    w1 ha hb (e1.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨by have := e1.trans e2; simpa [Nat.add_comm] using this, hl, hm⟩

/-- `rcbEqVec cb wRange a b`. -/
def rcbEqVec (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) : RawCB × ℕ :=
  let c1 := rcbConst cb true
  wRange.foldl (fun (st : RawCB × ℕ) i =>
    let eqk := rcbIff st.1 (a.getD i 0) (b.getD i 0)
    rcbAnd eqk.1 st.2 eqk.2) c1

lemma rcbEqVec_extLen (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) {Wlen : ℕ}
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 9 + 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbEqVec cb wRange a b).1 (wRange.length * 9 + 1) (2 * Wlen + 2) ∧
    (encNat (rcbEqVec cb wRange a b).2).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (cb₀ : RawCB) (w₀ : ℕ),
      (encNat w₀).length ≤ Wlen →
      (∀ i ∈ l, (encNat (a.getD i 0)).length ≤ Wlen) →
      (∀ i ∈ l, (encNat (b.getD i 0)).length ≤ Wlen) →
      (∀ j ≤ l.length * 9, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × ℕ) i =>
        let eqk := rcbIff st.1 (a.getD i 0) (b.getD i 0); rcbAnd eqk.1 st.2 eqk.2) (cb₀, w₀)
      cb₀.ExtLen r.1 (l.length * 9) (2 * Wlen + 2) ∧ (encNat r.2).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro cb₀ w₀ hw0 _ _ _; exact ⟨RawCB.ExtLen.refl cb₀ _, hw0⟩
    | cons i t ih =>
      intro cb₀ w₀ hw0 ha' hb' hw'
      simp only [List.foldl_cons, List.length_cons] at hw' ⊢
      have hmul : (t.length + 1) * 9 = 9 + t.length * 9 := by ring
      obtain ⟨e1, w1⟩ := rcbIff_extLen cb₀ (a.getD i 0) (b.getD i 0)
        (ha' i List.mem_cons_self) (hb' i List.mem_cons_self) (fun j hj => hw' j (by omega))
      obtain ⟨e2, w2⟩ := rcbAnd_extLen _ w₀ _ hw0 w1 (e1.fresh_shift (fun j hj => hw' j (by omega)))
      obtain ⟨e3, w3⟩ := ih _ _ w2
        (fun x hx => ha' x (List.mem_cons_of_mem i hx))
        (fun x hx => hb' x (List.mem_cons_of_mem i hx))
        ((e1.trans e2).fresh_shift (fun j hj => hw' j (by omega)))
      exact ⟨by have := (e1.trans e2).trans e3; rwa [← hmul] at this, w3⟩
  unfold rcbEqVec
  obtain ⟨e0, w0⟩ := rcbConst_extLen cb true (fun j hj => hw j (by omega))
  obtain ⟨e1, w1⟩ := hgen wRange (rcbConst cb true).1 (rcbConst cb true).2 w0 ha hb
    (e0.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨by have := e0.trans e1; simpa [Nat.add_comm] using this, w1⟩

lemma rcbEqVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB encNat)
      (fun p => rcbEqVec p.1.1 p.1.2 p.2.1 p.2.2) := by
  let Ctx := List ℕ × List ℕ
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encList encNat)
  let E := encProd eCtx (encProd (encProd encRawCB encNat) encNat)
  let step : Ctx × (RawCB × ℕ) × ℕ → RawCB × ℕ := fun t =>
    let eqk := rcbIff t.2.1.1 (t.1.1.getD t.2.2 0) (t.1.2.getD t.2.2 0)
    rcbAnd eqk.1 t.2.1.2 eqk.2
  have hstep : PolyTM E (encProd encRawCB encNat) step := by
    have ha : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hb : PolyTM E (encList encNat) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hprev : PolyTM E encNat (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hai := PolyTM.comp₂ ha hi (PolyTM.listGetD splitEncNat 0)
    have hbi := PolyTM.comp₂ hb hi (PolyTM.listGetD splitEncNat 0)
    have heqk := PolyTM.comp₂ hcb (PolyTM.pair hai hbi) rcbIff_polyTM
    exact PolyTM.comp₂ (PolyTM.fst_of heqk) (PolyTM.pair hprev (PolyTM.snd_of heqk)) rcbAnd_polyTM
  have hfold := rcbFoldl_polyTM splitEncNat hstep (Polynomial.C 9 * Polynomial.X)
    (Polynomial.C 44 * Polynomial.X + Polynomial.C 22)
    (Polynomial.C 22 * Polynomial.X + Polynomial.C 10)
    (fun ctx cb₀ w₀ l k hk => by
      set N := (encProd eCtx (encProd (encProd encRawCB encNat) (encList encNat)) (ctx, (cb₀, w₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length (encProd encRawCB encNat) (encList encNat) ((cb₀, w₀), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, w₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB encNat (cb₀, w₀))
          (le_trans (left_le_encProd_length (encProd encRawCB encNat) (encList encNat) ((cb₀, w₀), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, w₀), l)))
      have hw0 : (encNat w₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB encNat (cb₀, w₀))
          (le_trans (left_le_encProd_length (encProd encRawCB encNat) (encList encNat) ((cb₀, w₀), l))
            (right_le_encProd_length eCtx _ (ctx, (cb₀, w₀), l)))
      have ha_le : (encList encNat ctx.1).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) (encList encNat) ctx)
          (left_le_encProd_length eCtx _ (ctx, (cb₀, w₀), l))
      have hb_le : (encList encNat ctx.2).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) (encList encNat) ctx)
          (left_le_encProd_length eCtx _ (ctx, (cb₀, w₀), l))
      set Wlen := 22 * N + 10
      have hgen : ∀ (xs : List ℕ) (cb : RawCB) (w : ℕ),
          (encNat w).length ≤ Wlen →
          (∀ j ≤ xs.length * 9, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun st i => step (ctx, st, i)) (cb, w)
          cb.ExtLen r.1 (xs.length * 9) (2 * Wlen + 2) ∧ (encNat r.2).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro cb w hw _; exact ⟨RawCB.ExtLen.refl cb _, hw⟩
        | cons i t ih =>
          intro cb w hw hw'
          simp only [List.foldl_cons, List.length_cons] at hw' ⊢
          have hmul : (t.length + 1) * 9 = 9 + t.length * 9 := by ring
          obtain ⟨e1, w1⟩ := rcbIff_extLen cb (ctx.1.getD i 0) (ctx.2.getD i 0)
            (by have := encList_nat_getD_le ctx.1 i; omega)
            (by have := encList_nat_getD_le ctx.2 i; omega) (fun j hj => hw' j (by omega))
          obtain ⟨e2, w2⟩ := rcbAnd_extLen _ w _ hw w1 (e1.fresh_shift (fun j hj => hw' j (by omega)))
          obtain ⟨e3, w3⟩ := ih _ _ w2 ((e1.trans e2).fresh_shift (fun j hj => hw' j (by omega)))
          exact ⟨by have := (e1.trans e2).trans e3; rwa [← hmul] at this, w3⟩
      obtain ⟨e, hw'⟩ := hgen (l.take k) cb₀ w₀ (by omega)
        (fun j hj => by have := cb_fresh_wire_le cb₀ j; simp only [List.length_take] at hj; omega)
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e hw' ⊢
      exact ⟨e.mono (by omega) (by omega), hw'⟩)
  let E0 := encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat))
  have hc1 := PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst) (PolyTM.const E0 encBool true) rcbConst_polyTM
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB encNat) (encList encNat)))
      (fun p => (p.2, (rcbConst p.1.1 true, p.1.2))) :=
    PolyTM.pair PolyTM.snd (PolyTM.pair hc1 (PolyTM.snd_of PolyTM.fst))
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

lemma rcbEqVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.mkEqVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbEqVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', r.wire) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ W),
      let r := (List.range k).foldl (fun (st : RawCB × ℕ) i =>
        let eqk := rcbIff st.1 ((vecToList a).getD i 0) ((vecToList b).getD i 0)
        rcbAnd eqk.1 st.2 eqk.2) (rcbConst (ofCB cb) true)
      let g := CircuitBuilder.mkEqVec.go cb W a b ha hb k hk
      r = (ofCB g.cb', g.wire) := by
    intro k
    induction k with
    | zero => intro _; simp [CircuitBuilder.mkEqVec.go, rcbConst_ofCB]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      rw [CircuitBuilder.mkEqVec.go]
      dsimp only at hprev ⊢
      rw [hprev, vecToList_getD a ⟨k, hk⟩, vecToList_getD b ⟨k, hk⟩, rcbIff_ofCB, rcbAnd_ofCB]
  unfold rcbEqVec CircuitBuilder.mkEqVec
  exact hgen W le_rfl

/-- `rcbNegA cb wRange a`: bitwise NOT of `a` (matches `mkLeVec.negA`). -/
def rcbNegA (cb : RawCB) (wRange : List ℕ) (a : List ℕ) : RawCB × List ℕ :=
  let r := wRange.foldl (fun (st : RawCB × List ℕ) i =>
    let res := rcbNot st.1 (a.getD i 0)
    (res.1, res.2 :: st.2)) (cb, [])
  (r.1, r.2.reverse)

lemma rcbNegA_extLen (cb : RawCB) (wRange : List ℕ) (a : List ℕ) {Wlen : ℕ}
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbNegA cb wRange a).1 wRange.length (2 * Wlen + 2) ∧
    (rcbNegA cb wRange a).2.length = wRange.length ∧
    ∀ w ∈ (rcbNegA cb wRange a).2, (encNat w).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (cb₀ : RawCB) (acc : List ℕ),
      (∀ i ∈ l, (encNat (a.getD i 0)).length ≤ Wlen) →
      (∀ j ≤ l.length, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbNot st.1 (a.getD i 0); (res.1, res.2 :: st.2)) (cb₀, acc)
      cb₀.ExtLen r.1 l.length (2 * Wlen + 2) ∧
      r.2.length = acc.length + l.length ∧
      (∀ w ∈ r.2, w ∈ acc ∨ (encNat w).length ≤ Wlen) := by
    intro l
    induction l with
    | nil => intro cb₀ acc _ _; exact ⟨RawCB.ExtLen.refl cb₀ _, by simp, fun w h => Or.inl h⟩
    | cons i t ih =>
      intro cb₀ acc ha' hw'
      simp only [List.foldl_cons, List.length_cons] at hw' ⊢
      obtain ⟨e1, w1⟩ := rcbNot_extLen cb₀ (a.getD i 0) (ha' i List.mem_cons_self) (fun j hj => hw' j (by omega))
      obtain ⟨e2, hl, hm⟩ := ih (rcbNot cb₀ (a.getD i 0)).1 ((rcbNot cb₀ (a.getD i 0)).2 :: acc)
        (fun x hx => ha' x (List.mem_cons_of_mem i hx))
        (e1.fresh_shift (fun j hj => hw' j (by omega)))
      dsimp only at hl ⊢
      refine ⟨by have := e1.trans e2; simpa [Nat.add_comm] using this, by simp only [List.length_cons] at hl ⊢; omega,
        fun w hw'' => by
          rcases hm w hw'' with h | h
          · rcases List.mem_cons.mp h with rfl | h'; exact Or.inr w1; exact Or.inl h'
          · exact Or.inr h⟩
  obtain ⟨e, hl, hm⟩ := hgen wRange cb [] ha hw
  dsimp only at hl
  exact ⟨e, by simp only [rcbNegA, List.length_reverse, List.length_nil] at hl ⊢; omega, fun w hw' => by
    have hw'' : w ∈ (wRange.foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbNot st.1 (a.getD i 0); (res.1, res.2 :: st.2)) (cb, [])).2 := by
      simpa [rcbNegA] using hw'
    rcases hm w hw'' with h | h; cases h; exact h⟩

lemma rcbNegA_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encList encNat)) (encProd encRawCB (encList encNat))
      (fun p => rcbNegA p.1.1 p.1.2 p.2) := by
  let E := encProd (encList encNat) (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : List ℕ × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    let res := rcbNot t.2.1.1 (t.1.getD t.2.2 0)
    (res.1, res.2 :: t.2.1.2)
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have ha : PolyTM E (encList encNat) Prod.fst := PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hres := PolyTM.comp₂ hcb (PolyTM.comp₂ ha hi (PolyTM.listGetD splitEncNat 0)) rcbNot_polyTM
    exact PolyTM.pair (PolyTM.fst_of hres) (PolyTM.comp₂ (PolyTM.snd_of hres) hacc (PolyTM.listCons encNat))
  have hfold := rcbFoldl_polyTM splitEncNat hstep Polynomial.X
    (Polynomial.C 12 * Polynomial.X + Polynomial.C 22)
    (Polynomial.C 6 * Polynomial.X * Polynomial.X + Polynomial.C 14 * Polynomial.X + Polynomial.C 4)
    (fun a cb₀ s₀ l k hk => by
      set N := (encProd (encList encNat) (encProd (encProd encRawCB (encList encNat)) (encList encNat)) (a, (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length (encList encNat) _ (a, (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length (encList encNat) _ (a, (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length (encList encNat) _ (a, (cb₀, s₀), l)))
      have ha_le : (encList encNat a).length ≤ N :=
        left_le_encProd_length (encList encNat) _ (a, (cb₀, s₀), l)
      have h := rcbBuildWires_inv (fun c i => rcbNot c (a.getD i 0)) 1 (6 * N + 10)
        (fun c i hwi => rcbNot_extLen c (a.getD i 0) (by have := encList_nat_getD_le a i; omega) hwi)
        (l.take k) cb₀ s₀
        (fun j hj => by have := cb_fresh_wire_le cb₀ j; simp only [List.length_take, mul_one] at hj; omega)
      simp only [List.length_take, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at h ⊢
      refine ⟨h.1.mono (by omega) (by omega), ?_⟩
      have hmul : min k l.length * (6 * N + 10 + 1) ≤ N * (6 * N + 11) := Nat.mul_le_mul_right _ (by omega)
      nlinarith [h.2.2.1])
  have hprep : PolyTM (encProd (encProd encRawCB (encList encNat)) (encList encNat))
      (encProd (encList encNat) (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => (p.2, ((p.1.1, []), p.1.2))) :=
    PolyTM.pair PolyTM.snd (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.listNil _ encNat))
      (PolyTM.snd_of PolyTM.fst))
  have hrev := PolyTM.comp (PolyTM.comp hprep hfold)
    (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd (PolyTM.listReverse splitEncNat)))
  exact PolyTM.of_eq (fun _ => rfl) hrev

lemma rcbNegA_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ) (a : Fin W → ℕ) (ha) :
    let r := CircuitBuilder.mkLeVec.negA cb W a ha W le_rfl
    rcbNegA (ofCB cb) (List.range W) (vecToList a) = (ofCB r.1.1, vecToList r.1.2) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ W),
      let r := (List.range k).foldl (fun (st : RawCB × List ℕ) i =>
        let res := rcbNot st.1 ((vecToList a).getD i 0); (res.1, res.2 :: st.2)) (ofCB cb, [])
      let g := CircuitBuilder.mkLeVec.negA cb W a ha k hk
      r = (ofCB g.1.1, (vecToList g.1.2).reverse) := by
    intro k
    induction k with
    | zero => intro _; simp [CircuitBuilder.mkLeVec.negA, vecToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev
      rw [hprev, vecToList_getD a ⟨k, hk⟩]
      let g := CircuitBuilder.mkLeVec.negA cb W a ha k (by omega)
      have hn := rcbNot_ofCB g.1.1 (a ⟨k, hk⟩) (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) g.2.1.1)
        (spec := fun w => cb.eval w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
        (fun w => g.2.1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩))
      rw [CircuitBuilder.mkLeVec.negA]
      dsimp only [g] at hn ⊢
      rw [hn]
      congr 1
      rw [vecToList_snoc, List.reverse_append]; rfl
  unfold rcbNegA
  dsimp only
  rw [hgen W le_rfl, List.reverse_reverse]

/-- `rcbLeVec`, `rcbLtVec`, `rcbIntNeg`, `rcbIntSub`. -/
def rcbLeVec (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) : RawCB × ℕ :=
  let invA := rcbNegA cb wRange a
  let c1 := rcbConst invA.1 true
  let addR := rcbAddVecWithCarry c1.1 wRange b invA.2 c1.2
  (addR.1, addR.2.2)

def rcbLtVec (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) : RawCB × ℕ :=
  let le := rcbLeVec cb wRange b a
  rcbNot le.1 le.2

def rcbIntNeg (cb : RawCB) (wRange : List ℕ) (a : List ℕ) : RawCB × List ℕ :=
  let invA := rcbNegA cb wRange a
  let c1 := rcbConst invA.1 true
  let c0v := rcbConstVec c1.1 wRange 0
  let addR := rcbAddVecWithCarry c0v.1 wRange c0v.2 invA.2 c1.2
  (addR.1, addR.2.1)

def rcbIntSub (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) : RawCB × List ℕ :=
  let nb := rcbIntNeg cb wRange b
  rcbAddVec nb.1 wRange a nb.2

lemma rcbLeVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB encNat)
      (fun p => rcbLeVec p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat))
  have hwR : PolyTM E (encList encNat) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have ha : PolyTM E (encList encNat) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM E (encList encNat) (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hinv := PolyTM.comp (PolyTM.pair PolyTM.fst ha) rcbNegA_polyTM
  have hc1 := PolyTM.comp₂ (PolyTM.fst_of hinv) (PolyTM.const E encBool true) rcbConst_polyTM
  have hadd := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hc1) hwR)
    (PolyTM.pair (PolyTM.pair hb (PolyTM.snd_of hinv)) (PolyTM.snd_of hc1))) rcbAddVecWithCarry_polyTM
  exact PolyTM.pair (PolyTM.fst_of hadd) (PolyTM.snd_of (PolyTM.snd_of hadd))

lemma rcbLtVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB encNat)
      (fun p => rcbLtVec p.1.1 p.1.2 p.2.1 p.2.2) :=
  PolyTM.comp (PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.comp PolyTM.snd PolyTM.swap)) rcbLeVec_polyTM) rcbNot_polyTM

lemma rcbIntNeg_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encList encNat)) (encProd encRawCB (encList encNat))
      (fun p => rcbIntNeg p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encRawCB (encList encNat)) (encList encNat)
  have hwR : PolyTM E (encList encNat) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hinv := rcbNegA_polyTM
  have hc1 := PolyTM.comp₂ (PolyTM.fst_of hinv) (PolyTM.const E encBool true) rcbConst_polyTM
  have hc0v := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hc1) hwR) (PolyTM.const E encNat 0)) rcbConstVec_polyTM
  have hadd := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hc0v) hwR)
    (PolyTM.pair (PolyTM.pair (PolyTM.snd_of hc0v) (PolyTM.snd_of hinv)) (PolyTM.snd_of hc1))) rcbAddVecWithCarry_polyTM
  exact PolyTM.pair (PolyTM.fst_of hadd) (PolyTM.fst_of (PolyTM.snd_of hadd))

lemma rcbIntSub_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB (encList encNat))
      (fun p => rcbIntSub p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat))
  have hwR : PolyTM E (encList encNat) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have ha : PolyTM E (encList encNat) (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hb : PolyTM E (encList encNat) (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hnb := PolyTM.comp (PolyTM.pair PolyTM.fst hb) rcbIntNeg_polyTM
  exact PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hnb) hwR) (PolyTM.pair ha (PolyTM.snd_of hnb))) rcbAddVec_polyTM

lemma rcbLeVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.mkLeVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbLeVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', r.wire) := by
  unfold rcbLeVec CircuitBuilder.mkLeVec; dsimp only
  rw [rcbNegA_ofCB, rcbConst_ofCB, rcbAddVecWithCarry_ofCB]

lemma rcbLtVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.sLtVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbLtVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', r.wire) := by
  unfold rcbLtVec CircuitBuilder.sLtVec CircuitBuilder.sLeVec CircuitBuilder.sNot; dsimp only
  rw [rcbLeVec_ofCB, rcbNot_ofCB]

lemma rcbIntNeg_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a : Fin W → ℕ) (ha) {sa} (hsa) :
    let r := cb.sIntNeg W a ha (sa := sa) hsa
    rcbIntNeg (ofCB cb) (List.range W) (vecToList a) = (ofCB r.cb', vecToList r.wires) := by
  unfold rcbIntNeg CircuitBuilder.sIntNeg CircuitBuilder.sConst CircuitBuilder.sConstVec; dsimp only
  rw [rcbNegA_ofCB, rcbConst_ofCB, rcbConstVec_ofCB, rcbAddVecWithCarry_ofCB]

lemma rcbIntSub_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.sIntSub W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbIntSub (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) := by
  unfold rcbIntSub CircuitBuilder.sIntSub CircuitBuilder.sIntAdd; dsimp only
  rw [rcbIntNeg_ofCB, rcbAddVec_ofCB]

lemma encList_getD_le_of_mem {l : List ℕ} {Wlen : ℕ}
    (h : ∀ w ∈ l, (encNat w).length ≤ Wlen) (h0 : 2 ≤ Wlen) (i : ℕ) :
    (encNat (l.getD i 0)).length ≤ Wlen := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    have h0len : (encNat 0).length = 1 := by simp [encNat, natBitsLSB]
    omega

lemma rcbLeVec_extLen (cb : RawCB) (wRange a b : List ℕ) {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 21 + 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbLeVec cb wRange a b).1 (wRange.length * 21 + 1) (2 * Wlen + 2) ∧
    (encNat (rcbLeVec cb wRange a b).2).length ≤ Wlen := by
  obtain ⟨e1, _, hm1⟩ := rcbNegA_extLen cb wRange a ha (fun j hj => hw j (by omega))
  obtain ⟨e2, wc1⟩ := rcbConst_extLen _ true (e1.fresh_shift (fun j hj => hw j (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, _, _, hcf⟩ := rcbAddVecWithCarry_extLen _ wRange b (rcbNegA cb wRange a).2
    (rcbConst (rcbNegA cb wRange a).1 true).2 wc1 hb
    (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (e12.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨(e12.trans e3).mono (by omega) le_rfl, hcf⟩

lemma rcbLtVec_extLen (cb : RawCB) (wRange a b : List ℕ) {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 21 + 2, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbLtVec cb wRange a b).1 (wRange.length * 21 + 2) (2 * Wlen + 2) ∧
    (encNat (rcbLtVec cb wRange a b).2).length ≤ Wlen := by
  obtain ⟨e1, w1⟩ := rcbLeVec_extLen cb wRange b a h0 hb ha (fun j hj => hw j (by omega))
  obtain ⟨e2, w2⟩ := rcbNot_extLen _ _ w1 (e1.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨(e1.trans e2).mono (by omega) le_rfl, w2⟩

lemma rcbIntNeg_extLen (cb : RawCB) (wRange a : List ℕ) {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 22 + 1, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIntNeg cb wRange a).1 (wRange.length * 22 + 1) (2 * Wlen + 2) ∧
    (rcbIntNeg cb wRange a).2.length = wRange.length ∧
    ∀ w ∈ (rcbIntNeg cb wRange a).2, (encNat w).length ≤ Wlen := by
  obtain ⟨e1, _, hm1⟩ := rcbNegA_extLen cb wRange a ha (fun j hj => hw j (by omega))
  obtain ⟨e2, wc1⟩ := rcbConst_extLen _ true (e1.fresh_shift (fun j hj => hw j (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, _, hm3⟩ := rcbConstVec_extLen _ wRange 0 (e12.fresh_shift (fun j hj => hw j (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, hl4, hm4, _⟩ := rcbAddVecWithCarry_extLen _ wRange (rcbConstVec _ wRange 0).2 (rcbNegA cb wRange a).2
    (rcbConst (rcbNegA cb wRange a).1 true).2 wc1
    (fun i _ => encList_getD_le_of_mem hm3 h0 i)
    (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (e13.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨(e13.trans e4).mono (by omega) le_rfl, hl4, hm4⟩

lemma rcbIntSub_extLen (cb : RawCB) (wRange a b : List ℕ) {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (ha : ∀ i ∈ wRange, (encNat (a.getD i 0)).length ≤ Wlen)
    (hb : ∀ i ∈ wRange, (encNat (b.getD i 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length * 42 + 2, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIntSub cb wRange a b).1 (wRange.length * 42 + 2) (2 * Wlen + 2) ∧
    (rcbIntSub cb wRange a b).2.length = wRange.length ∧
    ∀ w ∈ (rcbIntSub cb wRange a b).2, (encNat w).length ≤ Wlen := by
  obtain ⟨e1, _, hm1⟩ := rcbIntNeg_extLen cb wRange b h0 hb (fun j hj => hw j (by omega))
  obtain ⟨e2, hl2, hm2⟩ := rcbAddVec_extLen _ wRange a (rcbIntNeg cb wRange b).2 ha
    (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (e1.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨(e1.trans e2).mono (by omega) le_rfl, hl2, hm2⟩

/-- `rcbMulVec cb wRange a b` matching `CircuitBuilder.mkMulVec` / `sIntMul`. -/
def rcbMulVec (cb : RawCB) (wRange : List ℕ) (a b : List ℕ) : RawCB × List ℕ :=
  let init := rcbConstVec cb wRange 0
  wRange.foldl (fun (st : RawCB × List ℕ) k =>
    let c0 := rcbConst st.1 false
    let shifted := wRange.map (fun i => if k ≤ i then a.getD (i - k) 0 else c0.2)
    let zvec := rcbConstVec c0.1 wRange 0
    let gated := rcbMuxVec zvec.1 wRange (b.getD k 0) shifted zvec.2
    rcbAddVec gated.1 wRange st.2 gated.2) init

lemma rcbMulVec_extLen (cb : RawCB) (wRange a b : List ℕ) {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (ha : ∀ w ∈ a, (encNat w).length ≤ Wlen)
    (hb : ∀ k ∈ wRange, (encNat (b.getD k 0)).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length + wRange.length * (wRange.length * 28 + 2),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbMulVec cb wRange a b).1 (wRange.length + wRange.length * (wRange.length * 28 + 2)) (2 * Wlen + 2) ∧
    (rcbMulVec cb wRange a b).2.length = wRange.length ∧
    ∀ w ∈ (rcbMulVec cb wRange a b).2, (encNat w).length ≤ Wlen := by
  let stepF : RawCB × List ℕ → ℕ → RawCB × List ℕ := fun st k =>
    let c0 := rcbConst st.1 false
    let shifted := wRange.map (fun i => if k ≤ i then a.getD (i - k) 0 else c0.2)
    let zvec := rcbConstVec c0.1 wRange 0
    let gated := rcbMuxVec zvec.1 wRange (b.getD k 0) shifted zvec.2
    rcbAddVec gated.1 wRange st.2 gated.2
  have hstep : ∀ (st : RawCB × List ℕ) (k : ℕ),
      (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
      (encNat (b.getD k 0)).length ≤ Wlen →
      (∀ j ≤ wRange.length * 28 + 2, (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      st.1.ExtLen (stepF st k).1 (wRange.length * 28 + 2) (2 * Wlen + 2) ∧
      (stepF st k).2.length = wRange.length ∧
      ∀ w ∈ (stepF st k).2, (encNat w).length ≤ Wlen := by
    intro st k hst hbk hws
    obtain ⟨e1, wc0⟩ := rcbConst_extLen st.1 false (fun j hj => hws j (by omega))
    obtain ⟨e2, _, hm2⟩ := rcbConstVec_extLen _ wRange 0 (e1.fresh_shift (fun j hj => hws j (by omega)))
    have e12 := e1.trans e2
    have hsh : ∀ w ∈ wRange.map (fun i => if k ≤ i then a.getD (i - k) 0 else (rcbConst st.1 false).2),
        (encNat w).length ≤ Wlen := by
      intro w hw'
      rcases List.mem_map.mp hw' with ⟨i, _, rfl⟩
      split_ifs
      · exact encList_getD_le_of_mem ha h0 (i - k)
      · exact wc0
    obtain ⟨e3, _, hm3⟩ := rcbMuxVec_extLen _ wRange (b.getD k 0)
      (wRange.map (fun i => if k ≤ i then a.getD (i - k) 0 else (rcbConst st.1 false).2))
      (rcbConstVec (rcbConst st.1 false).1 wRange 0).2 hbk
      (fun i _ => encList_getD_le_of_mem hsh h0 i)
      (fun i _ => encList_getD_le_of_mem hm2 h0 i)
      (e12.fresh_shift (fun j hj => hws j (by omega)))
    have e13 := e12.trans e3
    obtain ⟨e4, hl4, hm4⟩ := rcbAddVec_extLen _ wRange st.2 _
      (fun i _ => encList_getD_le_of_mem hst h0 i)
      (fun i _ => encList_getD_le_of_mem hm3 h0 i)
      (e13.fresh_shift (fun j hj => hws j (by omega)))
    exact ⟨(e13.trans e4).mono (by omega) le_rfl, hl4, hm4⟩
  have hgen : ∀ (l : List ℕ) (st : RawCB × List ℕ),
      st.2.length = wRange.length →
      (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
      (∀ k ∈ l, (encNat (b.getD k 0)).length ≤ Wlen) →
      (∀ j ≤ l.length * (wRange.length * 28 + 2), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      st.1.ExtLen (l.foldl stepF st).1 (l.length * (wRange.length * 28 + 2)) (2 * Wlen + 2) ∧
      (l.foldl stepF st).2.length = wRange.length ∧
      ∀ w ∈ (l.foldl stepF st).2, (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro st hl hm _ _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hl, hm⟩
    | cons k t ih =>
      intro st hl hm hbl hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * (wRange.length * 28 + 2) =
          (wRange.length * 28 + 2) + t.length * (wRange.length * 28 + 2) := by ring
      obtain ⟨e1, hl1, hm1⟩ := hstep st k hm (hbl k List.mem_cons_self) (fun j hj => hwl j (by omega))
      obtain ⟨e2, hl2, hm2⟩ := ih (stepF st k) hl1 hm1
        (fun x hx => hbl x (List.mem_cons_of_mem k hx))
        (e1.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, hl2, hm2⟩
  obtain ⟨e0, hl0, hm0⟩ := rcbConstVec_extLen cb wRange 0 (fun j hj => hw j (by omega))
  obtain ⟨ef, hlf, hmf⟩ := hgen wRange (rcbConstVec cb wRange 0) hl0 hm0 hb
    (e0.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨e0.trans ef, hlf, hmf⟩

lemma rcbMulVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB (encList encNat))
      (fun p => rcbMulVec p.1.1 p.1.2 p.2.1 p.2.2) := by
  let Ctx := List ℕ × (List ℕ × List ℕ)
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encProd (encList encNat) (encList encNat))
  let E := encProd eCtx (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : Ctx × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    let wRange := t.1.1
    let a := t.1.2.1
    let b := t.1.2.2
    let st := t.2.1
    let k := t.2.2
    let c0 := rcbConst st.1 false
    let shifted := wRange.map (fun i => if k ≤ i then a.getD (i - k) 0 else c0.2)
    let zvec := rcbConstVec c0.1 wRange 0
    let gated := rcbMuxVec zvec.1 wRange (b.getD k 0) shifted zvec.2
    rcbAddVec gated.1 wRange st.2 gated.2
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have hwR : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have ha : PolyTM E (encList encNat) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hb : PolyTM E (encList encNat) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hc0 := PolyTM.comp₂ hcb (PolyTM.const E encBool false) rcbConst_polyTM
    have hsh : PolyTM E (encList encNat) (fun t =>
        t.1.1.map (fun i => if t.2.2 ≤ i then t.1.2.1.getD (i - t.2.2) 0 else (rcbConst t.2.1.1 false).2)) := by
      let C2 := List ℕ × (ℕ × ℕ)
      let eC2 : C2 → List Bool := encProd (encList encNat) (encProd encNat encNat)
      let fElem : C2 × ℕ → ℕ := fun p => if p.1.2.1 ≤ p.2 then p.1.1.getD (p.2 - p.1.2.1) 0 else p.1.2.2
      have hfElem : PolyTM (encProd eC2 encNat) encNat fElem := by
        have hcond : PolyTM (encProd eC2 encNat) encBool (fun p => decide (p.1.2.1 ≤ p.2)) :=
          PolyTM.comp₂ (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) PolyTM.snd PolyTM.natBle
        have hthen : PolyTM (encProd eC2 encNat) encNat (fun p => p.1.1.getD (p.2 - p.1.2.1) 0) :=
          PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst)
            (PolyTM.comp₂ PolyTM.snd (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) PolyTM.natSub)
            (PolyTM.listGetD splitEncNat 0)
        have helse : PolyTM (encProd eC2 encNat) encNat (fun p => p.1.2.2) :=
          PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
        exact PolyTM.of_eq (fun p => by simp [fElem]) (PolyTM.ite hcond hthen helse)
      have hmap := PolyTM.listMap splitEncNat (f := fun c i => fElem (c, i)) hfElem
      exact PolyTM.of_eq (fun _ => rfl)
        (PolyTM.comp (PolyTM.pair (PolyTM.pair ha (PolyTM.pair hk (PolyTM.snd_of hc0))) hwR) hmap)
    have hzvec := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hc0) hwR) (PolyTM.const E encNat 0)) rcbConstVec_polyTM
    have hbk := PolyTM.comp₂ hb hk (PolyTM.listGetD splitEncNat 0)
    have hgated := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hzvec) hwR)
      (PolyTM.pair hbk (PolyTM.pair hsh (PolyTM.snd_of hzvec)))) rcbMuxVec_polyTM
    exact PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hgated) hwR)
      (PolyTM.pair hacc (PolyTM.snd_of hgated))) rcbAddVec_polyTM
  have hfold := rcbFoldl_polyTM splitEncNat hstep
    (Polynomial.C 28 * Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X)
    (Polynomial.C 120 * Polynomial.X + Polynomial.C 52)
    (Polynomial.C 62 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 15)
    (fun ctx cb₀ s₀ l k hk => by
      rcases ctx with ⟨wRange, a, b⟩
      set N := (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat))
        ((wRange, a, b), (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l))
        omega
      have hlen_wR : wRange.length ≤ N := by
        have h1 := encList_length_ge encNat wRange
        have h2 : (encList encNat wRange).length ≤ N :=
          le_trans (left_le_encProd_length (encList encNat) _ (wRange, a, b))
            (left_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length (encProd encRawCB (encList encNat)) (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      have ha_le : (encList encNat a).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) (encList encNat) (a, b))
          (le_trans (right_le_encProd_length (encList encNat) _ (wRange, a, b))
            (left_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      have hb_le : (encList encNat b).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) (encList encNat) (a, b))
          (le_trans (right_le_encProd_length (encList encNat) _ (wRange, a, b))
            (left_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      set Wlen := 60 * N + 24
      have hWlen : Wlen = 60 * N + 24 := rfl
      have hstep' : ∀ (st : RawCB × List ℕ) (i : ℕ),
          (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
          (∀ j ≤ wRange.length * 28 + 2, (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          st.1.ExtLen (step ((wRange, a, b), st, i)).1 (wRange.length * 28 + 2) (2 * Wlen + 2) ∧
          (step ((wRange, a, b), st, i)).2.length = wRange.length ∧
          ∀ w ∈ (step ((wRange, a, b), st, i)).2, (encNat w).length ≤ Wlen := by
        intro st i hst hws
        obtain ⟨e1, wc0⟩ := rcbConst_extLen st.1 false (fun j hj => hws j (by omega))
        obtain ⟨e2, _, hm2⟩ := rcbConstVec_extLen _ wRange 0 (e1.fresh_shift (fun j hj => hws j (by omega)))
        have e12 := e1.trans e2
        have ha_mem : ∀ w ∈ a, (encNat w).length ≤ Wlen := fun w hw => by
          have := encA_le_encList encNat hw; omega
        have hsh : ∀ w ∈ wRange.map (fun idx => if i ≤ idx then a.getD (idx - i) 0 else (rcbConst st.1 false).2),
            (encNat w).length ≤ Wlen := by
          intro w hw'
          rcases List.mem_map.mp hw' with ⟨idx, _, rfl⟩
          split_ifs
          · exact encList_getD_le_of_mem ha_mem (by omega) (idx - i)
          · exact wc0
        obtain ⟨e3, _, hm3⟩ := rcbMuxVec_extLen _ wRange (b.getD i 0)
          (wRange.map (fun idx => if i ≤ idx then a.getD (idx - i) 0 else (rcbConst st.1 false).2))
          (rcbConstVec (rcbConst st.1 false).1 wRange 0).2
          (by have := encList_nat_getD_le b i; omega)
          (fun idx _ => encList_getD_le_of_mem hsh (by omega) idx)
          (fun idx _ => encList_getD_le_of_mem hm2 (by omega) idx)
          (e12.fresh_shift (fun j hj => hws j (by omega)))
        have e13 := e12.trans e3
        obtain ⟨e4, hl4, hm4⟩ := rcbAddVec_extLen _ wRange st.2 _
          (fun idx _ => encList_getD_le_of_mem hst (by omega) idx)
          (fun idx _ => encList_getD_le_of_mem hm3 (by omega) idx)
          (e13.fresh_shift (fun j hj => hws j (by omega)))
        exact ⟨(e13.trans e4).mono (by omega) le_rfl, hl4, hm4⟩
      have hgen : ∀ (xs : List ℕ) (st : RawCB × List ℕ),
          (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
          (∀ j ≤ xs.length * (wRange.length * 28 + 2), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          st.1.ExtLen (xs.foldl (fun s i => step ((wRange, a, b), s, i)) st).1
            (xs.length * (wRange.length * 28 + 2)) (2 * Wlen + 2) ∧
          (xs = [] ∨ (xs.foldl (fun s i => step ((wRange, a, b), s, i)) st).2.length = wRange.length) ∧
          ∀ w ∈ (xs.foldl (fun s i => step ((wRange, a, b), s, i)) st).2, (encNat w).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro st hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, Or.inl trivial, hm⟩
        | cons i t ih =>
          intro st hm hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * (wRange.length * 28 + 2) =
              (wRange.length * 28 + 2) + t.length * (wRange.length * 28 + 2) := by ring
          obtain ⟨e1, hl1, hm1⟩ := hstep' st i hm (fun j hj => hwl j (by omega))
          obtain ⟨e2, hl2, hm2⟩ := ih (step ((wRange, a, b), st, i)) hm1
            (e1.fresh_shift (fun j hj => hwl j (by omega)))
          refine ⟨by have := e1.trans e2; rwa [← hmul] at this, ?_, hm2⟩
          rcases hl2 with rfl | hl2
          · exact Or.inr hl1
          · exact Or.inr hl2
      have hs0_mem : ∀ w ∈ s₀, (encNat w).length ≤ Wlen := fun w hw => by
        have := encA_le_encList encNat hw; omega
      have hfresh : ∀ j ≤ (l.take k).length * (wRange.length * 28 + 2),
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := by
        intro j hj
        simp only [List.length_take] at hj
        have hj_le : j ≤ N * (N * 28 + 2) :=
          le_trans hj (Nat.mul_le_mul (by omega) (by omega))
        have hlog : natBitLen j ≤ 2 * N + 7 := by
          have h2N : N < 2 ^ N := Nat.lt_two_pow_self
          have h22 : N * (N * 28 + 2) < 2 ^ N * (2 ^ N * 32) := by
            by_cases hN : N = 0
            · rw [hN]; norm_num
            · nlinarith
          have hpow : 2 ^ N * (2 ^ N * 32) ≤ 2 ^ (2 * N + 6) := by
            have h1 : 2 ^ (2 * N + 6) = 2 ^ N * (2 ^ N * 64) := by
              rw [show 2 * N + 6 = N + (N + 6) by omega, pow_add, pow_add]; norm_num
            rw [h1]; nlinarith [Nat.one_le_two_pow (n := N)]
          exact natBitLen_le_of_lt_pow (by omega)
        have := cb_fresh_wire_le_log cb₀ j
        omega
      obtain ⟨e, hl, hm⟩ := hgen (l.take k) (cb₀, s₀) hs0_mem hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e ⊢
      have hgate : min k l.length * (wRange.length * 28 + 2) ≤ 28 * N * N + 2 * N := by
        have h1 : min k l.length * (wRange.length * 28 + 2) ≤ N * (N * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      refine ⟨e.mono hgate (by omega), ?_⟩
      rcases hl with hnil | hlen
      · rw [hnil]; simp only [List.foldl_nil]; nlinarith
      · have hbd := encList_length_le_of_bound encNat _ Wlen hm
        rw [hlen] at hbd
        have hmul : wRange.length * (Wlen + 1) ≤ N * (60 * N + 25) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
  let E0 := encProd (encProd encRawCB (encList encNat)) (encProd (encList encNat) (encList encNat))
  have hwR : PolyTM E0 (encList encNat) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hinit := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.const E0 encNat 0)) rcbConstVec_polyTM
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => ((p.1.2, p.2), (rcbConstVec p.1.1 p.1.2 0, p.1.2))) :=
    PolyTM.pair (PolyTM.pair hwR PolyTM.snd) (PolyTM.pair hinit hwR)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

lemma rcbConst_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (b : Bool) :
    ofCB (cb.mkConst b).cb' = (rcbConst (ofCB cb) b).1 := congrArg Prod.fst (rcbConst_ofCB cb b).symm
lemma rcbConst_ofCB_wire {n : ℕ} (cb : CircuitBuilder n) (b : Bool) :
    (cb.mkConst b).wire = (rcbConst (ofCB cb) b).2 := congrArg Prod.snd (rcbConst_ofCB cb b).symm
lemma rcbConstVec_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W v : ℕ) :
    ofCB (cb.mkConstVec W v).cb' = (rcbConstVec (ofCB cb) (List.range W) v).1 :=
  congrArg Prod.fst (rcbConstVec_ofCB cb W v).symm
lemma rcbConstVec_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W v : ℕ) :
    vecToList (cb.mkConstVec W v).wires = (rcbConstVec (ofCB cb) (List.range W) v).2 :=
  congrArg Prod.snd (rcbConstVec_ofCB cb W v).symm
lemma rcbMuxVec_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W c : ℕ) (hc) {sc} (hsc)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.mkMuxVec W c hc (sc := sc) hsc a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbMuxVec (ofCB cb) (List.range W) c (vecToList a) (vecToList b)).1 :=
  congrArg Prod.fst (rcbMuxVec_ofCB cb W c hc hsc a b ha hb hsa hsb).symm
lemma rcbMuxVec_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W c : ℕ) (hc) {sc} (hsc)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    vecToList (cb.mkMuxVec W c hc (sc := sc) hsc a b ha hb (sa := sa) (sb := sb) hsa hsb).wires =
      (rcbMuxVec (ofCB cb) (List.range W) c (vecToList a) (vecToList b)).2 :=
  congrArg Prod.snd (rcbMuxVec_ofCB cb W c hc hsc a b ha hb hsa hsb).symm
lemma rcbAddVec_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.mkAddVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbAddVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).1 :=
  congrArg Prod.fst (rcbAddVec_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbAddVec_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    vecToList (cb.mkAddVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).wires =
      (rcbAddVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).2 :=
  congrArg Prod.snd (rcbAddVec_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbEqVec_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.mkEqVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbEqVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).1 :=
  congrArg Prod.fst (rcbEqVec_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbEqVec_ofCB_wire {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    (cb.mkEqVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).wire =
      (rcbEqVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).2 :=
  congrArg Prod.snd (rcbEqVec_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbIntSub_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.sIntSub W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbIntSub (ofCB cb) (List.range W) (vecToList a) (vecToList b)).1 :=
  congrArg Prod.fst (rcbIntSub_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbIntSub_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    vecToList (cb.sIntSub W a b ha hb (sa := sa) (sb := sb) hsa hsb).wires =
      (rcbIntSub (ofCB cb) (List.range W) (vecToList a) (vecToList b)).2 :=
  congrArg Prod.snd (rcbIntSub_ofCB cb W a b ha hb hsa hsb).symm

lemma rcbMulVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.mkMulVec W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbMulVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) := by
  let stepF : RawCB × List ℕ → ℕ → RawCB × List ℕ := fun st k =>
    let c0 := rcbConst st.1 false
    let shifted := (List.range W).map (fun i => if k ≤ i then (vecToList a).getD (i - k) 0 else c0.2)
    let zvec := rcbConstVec c0.1 (List.range W) 0
    let gated := rcbMuxVec zvec.1 (List.range W) ((vecToList b).getD k 0) shifted zvec.2
    rcbAddVec gated.1 (List.range W) st.2 gated.2
  have hgen : ∀ (k : ℕ) (hk : k ≤ W),
      let r := (List.range k).foldl stepF (rcbConstVec (ofCB cb) (List.range W) 0)
      let g := CircuitBuilder.mkMulVec.go cb W a b ha hb hsa k hk
      r = (ofCB g.cb', vecToList g.wires) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, CircuitBuilder.mkMulVec.go]
      exact rcbConstVec_ofCB cb W 0
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      dsimp only [stepF]
      rw [CircuitBuilder.mkMulVec.go]
      set prev := CircuitBuilder.mkMulVec.go cb W a b ha hb hsa k (by omega)
      dsimp only
      symm
      rw [← rcbAddVec_ofCB, rcbMuxVec_ofCB_cb', rcbMuxVec_ofCB_wires,
          rcbConstVec_ofCB_cb', rcbConstVec_ofCB_wires, rcbConst_ofCB_cb', rcbConst_ofCB_wire]
      rw [vecToList_getD b ⟨k, hk⟩]
      have hsh : (vecToList fun i : Fin W =>
            if h : k ≤ i.1 then a ⟨i.1 - k, by omega⟩
            else (rcbConst (ofCB prev.cb') false).2) =
          (List.range W).map (fun i =>
            if k ≤ i then (vecToList a).getD (i - k) 0
            else (rcbConst (ofCB prev.cb') false).2) := by
        unfold vecToList
        rw [← finRange_map_val W, List.map_map]
        apply List.map_congr_left
        intro i _
        dsimp only [Function.comp_apply]
        split_ifs with h
        · exact (vecToList_getD a ⟨i.1 - k, by omega⟩).symm
        · rfl
      rw [hsh]
  unfold rcbMulVec CircuitBuilder.mkMulVec
  exact hgen W le_rfl

lemma rcbMulVec_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.mkMulVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbMulVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).1 :=
  congrArg Prod.fst (rcbMulVec_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbMulVec_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    vecToList (cb.mkMulVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).wires =
      (rcbMulVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).2 :=
  congrArg Prod.snd (rcbMulVec_ofCB cb W a b ha hb hsa hsb).symm
lemma rcbSIntMul_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.sIntMul W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbMulVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) :=
  rcbMulVec_ofCB cb W a b ha hb hsa hsb
lemma rcbSIntMul_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.sIntMul W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbMulVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).1 :=
  rcbMulVec_ofCB_cb' cb W a b ha hb hsa hsb
lemma rcbSIntMul_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    vecToList (cb.sIntMul W a b ha hb (sa := sa) (sb := sb) hsa hsb).wires =
      (rcbMulVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).2 :=
  rcbMulVec_ofCB_wires cb W a b ha hb hsa hsb
lemma rcbSIntAdd_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := cb.sIntAdd W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbAddVec (ofCB cb) (List.range W) (vecToList a) (vecToList b) = (ofCB r.cb', vecToList r.wires) :=
  rcbAddVec_ofCB cb W a b ha hb hsa hsb
lemma rcbSIntAdd_ofCB_cb' {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    ofCB (cb.sIntAdd W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb' =
      (rcbAddVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).1 :=
  rcbAddVec_ofCB_cb' cb W a b ha hb hsa hsb
lemma rcbSIntAdd_ofCB_wires {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    vecToList (cb.sIntAdd W a b ha hb (sa := sa) (sb := sb) hsa hsb).wires =
      (rcbAddVec (ofCB cb) (List.range W) (vecToList a) (vecToList b)).2 :=
  rcbAddVec_ofCB_wires cb W a b ha hb hsa hsb

/-- `rcbGaussMul` matching `sGaussMul`. -/
def rcbGaussMul (cb : RawCB) (wRange : List ℕ) (aRe aIm bRe bIm : List ℕ) :
    RawCB × List ℕ × List ℕ :=
  let m1 := rcbMulVec cb wRange aRe bRe
  let m2 := rcbMulVec m1.1 wRange aIm bIm
  let m3 := rcbMulVec m2.1 wRange aRe bIm
  let m4 := rcbMulVec m3.1 wRange aIm bRe
  let re := rcbIntSub m4.1 wRange m1.2 m2.2
  let im := rcbAddVec re.1 wRange m3.2 m4.2
  (im.1, re.2, im.2)

lemma rcbGaussMul_extLen (cb : RawCB) (wRange aRe aIm bRe bIm : List ℕ) {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (haRe : ∀ w ∈ aRe, (encNat w).length ≤ Wlen)
    (haIm : ∀ w ∈ aIm, (encNat w).length ≤ Wlen)
    (hbRe : ∀ w ∈ bRe, (encNat w).length ≤ Wlen)
    (hbIm : ∀ w ∈ bIm, (encNat w).length ≤ Wlen)
    (hw : ∀ j ≤ 4 * (wRange.length + wRange.length * (wRange.length * 28 + 2)) +
        (wRange.length * 42 + 2) + (wRange.length * 20 + 1),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbGaussMul cb wRange aRe aIm bRe bIm).1
      (4 * (wRange.length + wRange.length * (wRange.length * 28 + 2)) +
        (wRange.length * 42 + 2) + (wRange.length * 20 + 1)) (2 * Wlen + 2) ∧
    (rcbGaussMul cb wRange aRe aIm bRe bIm).2.1.length = wRange.length ∧
    (rcbGaussMul cb wRange aRe aIm bRe bIm).2.2.length = wRange.length ∧
    (∀ w ∈ (rcbGaussMul cb wRange aRe aIm bRe bIm).2.1, (encNat w).length ≤ Wlen) ∧
    (∀ w ∈ (rcbGaussMul cb wRange aRe aIm bRe bIm).2.2, (encNat w).length ≤ Wlen) := by
  have hbRe' : ∀ k ∈ wRange, (encNat (bRe.getD k 0)).length ≤ Wlen := fun k _ => encList_getD_le_of_mem hbRe h0 k
  have hbIm' : ∀ k ∈ wRange, (encNat (bIm.getD k 0)).length ≤ Wlen := fun k _ => encList_getD_le_of_mem hbIm h0 k
  obtain ⟨e1, _, hm1⟩ := rcbMulVec_extLen cb wRange aRe bRe h0 haRe hbRe' (fun j hj => hw j (by omega))
  obtain ⟨e2, _, hm2⟩ := rcbMulVec_extLen _ wRange aIm bIm h0 haIm hbIm' (e1.fresh_shift (fun j hj => hw j (by omega)))
  have e12 := e1.trans e2
  obtain ⟨e3, _, hm3⟩ := rcbMulVec_extLen _ wRange aRe bIm h0 haRe hbIm' (e12.fresh_shift (fun j hj => hw j (by omega)))
  have e13 := e12.trans e3
  obtain ⟨e4, _, hm4⟩ := rcbMulVec_extLen _ wRange aIm bRe h0 haIm hbRe' (e13.fresh_shift (fun j hj => hw j (by omega)))
  have e14 := e13.trans e4
  obtain ⟨e5, hl5, hm5⟩ := rcbIntSub_extLen _ wRange _ _ h0
    (fun i _ => encList_getD_le_of_mem hm1 h0 i)
    (fun i _ => encList_getD_le_of_mem hm2 h0 i)
    (e14.fresh_shift (fun j hj => hw j (by omega)))
  have e15 := e14.trans e5
  obtain ⟨e6, hl6, hm6⟩ := rcbAddVec_extLen _ wRange _ _
    (fun i _ => encList_getD_le_of_mem hm3 h0 i)
    (fun i _ => encList_getD_le_of_mem hm4 h0 i)
    (e15.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨(e15.trans e6).mono (by omega) le_rfl, hl5, hl6, hm5, hm6⟩

lemma rcbGaussMul_polyTM :
    PolyTM (encProd (encProd encRawCB (encList encNat))
        (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))))
      (encProd encRawCB (encProd (encList encNat) (encList encNat)))
      (fun p => rcbGaussMul p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let E := encProd (encProd encRawCB (encList encNat))
    (encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat)))
  have hwR : PolyTM E (encList encNat) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have haRe : PolyTM E (encList encNat) (fun p => p.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
  have haIm : PolyTM E (encList encNat) (fun p => p.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
  have hbRe : PolyTM E (encList encNat) (fun p => p.2.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)
  have hbIm : PolyTM E (encList encNat) (fun p => p.2.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)
  have hm1 := PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair haRe hbRe)) rcbMulVec_polyTM
  have hm2 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hm1) hwR) (PolyTM.pair haIm hbIm)) rcbMulVec_polyTM
  have hm3 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hm2) hwR) (PolyTM.pair haRe hbIm)) rcbMulVec_polyTM
  have hm4 := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hm3) hwR) (PolyTM.pair haIm hbRe)) rcbMulVec_polyTM
  have hre := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hm4) hwR)
    (PolyTM.pair (PolyTM.snd_of hm1) (PolyTM.snd_of hm2))) rcbIntSub_polyTM
  have him := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hre) hwR)
    (PolyTM.pair (PolyTM.snd_of hm3) (PolyTM.snd_of hm4))) rcbAddVec_polyTM
  exact PolyTM.pair (PolyTM.fst_of him) (PolyTM.pair (PolyTM.snd_of hre) (PolyTM.snd_of him))

lemma rcbGaussMul_ofCB {n : ℕ} (cb : CircuitBuilder n) (W : ℕ)
    (aRe aIm bRe bIm : Fin W → ℕ) (haRe haIm hbRe hbIm) {sa sb} (hsaRe hsaIm hsbRe hsbIm) :
    let r := PolyWit.sGaussMul cb W aRe aIm bRe bIm haRe haIm hbRe hbIm (sa := sa) (sb := sb) hsaRe hsaIm hsbRe hsbIm
    rcbGaussMul (ofCB cb) (List.range W) (vecToList aRe) (vecToList aIm) (vecToList bRe) (vecToList bIm) =
      (ofCB r.cb', vecToList r.reW, vecToList r.imW) := by
  intro r
  have h1 := rcbSIntMul_ofCB cb W aRe bRe haRe hbRe hsaRe hsbRe
  rcases eq1 : cb.sIntMul W aRe bRe haRe hbRe hsaRe hsbRe with ⟨cb1, w1, ext1, lt1, cor1, sz1⟩
  have h1' : rcbMulVec (ofCB cb) (List.range W) (vecToList aRe) (vecToList bRe) = (ofCB cb1, vecToList w1) := by
    simpa [eq1] using h1
  have h2 := rcbSIntMul_ofCB cb1 W aIm bIm
    (fun i => Nat.lt_of_lt_of_le (haIm i) ext1.1) (fun i => Nat.lt_of_lt_of_le (hbIm i) ext1.1)
    (sa := fun w => (sa w).im) (sb := fun w => (sb w).im)
    (fun w => by rw [CircuitBuilder.eval_vec_ext ext1 aIm haIm w, hsaIm w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext ext1 bIm hbIm w, hsbIm w])
  rcases eq2 : cb1.sIntMul W aIm bIm
    (fun i => Nat.lt_of_lt_of_le (haIm i) ext1.1) (fun i => Nat.lt_of_lt_of_le (hbIm i) ext1.1)
    (sa := fun w => (sa w).im) (sb := fun w => (sb w).im)
    (fun w => by rw [CircuitBuilder.eval_vec_ext ext1 aIm haIm w, hsaIm w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext ext1 bIm hbIm w, hsbIm w]) with ⟨cb2, w2, ext2, lt2, cor2, sz2⟩
  have h2' : rcbMulVec (ofCB cb1) (List.range W) (vecToList aIm) (vecToList bIm) = (ofCB cb2, vecToList w2) := by
    simpa [eq2] using h2
  have e12 := ext1.trans ext2
  have h3 := rcbSIntMul_ofCB cb2 W aRe bIm
    (fun i => Nat.lt_of_lt_of_le (haRe i) e12.1) (fun i => Nat.lt_of_lt_of_le (hbIm i) e12.1)
    (sa := fun w => (sa w).re) (sb := fun w => (sb w).im)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e12 aRe haRe w, hsaRe w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext e12 bIm hbIm w, hsbIm w])
  rcases eq3 : cb2.sIntMul W aRe bIm
    (fun i => Nat.lt_of_lt_of_le (haRe i) e12.1) (fun i => Nat.lt_of_lt_of_le (hbIm i) e12.1)
    (sa := fun w => (sa w).re) (sb := fun w => (sb w).im)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e12 aRe haRe w, hsaRe w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext e12 bIm hbIm w, hsbIm w]) with ⟨cb3, w3, ext3, lt3, cor3, sz3⟩
  have h3' : rcbMulVec (ofCB cb2) (List.range W) (vecToList aRe) (vecToList bIm) = (ofCB cb3, vecToList w3) := by
    simpa [eq3] using h3
  have e13 := e12.trans ext3
  have h4 := rcbSIntMul_ofCB cb3 W aIm bRe
    (fun i => Nat.lt_of_lt_of_le (haIm i) e13.1) (fun i => Nat.lt_of_lt_of_le (hbRe i) e13.1)
    (sa := fun w => (sa w).im) (sb := fun w => (sb w).re)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e13 aIm haIm w, hsaIm w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext e13 bRe hbRe w, hsbRe w])
  rcases eq4 : cb3.sIntMul W aIm bRe
    (fun i => Nat.lt_of_lt_of_le (haIm i) e13.1) (fun i => Nat.lt_of_lt_of_le (hbRe i) e13.1)
    (sa := fun w => (sa w).im) (sb := fun w => (sb w).re)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e13 aIm haIm w, hsaIm w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext e13 bRe hbRe w, hsbRe w]) with ⟨cb4, w4, ext4, lt4, cor4, sz4⟩
  have h4' : rcbMulVec (ofCB cb3) (List.range W) (vecToList aIm) (vecToList bRe) = (ofCB cb4, vecToList w4) := by
    simpa [eq4] using h4
  have e_m1 := ext2.trans (ext3.trans ext4)
  have e_m2 := ext3.trans ext4
  have h5 := rcbIntSub_ofCB cb4 W w1 w2
    (fun i => Nat.lt_of_lt_of_le (lt1 i) e_m1.1) (fun i => Nat.lt_of_lt_of_le (lt2 i) e_m2.1)
    (sa := fun w => (sa w).re * (sb w).re) (sb := fun w => (sa w).im * (sb w).im)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e_m1 w1 lt1 w, cor1 w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext e_m2 w2 lt2 w, cor2 w])
  rcases eq5 : cb4.sIntSub W w1 w2
    (fun i => Nat.lt_of_lt_of_le (lt1 i) e_m1.1) (fun i => Nat.lt_of_lt_of_le (lt2 i) e_m2.1)
    (sa := fun w => (sa w).re * (sb w).re) (sb := fun w => (sa w).im * (sb w).im)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e_m1 w1 lt1 w, cor1 w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext e_m2 w2 lt2 w, cor2 w]) with ⟨cb5, wRe, ext5, ltRe, corRe, sz5⟩
  have h5' : rcbIntSub (ofCB cb4) (List.range W) (vecToList w1) (vecToList w2) = (ofCB cb5, vecToList wRe) := by
    simpa [eq5] using h5
  have e_m3 := ext4.trans ext5
  have h6 := rcbSIntAdd_ofCB cb5 W w3 w4
    (fun i => Nat.lt_of_lt_of_le (lt3 i) e_m3.1) (fun i => Nat.lt_of_lt_of_le (lt4 i) ext5.1)
    (sa := fun w => (sa w).re * (sb w).im) (sb := fun w => (sa w).im * (sb w).re)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e_m3 w3 lt3 w, cor3 w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext ext5 w4 lt4 w, cor4 w])
  rcases eq6 : cb5.sIntAdd W w3 w4
    (fun i => Nat.lt_of_lt_of_le (lt3 i) e_m3.1) (fun i => Nat.lt_of_lt_of_le (lt4 i) ext5.1)
    (sa := fun w => (sa w).re * (sb w).im) (sb := fun w => (sa w).im * (sb w).re)
    (fun w => by rw [CircuitBuilder.eval_vec_ext e_m3 w3 lt3 w, cor3 w])
    (fun w => by rw [CircuitBuilder.eval_vec_ext ext5 w4 lt4 w, cor4 w]) with ⟨cb6, wIm, ext6, ltIm, corIm, sz6⟩
  have h6' : rcbAddVec (ofCB cb5) (List.range W) (vecToList w3) (vecToList w4) = (ofCB cb6, vecToList wIm) := by
    simpa [eq6] using h6
  have hr : r.cb' = cb6 ∧ r.reW = wRe ∧ r.imW = wIm := by
    dsimp only [r]; unfold PolyWit.sGaussMul
    rw [eq1]; dsimp only
    rw [eq2]; dsimp only
    rw [eq3]; dsimp only
    rw [eq4]; dsimp only
    rw [eq5]; dsimp only
    rw [eq6]; exact ⟨rfl, rfl, rfl⟩
  rw [hr.1, hr.2.1, hr.2.2]
  unfold rcbGaussMul
  rw [h1']; dsimp only
  rw [h2']; dsimp only
  rw [h3']; dsimp only
  rw [h4']; dsimp only
  rw [h5']; dsimp only
  rw [h6']

/-- Convert a 2D wire array `Fin N → Fin W → ℕ` into `List (List ℕ)`. -/
def vec2ToList {N W : ℕ} (f : Fin N → Fin W → ℕ) : List (List ℕ) :=
  (List.finRange N).map (fun k => vecToList (f k))

lemma vec2ToList_getD {N W : ℕ} (f : Fin N → Fin W → ℕ) (k : Fin N) :
    (vec2ToList f).getD k.1 [] = vecToList (f k) := by
  unfold vec2ToList
  rw [List.getD_eq_getElem _ _ (by simp [k.2])]
  simp only [List.getElem_map]
  have hk : (List.finRange N)[k.1]'(by simp [k.2]) = k := by ext; simp
  rw [hk]

lemma encList_list_getD_mem_le (vals : List (List ℕ)) (k : ℕ) {w : ℕ} (hw : w ∈ vals.getD k []) :
    (encNat w).length ≤ (encList (encList encNat) vals).length := by
  by_cases hk : k < vals.length
  · rw [List.getD_eq_getElem _ _ hk] at hw
    exact le_trans (encA_le_encList encNat hw) (encA_le_encList (encList encNat) (List.getElem_mem hk))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw; cases hw

/-- `rcbSelectVec` matching `CircuitBuilder.sSelectVec`. -/
def rcbSelectVec (cb : RawCB) (wRange wIdxRange nRange : List ℕ) (idx : List ℕ) (vals : List (List ℕ)) :
    RawCB × List ℕ :=
  nRange.foldl (fun (st : RawCB × List ℕ) k =>
    let ck := rcbConstVec st.1 wIdxRange k
    let eqk := rcbEqVec ck.1 wIdxRange idx ck.2
    rcbMuxVec eqk.1 wRange eqk.2 (vals.getD k []) st.2) (cb, vals.getD 0 [])

lemma rcbSelectVec_extLen (cb : RawCB) (wRange wIdxRange nRange idx : List ℕ) (vals : List (List ℕ))
    {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (hidx : ∀ i ∈ wIdxRange, (encNat (idx.getD i 0)).length ≤ Wlen)
    (hvals : ∀ k, ∀ w ∈ vals.getD k [], (encNat w).length ≤ Wlen)
    (hw : ∀ j ≤ nRange.length * (10 * wIdxRange.length + 7 * wRange.length + 1),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbSelectVec cb wRange wIdxRange nRange idx vals).1
      (nRange.length * (10 * wIdxRange.length + 7 * wRange.length + 1)) (2 * Wlen + 2) ∧
    ∀ w ∈ (rcbSelectVec cb wRange wIdxRange nRange idx vals).2, (encNat w).length ≤ Wlen := by
  let stepF : RawCB × List ℕ → ℕ → RawCB × List ℕ := fun st k =>
    let ck := rcbConstVec st.1 wIdxRange k
    let eqk := rcbEqVec ck.1 wIdxRange idx ck.2
    rcbMuxVec eqk.1 wRange eqk.2 (vals.getD k []) st.2
  have hgen : ∀ (l : List ℕ) (st : RawCB × List ℕ),
      (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
      (∀ j ≤ l.length * (10 * wIdxRange.length + 7 * wRange.length + 1),
        (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      st.1.ExtLen (l.foldl stepF st).1
        (l.length * (10 * wIdxRange.length + 7 * wRange.length + 1)) (2 * Wlen + 2) ∧
      ∀ w ∈ (l.foldl stepF st).2, (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro st hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hm⟩
    | cons k t ih =>
      intro st hm hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * (10 * wIdxRange.length + 7 * wRange.length + 1) =
          (10 * wIdxRange.length + 7 * wRange.length + 1) +
            t.length * (10 * wIdxRange.length + 7 * wRange.length + 1) := by ring
      obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen st.1 wIdxRange k (fun j hj => hwl j (by omega))
      obtain ⟨e2, weq⟩ := rcbEqVec_extLen _ wIdxRange idx _ hidx
        (fun i _ => encList_getD_le_of_mem hm1 h0 i) (e1.fresh_shift (fun j hj => hwl j (by omega)))
      have e12 := e1.trans e2
      obtain ⟨e3, _, hm3⟩ := rcbMuxVec_extLen _ wRange _ (vals.getD k []) st.2 weq
        (fun i _ => encList_getD_le_of_mem (hvals k) h0 i)
        (fun i _ => encList_getD_le_of_mem hm h0 i)
        (e12.fresh_shift (fun j hj => hwl j (by omega)))
      have e13 : st.1.ExtLen (stepF st k).1 (10 * wIdxRange.length + 7 * wRange.length + 1) (2 * Wlen + 2) :=
        (e12.trans e3).mono (by omega) le_rfl
      obtain ⟨ef, hmf⟩ := ih (stepF st k) hm3 (e13.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e13.trans ef; rwa [← hmul] at this, hmf⟩
  exact hgen nRange (cb, vals.getD 0 []) (hvals 0) hw

lemma rcbSelectVec_polyTM :
    PolyTM (encProd (encProd encRawCB (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))
        (encProd (encList encNat) (encList (encList encNat))))
      (encProd encRawCB (encList encNat))
      (fun p => rcbSelectVec p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  let Ctx := (List ℕ × List ℕ) × (List ℕ × List (List ℕ))
  let eCtx : Ctx → List Bool :=
    encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList (encList encNat)))
  let E := encProd eCtx (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : Ctx × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    let ck := rcbConstVec t.2.1.1 t.1.1.2 t.2.2
    let eqk := rcbEqVec ck.1 t.1.1.2 t.1.2.1 ck.2
    rcbMuxVec eqk.1 t.1.1.1 eqk.2 (t.1.2.2.getD t.2.2 []) t.2.1.2
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have hwR : PolyTM E (encList encNat) (fun t => t.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
    have hwIR : PolyTM E (encList encNat) (fun t => t.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
    have hidx : PolyTM E (encList encNat) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hvals : PolyTM E (encList (encList encNat)) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hck := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwIR) hk) rcbConstVec_polyTM
    have heqk := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hck) hwIR)
      (PolyTM.pair hidx (PolyTM.snd_of hck))) rcbEqVec_polyTM
    have hvk := PolyTM.comp₂ hvals hk (PolyTM.listGetD (splitEncList splitEncNat) [])
    exact PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of heqk) hwR)
      (PolyTM.pair (PolyTM.snd_of heqk) (PolyTM.pair hvk hacc))) rcbMuxVec_polyTM
  have hfold := rcbFoldl_polyTM splitEncNat hstep
    (Polynomial.C 17 * Polynomial.X * Polynomial.X + Polynomial.X)
    (Polynomial.C 60 * Polynomial.X + Polynomial.C 52)
    (Polynomial.C 32 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 15)
    (fun ctx cb₀ s₀ l k hk => by
      rcases ctx with ⟨⟨wRange, wIdxRange⟩, ⟨idx, vals⟩⟩
      set N := (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat))
        (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l))
        omega
      have hlen_wR : wRange.length ≤ N := by
        have h1 := encList_length_ge encNat wRange
        have h2 : (encList encNat wRange).length ≤ N :=
          le_trans (left_le_encProd_length (encList encNat) (encList encNat) (wRange, wIdxRange))
            (le_trans (left_le_encProd_length _ _ ((wRange, wIdxRange), (idx, vals)))
              (left_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)))
        omega
      have hlen_wIR : wIdxRange.length ≤ N := by
        have h1 := encList_length_ge encNat wIdxRange
        have h2 : (encList encNat wIdxRange).length ≤ N :=
          le_trans (right_le_encProd_length (encList encNat) (encList encNat) (wRange, wIdxRange))
            (le_trans (left_le_encProd_length _ _ ((wRange, wIdxRange), (idx, vals)))
              (left_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)))
      have hidx_le : (encList encNat idx).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) _ (idx, vals))
          (le_trans (right_le_encProd_length _ _ ((wRange, wIdxRange), (idx, vals)))
            (left_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)))
      have hvals_le : (encList (encList encNat) vals).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) _ (idx, vals))
          (le_trans (right_le_encProd_length _ _ ((wRange, wIdxRange), (idx, vals)))
            (left_le_encProd_length eCtx _ (((wRange, wIdxRange), (idx, vals)), (cb₀, s₀), l)))
      set Wlen := 30 * N + 24
      have hWlen : Wlen = 30 * N + 24 := rfl
      have hgen : ∀ (xs : List ℕ) (st : RawCB × List ℕ),
          (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
          (∀ j ≤ xs.length * (10 * wIdxRange.length + 7 * wRange.length + 1),
            (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          st.1.ExtLen (xs.foldl (fun s i => step (((wRange, wIdxRange), (idx, vals)), s, i)) st).1
            (xs.length * (10 * wIdxRange.length + 7 * wRange.length + 1)) (2 * Wlen + 2) ∧
          (xs = [] ∨ (xs.foldl (fun s i => step (((wRange, wIdxRange), (idx, vals)), s, i)) st).2.length = wRange.length) ∧
          ∀ w ∈ (xs.foldl (fun s i => step (((wRange, wIdxRange), (idx, vals)), s, i)) st).2, (encNat w).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro st hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, Or.inl trivial, hm⟩
        | cons i t ih =>
          intro st hm hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * (10 * wIdxRange.length + 7 * wRange.length + 1) =
              (10 * wIdxRange.length + 7 * wRange.length + 1) +
                t.length * (10 * wIdxRange.length + 7 * wRange.length + 1) := by ring
          obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen st.1 wIdxRange i (fun j hj => hwl j (by omega))
          obtain ⟨e2, weq⟩ := rcbEqVec_extLen _ wIdxRange idx _
            (fun idx' _ => by have := encList_nat_getD_le idx idx'; omega)
            (fun idx' _ => encList_getD_le_of_mem hm1 (by omega) idx') (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have e12 := e1.trans e2
          obtain ⟨e3, hl3, hm3⟩ := rcbMuxVec_extLen _ wRange _ (vals.getD i []) st.2 weq
            (fun idx' _ => encList_getD_le_of_mem (fun w hw => by have := encList_list_getD_mem_le vals i hw; omega) (by omega) idx')
            (fun idx' _ => encList_getD_le_of_mem hm (by omega) idx')
            (e12.fresh_shift (fun j hj => hwl j (by omega)))
          have e13 : st.1.ExtLen (step (((wRange, wIdxRange), (idx, vals)), st, i)).1
              (10 * wIdxRange.length + 7 * wRange.length + 1) (2 * Wlen + 2) :=
            (e12.trans e3).mono (by omega) le_rfl
          obtain ⟨ef, hlf, hmf⟩ := ih (step (((wRange, wIdxRange), (idx, vals)), st, i)) hm3
            (e13.fresh_shift (fun j hj => hwl j (by omega)))
          refine ⟨by have := e13.trans ef; rwa [← hmul] at this, ?_, hmf⟩
          rcases hlf with rfl | hlf; exact Or.inr hl3; exact Or.inr hlf
      have hfresh : ∀ j ≤ (l.take k).length * (10 * wIdxRange.length + 7 * wRange.length + 1),
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := by
        intro j hj
        simp only [List.length_take] at hj
        have hj_le : j ≤ N * (17 * N + 1) := le_trans hj (Nat.mul_le_mul (by omega) (by omega))
        have hlog : natBitLen j ≤ 2 * N + 7 := by
          have h2N : N < 2 ^ N := Nat.lt_two_pow_self
          have h22 : N * (17 * N + 1) < 2 ^ N * (2 ^ N * 32) := by
            by_cases hN : N = 0
            · rw [hN]; norm_num
            · nlinarith
          have hpow : 2 ^ N * (2 ^ N * 32) ≤ 2 ^ (2 * N + 6) := by
            have h1 : 2 ^ (2 * N + 6) = 2 ^ N * (2 ^ N * 64) := by
              rw [show 2 * N + 6 = N + (N + 6) by omega, pow_add, pow_add]; norm_num
            rw [h1]; nlinarith [Nat.one_le_two_pow (n := N)]
          exact natBitLen_le_of_lt_pow (by omega)
        have := cb_fresh_wire_le_log cb₀ j
        omega
      obtain ⟨e, hl, hm⟩ := hgen (l.take k) (cb₀, s₀)
        (fun w hw => by dsimp only at hw; have := encA_le_encList encNat hw; omega) hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e ⊢
      have hgate : min k l.length * (10 * wIdxRange.length + 7 * wRange.length + 1) ≤ 17 * N * N + N := by
        have h1 : min k l.length * (10 * wIdxRange.length + 7 * wRange.length + 1) ≤ N * (17 * N + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      refine ⟨e.mono hgate (by omega), ?_⟩
      rcases hl with hnil | hlen
      · rw [hnil]; simp only [List.foldl_nil]; nlinarith
      · have hbd := encList_length_le_of_bound encNat _ Wlen hm
        rw [hlen] at hbd
        have hmul : wRange.length * (Wlen + 1) ≤ N * (30 * N + 25) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
  let E0 := encProd (encProd encRawCB (encProd (encList encNat) (encProd (encList encNat) (encList encNat))))
    (encProd (encList encNat) (encList (encList encNat)))
  have hcb : PolyTM E0 encRawCB (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hwR : PolyTM E0 (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hwIR : PolyTM E0 (encList encNat) (fun p => p.1.2.2.1) := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hnR : PolyTM E0 (encList encNat) (fun p => p.1.2.2.2) := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))
  have hv0 := PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) (PolyTM.const E0 encNat 0)
    (PolyTM.listGetD (splitEncList splitEncNat) [])
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => (((p.1.2.1, p.1.2.2.1), p.2), ((p.1.1, p.2.2.getD 0 []), p.1.2.2.2))) :=
    PolyTM.pair (PolyTM.pair (PolyTM.pair hwR hwIR) PolyTM.snd) (PolyTM.pair (PolyTM.pair hcb hv0) hnR)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

lemma rcbSelectVec_ofCB {n : ℕ} (cb : CircuitBuilder n) (W wIdx N : ℕ) (hN : 1 ≤ N)
    (idx : Fin wIdx → ℕ) (hidx) {sidx} (hsidx) (hNlt : N ≤ 2 ^ wIdx)
    (vals : Fin N → Fin W → ℕ) (hvals) {svals} (hsvals) :
    let r := cb.sSelectVec W wIdx N hN idx hidx (sidx := sidx) hsidx hNlt vals hvals (svals := svals) hsvals
    rcbSelectVec (ofCB cb) (List.range W) (List.range wIdx) (List.range N) (vecToList idx) (vec2ToList vals) =
      (ofCB r.cb', vecToList r.wires) := by
  let stepF : RawCB × List ℕ → ℕ → RawCB × List ℕ := fun st k =>
    let ck := rcbConstVec st.1 (List.range wIdx) k
    let eqk := rcbEqVec ck.1 (List.range wIdx) (vecToList idx) ck.2
    rcbMuxVec eqk.1 (List.range W) eqk.2 ((vec2ToList vals).getD k []) st.2
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let r := (List.range k).foldl stepF (ofCB cb, (vec2ToList vals).getD 0 [])
      let g := CircuitBuilder.sSelectVec.go cb W wIdx N hN idx hidx hsidx hNlt vals hvals hsvals k hk
      r = (ofCB g.cb', vecToList g.wires) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, CircuitBuilder.sSelectVec.go]
      exact congrArg (ofCB cb, ·) (vec2ToList_getD vals ⟨0, hN⟩)
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      dsimp only [stepF]
      rw [CircuitBuilder.sSelectVec.go]
      set prev := CircuitBuilder.sSelectVec.go cb W wIdx N hN idx hidx hsidx hNlt vals hvals hsvals k (by omega)
      dsimp only
      symm
      unfold CircuitBuilder.sMuxVec CircuitBuilder.sEqVec CircuitBuilder.sConstVec
      dsimp only
      rw [← rcbMuxVec_ofCB, rcbEqVec_ofCB_cb', rcbEqVec_ofCB_wire,
          rcbConstVec_ofCB_cb', rcbConstVec_ofCB_wires, vec2ToList_getD vals ⟨k, hk⟩]
  unfold rcbSelectVec CircuitBuilder.sSelectVec
  exact hgen N le_rfl

/-- `rcbSelectWire` matching `CircuitBuilder.sSelectWire`. -/
def rcbSelectWire (cb : RawCB) (wIdxRange nRange : List ℕ) (idx : List ℕ) (vals : List ℕ) :
    RawCB × ℕ :=
  nRange.foldl (fun (st : RawCB × ℕ) k =>
    let ck := rcbConstVec st.1 wIdxRange k
    let eqk := rcbEqVec ck.1 wIdxRange idx ck.2
    rcbMux eqk.1 eqk.2 (vals.getD k 0) st.2) (cb, vals.getD 0 0)

lemma rcbSelectWire_extLen (cb : RawCB) (wIdxRange nRange idx vals : List ℕ)
    {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (hidx : ∀ i ∈ wIdxRange, (encNat (idx.getD i 0)).length ≤ Wlen)
    (hvals : ∀ k, (encNat (vals.getD k 0)).length ≤ Wlen)
    (hw : ∀ j ≤ nRange.length * (10 * wIdxRange.length + 8),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbSelectWire cb wIdxRange nRange idx vals).1
      (nRange.length * (10 * wIdxRange.length + 8)) (2 * Wlen + 2) ∧
    (encNat (rcbSelectWire cb wIdxRange nRange idx vals).2).length ≤ Wlen := by
  let stepF : RawCB × ℕ → ℕ → RawCB × ℕ := fun st k =>
    let ck := rcbConstVec st.1 wIdxRange k
    let eqk := rcbEqVec ck.1 wIdxRange idx ck.2
    rcbMux eqk.1 eqk.2 (vals.getD k 0) st.2
  have hgen : ∀ (l : List ℕ) (st : RawCB × ℕ),
      (encNat st.2).length ≤ Wlen →
      (∀ j ≤ l.length * (10 * wIdxRange.length + 8),
        (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      st.1.ExtLen (l.foldl stepF st).1
        (l.length * (10 * wIdxRange.length + 8)) (2 * Wlen + 2) ∧
      (encNat (l.foldl stepF st).2).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro st hw0 _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hw0⟩
    | cons k t ih =>
      intro st hw0 hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * (10 * wIdxRange.length + 8) =
          (10 * wIdxRange.length + 8) + t.length * (10 * wIdxRange.length + 8) := by ring
      obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen st.1 wIdxRange k (fun j hj => hwl j (by omega))
      obtain ⟨e2, weq⟩ := rcbEqVec_extLen _ wIdxRange idx _ hidx
        (fun i _ => encList_getD_le_of_mem hm1 h0 i) (e1.fresh_shift (fun j hj => hwl j (by omega)))
      have e12 := e1.trans e2
      obtain ⟨e3, w3⟩ := rcbMux_extLen _ _ (vals.getD k 0) st.2 weq (hvals k) hw0
        (e12.fresh_shift (fun j hj => hwl j (by omega)))
      have e13 : st.1.ExtLen (stepF st k).1 (10 * wIdxRange.length + 8) (2 * Wlen + 2) :=
        (e12.trans e3).mono (by omega) le_rfl
      obtain ⟨ef, wf⟩ := ih (stepF st k) w3 (e13.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e13.trans ef; rwa [← hmul] at this, wf⟩
  exact hgen nRange (cb, vals.getD 0 0) (hvals 0) hw

lemma rcbSelectWire_polyTM :
    PolyTM (encProd (encProd encRawCB (encProd (encList encNat) (encList encNat)))
        (encProd (encList encNat) (encList encNat)))
      (encProd encRawCB encNat)
      (fun p => rcbSelectWire p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let Ctx := List ℕ × (List ℕ × List ℕ)
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encProd (encList encNat) (encList encNat))
  let E := encProd eCtx (encProd (encProd encRawCB encNat) encNat)
  let step : Ctx × (RawCB × ℕ) × ℕ → RawCB × ℕ := fun t =>
    let ck := rcbConstVec t.2.1.1 t.1.1 t.2.2
    let eqk := rcbEqVec ck.1 t.1.1 t.1.2.1 ck.2
    rcbMux eqk.1 eqk.2 (t.1.2.2.getD t.2.2 0) t.2.1.2
  have hstep : PolyTM E (encProd encRawCB encNat) step := by
    have hwIR : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hidx : PolyTM E (encList encNat) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hvals : PolyTM E (encList encNat) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E encNat (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hck := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwIR) hk) rcbConstVec_polyTM
    have heqk := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hck) hwIR)
      (PolyTM.pair hidx (PolyTM.snd_of hck))) rcbEqVec_polyTM
    have hvk := PolyTM.comp₂ hvals hk (PolyTM.listGetD splitEncNat 0)
    exact PolyTM.comp₂ (PolyTM.fst_of heqk) (PolyTM.pair (PolyTM.snd_of heqk) (PolyTM.pair hvk hacc)) rcbMux_polyTM
  have hfold := rcbFoldl_polyTM splitEncNat hstep
    (Polynomial.C 10 * Polynomial.X * Polynomial.X + Polynomial.C 8 * Polynomial.X)
    (Polynomial.C 60 * Polynomial.X + Polynomial.C 52)
    (Polynomial.C 30 * Polynomial.X + Polynomial.C 24)
    (fun ctx cb₀ s₀ l k hk => by
      rcases ctx with ⟨wIdxRange, idx, vals⟩
      set N := (encProd eCtx (encProd (encProd encRawCB encNat) (encList encNat))
        ((wIdxRange, idx, vals), (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wIdxRange, idx, vals), (cb₀, s₀), l))
        omega
      have hlen_wIR : wIdxRange.length ≤ N := by
        have h1 := encList_length_ge encNat wIdxRange
        have h2 : (encList encNat wIdxRange).length ≤ N :=
          le_trans (left_le_encProd_length (encList encNat) _ (wIdxRange, idx, vals))
            (left_le_encProd_length eCtx _ ((wIdxRange, idx, vals), (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB encNat (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wIdxRange, idx, vals), (cb₀, s₀), l)))
      have hs0 : (encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB encNat (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wIdxRange, idx, vals), (cb₀, s₀), l)))
      have hidx_le : (encList encNat idx).length ≤ N :=
        le_trans (left_le_encProd_length (encList encNat) _ (idx, vals))
          (le_trans (right_le_encProd_length (encList encNat) _ (wIdxRange, idx, vals))
            (left_le_encProd_length eCtx _ ((wIdxRange, idx, vals), (cb₀, s₀), l)))
      have hvals_le : (encList encNat vals).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) _ (idx, vals))
          (le_trans (right_le_encProd_length (encList encNat) _ (wIdxRange, idx, vals))
            (left_le_encProd_length eCtx _ ((wIdxRange, idx, vals), (cb₀, s₀), l)))
      set Wlen := 30 * N + 24
      have hWlen : Wlen = 30 * N + 24 := rfl
      have hgen : ∀ (xs : List ℕ) (st : RawCB × ℕ),
          (encNat st.2).length ≤ Wlen →
          (∀ j ≤ xs.length * (10 * wIdxRange.length + 8), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          st.1.ExtLen (xs.foldl (fun s i => step ((wIdxRange, idx, vals), s, i)) st).1
            (xs.length * (10 * wIdxRange.length + 8)) (2 * Wlen + 2) ∧
          (encNat (xs.foldl (fun s i => step ((wIdxRange, idx, vals), s, i)) st).2).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro st hw0 _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hw0⟩
        | cons i t ih =>
          intro st hw0 hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * (10 * wIdxRange.length + 8) =
              (10 * wIdxRange.length + 8) + t.length * (10 * wIdxRange.length + 8) := by ring
          obtain ⟨e1, _, hm1⟩ := rcbConstVec_extLen st.1 wIdxRange i (fun j hj => hwl j (by omega))
          obtain ⟨e2, weq⟩ := rcbEqVec_extLen _ wIdxRange idx _
            (fun idx' _ => by have := encList_nat_getD_le idx idx'; omega)
            (fun idx' _ => encList_getD_le_of_mem hm1 (by omega) idx') (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have e12 := e1.trans e2
          obtain ⟨e3, w3⟩ := rcbMux_extLen _ _ (vals.getD i 0) st.2 weq
            (by have := encList_nat_getD_le vals i; omega) hw0 (e12.fresh_shift (fun j hj => hwl j (by omega)))
          have e13 : st.1.ExtLen (step ((wIdxRange, idx, vals), st, i)).1 (10 * wIdxRange.length + 8) (2 * Wlen + 2) :=
            (e12.trans e3).mono (by omega) le_rfl
          obtain ⟨ef, wf⟩ := ih (step ((wIdxRange, idx, vals), st, i)) w3 (e13.fresh_shift (fun j hj => hwl j (by omega)))
          exact ⟨by have := e13.trans ef; rwa [← hmul] at this, wf⟩
      have hfresh : ∀ j ≤ (l.take k).length * (10 * wIdxRange.length + 8),
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := by
        intro j hj
        simp only [List.length_take] at hj
        have hj_le : j ≤ N * (10 * N + 8) := le_trans hj (Nat.mul_le_mul (by omega) (by omega))
        have hlog : natBitLen j ≤ 2 * N + 7 := by
          have h2N : N < 2 ^ N := Nat.lt_two_pow_self
          have h22 : N * (10 * N + 8) < 2 ^ N * (2 ^ N * 32) := by
            by_cases hN : N = 0
            · rw [hN]; norm_num
            · nlinarith
          have hpow : 2 ^ N * (2 ^ N * 32) ≤ 2 ^ (2 * N + 6) := by
            have h1 : 2 ^ (2 * N + 6) = 2 ^ N * (2 ^ N * 64) := by
              rw [show 2 * N + 6 = N + (N + 6) by omega, pow_add, pow_add]; norm_num
            rw [h1]; nlinarith [Nat.one_le_two_pow (n := N)]
          exact natBitLen_le_of_lt_pow (by omega)
        have := cb_fresh_wire_le_log cb₀ j
        omega
      obtain ⟨e, wf⟩ := hgen (l.take k) (cb₀, s₀) (by dsimp only; omega) hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e wf ⊢
      have hgate : min k l.length * (10 * wIdxRange.length + 8) ≤ 10 * N * N + 8 * N := by
        have h1 : min k l.length * (10 * wIdxRange.length + 8) ≤ N * (10 * N + 8) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact ⟨e.mono hgate (by omega), by omega⟩)
  let E0 := encProd (encProd encRawCB (encProd (encList encNat) (encList encNat)))
    (encProd (encList encNat) (encList encNat))
  have hcb : PolyTM E0 encRawCB (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hwIR : PolyTM E0 (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hnR : PolyTM E0 (encList encNat) (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hv0 := PolyTM.comp₂ (PolyTM.snd_of PolyTM.snd) (PolyTM.const E0 encNat 0) (PolyTM.listGetD splitEncNat 0)
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB encNat) (encList encNat)))
      (fun p => ((p.1.2.1, p.2), ((p.1.1, p.2.2.getD 0 0), p.1.2.2))) :=
    PolyTM.pair (PolyTM.pair hwIR PolyTM.snd) (PolyTM.pair (PolyTM.pair hcb hv0) hnR)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

lemma rcbSelectWire_ofCB {n : ℕ} (cb : CircuitBuilder n) (wIdx N : ℕ) (hN : 1 ≤ N)
    (idx : Fin wIdx → ℕ) (hidx) {sidx} (hsidx) (hNlt : N ≤ 2 ^ wIdx)
    (vals : Fin N → ℕ) (hvals) {svals} (hsvals) :
    let r := cb.sSelectWire wIdx N hN idx hidx (sidx := sidx) hsidx hNlt vals hvals (svals := svals) hsvals
    rcbSelectWire (ofCB cb) (List.range wIdx) (List.range N) (vecToList idx) (vecToList vals) =
      (ofCB r.cb', r.wire) := by
  let stepF : RawCB × ℕ → ℕ → RawCB × ℕ := fun st k =>
    let ck := rcbConstVec st.1 (List.range wIdx) k
    let eqk := rcbEqVec ck.1 (List.range wIdx) (vecToList idx) ck.2
    rcbMux eqk.1 eqk.2 ((vecToList vals).getD k 0) st.2
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let r := (List.range k).foldl stepF (ofCB cb, (vecToList vals).getD 0 0)
      let g := CircuitBuilder.sSelectWire.go cb wIdx N hN idx hidx hsidx hNlt vals hvals hsvals k hk
      r = (ofCB g.cb', g.wire) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, CircuitBuilder.sSelectWire.go]
      exact congrArg (ofCB cb, ·) (vecToList_getD vals ⟨0, hN⟩)
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      dsimp only [stepF]
      rw [CircuitBuilder.sSelectWire.go]
      set prev := CircuitBuilder.sSelectWire.go cb wIdx N hN idx hidx hsidx hNlt vals hvals hsvals k (by omega)
      dsimp only
      symm
      unfold CircuitBuilder.sMux CircuitBuilder.sEqVec CircuitBuilder.sConstVec
      dsimp only
      rw [← rcbMux_ofCB, rcbEqVec_ofCB_cb', rcbEqVec_ofCB_wire,
          rcbConstVec_ofCB_cb', rcbConstVec_ofCB_wires, vecToList_getD vals ⟨k, hk⟩]
  unfold rcbSelectWire CircuitBuilder.sSelectWire
  exact hgen N le_rfl

/-- `rcbIntSum` matching `CircuitBuilder.sIntSum`. -/
def rcbIntSum (cb : RawCB) (wRange nRange : List ℕ) (vals : List (List ℕ)) : RawCB × List ℕ :=
  let init := rcbIntConst cb wRange 0
  nRange.foldl (fun (st : RawCB × List ℕ) k => rcbAddVec st.1 wRange st.2 (vals.getD k [])) init

lemma rcbIntSum_extLen (cb : RawCB) (wRange nRange : List ℕ) (vals : List (List ℕ))
    {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (hvals : ∀ k, ∀ w ∈ vals.getD k [], (encNat w).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length + nRange.length * (wRange.length * 20 + 1),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIntSum cb wRange nRange vals).1
      (wRange.length + nRange.length * (wRange.length * 20 + 1)) (2 * Wlen + 2) ∧
    (rcbIntSum cb wRange nRange vals).2.length = wRange.length ∧
    ∀ w ∈ (rcbIntSum cb wRange nRange vals).2, (encNat w).length ≤ Wlen := by
  have hgen : ∀ (l : List ℕ) (st : RawCB × List ℕ),
      st.2.length = wRange.length →
      (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
      (∀ j ≤ l.length * (wRange.length * 20 + 1), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      st.1.ExtLen (l.foldl (fun (s : RawCB × List ℕ) k => rcbAddVec s.1 wRange s.2 (vals.getD k [])) st).1
        (l.length * (wRange.length * 20 + 1)) (2 * Wlen + 2) ∧
      (l.foldl (fun (s : RawCB × List ℕ) k => rcbAddVec s.1 wRange s.2 (vals.getD k [])) st).2.length = wRange.length ∧
      ∀ w ∈ (l.foldl (fun (s : RawCB × List ℕ) k => rcbAddVec s.1 wRange s.2 (vals.getD k [])) st).2,
        (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro st hl hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hl, hm⟩
    | cons k t ih =>
      intro st hl hm hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * (wRange.length * 20 + 1) =
          (wRange.length * 20 + 1) + t.length * (wRange.length * 20 + 1) := by ring
      obtain ⟨e1, hl1, hm1⟩ := rcbAddVec_extLen st.1 wRange st.2 (vals.getD k [])
        (fun i _ => encList_getD_le_of_mem hm h0 i)
        (fun i _ => encList_getD_le_of_mem (hvals k) h0 i)
        (fun j hj => hwl j (by omega))
      obtain ⟨e2, hl2, hm2⟩ := ih _ hl1 hm1 (e1.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, hl2, hm2⟩
  obtain ⟨e0, hl0, hm0⟩ := rcbIntConst_extLen cb wRange 0 (fun j hj => hw j (by omega))
  obtain ⟨ef, hlf, hmf⟩ := hgen nRange (rcbIntConst cb wRange 0) hl0 hm0 (e0.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨e0.trans ef, hlf, hmf⟩

lemma rcbIntSum_polyTM :
    PolyTM (encProd (encProd encRawCB (encProd (encList encNat) (encList encNat))) (encList (encList encNat)))
      (encProd encRawCB (encList encNat))
      (fun p => rcbIntSum p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let Ctx := List ℕ × List (List ℕ)
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encList (encList encNat))
  let E := encProd eCtx (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : Ctx × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    rcbAddVec t.2.1.1 t.1.1 t.2.1.2 (t.1.2.getD t.2.2 [])
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have hwR : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hvals : PolyTM E (encList (encList encNat)) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hvk := PolyTM.comp₂ hvals hk (PolyTM.listGetD (splitEncList splitEncNat) [])
    exact PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwR) (PolyTM.pair hacc hvk)) rcbAddVec_polyTM
  have hfold := rcbFoldl_polyTM splitEncNat hstep
    (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.X)
    (Polynomial.C 60 * Polynomial.X + Polynomial.C 52)
    (Polynomial.C 32 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 15)
    (fun ctx cb₀ s₀ l k hk => by
      rcases ctx with ⟨wRange, vals⟩
      set N := (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat))
        ((wRange, vals), (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l))
        omega
      have hlen_wR : wRange.length ≤ N := by
        have h1 := encList_length_ge encNat wRange
        have h2 : (encList encNat wRange).length ≤ N :=
          le_trans (left_le_encProd_length (encList encNat) _ (wRange, vals))
            (left_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l)))
      have hvals_le : (encList (encList encNat) vals).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) _ (wRange, vals))
          (left_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l))
      set Wlen := 30 * N + 24
      have hWlen : Wlen = 30 * N + 24 := rfl
      have hgen : ∀ (xs : List ℕ) (st : RawCB × List ℕ),
          (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
          (∀ j ≤ xs.length * (wRange.length * 20 + 1), (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          st.1.ExtLen (xs.foldl (fun s i => step ((wRange, vals), s, i)) st).1
            (xs.length * (wRange.length * 20 + 1)) (2 * Wlen + 2) ∧
          (xs = [] ∨ (xs.foldl (fun s i => step ((wRange, vals), s, i)) st).2.length = wRange.length) ∧
          ∀ w ∈ (xs.foldl (fun s i => step ((wRange, vals), s, i)) st).2, (encNat w).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro st hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, Or.inl trivial, hm⟩
        | cons i t ih =>
          intro st hm hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * (wRange.length * 20 + 1) =
              (wRange.length * 20 + 1) + t.length * (wRange.length * 20 + 1) := by ring
          obtain ⟨e1, hl1, hm1⟩ := rcbAddVec_extLen st.1 wRange st.2 (vals.getD i [])
            (fun idx' _ => encList_getD_le_of_mem hm (by omega) idx')
            (fun idx' _ => encList_getD_le_of_mem (fun w hw => by have := encList_list_getD_mem_le vals i hw; omega) (by omega) idx')
            (fun j hj => hwl j (by omega))
          obtain ⟨ef, hlf, hmf⟩ := ih (step ((wRange, vals), st, i)) hm1 (e1.fresh_shift (fun j hj => hwl j (by omega)))
          refine ⟨by have := e1.trans ef; rwa [← hmul] at this, ?_, hmf⟩
          rcases hlf with rfl | hlf; exact Or.inr hl1; exact Or.inr hlf
      have hfresh : ∀ j ≤ (l.take k).length * (wRange.length * 20 + 1),
          (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := by
        intro j hj
        simp only [List.length_take] at hj
        have hj_le : j ≤ N * (20 * N + 1) := le_trans hj (Nat.mul_le_mul (by omega) (by omega))
        have hlog : natBitLen j ≤ 2 * N + 7 := by
          have h2N : N < 2 ^ N := Nat.lt_two_pow_self
          have h22 : N * (20 * N + 1) < 2 ^ N * (2 ^ N * 32) := by
            by_cases hN : N = 0
            · rw [hN]; norm_num
            · nlinarith
          have hpow : 2 ^ N * (2 ^ N * 32) ≤ 2 ^ (2 * N + 6) := by
            have h1 : 2 ^ (2 * N + 6) = 2 ^ N * (2 ^ N * 64) := by
              rw [show 2 * N + 6 = N + (N + 6) by omega, pow_add, pow_add]; norm_num
            rw [h1]; nlinarith [Nat.one_le_two_pow (n := N)]
          exact natBitLen_le_of_lt_pow (by omega)
        have := cb_fresh_wire_le_log cb₀ j
        omega
      obtain ⟨e, hl, hm⟩ := hgen (l.take k) (cb₀, s₀)
        (fun w hw => by dsimp only at hw; have := encA_le_encList encNat hw; omega) hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e ⊢
      have hgate : min k l.length * (wRange.length * 20 + 1) ≤ 20 * N * N + N := by
        have h1 : min k l.length * (wRange.length * 20 + 1) ≤ N * (20 * N + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      refine ⟨e.mono hgate (by omega), ?_⟩
      rcases hl with hnil | hlen
      · rw [hnil]; simp only [List.foldl_nil]; nlinarith
      · have hbd := encList_length_le_of_bound encNat _ Wlen hm
        rw [hlen] at hbd
        have hmul : wRange.length * (Wlen + 1) ≤ N * (30 * N + 25) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
  let E0 := encProd (encProd encRawCB (encProd (encList encNat) (encList encNat))) (encList (encList encNat))
  have hcb : PolyTM E0 encRawCB (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hwR : PolyTM E0 (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hnR : PolyTM E0 (encList encNat) (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hinit := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwR) (PolyTM.const E0 encInt 0)) rcbIntConst_polyTM
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => ((p.1.2.1, p.2), (rcbIntConst p.1.1 p.1.2.1 0, p.1.2.2))) :=
    PolyTM.pair (PolyTM.pair hwR PolyTM.snd) (PolyTM.pair hinit hnR)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

lemma rcbIntSum_ofCB {n : ℕ} (cb : CircuitBuilder n) (N W : ℕ)
    (vals : Fin N → Fin W → ℕ) (hvals) {svals} (hsvals) :
    let r := cb.sIntSum N W vals hvals (svals := svals) hsvals
    rcbIntSum (ofCB cb) (List.range W) (List.range N) (vec2ToList vals) = (ofCB r.cb', vecToList r.wires) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let r := (List.range k).foldl (fun (st : RawCB × List ℕ) j =>
        rcbAddVec st.1 (List.range W) st.2 ((vec2ToList vals).getD j [])) (rcbIntConst (ofCB cb) (List.range W) 0)
      let g := CircuitBuilder.sIntSum.go cb N W vals hvals hsvals k hk
      r = (ofCB g.cb', vecToList g.wires) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, CircuitBuilder.sIntSum.go]
      exact rcbIntConst_ofCB cb W 0
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      rw [CircuitBuilder.sIntSum.go]
      dsimp only
      symm
      rw [← rcbSIntAdd_ofCB, vec2ToList_getD vals ⟨k, hk⟩]
  unfold rcbIntSum CircuitBuilder.sIntSum
  exact hgen N le_rfl

/-- `rcbIntProd` matching `CircuitBuilder.sIntProd`. -/
def rcbIntProd (cb : RawCB) (wRange nRange : List ℕ) (vals : List (List ℕ)) : RawCB × List ℕ :=
  let init := rcbIntConst cb wRange 1
  nRange.foldl (fun (st : RawCB × List ℕ) k => rcbMulVec st.1 wRange st.2 (vals.getD k [])) init

lemma rcbIntProd_extLen (cb : RawCB) (wRange nRange : List ℕ) (vals : List (List ℕ))
    {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (hvals : ∀ k, ∀ w ∈ vals.getD k [], (encNat w).length ≤ Wlen)
    (hw : ∀ j ≤ wRange.length + nRange.length * (wRange.length + wRange.length * (wRange.length * 28 + 2)),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIntProd cb wRange nRange vals).1
      (wRange.length + nRange.length * (wRange.length + wRange.length * (wRange.length * 28 + 2))) (2 * Wlen + 2) ∧
    (rcbIntProd cb wRange nRange vals).2.length = wRange.length ∧
    ∀ w ∈ (rcbIntProd cb wRange nRange vals).2, (encNat w).length ≤ Wlen := by
  let per := wRange.length + wRange.length * (wRange.length * 28 + 2)
  have hgen : ∀ (l : List ℕ) (st : RawCB × List ℕ),
      st.2.length = wRange.length →
      (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
      (∀ j ≤ l.length * per, (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
      st.1.ExtLen (l.foldl (fun (s : RawCB × List ℕ) k => rcbMulVec s.1 wRange s.2 (vals.getD k [])) st).1
        (l.length * per) (2 * Wlen + 2) ∧
      (l.foldl (fun (s : RawCB × List ℕ) k => rcbMulVec s.1 wRange s.2 (vals.getD k [])) st).2.length = wRange.length ∧
      ∀ w ∈ (l.foldl (fun (s : RawCB × List ℕ) k => rcbMulVec s.1 wRange s.2 (vals.getD k [])) st).2,
        (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro st hl hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, hl, hm⟩
    | cons k t ih =>
      intro st hl hm hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * per = per + t.length * per := by ring
      obtain ⟨e1, hl1, hm1⟩ := rcbMulVec_extLen st.1 wRange st.2 (vals.getD k []) h0 hm
        (fun i _ => encList_getD_le_of_mem (hvals k) h0 i)
        (fun j hj => hwl j (by omega))
      obtain ⟨e2, hl2, hm2⟩ := ih _ hl1 hm1 (e1.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, hl2, hm2⟩
  obtain ⟨e0, hl0, hm0⟩ := rcbIntConst_extLen cb wRange 1 (fun j hj => hw j (by omega))
  obtain ⟨ef, hlf, hmf⟩ := hgen nRange (rcbIntConst cb wRange 1) hl0 hm0 (e0.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨e0.trans ef, hlf, hmf⟩

lemma rcbIntProd_polyTM :
    PolyTM (encProd (encProd encRawCB (encProd (encList encNat) (encList encNat))) (encList (encList encNat)))
      (encProd encRawCB (encList encNat))
      (fun p => rcbIntProd p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let Ctx := List ℕ × List (List ℕ)
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encList (encList encNat))
  let E := encProd eCtx (encProd (encProd encRawCB (encList encNat)) encNat)
  let step : Ctx × (RawCB × List ℕ) × ℕ → RawCB × List ℕ := fun t =>
    rcbMulVec t.2.1.1 t.1.1 t.2.1.2 (t.1.2.getD t.2.2 [])
  have hstep : PolyTM E (encProd encRawCB (encList encNat)) step := by
    have hwR : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have hvals : PolyTM E (encList (encList encNat)) (fun t => t.1.2) := PolyTM.snd_of PolyTM.fst
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList encNat) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hvk := PolyTM.comp₂ hvals hk (PolyTM.listGetD (splitEncList splitEncNat) [])
    exact PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwR) (PolyTM.pair hacc hvk)) rcbMulVec_polyTM
  have hfold := rcbFoldl_polyTM splitEncNat hstep
    (Polynomial.C 28 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X * Polynomial.X)
    (Polynomial.C 60 * Polynomial.X + Polynomial.C 56)
    (Polynomial.C 32 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 15)
    (fun ctx cb₀ s₀ l k hk => by
      rcases ctx with ⟨wRange, vals⟩
      set N := (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat))
        ((wRange, vals), (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l))
        omega
      have hlen_wR : wRange.length ≤ N := by
        have h1 := encList_length_ge encNat wRange
        have h2 : (encList encNat wRange).length ≤ N :=
          le_trans (left_le_encProd_length (encList encNat) _ (wRange, vals))
            (left_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l)))
      have hs0 : (encList encNat s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB (encList encNat) (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l)))
      have hvals_le : (encList (encList encNat) vals).length ≤ N :=
        le_trans (right_le_encProd_length (encList encNat) _ (wRange, vals))
          (left_le_encProd_length eCtx _ ((wRange, vals), (cb₀, s₀), l))
      set Wlen := 30 * N + 26
      have hWlen : Wlen = 30 * N + 26 := rfl
      set per := wRange.length + wRange.length * (wRange.length * 28 + 2)
      have hgen : ∀ (xs : List ℕ) (st : RawCB × List ℕ),
          (∀ w ∈ st.2, (encNat w).length ≤ Wlen) →
          (∀ j ≤ xs.length * per, (encNat (st.1.1.1 + st.1.1.2 + j)).length ≤ Wlen) →
          st.1.ExtLen (xs.foldl (fun s i => step ((wRange, vals), s, i)) st).1
            (xs.length * per) (2 * Wlen + 2) ∧
          (xs = [] ∨ (xs.foldl (fun s i => step ((wRange, vals), s, i)) st).2.length = wRange.length) ∧
          ∀ w ∈ (xs.foldl (fun s i => step ((wRange, vals), s, i)) st).2, (encNat w).length ≤ Wlen := by
        intro xs
        induction xs with
        | nil => intro st hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl st.1 _, Or.inl trivial, hm⟩
        | cons i t ih =>
          intro st hm hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * per = per + t.length * per := by ring
          obtain ⟨e1, hl1, hm1⟩ := rcbMulVec_extLen st.1 wRange st.2 (vals.getD i []) (by omega) hm
            (fun idx' _ => encList_getD_le_of_mem (fun w hw => by have := encList_list_getD_mem_le vals i hw; omega) (by omega) idx')
            (fun j hj => hwl j (by omega))
          obtain ⟨ef, hlf, hmf⟩ := ih (step ((wRange, vals), st, i)) hm1 (e1.fresh_shift (fun j hj => hwl j (by omega)))
          refine ⟨by have := e1.trans ef; rwa [← hmul] at this, ?_, hmf⟩
          rcases hlf with rfl | hlf; exact Or.inr hl1; exact Or.inr hlf
      have hper_le : per ≤ N * (28 * N + 3) := by
        dsimp only [per]
        have h1 : wRange.length * (wRange.length * 28 + 2) ≤ N * (N * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hfresh : ∀ j ≤ (l.take k).length * per, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := by
        intro j hj
        simp only [List.length_take] at hj
        have hj_le : j ≤ N * (N * (28 * N + 3)) := le_trans hj (Nat.mul_le_mul (by omega) hper_le)
        have hlog : natBitLen j ≤ 3 * N + 7 := by
          have h2N : N < 2 ^ N := Nat.lt_two_pow_self
          have h22 : N * (N * (28 * N + 3)) < 2 ^ N * (2 ^ N * (2 ^ N * 32)) := by
            by_cases hN : N = 0
            · rw [hN]; norm_num
            · have h1 : N * (28 * N + 3) < 2 ^ N * (2 ^ N * 32) := by nlinarith
              exact Nat.mul_lt_mul_of_lt_of_lt h2N h1
          have hpow : 2 ^ N * (2 ^ N * (2 ^ N * 32)) ≤ 2 ^ (3 * N + 6) := by
            have h1 : 2 ^ (3 * N + 6) = 2 ^ N * (2 ^ N * (2 ^ N * 64)) := by
              rw [show 3 * N + 6 = N + (N + (N + 6)) by omega, pow_add, pow_add, pow_add]; norm_num
            rw [h1]
            have hpos : 1 ≤ 2 ^ N * (2 ^ N * 2 ^ N) := by
              have := Nat.one_le_two_pow (n := N); nlinarith
            nlinarith
          exact natBitLen_le_of_lt_pow (by omega)
        have := cb_fresh_wire_le_log cb₀ j
        omega
      obtain ⟨e, hl, hm⟩ := hgen (l.take k) (cb₀, s₀)
        (fun w hw => by dsimp only at hw; have := encA_le_encList encNat hw; omega) hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e ⊢
      have hgate : min k l.length * per ≤ 28 * N * N * N + 3 * N * N := by
        have h1 : min k l.length * per ≤ N * (N * (28 * N + 3)) := Nat.mul_le_mul (by omega) hper_le
        nlinarith
      refine ⟨e.mono hgate (by omega), ?_⟩
      rcases hl with hnil | hlen
      · rw [hnil]; simp only [List.foldl_nil]; nlinarith
      · have hbd := encList_length_le_of_bound encNat _ Wlen hm
        rw [hlen] at hbd
        have hmul : wRange.length * (Wlen + 1) ≤ N * (30 * N + 27) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
  let E0 := encProd (encProd encRawCB (encProd (encList encNat) (encList encNat))) (encList (encList encNat))
  have hcb : PolyTM E0 encRawCB (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hwR : PolyTM E0 (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hnR : PolyTM E0 (encList encNat) (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hinit := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwR) (PolyTM.const E0 encInt 1)) rcbIntConst_polyTM
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList encNat)) (encList encNat)))
      (fun p => ((p.1.2.1, p.2), (rcbIntConst p.1.1 p.1.2.1 1, p.1.2.2))) :=
    PolyTM.pair (PolyTM.pair hwR PolyTM.snd) (PolyTM.pair hinit hnR)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

lemma rcbIntProd_ofCB {n : ℕ} (cb : CircuitBuilder n) (N W : ℕ)
    (vals : Fin N → Fin W → ℕ) (hvals) {svals} (hsvals) :
    let r := cb.sIntProd N W vals hvals (svals := svals) hsvals
    rcbIntProd (ofCB cb) (List.range W) (List.range N) (vec2ToList vals) = (ofCB r.cb', vecToList r.wires) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let r := (List.range k).foldl (fun (st : RawCB × List ℕ) j =>
        rcbMulVec st.1 (List.range W) st.2 ((vec2ToList vals).getD j [])) (rcbIntConst (ofCB cb) (List.range W) 1)
      let g := CircuitBuilder.sIntProd.go cb N W vals hvals hsvals k hk
      r = (ofCB g.cb', vecToList g.wires) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, CircuitBuilder.sIntProd.go]
      exact rcbIntConst_ofCB cb W 1
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      rw [CircuitBuilder.sIntProd.go]
      dsimp only
      symm
      rw [← rcbSIntMul_ofCB, vec2ToList_getD vals ⟨k, hk⟩]
  unfold rcbIntProd CircuitBuilder.sIntProd
  exact hgen N le_rfl

/-- `rcbIntDot` matching `PolyWit.sIntDot`. -/
def rcbIntDot (cb : RawCB) (wRange nRange : List ℕ) (a b : List (List ℕ)) : RawCB × List ℕ :=
  let prods := nRange.foldl (fun (st : RawCB × List (List ℕ)) k =>
    let p := rcbMulVec st.1 wRange (a.getD k []) (b.getD k [])
    (p.1, p.2 :: st.2)) (cb, [])
  rcbIntSum prods.1 wRange nRange prods.2.reverse

lemma rcbIntDot_extLen (cb : RawCB) (wRange nRange : List ℕ) (a b : List (List ℕ))
    {Wlen : ℕ} (h0 : 2 ≤ Wlen)
    (ha : ∀ k, ∀ w ∈ a.getD k [], (encNat w).length ≤ Wlen)
    (hb : ∀ k, ∀ w ∈ b.getD k [], (encNat w).length ≤ Wlen)
    (hw : ∀ j ≤ nRange.length * (wRange.length + wRange.length * (wRange.length * 28 + 2)) +
        (wRange.length + nRange.length * (wRange.length * 20 + 1)),
      (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) :
    cb.ExtLen (rcbIntDot cb wRange nRange a b).1
      (nRange.length * (wRange.length + wRange.length * (wRange.length * 28 + 2)) +
        (wRange.length + nRange.length * (wRange.length * 20 + 1))) (2 * Wlen + 2) ∧
    (rcbIntDot cb wRange nRange a b).2.length = wRange.length ∧
    ∀ w ∈ (rcbIntDot cb wRange nRange a b).2, (encNat w).length ≤ Wlen := by
  let per := wRange.length + wRange.length * (wRange.length * 28 + 2)
  have hgen : ∀ (l : List ℕ) (cb₀ : RawCB) (acc : List (List ℕ)),
      (∀ v ∈ acc, ∀ w ∈ v, (encNat w).length ≤ Wlen) →
      (∀ j ≤ l.length * per, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen) →
      let r := l.foldl (fun (st : RawCB × List (List ℕ)) k =>
        let p := rcbMulVec st.1 wRange (a.getD k []) (b.getD k []); (p.1, p.2 :: st.2)) (cb₀, acc)
      cb₀.ExtLen r.1 (l.length * per) (2 * Wlen + 2) ∧
      ∀ v ∈ r.2, ∀ w ∈ v, (encNat w).length ≤ Wlen := by
    intro l
    induction l with
    | nil => intro cb₀ acc hm _; simp only [List.foldl_nil, List.length_nil, zero_mul]; exact ⟨RawCB.ExtLen.refl cb₀ _, hm⟩
    | cons k t ih =>
      intro cb₀ acc hm hwl
      simp only [List.foldl_cons, List.length_cons] at hwl ⊢
      have hmul : (t.length + 1) * per = per + t.length * per := by ring
      obtain ⟨e1, _, hm1⟩ := rcbMulVec_extLen cb₀ wRange (a.getD k []) (b.getD k []) h0 (ha k)
        (fun i _ => encList_getD_le_of_mem (hb k) h0 i) (fun j hj => hwl j (by omega))
      obtain ⟨e2, hm2⟩ := ih (rcbMulVec cb₀ wRange (a.getD k []) (b.getD k [])).1
        ((rcbMulVec cb₀ wRange (a.getD k []) (b.getD k [])).2 :: acc)
        (fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; exact hm1; exact hm v hv')
        (e1.fresh_shift (fun j hj => hwl j (by omega)))
      exact ⟨by have := e1.trans e2; rwa [← hmul] at this, hm2⟩
  obtain ⟨e1, hm1⟩ := hgen nRange cb [] (fun _ h => by cases h) (fun j hj => hw j (by dsimp only [per] at hj; omega))
  set prodsL := (nRange.foldl (fun (st : RawCB × List (List ℕ)) k =>
      let p := rcbMulVec st.1 wRange (a.getD k []) (b.getD k []); (p.1, p.2 :: st.2)) (cb, [])).2.reverse
  have hm1' : ∀ k, ∀ w ∈ prodsL.getD k [], (encNat w).length ≤ Wlen := by
    intro k w hw'
    by_cases hk : k < prodsL.length
    · rw [List.getD_eq_getElem _ _ hk] at hw'
      exact hm1 _ (List.mem_reverse.mp (List.getElem_mem hk)) w hw'
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hw'; cases hw'
  obtain ⟨e2, hl2, hm2⟩ := rcbIntSum_extLen _ wRange nRange _ h0 hm1' (e1.fresh_shift (fun j hj => hw j (by omega)))
  exact ⟨e1.trans e2, hl2, hm2⟩

lemma rcbIntDot_polyTM :
    PolyTM (encProd (encProd encRawCB (encProd (encList encNat) (encList encNat)))
        (encProd (encList (encList encNat)) (encList (encList encNat))))
      (encProd encRawCB (encList encNat))
      (fun p => rcbIntDot p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let Ctx := List ℕ × (List (List ℕ) × List (List ℕ))
  let eCtx : Ctx → List Bool := encProd (encList encNat) (encProd (encList (encList encNat)) (encList (encList encNat)))
  let E := encProd eCtx (encProd (encProd encRawCB (encList (encList encNat))) encNat)
  let step : Ctx × (RawCB × List (List ℕ)) × ℕ → RawCB × List (List ℕ) := fun t =>
    let p := rcbMulVec t.2.1.1 t.1.1 (t.1.2.1.getD t.2.2 []) (t.1.2.2.getD t.2.2 [])
    (p.1, p.2 :: t.2.1.2)
  have hstep : PolyTM E (encProd encRawCB (encList (encList encNat))) step := by
    have hwR : PolyTM E (encList encNat) (fun t => t.1.1) := PolyTM.fst_of PolyTM.fst
    have ha : PolyTM E (encList (encList encNat)) (fun t => t.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
    have hb : PolyTM E (encList (encList encNat)) (fun t => t.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
    have hcb : PolyTM E encRawCB (fun t => t.2.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hacc : PolyTM E (encList (encList encNat)) (fun t => t.2.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hk : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have hak := PolyTM.comp₂ ha hk (PolyTM.listGetD (splitEncList splitEncNat) [])
    have hbk := PolyTM.comp₂ hb hk (PolyTM.listGetD (splitEncList splitEncNat) [])
    have hp := PolyTM.comp (PolyTM.pair (PolyTM.pair hcb hwR) (PolyTM.pair hak hbk)) rcbMulVec_polyTM
    exact PolyTM.pair (PolyTM.fst_of hp) (PolyTM.comp₂ (PolyTM.snd_of hp) hacc (PolyTM.listCons (encList encNat)))
  have hfold := rcbFoldl_polyTM splitEncNat hstep
    (Polynomial.C 28 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X * Polynomial.X)
    (Polynomial.C 60 * Polynomial.X + Polynomial.C 56)
    (Polynomial.C 32 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X * Polynomial.X + Polynomial.C 15 * Polynomial.X + Polynomial.C 10)
    (fun ctx cb₀ s₀ l k hk => by
      rcases ctx with ⟨wRange, a, b⟩
      set N := (encProd eCtx (encProd (encProd encRawCB (encList (encList encNat))) (encList encNat))
        ((wRange, a, b), (cb₀, s₀), l)).length
      have hlen_l : l.length ≤ N := by
        have h1 := encList_length_ge encNat l
        have h2 : (encList encNat l).length ≤ N :=
          le_trans (right_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l))
        omega
      have hlen_wR : wRange.length ≤ N := by
        have h1 := encList_length_ge encNat wRange
        have h2 : (encList encNat wRange).length ≤ N :=
          le_trans (left_le_encProd_length (encList encNat) _ (wRange, a, b))
            (left_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l))
        omega
      have hcb0 : (encRawCB cb₀).length ≤ N :=
        le_trans (left_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      have hs0 : (encList (encList encNat) s₀).length ≤ N :=
        le_trans (right_le_encProd_length encRawCB _ (cb₀, s₀))
          (le_trans (left_le_encProd_length _ (encList encNat) ((cb₀, s₀), l))
            (right_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      have ha_le : (encList (encList encNat) a).length ≤ N :=
        le_trans (left_le_encProd_length _ _ (a, b))
          (le_trans (right_le_encProd_length (encList encNat) _ (wRange, a, b))
            (left_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      have hb_le : (encList (encList encNat) b).length ≤ N :=
        le_trans (right_le_encProd_length _ _ (a, b))
          (le_trans (right_le_encProd_length (encList encNat) _ (wRange, a, b))
            (left_le_encProd_length eCtx _ ((wRange, a, b), (cb₀, s₀), l)))
      set Wlen := 30 * N + 26
      have hWlen : Wlen = 30 * N + 26 := rfl
      set per := wRange.length + wRange.length * (wRange.length * 28 + 2)
      have hper_le : per ≤ N * (28 * N + 3) := by
        dsimp only [per]
        have h1 : wRange.length * (wRange.length * 28 + 2) ≤ N * (N * 28 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hgen : ∀ (xs : List ℕ) (cb : RawCB) (acc : List (List ℕ)),
          (∀ j ≤ xs.length * per, (encNat (cb.1.1 + cb.1.2 + j)).length ≤ Wlen) →
          let r := xs.foldl (fun s i => step ((wRange, a, b), s, i)) (cb, acc)
          cb.ExtLen r.1 (xs.length * per) (2 * Wlen + 2) ∧
          (encList (encList encNat) r.2).length ≤
            (encList (encList encNat) acc).length + xs.length * (wRange.length * (Wlen + 1) + 2) := by
        intro xs
        induction xs with
        | nil => intro cb acc _; simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]; exact ⟨RawCB.ExtLen.refl cb _, le_rfl⟩
        | cons i t ih =>
          intro cb acc hwl
          simp only [List.foldl_cons, List.length_cons] at hwl ⊢
          have hmul : (t.length + 1) * per = per + t.length * per := by ring
          obtain ⟨e1, hl1, hm1⟩ := rcbMulVec_extLen cb wRange (a.getD i []) (b.getD i []) (by omega)
            (fun w hw => by have := encList_list_getD_mem_le a i hw; omega)
            (fun idx' _ => encList_getD_le_of_mem (fun w hw => by have := encList_list_getD_mem_le b i hw; omega) (by omega) idx')
            (fun j hj => hwl j (by omega))
          obtain ⟨e2, hlist⟩ := ih (rcbMulVec cb wRange (a.getD i []) (b.getD i [])).1
            ((rcbMulVec cb wRange (a.getD i []) (b.getD i [])).2 :: acc)
            (e1.fresh_shift (fun j hj => hwl j (by omega)))
          have hbd := encList_length_le_of_bound encNat _ Wlen hm1
          rw [hl1] at hbd
          have hcons : (encList (encList encNat) ((rcbMulVec cb wRange (a.getD i []) (b.getD i [])).2 :: acc)).length ≤
              (encList (encList encNat) acc).length + (wRange.length * (Wlen + 1) + 2) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul2 : (t.length + 1) * (wRange.length * (Wlen + 1) + 2) =
              t.length * (wRange.length * (Wlen + 1) + 2) + (wRange.length * (Wlen + 1) + 2) := by ring
          dsimp only [step] at hlist ⊢
          exact ⟨by have := e1.trans e2; rwa [← hmul] at this, by omega⟩
      have hfresh : ∀ j ≤ (l.take k).length * per, (encNat (cb₀.1.1 + cb₀.1.2 + j)).length ≤ Wlen := by
        intro j hj
        simp only [List.length_take] at hj
        have hj_le : j ≤ N * (N * (28 * N + 3)) := le_trans hj (Nat.mul_le_mul (by omega) hper_le)
        have hlog : natBitLen j ≤ 3 * N + 7 := by
          have h2N : N < 2 ^ N := Nat.lt_two_pow_self
          have h22 : N * (N * (28 * N + 3)) < 2 ^ N * (2 ^ N * (2 ^ N * 32)) := by
            by_cases hN : N = 0
            · rw [hN]; norm_num
            · have h1 : N * (28 * N + 3) < 2 ^ N * (2 ^ N * 32) := by nlinarith
              exact Nat.mul_lt_mul_of_lt_of_lt h2N h1
          have hpow : 2 ^ N * (2 ^ N * (2 ^ N * 32)) ≤ 2 ^ (3 * N + 6) := by
            have h1 : 2 ^ (3 * N + 6) = 2 ^ N * (2 ^ N * (2 ^ N * 64)) := by
              rw [show 3 * N + 6 = N + (N + (N + 6)) by omega, pow_add, pow_add, pow_add]; norm_num
            rw [h1]
            have hpos : 1 ≤ 2 ^ N * (2 ^ N * 2 ^ N) := by
              have := Nat.one_le_two_pow (n := N); nlinarith
            nlinarith
          exact natBitLen_le_of_lt_pow (by omega)
        have := cb_fresh_wire_le_log cb₀ j
        omega
      obtain ⟨e, hlist⟩ := hgen (l.take k) cb₀ s₀ hfresh
      simp only [List.length_take, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at e hlist ⊢
      have hgate : min k l.length * per ≤ 28 * N * N * N + 3 * N * N := by
        have h1 : min k l.length * per ≤ N * (N * (28 * N + 3)) := Nat.mul_le_mul (by omega) hper_le
        nlinarith
      refine ⟨e.mono hgate (by omega), ?_⟩
      have hmul1 : wRange.length * (Wlen + 1) ≤ N * (30 * N + 27) := Nat.mul_le_mul_right _ (by omega)
      have hmul2 : min k l.length * (wRange.length * (Wlen + 1) + 2) ≤ N * (N * (30 * N + 27) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith)
  let E0 := encProd (encProd encRawCB (encProd (encList encNat) (encList encNat)))
    (encProd (encList (encList encNat)) (encList (encList encNat)))
  have hcb : PolyTM E0 encRawCB (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hwR : PolyTM E0 (encList encNat) (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)
  have hnR : PolyTM E0 (encList encNat) (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)
  have hprep : PolyTM E0 (encProd eCtx (encProd (encProd encRawCB (encList (encList encNat))) (encList encNat)))
      (fun p => ((p.1.2.1, p.2), ((p.1.1, []), p.1.2.2))) :=
    PolyTM.pair (PolyTM.pair hwR PolyTM.snd) (PolyTM.pair (PolyTM.pair hcb (PolyTM.listNil E0 (encList encNat))) hnR)
  have hprods := PolyTM.comp hprep hfold
  have hrev := PolyTM.comp (PolyTM.snd_of hprods) (PolyTM.listReverse (splitEncList splitEncNat))
  have hsum := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of hprods) (PolyTM.pair hwR hnR)) hrev) rcbIntSum_polyTM
  exact PolyTM.of_eq (fun _ => rfl) hsum

lemma rcbIntDot_ofCB {n : ℕ} (cb : CircuitBuilder n) (N W : ℕ)
    (a b : Fin N → Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    let r := PolyWit.sIntDot cb N W a b ha hb (sa := sa) (sb := sb) hsa hsb
    rcbIntDot (ofCB cb) (List.range W) (List.range N) (vec2ToList a) (vec2ToList b) = (ofCB r.cb', vecToList r.wires) := by
  intro r
  let stepF : RawCB × List (List ℕ) → ℕ → RawCB × List (List ℕ) := fun st k =>
    let p := rcbMulVec st.1 (List.range W) ((vec2ToList a).getD k []) ((vec2ToList b).getD k [])
    (p.1, p.2 :: st.2)
  have hgen : ∀ (k : ℕ) (hk : k ≤ N),
      let res := (List.range k).foldl stepF (ofCB cb, [])
      let g := CircuitBuilder.sBuildVecArray.go cb N W (PolyWit.mulB W)
        (fun k w => CircuitBuilder.intToTwosNat W (sa k w * sb k w))
        (fun k c' hc' =>
          match c'.sIntMul W (a k) (b k)
            (fun i => Nat.lt_of_lt_of_le (ha k i) hc'.1)
            (fun i => Nat.lt_of_lt_of_le (hb k i) hc'.1)
            (sa := sa k) (sb := sb k)
            (fun w => by rw [CircuitBuilder.eval_vec_ext hc' (a k) (ha k) w, hsa k w])
            (fun w => by rw [CircuitBuilder.eval_vec_ext hc' (b k) (hb k) w, hsb k w]) with
          | ⟨c1, pW, e1, ltP, corP, sz1⟩ => ⟨c1, pW, e1, ltP, corP, sz1⟩) k hk
      res = (ofCB g.cb', (vec2ToList g.wires).reverse) := by
    intro k
    induction k with
    | zero => intro _; simp [CircuitBuilder.sBuildVecArray.go, vec2ToList]
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [hprev]
      dsimp only [stepF]
      rw [CircuitBuilder.sBuildVecArray.go]
      set prev := CircuitBuilder.sBuildVecArray.go cb N W (PolyWit.mulB W)
        (fun k w => CircuitBuilder.intToTwosNat W (sa k w * sb k w))
        (fun k c' hc' =>
          match c'.sIntMul W (a k) (b k)
            (fun i => Nat.lt_of_lt_of_le (ha k i) hc'.1)
            (fun i => Nat.lt_of_lt_of_le (hb k i) hc'.1)
            (sa := sa k) (sb := sb k)
            (fun w => by rw [CircuitBuilder.eval_vec_ext hc' (a k) (ha k) w, hsa k w])
            (fun w => by rw [CircuitBuilder.eval_vec_ext hc' (b k) (hb k) w, hsb k w]) with
          | ⟨c1, pW, e1, ltP, corP, sz1⟩ => ⟨c1, pW, e1, ltP, corP, sz1⟩) k (by omega)
      dsimp only
      have hm := rcbSIntMul_ofCB prev.cb' W (a ⟨k, hk⟩) (b ⟨k, hk⟩)
        (fun i => Nat.lt_of_lt_of_le (ha ⟨k, hk⟩ i) prev.ext.1)
        (fun i => Nat.lt_of_lt_of_le (hb ⟨k, hk⟩ i) prev.ext.1)
        (sa := sa ⟨k, hk⟩) (sb := sb ⟨k, hk⟩)
        (fun w => by rw [CircuitBuilder.eval_vec_ext prev.ext (a ⟨k, hk⟩) (ha ⟨k, hk⟩) w, hsa ⟨k, hk⟩ w])
        (fun w => by rw [CircuitBuilder.eval_vec_ext prev.ext (b ⟨k, hk⟩) (hb ⟨k, hk⟩) w, hsb ⟨k, hk⟩ w])
      rcases eqm : prev.cb'.sIntMul W (a ⟨k, hk⟩) (b ⟨k, hk⟩)
        (fun i => Nat.lt_of_lt_of_le (ha ⟨k, hk⟩ i) prev.ext.1)
        (fun i => Nat.lt_of_lt_of_le (hb ⟨k, hk⟩ i) prev.ext.1)
        (sa := sa ⟨k, hk⟩) (sb := sb ⟨k, hk⟩)
        (fun w => by rw [CircuitBuilder.eval_vec_ext prev.ext (a ⟨k, hk⟩) (ha ⟨k, hk⟩) w, hsa ⟨k, hk⟩ w])
        (fun w => by rw [CircuitBuilder.eval_vec_ext prev.ext (b ⟨k, hk⟩) (hb ⟨k, hk⟩) w, hsb ⟨k, hk⟩ w]) with
        ⟨c1, pW, e1, ltP, corP, sz1⟩
      dsimp only at hm; rw [eqm] at hm; dsimp only at hm
      rw [vec2ToList_getD a ⟨k, hk⟩, vec2ToList_getD b ⟨k, hk⟩, hm]
      dsimp only
      congr 1
      have hsnoc : vec2ToList (fun j : Fin (k + 1) => if h : j.1 < k then prev.wires ⟨j.1, h⟩ else pW) =
          vec2ToList prev.wires ++ [vecToList pW] := by
        apply List.ext_getElem
        · simp [vec2ToList]
        · intro i h1 h2
          simp only [vec2ToList, List.length_map, List.length_finRange] at h1
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [vec2ToList, hik])]
            simp [vec2ToList, hik]
          · have heq : i = k := by omega
            subst heq; simp [vec2ToList]
      rw [hsnoc, List.reverse_append]; rfl
  have harr := hgen N le_rfl
  dsimp only [stepF] at harr
  rcases eq1 : cb.sBuildVecArray N W (PolyWit.mulB W)
    (fun k w => CircuitBuilder.intToTwosNat W (sa k w * sb k w))
    (fun k c' hc' =>
      match c'.sIntMul W (a k) (b k)
        (fun i => Nat.lt_of_lt_of_le (ha k i) hc'.1)
        (fun i => Nat.lt_of_lt_of_le (hb k i) hc'.1)
        (sa := sa k) (sb := sb k)
        (fun w => by rw [CircuitBuilder.eval_vec_ext hc' (a k) (ha k) w, hsa k w])
        (fun w => by rw [CircuitBuilder.eval_vec_ext hc' (b k) (hb k) w, hsb k w]) with
      | ⟨c1, pW, e1, ltP, corP, sz1⟩ => ⟨c1, pW, e1, ltP, corP, sz1⟩) with
    ⟨c1, prodW, e1, ltProd, corProd, sz1⟩
  have harr' : (List.range N).foldl (fun (st : RawCB × List (List ℕ)) k =>
      let p := rcbMulVec st.1 (List.range W) ((vec2ToList a).getD k []) ((vec2ToList b).getD k [])
      (p.1, p.2 :: st.2)) (ofCB cb, []) = (ofCB c1, (vec2ToList prodW).reverse) := by
    unfold CircuitBuilder.sBuildVecArray at eq1
    rw [eq1] at harr
    exact harr
  have hsum := rcbIntSum_ofCB c1 N W prodW ltProd (svals := fun k w => sa k w * sb k w) corProd
  rcases eq2 : c1.sIntSum N W prodW ltProd (svals := fun k w => sa k w * sb k w) corProd with
    ⟨c2, sumW, e2, ltSum, corSum, sz2⟩
  have hr : r.cb' = c2 ∧ r.wires = sumW := by
    dsimp only [r]; unfold PolyWit.sIntDot
    rw [eq1]; dsimp only; rw [eq2]; exact ⟨rfl, rfl⟩
  rw [hr.1, hr.2]
  unfold rcbIntDot
  rw [harr']; dsimp only; rw [List.reverse_reverse]
  simpa [eq2] using hsum

end ConnLean
