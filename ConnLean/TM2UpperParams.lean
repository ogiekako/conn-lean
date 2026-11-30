import ConnLean.TM2CircuitBuilder

/-!
# Raw Parameters & Polynomial Size Bound for `connToRowSystemPoly`

Extracts all numeric parameters, precomputed tables, and precomputed `List.range`s from
`RawNormConn` in `PolyTM`, proves exact agreement with `NormalizedConnInstance` / `PolyWit`,
and proves the polynomial bound
`witnessLen inst ≤ P.eval (encodeLengthProductRowSystem (connToRowSystemPoly inst)).length`.
-/

namespace ConnLean

def encUnit (_ : Unit) : List Bool := []

lemma natBitLen_mono_up {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen; have := Nat.log_mono_right (b := 2) h; omega

/-! ## Section 1: Raw `NormalizedConnInstance` Conversion -/

def intEdgeToRaw (e : IntEdge) : RawIntEdge := (e.a, e.b)
def intTriToRaw' (Δ : IntTriangle) : RawIntTri := (Δ.v 0, (Δ.v 1, Δ.v 2))
def normPolyToRaw (P : NormalizedPolygon) : RawNormPoly :=
  (P.edges.map intEdgeToRaw, P.triangles.map intTriToRaw')
def normConnToRaw (inst : NormalizedConnInstance) : RawNormConn :=
  (inst.n, (List.finRange inst.n).map (fun i => normPolyToRaw (inst.pieces i)))

lemma encodeNormalizedConn_eq_raw (inst : NormalizedConnInstance) :
    encodeNormalizedConn inst = encRawNormConn (normConnToRaw inst) := by
  unfold encodeNormalizedConn encRawNormConn normConnToRaw
  rw [encList_ofFn_eq]
  congr 1
  apply encList_map_congr encNormalizedPolygon encRawNormPoly
  intro i
  unfold encNormalizedPolygon encRawNormPoly normPolyToRaw
  congr 1
  · exact encList_map_eq encIntEdge encRawIntEdge intEdgeToRaw (fun _ => rfl) _
  · exact encList_map_eq encIntTriangle encRawIntTri intTriToRaw'
      (fun Δ => by simp [encIntTriangle, encRawIntTri, intTriToRaw', List.append_assoc]) _

/-! ## Section 2: Raw Bit-Size & Table Extractors -/

def rawIntBitLen (z : ℤ) : ℕ := natBitLen z.natAbs + 1
def rawGIntBitLen (g : GaussianInt) : ℕ := rawIntBitLen g.re + rawIntBitLen g.im
def rawEdgeBitLen (e : RawIntEdge) : ℕ := rawGIntBitLen e.1 + rawGIntBitLen e.2 + 1
def rawTriBitLen (t : RawIntTri) : ℕ := rawGIntBitLen t.1 + rawGIntBitLen t.2.1 + rawGIntBitLen t.2.2 + 1
def rawPolyBitLen (P : RawNormPoly) : ℕ :=
  1 + (P.1.map rawEdgeBitLen).sum + (P.2.map rawTriBitLen).sum
def rawNormConnBitSize (polys : List RawNormPoly) : ℕ :=
  1 + polys.length + (polys.map rawPolyBitLen).sum

lemma rawIntBitLen_le_encInt (z : ℤ) : rawIntBitLen z ≤ (encInt z).length + 1 := by
  unfold rawIntBitLen encInt
  have h1 := natBitLen_le_encNat_length z.natAbs
  cases z with
  | ofNat n => simp only [List.length_cons] at h1 ⊢; omega
  | negSucc n => simp only [Int.natAbs_negSucc, List.length_cons] at h1 ⊢; omega

lemma rawGIntBitLen_le_enc (g : GaussianInt) : rawGIntBitLen g ≤ (encGaussianInt g).length + 2 := by
  unfold rawGIntBitLen encGaussianInt
  rw [List.length_append]
  have h1 := rawIntBitLen_le_encInt g.re
  have h2 := rawIntBitLen_le_encInt g.im
  omega

lemma rawEdgeBitLen_le_enc (e : RawIntEdge) : rawEdgeBitLen e ≤ (encRawIntEdge e).length + 5 := by
  unfold rawEdgeBitLen encRawIntEdge
  rw [List.length_append]
  have h1 := rawGIntBitLen_le_enc e.1
  have h2 := rawGIntBitLen_le_enc e.2
  omega

lemma rawTriBitLen_le_enc (t : RawIntTri) : rawTriBitLen t ≤ (encRawIntTri t).length + 7 := by
  unfold rawTriBitLen encRawIntTri
  simp only [List.length_append]
  have h1 := rawGIntBitLen_le_enc t.1
  have h2 := rawGIntBitLen_le_enc t.2.1
  have h3 := rawGIntBitLen_le_enc t.2.2
  omega

lemma list_sum_le_encList {α : Type} (e : α → List Bool) (f : α → ℕ) (c : ℕ)
    (hf : ∀ x, f x ≤ (e x).length + c) (l : List α) :
    (l.map f).sum ≤ (c + 1) * (encList e l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have ha := hf a
    nlinarith

lemma rawPolyBitLen_le_enc (P : RawNormPoly) : rawPolyBitLen P ≤ 8 * (encRawNormPoly P).length + 1 := by
  unfold rawPolyBitLen encRawNormPoly
  rw [List.length_append]
  have h1 := list_sum_le_encList encRawIntEdge rawEdgeBitLen 5 rawEdgeBitLen_le_enc P.1
  have h2 := list_sum_le_encList encRawIntTri rawTriBitLen 7 rawTriBitLen_le_enc P.2
  omega

lemma rawNormConnBitSize_le_enc (polys : List RawNormPoly) :
    rawNormConnBitSize polys ≤ 10 * (encList encRawNormPoly polys).length + 1 := by
  unfold rawNormConnBitSize
  have hlen := encList_length_ge encRawNormPoly polys
  have hsum : ∀ l : List RawNormPoly, (l.map rawPolyBitLen).sum ≤ 9 * (encList encRawNormPoly l).length := by
    intro l
    induction l with
    | nil => simp
    | cons P t ih =>
      simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
      have hP := rawPolyBitLen_le_enc P
      omega
  have := hsum polys
  omega

lemma rawIntBitLen_polyTM : PolyTM encInt encNat rawIntBitLen :=
  PolyTM.comp (PolyTM.comp PolyTM.intNatAbs PolyTM.natBitLen) PolyTM.natSucc

lemma rawGIntBitLen_polyTM : PolyTM encGaussianInt encNat rawGIntBitLen :=
  PolyTM.comp₂ (PolyTM.comp gIntRe_polyTM rawIntBitLen_polyTM)
    (PolyTM.comp gIntIm_polyTM rawIntBitLen_polyTM) PolyTM.natAdd

lemma rawEdgeBitLen_polyTM : PolyTM encRawIntEdge encNat rawEdgeBitLen := by
  have h1 : PolyTM encRawIntEdge encGaussianInt Prod.fst := splitEncGaussianInt.fst_concat (eb := encGaussianInt)
  have h2 : PolyTM encRawIntEdge encGaussianInt Prod.snd := splitEncGaussianInt.snd_concat (eb := encGaussianInt)
  exact PolyTM.comp (PolyTM.comp₂ (PolyTM.comp h1 rawGIntBitLen_polyTM)
    (PolyTM.comp h2 rawGIntBitLen_polyTM) PolyTM.natAdd) PolyTM.natSucc

lemma rawTriBitLen_polyTM : PolyTM encRawIntTri encNat rawTriBitLen := by
  let eTail : GaussianInt × GaussianInt → List Bool := fun p => encGaussianInt p.1 ++ encGaussianInt p.2
  have h1 : PolyTM encRawIntTri encGaussianInt Prod.fst := splitEncGaussianInt.fst_concat (eb := eTail)
  have hTail : PolyTM encRawIntTri eTail Prod.snd := splitEncGaussianInt.snd_concat (eb := eTail)
  have h2 : PolyTM encRawIntTri encGaussianInt (fun t => t.2.1) :=
    PolyTM.comp hTail (splitEncGaussianInt.fst_concat (eb := encGaussianInt))
  have h3 : PolyTM encRawIntTri encGaussianInt (fun t => t.2.2) :=
    PolyTM.comp hTail (splitEncGaussianInt.snd_concat (eb := encGaussianInt))
  exact PolyTM.comp (PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp h1 rawGIntBitLen_polyTM) (PolyTM.comp h2 rawGIntBitLen_polyTM) PolyTM.natAdd)
    (PolyTM.comp h3 rawGIntBitLen_polyTM) PolyTM.natAdd) PolyTM.natSucc

lemma listNatSum_polyTM : PolyTM (encList encNat) encNat List.sum := by
  let step : Unit × ℕ × ℕ → ℕ := fun t => t.2.1 + t.2.2
  have hstep : PolyTM (encProd encUnit (encProd encNat encNat)) encNat step :=
    PolyTM.comp PolyTM.snd PolyTM.natAdd
  have hfold := PolyTM.listFoldl splitEncNat hstep (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    (fun _ s₀ l k _ => by
      set N := (encProd encUnit (encProd encNat (encList encNat)) ((), s₀, l)).length
      have hgen : ∀ (xs : List ℕ) (acc : ℕ),
          natBitLen (xs.foldl (· + ·) acc) ≤ natBitLen acc + (encList encNat xs).length := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons a t ih =>
          intro acc
          simp only [List.foldl_cons, encList, List.length_cons, List.length_append]
          have h1 := ih (acc + a)
          have h2 := natBitLen_add_le_up acc a
          have h3 := natBitLen_le_encNat_length a
          omega
      have htake : (encList encNat (l.take k)).length ≤ (encList encNat l).length := by
        have h := encList_append_len encNat (l.take k) (l.drop k)
        rw [List.take_append_drop] at h
        have hge := encList_length_ge encNat (l.drop k)
        omega
      have hs0 : natBitLen s₀ ≤ N :=
        le_trans (natBitLen_le_encNat_length s₀)
          (le_trans (left_le_encProd_length encNat _ (s₀, l)) (right_le_encProd_length encUnit _ ((), s₀, l)))
      have hl : (encList encNat l).length ≤ N :=
        le_trans (right_le_encProd_length encNat _ (s₀, l)) (right_le_encProd_length encUnit _ ((), s₀, l))
      have hnb := hgen (l.take k) s₀
      have hen := encNat_length_le ((l.take k).foldl (· + ·) s₀)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [step]
      omega)
  have hprep : PolyTM (encList encNat) (encProd encUnit (encProd encNat (encList encNat))) (fun l => ((), 0, l)) :=
    PolyTM.pair (PolyTM.const _ encUnit ()) (PolyTM.pair (PolyTM.const _ encNat 0) (PolyTM.id (encList encNat)))
  refine PolyTM.of_eq (fun l => ?_) (PolyTM.comp hprep hfold)
  simp only [Function.comp_apply, step]
  have hsum : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp only [List.foldl_cons, List.sum_cons, ih]; omega
  simpa using hsum l 0

lemma rawPolyBitLen_polyTM : PolyTM encRawNormPoly encNat rawPolyBitLen := by
  have h1 : PolyTM encRawNormPoly (encList encRawIntEdge) Prod.fst :=
    (splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri)
  have h2 : PolyTM encRawNormPoly (encList encRawIntTri) Prod.snd :=
    (splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)
  have hf1 := PolyTM.comp (PolyTM.snd (eb := encUnit) (ec := encRawIntEdge)) rawEdgeBitLen_polyTM
  have hf2 := PolyTM.comp (PolyTM.snd (eb := encUnit) (ec := encRawIntTri)) rawTriBitLen_polyTM
  have hm1 := PolyTM.comp (PolyTM.pair (PolyTM.const _ encUnit ()) h1)
    (PolyTM.listMap splitEncRawIntEdge (f := fun _ e => rawEdgeBitLen e) (PolyTM.of_eq (fun _ => rfl) hf1))
  have hm2 := PolyTM.comp (PolyTM.pair (PolyTM.const _ encUnit ()) h2)
    (PolyTM.listMap splitEncRawIntTri (f := fun _ t => rawTriBitLen t) (PolyTM.of_eq (fun _ => rfl) hf2))
  have hs1 := PolyTM.comp hm1 listNatSum_polyTM
  have hs2 := PolyTM.comp hm2 listNatSum_polyTM
  have hres := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 1) hs1 PolyTM.natAdd) hs2 PolyTM.natAdd
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawNormConnBitSize_polyTM : PolyTM (encList encRawNormPoly) encNat rawNormConnBitSize := by
  have hlen := PolyTM.listLen splitEncRawNormPoly
  have hf : PolyTM (encProd encUnit encRawNormPoly) encNat (fun p => rawPolyBitLen p.2) :=
    PolyTM.comp (PolyTM.snd (eb := encUnit) (ec := encRawNormPoly)) rawPolyBitLen_polyTM
  have hmap := PolyTM.comp (PolyTM.pair (PolyTM.const _ encUnit ()) (PolyTM.id (encList encRawNormPoly)))
    (PolyTM.listMap splitEncRawNormPoly (f := fun _ P => rawPolyBitLen P) hf)
  have hsum := PolyTM.comp hmap listNatSum_polyTM
  exact PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 1) hlen PolyTM.natAdd) hsum PolyTM.natAdd

lemma rawNormConnBitSize_eq (inst : NormalizedConnInstance) :
    rawNormConnBitSize (normConnToRaw inst).2 = normConnBitSize inst := by
  rw [normConnBitSize_eq]
  unfold rawNormConnBitSize normConnToRaw
  simp only [List.length_map, List.length_finRange, List.map_map]
  congr 1
  have hsum_fin : ∀ (f : Fin inst.n → ℕ),
      ((List.finRange inst.n).map f).sum = ∑ i : Fin inst.n, f i := fun f => by
    rw [← Fin.sum_univ_def]
  rw [hsum_fin]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, rawPolyBitLen, normPolyToRaw, List.map_map]
  have he : (List.map (rawEdgeBitLen ∘ intEdgeToRaw) (inst.pieces i).edges).sum =
      (List.map (fun e => intBitLen e.a.re + intBitLen e.a.im + (intBitLen e.b.re + intBitLen e.b.im) + 1)
        (inst.pieces i).edges).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro e _
    simp [rawEdgeBitLen, rawGIntBitLen, rawIntBitLen, intEdgeToRaw, intBitLen]
  have ht : (List.map (rawTriBitLen ∘ intTriToRaw') (inst.pieces i).triangles).sum =
      (List.map (fun Δ =>
        intBitLen (Δ.v 0).re + intBitLen (Δ.v 0).im + (intBitLen (Δ.v 1).re + intBitLen (Δ.v 1).im) +
        (intBitLen (Δ.v 2).re + intBitLen (Δ.v 2).im) + 1) (inst.pieces i).triangles).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro Δ _
    simp [rawTriBitLen, rawGIntBitLen, rawIntBitLen, intTriToRaw', intBitLen]
  rw [he, ht]

/-! ## Section 3: Edge Offsets, `allEdges`, and `triPairs` -/

def rawEdgeOffsets (polys : List RawNormPoly) : List ℕ :=
  (polys.foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (0, [])).2.reverse

def rawEdgeEnds (polys : List RawNormPoly) : List ℕ :=
  (polys.foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, (st.1 + P.1.length) :: st.2)) (0, [])).2.reverse

def rawAllEdges (polys : List RawNormPoly) : List RawIntEdge :=
  polys.flatMap Prod.fst

abbrev RawTriPair := (ℕ × ℕ) × (ℕ × ℕ)
def encRawTriPair (p : RawTriPair) : List Bool :=
  (encNat p.1.1 ++ encNat p.1.2) ++ (encNat p.2.1 ++ encNat p.2.2)

lemma splitEncRawTriPair : HasPolySplitter encRawTriPair :=
  (splitEncNat.append splitEncNat).append (splitEncNat.append splitEncNat)

def rawTriPairs (polys : List RawNormPoly) (nRange : List ℕ) : List RawTriPair :=
  nRange.flatMap fun i =>
    nRange.flatMap fun j =>
      if i < j then
        let tiLen := (polys.getD i ([], [])).2.length
        let tjLen := (polys.getD j ([], [])).2.length
        (List.range tiLen).flatMap fun ti =>
          (List.range tjLen).map fun tj => ((i, ti), (j, tj))
      else []

lemma rawEdgeOffsets_polyTM : PolyTM (encList encRawNormPoly) (encList encNat) rawEdgeOffsets := by
  let S := ℕ × List ℕ
  let eS : S → List Bool := encProd encNat (encList encNat)
  let step : Unit × S × RawNormPoly → S := fun t => (t.2.1.1 + t.2.2.1.length, t.2.1.1 :: t.2.1.2)
  have hstep : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) eS step := by
    have hacc : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) encNat (fun t => t.2.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hlist : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) (encList encNat) (fun t => t.2.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hP1 : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) (encList encRawIntEdge) (fun t => t.2.2.1) :=
      PolyTM.comp (PolyTM.snd_of PolyTM.snd)
        ((splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri))
    exact PolyTM.pair (PolyTM.comp₂ hacc (PolyTM.comp hP1 (PolyTM.listLen splitEncRawIntEdge)) PolyTM.natAdd)
      (PolyTM.comp₂ hacc hlist (PolyTM.listCons encNat))
  have hfold := PolyTM.listFoldl splitEncRawNormPoly hstep
    (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 20 * Polynomial.X + Polynomial.C 16)
    (fun _ s₀ l k _ => by
      rcases s₀ with ⟨a₀, l₀⟩
      set N := (encProd encUnit (encProd eS (encList encRawNormPoly)) ((), (a₀, l₀), l)).length
      have htake_len : (encList encRawNormPoly (l.take k)).length ≤ (encList encRawNormPoly l).length := by
        have h := encList_append_len encRawNormPoly (l.take k) (l.drop k)
        rw [List.take_append_drop] at h
        have hge := encList_length_ge encRawNormPoly (l.drop k); omega
      have hl_enc : (encList encRawNormPoly l).length ≤ N :=
        le_trans (right_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length encUnit _ ((), (a₀, l₀), l))
      have htake_l : (l.take k).length ≤ N := by
        have h1 := encList_length_ge encRawNormPoly l
        simp only [List.length_take]; omega
      have ha0 : natBitLen a₀ ≤ N :=
        le_trans (natBitLen_le_encNat_length a₀)
          (le_trans (left_le_encProd_length encNat _ (a₀, l₀))
            (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length encUnit _ ((), (a₀, l₀), l))))
      have hl0 : (encList encNat l₀).length ≤ N :=
        le_trans (right_le_encProd_length encNat _ (a₀, l₀))
          (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length encUnit _ ((), (a₀, l₀), l)))
      have hgen : ∀ (xs : List RawNormPoly) (a : ℕ) (acc : List ℕ),
          a + (encList encRawNormPoly xs).length ≤ a₀ + N →
          let r := xs.foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (a, acc)
          r.1 ≤ a₀ + N ∧
          (encList encNat r.2).length ≤ (encList encNat acc).length + xs.length * (4 * N + 8) := by
        intro xs
        induction xs with
        | nil => intro a acc hle; simp; omega
        | cons P t ih =>
          intro a acc hle
          simp only [List.foldl_cons, List.length_cons, encList, List.length_append] at hle ⊢
          have hP1 : P.1.length ≤ (encRawNormPoly P).length := by
            have := encList_length_ge encRawIntEdge P.1
            unfold encRawNormPoly; rw [List.length_append]; omega
          obtain ⟨h1, h2⟩ := ih (a + P.1.length) (a :: acc) (by omega)
          have ha_len : (encNat a).length ≤ 4 * N + 7 := by
            have he := encNat_length_le a
            have hnb1 : natBitLen a ≤ natBitLen (a₀ + N) := natBitLen_mono_up (by omega)
            have hnb2 := natBitLen_add_le_up a₀ N
            have hnb3 : natBitLen N ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 N; omega
            omega
          have hcons : (encList encNat (a :: acc)).length ≤ (encList encNat acc).length + (4 * N + 8) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul : (t.length + 1) * (4 * N + 8) = t.length * (4 * N + 8) + (4 * N + 8) := by ring
          exact ⟨h1, by omega⟩
      obtain ⟨h1, h2⟩ := hgen (l.take k) a₀ l₀ (by omega)
      dsimp only [eS, step] at h1 h2 ⊢
      rw [encProd_length]
      have ha_end : (encNat ((l.take k).foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (a₀, l₀)).1).length ≤
          4 * N + 7 := by
        have he := encNat_length_le ((l.take k).foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (a₀, l₀)).1
        have hnb1 : natBitLen _ ≤ natBitLen (a₀ + N) := natBitLen_mono_up h1
        have hnb2 := natBitLen_add_le_up a₀ N
        have hnb3 : natBitLen N ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 N; omega
        omega
      have hmul : (l.take k).length * (4 * N + 8) ≤ N * (4 * N + 8) := Nat.mul_le_mul_right _ htake_l
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hprep : PolyTM (encList encRawNormPoly) (encProd encUnit (encProd eS (encList encRawNormPoly)))
      (fun l => ((), (0, []), l)) :=
    PolyTM.pair (PolyTM.const _ encUnit ()) (PolyTM.pair (PolyTM.const _ eS (0, [])) (PolyTM.id (encList encRawNormPoly)))
  have hres := PolyTM.comp (PolyTM.snd_of (PolyTM.comp hprep hfold)) (PolyTM.listReverse splitEncNat)
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawEdgeEnds_polyTM : PolyTM (encList encRawNormPoly) (encList encNat) rawEdgeEnds := by
  let S := ℕ × List ℕ
  let eS : S → List Bool := encProd encNat (encList encNat)
  let step : Unit × S × RawNormPoly → S := fun t =>
    let nxt := t.2.1.1 + t.2.2.1.length
    (nxt, nxt :: t.2.1.2)
  have hstep : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) eS step := by
    have hacc : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) encNat (fun t => t.2.1.1) :=
      PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)
    have hlist : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) (encList encNat) (fun t => t.2.1.2) :=
      PolyTM.snd_of (PolyTM.fst_of PolyTM.snd)
    have hP1 : PolyTM (encProd encUnit (encProd eS encRawNormPoly)) (encList encRawIntEdge) (fun t => t.2.2.1) :=
      PolyTM.comp (PolyTM.snd_of PolyTM.snd)
        ((splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri))
    have hnxt := PolyTM.comp₂ hacc (PolyTM.comp hP1 (PolyTM.listLen splitEncRawIntEdge)) PolyTM.natAdd
    exact PolyTM.pair hnxt (PolyTM.comp₂ hnxt hlist (PolyTM.listCons encNat))
  have hfold := PolyTM.listFoldl splitEncRawNormPoly hstep
    (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 20 * Polynomial.X + Polynomial.C 16)
    (fun _ s₀ l k _ => by
      rcases s₀ with ⟨a₀, l₀⟩
      set N := (encProd encUnit (encProd eS (encList encRawNormPoly)) ((), (a₀, l₀), l)).length
      have htake_len : (encList encRawNormPoly (l.take k)).length ≤ (encList encRawNormPoly l).length := by
        have h := encList_append_len encRawNormPoly (l.take k) (l.drop k)
        rw [List.take_append_drop] at h
        have hge := encList_length_ge encRawNormPoly (l.drop k); omega
      have hl_enc : (encList encRawNormPoly l).length ≤ N :=
        le_trans (right_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length encUnit _ ((), (a₀, l₀), l))
      have htake_l : (l.take k).length ≤ N := by
        have h1 := encList_length_ge encRawNormPoly l
        simp only [List.length_take]; omega
      have ha0 : natBitLen a₀ ≤ N :=
        le_trans (natBitLen_le_encNat_length a₀)
          (le_trans (left_le_encProd_length encNat _ (a₀, l₀))
            (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length encUnit _ ((), (a₀, l₀), l))))
      have hl0 : (encList encNat l₀).length ≤ N :=
        le_trans (right_le_encProd_length encNat _ (a₀, l₀))
          (le_trans (left_le_encProd_length eS _ ((a₀, l₀), l)) (right_le_encProd_length encUnit _ ((), (a₀, l₀), l)))
      have hgen : ∀ (xs : List RawNormPoly) (a : ℕ) (acc : List ℕ),
          a + (encList encRawNormPoly xs).length ≤ a₀ + N →
          let r := xs.foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, (st.1 + P.1.length) :: st.2)) (a, acc)
          r.1 ≤ a₀ + N ∧
          (encList encNat r.2).length ≤ (encList encNat acc).length + xs.length * (4 * N + 8) := by
        intro xs
        induction xs with
        | nil => intro a acc hle; simp; omega
        | cons P t ih =>
          intro a acc hle
          simp only [List.foldl_cons, List.length_cons, encList, List.length_append] at hle ⊢
          have hP1 : P.1.length ≤ (encRawNormPoly P).length := by
            have := encList_length_ge encRawIntEdge P.1
            unfold encRawNormPoly; rw [List.length_append]; omega
          obtain ⟨h1, h2⟩ := ih (a + P.1.length) ((a + P.1.length) :: acc) (by omega)
          have ha_len : (encNat (a + P.1.length)).length ≤ 4 * N + 7 := by
            have he := encNat_length_le (a + P.1.length)
            have hnb1 : natBitLen (a + P.1.length) ≤ natBitLen (a₀ + N) := natBitLen_mono_up (by omega)
            have hnb2 := natBitLen_add_le_up a₀ N
            have hnb3 : natBitLen N ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 N; omega
            omega
          have hcons : (encList encNat ((a + P.1.length) :: acc)).length ≤ (encList encNat acc).length + (4 * N + 8) := by
            simp only [encList, List.length_cons, List.length_append]; omega
          have hmul : (t.length + 1) * (4 * N + 8) = t.length * (4 * N + 8) + (4 * N + 8) := by ring
          exact ⟨h1, by omega⟩
      obtain ⟨h1, h2⟩ := hgen (l.take k) a₀ l₀ (by omega)
      dsimp only [eS, step] at h1 h2 ⊢
      rw [encProd_length]
      have ha_end : (encNat ((l.take k).foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, (st.1 + P.1.length) :: st.2)) (a₀, l₀)).1).length ≤
          4 * N + 7 := by
        have he := encNat_length_le ((l.take k).foldl (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, (st.1 + P.1.length) :: st.2)) (a₀, l₀)).1
        have hnb1 : natBitLen _ ≤ natBitLen (a₀ + N) := natBitLen_mono_up h1
        have hnb2 := natBitLen_add_le_up a₀ N
        have hnb3 : natBitLen N ≤ N + 1 := by unfold natBitLen; have := Nat.log_le_self 2 N; omega
        omega
      have hmul : (l.take k).length * (4 * N + 8) ≤ N * (4 * N + 8) := Nat.mul_le_mul_right _ htake_l
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hprep : PolyTM (encList encRawNormPoly) (encProd encUnit (encProd eS (encList encRawNormPoly)))
      (fun l => ((), (0, []), l)) :=
    PolyTM.pair (PolyTM.const _ encUnit ()) (PolyTM.pair (PolyTM.const _ eS (0, [])) (PolyTM.id (encList encRawNormPoly)))
  have hres := PolyTM.comp (PolyTM.snd_of (PolyTM.comp hprep hfold)) (PolyTM.listReverse splitEncNat)
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawAllEdges_polyTM : PolyTM (encList encRawNormPoly) (encList encRawIntEdge) rawAllEdges := by
  have hf := PolyTM.listFlatMap (ea := encUnit) splitEncRawNormPoly (f := fun _ (P : RawNormPoly) => P.1)
    (PolyTM.comp (PolyTM.snd (eb := encUnit) (ec := encRawNormPoly))
      ((splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri)))
  have hres := PolyTM.comp (PolyTM.pair (PolyTM.const _ encUnit ()) (PolyTM.id (encList encRawNormPoly))) hf
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawTriPairs_polyTM :
    PolyTM (encProd (encList encRawNormPoly) (encList encNat)) (encList encRawTriPair)
      (fun p => rawTriPairs p.1 p.2) := by
  let e1 := encProd (encList encRawNormPoly) (encList encNat)
  -- Given `((polys, nRange), i)` and `j`, build the inner list of `(i, ti, j, tj)`.
  let inner2 : (List RawNormPoly × ℕ) × ℕ → List RawTriPair := fun q =>
    if q.1.2 < q.2 then
      let tiLen := (q.1.1.getD q.1.2 ([], [])).2.length
      let tjLen := (q.1.1.getD q.2 ([], [])).2.length
      (List.range tiLen).flatMap fun ti =>
        (List.range tjLen).map fun tj => ((q.1.2, ti), (q.2, tj))
    else []
  have hinner2 : PolyTM (encProd (encProd (encList encRawNormPoly) encNat) encNat) (encList encRawTriPair) inner2 := by
    let E2 := encProd (encProd (encList encRawNormPoly) encNat) encNat
    have hpolys : PolyTM E2 (encList encRawNormPoly) (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
    have hi : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
    have hj : PolyTM E2 encNat (fun q => q.2) := PolyTM.snd
    have hcond : PolyTM E2 encBool (fun q => decide (q.1.2 < q.2)) := PolyTM.comp₂ hi hj PolyTM.natBlt
    have hpi : PolyTM E2 encRawNormPoly (fun q => q.1.1.getD q.1.2 ([], [])) :=
      PolyTM.comp₂ hpolys hi (PolyTM.listGetD splitEncRawNormPoly ([], []))
    have hpj : PolyTM E2 encRawNormPoly (fun q => q.1.1.getD q.2 ([], [])) :=
      PolyTM.comp₂ hpolys hj (PolyTM.listGetD splitEncRawNormPoly ([], []))
    have htiLen : PolyTM E2 encNat (fun q => (q.1.1.getD q.1.2 ([], [])).2.length) :=
      PolyTM.comp (PolyTM.comp hpi ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)))
        (PolyTM.listLen splitEncRawIntTri)
    have htjLen : PolyTM E2 encNat (fun q => (q.1.1.getD q.2 ([], [])).2.length) :=
      PolyTM.comp (PolyTM.comp hpj ((splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)))
        (PolyTM.listLen splitEncRawIntTri)
    have hget_tri_le : ∀ (polys : List RawNormPoly) (idx : ℕ),
        (polys.getD idx ([], [])).2.length ≤ (encList encRawNormPoly polys).length := fun polys idx => by
      by_cases h : idx < polys.length
      · rw [List.getD_eq_getElem _ _ h]
        have h1 := encList_length_ge encRawIntTri (polys[idx]'h).2
        have h2 : (encList encRawIntTri (polys[idx]'h).2).length ≤ (encRawNormPoly (polys[idx]'h)).length := by
          unfold encRawNormPoly; rw [List.length_append]; omega
        have h3 := encA_le_encList encRawNormPoly (List.getElem_mem h)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; simp
    have htiRange : PolyTM E2 (encList encNat) (fun q => List.range (q.1.1.getD q.1.2 ([], [])).2.length) :=
      PolyTM.listRange htiLen Polynomial.X (fun q => by
        simp only [Polynomial.eval_X]
        have h1 := hget_tri_le q.1.1 q.1.2
        have h2 : (encList encRawNormPoly q.1.1).length ≤ (E2 q).length :=
          le_trans (left_le_encProd_length _ encNat q.1) (left_le_encProd_length _ encNat q)
        omega)
    have htjRange : PolyTM E2 (encList encNat) (fun q => List.range (q.1.1.getD q.2 ([], [])).2.length) :=
      PolyTM.listRange htjLen Polynomial.X (fun q => by
        simp only [Polynomial.eval_X]
        have h1 := hget_tri_le q.1.1 q.2
        have h2 : (encList encRawNormPoly q.1.1).length ≤ (E2 q).length :=
          le_trans (left_le_encProd_length _ encNat q.1) (left_le_encProd_length _ encNat q)
        omega)
    -- Map tj over tjRange with context `((i, j), ti)`
    let eCtxTJ := encProd (encProd encNat encNat) encNat
    let eTJ := encProd eCtxTJ encNat
    have hmkTP : PolyTM eTJ encRawTriPair (fun p => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) := by
      have hi_ : PolyTM eTJ encNat (fun p => p.1.1.1) := PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
      have hti_ : PolyTM eTJ encNat (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
      have hj_ : PolyTM eTJ encNat (fun p => p.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
      have htj_ : PolyTM eTJ encNat (fun p => p.2) := PolyTM.snd
      have h1 := PolyTM.concat hi_ hti_
      have h2 := PolyTM.concat hj_ htj_
      have h12 := PolyTM.concat h1 h2
      exact PolyTM.of_eq (fun _ => rfl) h12
    have hmapTJ : PolyTM (encProd eCtxTJ (encList encNat)) (encList encRawTriPair)
        (fun t => t.2.map fun tj => ((t.1.1.1, t.1.2), (t.1.1.2, tj))) :=
      PolyTM.listMap splitEncNat (f := fun (c : (ℕ × ℕ) × ℕ) (tj : ℕ) => ((c.1.1, c.2), (c.1.2, tj))) hmkTP
    -- FlatMap ti over tiRange with context `((i, j), tjRange)`
    let eCtxTI := encProd (encProd encNat encNat) (encList encNat)
    have hflatTI : PolyTM (encProd eCtxTI (encList encNat)) (encList encRawTriPair)
        (fun t => t.2.flatMap fun ti => t.1.2.map fun tj => ((t.1.1.1, ti), (t.1.1.2, tj))) :=
      PolyTM.listFlatMap splitEncNat (f := fun (c : (ℕ × ℕ) × List ℕ) (ti : ℕ) => c.2.map fun tj => ((c.1.1, ti), (c.1.2, tj)))
        (PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) PolyTM.snd) (PolyTM.snd_of PolyTM.fst)) hmapTJ)
    have hthen : PolyTM E2 (encList encRawTriPair)
        (fun q => (List.range (q.1.1.getD q.1.2 ([], [])).2.length).flatMap fun ti =>
          (List.range (q.1.1.getD q.2 ([], [])).2.length).map fun tj => ((q.1.2, ti), (q.2, tj))) := by
      have h := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.pair hi hj) htjRange) htiRange) hflatTI
      exact PolyTM.of_eq (fun _ => rfl) h
    exact PolyTM.of_eq (fun q => by simp [inner2]) (PolyTM.ite hcond hthen (PolyTM.listNil E2 encRawTriPair))
  -- FlatMap j over nRange with context `(polys, i)`
  have hflatJ : PolyTM (encProd (encProd (encList encRawNormPoly) encNat) (encList encNat)) (encList encRawTriPair)
      (fun t => t.2.flatMap fun j => inner2 (t.1, j)) :=
    PolyTM.listFlatMap splitEncNat (f := fun c j => inner2 (c, j)) hinner2
  -- FlatMap i over nRange with context `(polys, nRange)`
  have hflatI : PolyTM (encProd e1 (encList encNat)) (encList encRawTriPair)
      (fun t => t.2.flatMap fun i => t.1.2.flatMap fun j => inner2 ((t.1.1, i), j)) := by
    have hsub := PolyTM.comp (PolyTM.pair (PolyTM.pair (PolyTM.fst_of PolyTM.fst) PolyTM.snd) (PolyTM.snd_of PolyTM.fst)) hflatJ
    exact PolyTM.listFlatMap splitEncNat (f := fun (c : List RawNormPoly × List ℕ) (i : ℕ) => c.2.flatMap fun j => inner2 ((c.1, i), j))
      (PolyTM.of_eq (fun _ => rfl) hsub)
  have hres := PolyTM.comp (PolyTM.pair (PolyTM.id e1) PolyTM.snd) hflatI
  exact PolyTM.of_eq (fun _ => rfl) hres

lemma rawEdgeOffsets_eq (inst : NormalizedConnInstance) :
    rawEdgeOffsets (normConnToRaw inst).2 = (List.finRange inst.n).map (edgeOffset inst) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ inst.n),
      let r := ((List.finRange k).map (fun i => normPolyToRaw (inst.pieces ⟨i.1, by omega⟩))).foldl
        (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (0, [])
      r.1 = (∑ i : Fin inst.n, if i.1 < k then (inst.pieces i).edges.length else 0) ∧
      r.2.reverse = (List.finRange k).map (fun i => edgeOffset inst ⟨i.1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp [List.finRange]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hfr : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [⟨k, Nat.lt_succ_self k⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          simp only [List.length_finRange] at hi
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik])]; ext; simp
          · have heq : i = k := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            ext; simp
      rw [hfr, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmap_eq : ((List.finRange k).map Fin.castSucc).map (fun i => normPolyToRaw (inst.pieces ⟨i.1, by omega⟩)) =
          (List.finRange k).map (fun i => normPolyToRaw (inst.pieces ⟨i.1, by omega⟩)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      dsimp only at h1 h2 ⊢
      constructor
      · rw [h1]
        simp only [normPolyToRaw, List.length_map]
        have hsplit : (∑ i : Fin inst.n, if i.1 < k + 1 then (inst.pieces i).edges.length else 0) =
            (∑ i : Fin inst.n, if i.1 < k then (inst.pieces i).edges.length else 0) +
            (inst.pieces ⟨k, hk⟩).edges.length := by
          have hite : ∀ i : Fin inst.n,
              (if i.1 < k + 1 then (inst.pieces i).edges.length else 0) =
              (if i.1 < k then (inst.pieces i).edges.length else 0) +
              (if i = ⟨k, hk⟩ then (inst.pieces i).edges.length else 0) := fun i => by
            by_cases hlt : i.1 < k
            · have hne : i ≠ ⟨k, hk⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
              have hlt1 : i.1 < k + 1 := by omega
              simp [hlt, hlt1, hne]
            · by_cases heq : i.1 = k
              · have hi : i = ⟨k, hk⟩ := Fin.ext heq
                subst hi; simp
              · have hne : i ≠ ⟨k, hk⟩ := fun he => heq (congrArg Fin.val he)
                have hnot1 : ¬ i.1 < k + 1 := by omega
                simp [hlt, hnot1, hne]
          simp_rw [hite, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        omega
      · rw [List.reverse_cons, h2, h1, List.map_append, List.map_singleton, List.map_map]
        rfl
  unfold rawEdgeOffsets normConnToRaw
  exact (hgen inst.n le_rfl).2

lemma rawEdgeEnds_eq (inst : NormalizedConnInstance) :
    rawEdgeEnds (normConnToRaw inst).2 =
      (List.finRange inst.n).map (fun i => edgeOffset inst i + (inst.pieces i).edges.length) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ inst.n),
      let r := ((List.finRange k).map (fun i => normPolyToRaw (inst.pieces ⟨i.1, by omega⟩))).foldl
        (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, (st.1 + P.1.length) :: st.2)) (0, [])
      r.1 = (∑ i : Fin inst.n, if i.1 < k then (inst.pieces i).edges.length else 0) ∧
      r.2.reverse = (List.finRange k).map (fun i =>
        edgeOffset inst ⟨i.1, by omega⟩ + (inst.pieces ⟨i.1, by omega⟩).edges.length) := by
    intro k
    induction k with
    | zero => intro _; simp [List.finRange]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hfr : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [⟨k, Nat.lt_succ_self k⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          simp only [List.length_finRange] at hi
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik])]; ext; simp
          · have heq : i = k := by omega
            subst heq; rw [List.getElem_append_right (by simp)]; ext; simp
      rw [hfr, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmap_eq : ((List.finRange k).map Fin.castSucc).map (fun i => normPolyToRaw (inst.pieces ⟨i.1, by omega⟩)) =
          (List.finRange k).map (fun i => normPolyToRaw (inst.pieces ⟨i.1, by omega⟩)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      dsimp only at h1 h2 ⊢
      constructor
      · rw [h1]
        simp only [normPolyToRaw, List.length_map]
        have hsplit : (∑ i : Fin inst.n, if i.1 < k + 1 then (inst.pieces i).edges.length else 0) =
            (∑ i : Fin inst.n, if i.1 < k then (inst.pieces i).edges.length else 0) +
            (inst.pieces ⟨k, hk⟩).edges.length := by
          have hite : ∀ i : Fin inst.n,
              (if i.1 < k + 1 then (inst.pieces i).edges.length else 0) =
              (if i.1 < k then (inst.pieces i).edges.length else 0) +
              (if i = ⟨k, hk⟩ then (inst.pieces i).edges.length else 0) := fun i => by
            by_cases hlt : i.1 < k
            · have hne : i ≠ ⟨k, hk⟩ := fun he => by have := congrArg Fin.val he; simp at this; omega
              have hlt1 : i.1 < k + 1 := by omega
              simp [hlt, hlt1, hne]
            · by_cases heq : i.1 = k
              · have hi : i = ⟨k, hk⟩ := Fin.ext heq; subst hi; simp
              · have hne : i ≠ ⟨k, hk⟩ := fun he => heq (congrArg Fin.val he)
                have hnot1 : ¬ i.1 < k + 1 := by omega
                simp [hlt, hnot1, hne]
          simp_rw [hite, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        omega
      · rw [List.reverse_cons, h2, h1, List.map_append, List.map_singleton, List.map_map]
        simp [normPolyToRaw, edgeOffset]
        exact fun _ => rfl
  unfold rawEdgeEnds normConnToRaw
  exact (hgen inst.n le_rfl).2

lemma rawAllEdges_eq (inst : NormalizedConnInstance) :
    rawAllEdges (normConnToRaw inst).2 = inst.allEdges.map intEdgeToRaw := by
  unfold rawAllEdges normConnToRaw NormalizedConnInstance.allEdges
  rw [List.flatMap_map, List.map_flatMap]
  rfl

lemma rawTriPairs_eq (inst : NormalizedConnInstance) :
    rawTriPairs (normConnToRaw inst).2 (List.range inst.n) =
      inst.triPairs.map (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1))) := by
  unfold rawTriPairs NormalizedConnInstance.triPairs
  rw [← finRange_map_val inst.n, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro i _
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro j _
  by_cases h : i < j
  · have hv : i.1 < j.1 := h
    rw [if_pos hv, dif_pos h]
    have hgi : ((normConnToRaw inst).2.getD i.1 ([], [])).2.length = (inst.pieces i).triangles.length := by
      unfold normConnToRaw
      rw [List.getD_eq_getElem _ _ (by simp [i.2])]
      simp [normPolyToRaw]
    have hgj : ((normConnToRaw inst).2.getD j.1 ([], [])).2.length = (inst.pieces j).triangles.length := by
      unfold normConnToRaw
      rw [List.getD_eq_getElem _ _ (by simp [j.2])]
      simp [normPolyToRaw]
    dsimp only
    rw [hgi, hgj]
    rw [← finRange_map_val (inst.pieces i).triangles.length, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro ti _
    rw [← finRange_map_val (inst.pieces j).triangles.length, List.map_map, List.map_map]
    rfl
  · have hv : ¬ i.1 < j.1 := h
    rw [if_neg hv, dif_neg h]; rfl

/-! ## Section 4: `RawParams` Bundle & `buildRawParams_polyTM` -/

abbrev RawDims := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
abbrev RawWidths := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
abbrev RawOffs1 := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
abbrev RawOffs2 := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
abbrev RawScalars := (RawDims × RawWidths) × (RawOffs1 × RawOffs2)

abbrev RawTab1 := (List ℕ × List ℕ) × List RawIntEdge
abbrev RawTab2 := List RawTriPair × List RawNormPoly
abbrev RawTables := RawTab1 × RawTab2

abbrev RawRng1 := (List ℕ × List ℕ) × (List ℕ × List ℕ)
abbrev RawRng2 := (List ℕ × List ℕ) × (List ℕ × List ℕ)
abbrev RawRng3 := (List ℕ × List ℕ) × List ℕ
abbrev RawRanges := RawRng1 × (RawRng2 × RawRng3)

abbrev RawParams := RawScalars × (RawTables × RawRanges)

def encRawDims : RawDims → List Bool := encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encNat encNat))
def encRawWidths : RawWidths → List Bool := encRawDims
def encRawOffs1 : RawOffs1 → List Bool := encRawDims
def encRawOffs2 : RawOffs2 → List Bool := encRawDims
def encRawScalars : RawScalars → List Bool := encProd (encProd encRawDims encRawWidths) (encProd encRawOffs1 encRawOffs2)
def encRawTab1 : RawTab1 → List Bool := encProd (encProd (encList encNat) (encList encNat)) (encList encRawIntEdge)
def encRawTab2 : RawTab2 → List Bool := encProd (encList encRawTriPair) (encList encRawNormPoly)
def encRawTables : RawTables → List Bool := encProd encRawTab1 encRawTab2
def encRawRng1 : RawRng1 → List Bool := encProd (encProd (encList encNat) (encList encNat)) (encProd (encList encNat) (encList encNat))
def encRawRng2 : RawRng2 → List Bool := encRawRng1
def encRawRng3 : RawRng3 → List Bool := encProd (encProd (encList encNat) (encList encNat)) (encList encNat)
def encRawRanges : RawRanges → List Bool := encProd encRawRng1 (encProd encRawRng2 encRawRng3)
def encRawParams : RawParams → List Bool := encProd encRawScalars (encProd encRawTables encRawRanges)

-- Clean projections
abbrev rpN (P : RawParams) : ℕ := P.1.1.1.1.1
abbrev rpM (P : RawParams) : ℕ := P.1.1.1.1.2
abbrev rpP (P : RawParams) : ℕ := P.1.1.1.2.1.1
abbrev rpK (P : RawParams) : ℕ := P.1.1.1.2.1.2
abbrev rpD (P : RawParams) : ℕ := P.1.1.1.2.2.1
abbrev rpWit (P : RawParams) : ℕ := P.1.1.1.2.2.2

abbrev rpBz (P : RawParams) : ℕ := P.1.1.2.1.1
abbrev rpBx (P : RawParams) : ℕ := P.1.1.2.1.2
abbrev rpW (P : RawParams) : ℕ := P.1.1.2.2.1.1
abbrev rpWN (P : RawParams) : ℕ := P.1.1.2.2.1.2
abbrev rpWM (P : RawParams) : ℕ := P.1.1.2.2.2.1
abbrev rpWK (P : RawParams) : ℕ := P.1.1.2.2.2.2

abbrev rpOffDepth (P : RawParams) : ℕ := P.1.2.1.1.1
abbrev rpOffPEdge (P : RawParams) : ℕ := P.1.2.1.1.2
abbrev rpOffCEdge (P : RawParams) : ℕ := P.1.2.1.2.1.1
abbrev rpOffZRe (P : RawParams) : ℕ := P.1.2.1.2.1.2
abbrev rpOffZIm (P : RawParams) : ℕ := P.1.2.1.2.2.1
abbrev rpOffKappa (P : RawParams) : ℕ := P.1.2.1.2.2.2

abbrev rpOffAlpha (P : RawParams) : ℕ := P.1.2.2.1.1
abbrev rpOffOwner (P : RawParams) : ℕ := P.1.2.2.1.2
abbrev rpOffSide (P : RawParams) : ℕ := P.1.2.2.2.1.1
abbrev rpOffRows (P : RawParams) : ℕ := P.1.2.2.2.1.2
abbrev rpOffDelta (P : RawParams) : ℕ := P.1.2.2.2.2.1
abbrev rpOffX (P : RawParams) : ℕ := P.1.2.2.2.2.2

abbrev rpEdgeOffs (P : RawParams) : List ℕ := P.2.1.1.1.1
abbrev rpEdgeEnds (P : RawParams) : List ℕ := P.2.1.1.1.2
abbrev rpAllEdges (P : RawParams) : List RawIntEdge := P.2.1.1.2
abbrev rpTriPairs (P : RawParams) : List RawTriPair := P.2.1.2.1
abbrev rpPieces (P : RawParams) : List RawNormPoly := P.2.1.2.2

abbrev rpNRange (P : RawParams) : List ℕ := P.2.2.1.1.1
abbrev rpN1Range (P : RawParams) : List ℕ := P.2.2.1.1.2
abbrev rpMRange (P : RawParams) : List ℕ := P.2.2.1.2.1
abbrev rpPRange (P : RawParams) : List ℕ := P.2.2.1.2.2
abbrev rpKRange (P : RawParams) : List ℕ := P.2.2.2.1.1.1
abbrev rpDRange (P : RawParams) : List ℕ := P.2.2.2.1.1.2
abbrev rpWRange (P : RawParams) : List ℕ := P.2.2.2.1.2.1
abbrev rpWNRange (P : RawParams) : List ℕ := P.2.2.2.1.2.2
abbrev rpWMRange (P : RawParams) : List ℕ := P.2.2.2.2.1.1
abbrev rpWKRange (P : RawParams) : List ℕ := P.2.2.2.2.1.2
abbrev rpW2Range (P : RawParams) : List ℕ := P.2.2.2.2.2

-- PolyTM projections on `RawParams`
lemma rpN_polyTM : PolyTM encRawParams encNat rpN := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
lemma rpM_polyTM : PolyTM encRawParams encNat rpM := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)))
lemma rpP_polyTM : PolyTM encRawParams encNat rpP := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))))
lemma rpK_polyTM : PolyTM encRawParams encNat rpK := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))))
lemma rpD_polyTM : PolyTM encRawParams encNat rpD := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))))
lemma rpWit_polyTM : PolyTM encRawParams encNat rpWit := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst))))

lemma rpBz_polyTM : PolyTM encRawParams encNat rpBz := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
lemma rpBx_polyTM : PolyTM encRawParams encNat rpBx := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)))
lemma rpW_polyTM : PolyTM encRawParams encNat rpW := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))
lemma rpWN_polyTM : PolyTM encRawParams encNat rpWN := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))
lemma rpWM_polyTM : PolyTM encRawParams encNat rpWM := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))
lemma rpWK_polyTM : PolyTM encRawParams encNat rpWK := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst))))

lemma rpOffDepth_polyTM : PolyTM encRawParams encNat rpOffDepth := PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)))
lemma rpOffPEdge_polyTM : PolyTM encRawParams encNat rpOffPEdge := PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)))
lemma rpOffCEdge_polyTM : PolyTM encRawParams encNat rpOffCEdge := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))))
lemma rpOffZRe_polyTM : PolyTM encRawParams encNat rpOffZRe := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))))
lemma rpOffZIm_polyTM : PolyTM encRawParams encNat rpOffZIm := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))))
lemma rpOffKappa_polyTM : PolyTM encRawParams encNat rpOffKappa := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst))))

lemma rpOffAlpha_polyTM : PolyTM encRawParams encNat rpOffAlpha := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
lemma rpOffOwner_polyTM : PolyTM encRawParams encNat rpOffOwner := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst)))
lemma rpOffSide_polyTM : PolyTM encRawParams encNat rpOffSide := PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))
lemma rpOffRows_polyTM : PolyTM encRawParams encNat rpOffRows := PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))
lemma rpOffDelta_polyTM : PolyTM encRawParams encNat rpOffDelta := PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))
lemma rpOffX_polyTM : PolyTM encRawParams encNat rpOffX := PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.fst))))

lemma rpEdgeOffs_polyTM : PolyTM encRawParams (encList encNat) rpEdgeOffs :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))
lemma rpEdgeEnds_polyTM : PolyTM encRawParams (encList encNat) rpEdgeEnds :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd)))
lemma rpAllEdges_polyTM : PolyTM encRawParams (encList encRawIntEdge) rpAllEdges :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of PolyTM.snd))
lemma rpTriPairs_polyTM : PolyTM encRawParams (encList encRawTriPair) rpTriPairs :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))
lemma rpPieces_polyTM : PolyTM encRawParams (encList encRawNormPoly) rpPieces :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of PolyTM.snd))

lemma rpNRange_polyTM : PolyTM encRawParams (encList encNat) rpNRange :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma rpN1Range_polyTM : PolyTM encRawParams (encList encNat) rpN1Range :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma rpMRange_polyTM : PolyTM encRawParams (encList encNat) rpMRange :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma rpPRange_polyTM : PolyTM encRawParams (encList encNat) rpPRange :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of PolyTM.snd)))
lemma rpKRange_polyTM : PolyTM encRawParams (encList encNat) rpKRange :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma rpDRange_polyTM : PolyTM encRawParams (encList encNat) rpDRange :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma rpWRange_polyTM : PolyTM encRawParams (encList encNat) rpWRange :=
  PolyTM.fst_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma rpWNRange_polyTM : PolyTM encRawParams (encList encNat) rpWNRange :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma rpWMRange_polyTM : PolyTM encRawParams (encList encNat) rpWMRange :=
  PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma rpWKRange_polyTM : PolyTM encRawParams (encList encNat) rpWKRange :=
  PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd))))
lemma rpW2Range_polyTM : PolyTM encRawParams (encList encNat) rpW2Range :=
  PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of (PolyTM.snd_of PolyTM.snd)))

def buildRawParams (r : RawNormConn) : RawParams :=
  let polys := r.2
  let n := polys.length
  let nRange := List.range n
  let allEdges := rawAllEdges polys
  let m := allEdges.length
  let triPairs := rawTriPairs polys nRange
  let p := triPairs.length
  let k := 4 * (n - 1) + 3 * p + 2
  let d := 2 * n - 1
  let bs := rawNormConnBitSize polys
  let bz := 2 * n * (2 * bs + 3) + 2
  let ba := bz + 4 * bs + 10
  let bb := 2 * bz + 4 * bs + 10
  let bx := d * d + d * ba + 2
  let w := 2 * d + ba + bx + bb + (n + 1) * bz + 10
  let wn := natBitLen n
  let wm := natBitLen m
  let wk := natBitLen k
  let offDepth := n * wn
  let offPEdge := offDepth + n * wn
  let offCEdge := offPEdge + n * wm
  let offZRe := offCEdge + n * wm
  let offZIm := offZRe + n * (bz + 1)
  let offKappa := offZIm + n * (bz + 1)
  let offAlpha := offKappa + n * bz
  let offOwner := offAlpha + n * m
  let offSide := offOwner + p
  let offRows := offSide + p * 2
  let offDelta := offRows + d * wk
  let offX := offDelta + (bx + 1)
  let wit := offX + d * d * (bx + 1)
  let dims : RawDims := ((n, m), ((p, k), (d, wit)))
  let widths : RawWidths := ((bz, bx), ((w, wn), (wm, wk)))
  let offs1 : RawOffs1 := ((offDepth, offPEdge), ((offCEdge, offZRe), (offZIm, offKappa)))
  let offs2 : RawOffs2 := ((offAlpha, offOwner), ((offSide, offRows), (offDelta, offX)))
  let tabs : RawTables := (((rawEdgeOffsets polys, rawEdgeEnds polys), allEdges), (triPairs, polys))
  let rngs : RawRanges :=
    (((nRange, List.range (n - 1)), (List.range m, List.range p)),
     (((List.range k, List.range d), (List.range w, List.range wn)),
      ((List.range wm, List.range wk), List.range 2)))
  (((dims, widths), (offs1, offs2)), (tabs, rngs))

lemma buildRawParams_polyTM : PolyTM encRawNormConn encRawParams buildRawParams := by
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
  have hn1Range : PolyTM encRawNormConn (encList encNat) (fun r => List.range (r.2.length - 1)) :=
    PolyTM.listRange (PolyTM.comp hn PolyTM.natPred) Polynomial.X (fun r => by
      simp only [Polynomial.eval_X]; have := hn_le r; omega)
  have hallEdges : PolyTM encRawNormConn (encList encRawIntEdge) (fun r => rawAllEdges r.2) :=
    PolyTM.comp hpolys rawAllEdges_polyTM
  have hm : PolyTM encRawNormConn encNat (fun r => (rawAllEdges r.2).length) :=
    PolyTM.comp hallEdges (PolyTM.listLen splitEncRawIntEdge)
  have hm_le : ∀ r : RawNormConn, (rawAllEdges r.2).length ≤ (encRawNormConn r).length := fun r => by
    have h1 : (rawAllEdges r.2).length ≤ (encList encRawNormPoly r.2).length := by
      unfold rawAllEdges
      induction r.2 with
      | nil => simp
      | cons P t ih =>
        simp only [List.flatMap_cons, List.length_append, encList, List.length_cons]
        have hP : P.1.length ≤ (encRawNormPoly P).length := by
          have := encList_length_ge encRawIntEdge P.1
          unfold encRawNormPoly; rw [List.length_append]; omega
        omega
    have h2 : (encList encRawNormPoly r.2).length ≤ (encRawNormConn r).length := by
      unfold encRawNormConn; rw [List.length_append]; omega
    omega
  have hmRange : PolyTM encRawNormConn (encList encNat) (fun r => List.range (rawAllEdges r.2).length) :=
    PolyTM.listRange hm Polynomial.X (fun r => by simpa using hm_le r)
  have htriPairs : PolyTM encRawNormConn (encList encRawTriPair) (fun r => rawTriPairs r.2 (List.range r.2.length)) := by
    have h := PolyTM.comp (PolyTM.pair hpolys hnRange) rawTriPairs_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hp : PolyTM encRawNormConn encNat (fun r => (rawTriPairs r.2 (List.range r.2.length)).length) :=
    PolyTM.comp htriPairs (PolyTM.listLen splitEncRawTriPair)
  obtain ⟨Qp, hQp⟩ := PolyTM.output_poly htriPairs
  have hp_le : ∀ r : RawNormConn, (rawTriPairs r.2 (List.range r.2.length)).length ≤ Qp.eval (encRawNormConn r).length :=
    fun r => by
      have h1 := encList_length_ge encRawTriPair (rawTriPairs r.2 (List.range r.2.length))
      have h2 := hQp r
      omega
  have hpRange : PolyTM encRawNormConn (encList encNat) (fun r => List.range (rawTriPairs r.2 (List.range r.2.length)).length) :=
    PolyTM.listRange hp Qp hp_le
  have hk : PolyTM encRawNormConn encNat (fun r =>
      4 * (r.2.length - 1) + 3 * (rawTriPairs r.2 (List.range r.2.length)).length + 2) :=
    PolyTM.comp₂
      (PolyTM.comp₂
        (PolyTM.comp₂ (PolyTM.const _ encNat 4) (PolyTM.comp hn PolyTM.natPred) PolyTM.natMul)
        (PolyTM.comp₂ (PolyTM.const _ encNat 3) hp PolyTM.natMul) PolyTM.natAdd)
      (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hkRange := PolyTM.listRange hk (Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Qp + Polynomial.C 2)
    (fun r => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := hn_le r; have := hp_le r; omega)
  have hd : PolyTM encRawNormConn encNat (fun r => 2 * r.2.length - 1) :=
    PolyTM.comp (PolyTM.comp₂ (PolyTM.const _ encNat 2) hn PolyTM.natMul) PolyTM.natPred
  have hdRange := PolyTM.listRange hd (Polynomial.C 2 * Polynomial.X) (fun r => by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; have := hn_le r; omega)
  have hbs : PolyTM encRawNormConn encNat (fun r => rawNormConnBitSize r.2) :=
    PolyTM.comp hpolys rawNormConnBitSize_polyTM
  have hbs_le : ∀ r : RawNormConn, rawNormConnBitSize r.2 ≤ 10 * (encRawNormConn r).length + 1 := fun r => by
    have h1 := rawNormConnBitSize_le_enc r.2
    have h2 : (encList encRawNormPoly r.2).length ≤ (encRawNormConn r).length := by
      unfold encRawNormConn; rw [List.length_append]; omega
    omega
  have hbz : PolyTM encRawNormConn encNat (fun r => 2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) :=
    PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hn PolyTM.natMul)
        (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hbs PolyTM.natMul) (PolyTM.const _ encNat 3) PolyTM.natAdd)
        PolyTM.natMul)
      (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hba : PolyTM encRawNormConn encNat (fun r =>
      (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) :=
    PolyTM.comp₂
      (PolyTM.comp₂ hbz (PolyTM.comp₂ (PolyTM.const _ encNat 4) hbs PolyTM.natMul) PolyTM.natAdd)
      (PolyTM.const _ encNat 10) PolyTM.natAdd
  have hbb : PolyTM encRawNormConn encNat (fun r =>
      2 * (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) :=
    PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hbz PolyTM.natMul)
        (PolyTM.comp₂ (PolyTM.const _ encNat 4) hbs PolyTM.natMul) PolyTM.natAdd)
      (PolyTM.const _ encNat 10) PolyTM.natAdd
  have hbx : PolyTM encRawNormConn encNat (fun r =>
      (2 * r.2.length - 1) * (2 * r.2.length - 1) +
      (2 * r.2.length - 1) * ((2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) + 2) :=
    PolyTM.comp₂
      (PolyTM.comp₂ (PolyTM.comp₂ hd hd PolyTM.natMul) (PolyTM.comp₂ hd hba PolyTM.natMul) PolyTM.natAdd)
      (PolyTM.const _ encNat 2) PolyTM.natAdd
  have hw : PolyTM encRawNormConn encNat (fun r =>
      2 * (2 * r.2.length - 1) +
      ((2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) +
      ((2 * r.2.length - 1) * (2 * r.2.length - 1) +
        (2 * r.2.length - 1) * ((2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) + 2) +
      (2 * (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) +
      (r.2.length + 1) * (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 10) :=
    PolyTM.comp₂
      (PolyTM.comp₂
        (PolyTM.comp₂
          (PolyTM.comp₂
            (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const _ encNat 2) hd PolyTM.natMul) hba PolyTM.natAdd)
            hbx PolyTM.natAdd)
          hbb PolyTM.natAdd)
        (PolyTM.comp₂ (PolyTM.comp hn PolyTM.natSucc) hbz PolyTM.natMul) PolyTM.natAdd)
      (PolyTM.const _ encNat 10) PolyTM.natAdd
  have hwRange := PolyTM.listRange hw
    (Polynomial.C 400 * Polynomial.X * Polynomial.X * Polynomial.X + Polynomial.C 400 * Polynomial.X * Polynomial.X +
      Polynomial.C 400 * Polynomial.X + Polynomial.C 200)
    (fun r => by
      set L := (encRawNormConn r).length
      have hnL := hn_le r
      have hbsL := hbs_le r
      have hbz_le : 2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2 ≤ 40 * L * L + 10 * L + 2 := by nlinarith
      have hba_le : (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10 ≤
          40 * L * L + 50 * L + 16 := by omega
      have hbb_le : 2 * (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10 ≤
          80 * L * L + 60 * L + 18 := by nlinarith
      have hd_le : 2 * r.2.length - 1 ≤ 2 * L := by omega
      have hbx_le : (2 * r.2.length - 1) * (2 * r.2.length - 1) +
          (2 * r.2.length - 1) * ((2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) + 2 ≤
          80 * L * L * L + 104 * L * L + 32 * L + 2 := by
        have h1 : (2 * r.2.length - 1) * (2 * r.2.length - 1) ≤ (2 * L) * (2 * L) := Nat.mul_le_mul hd_le hd_le
        have h2 : (2 * r.2.length - 1) * ((2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) + 4 * rawNormConnBitSize r.2 + 10) ≤
            (2 * L) * (40 * L * L + 50 * L + 16) := Nat.mul_le_mul hd_le hba_le
        nlinarith
      have hnz_le : (r.2.length + 1) * (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) ≤
          40 * L * L * L + 50 * L * L + 12 * L + 2 := by
        have h1 : (r.2.length + 1) * (2 * r.2.length * (2 * rawNormConnBitSize r.2 + 3) + 2) ≤
            (L + 1) * (40 * L * L + 10 * L + 2) := Nat.mul_le_mul (by omega) hbz_le
        linarith
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 : 80 * L * L * L + 40 * L * L * L ≤ 400 * L * L * L := by
        have : 80 * (L * L * L) + 40 * (L * L * L) ≤ 400 * (L * L * L) := by omega
        linarith
      have h2 : 40 * L * L + 80 * L * L + 104 * L * L + 50 * L * L ≤ 400 * L * L := by
        have : 40 * (L * L) + 80 * (L * L) + 104 * (L * L) + 50 * (L * L) ≤ 400 * (L * L) := by omega
        linarith
      omega)
  have hwn := PolyTM.comp hn PolyTM.natBitLen
  have hwm := PolyTM.comp hm PolyTM.natBitLen
  have hwk := PolyTM.comp hk PolyTM.natBitLen
  have hwnRange := PolyTM.listRange hwn (Polynomial.X + Polynomial.C 1) (fun r => by
    simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have h1 := hn_le r; unfold natBitLen; have := Nat.log_le_self 2 r.2.length; omega)
  have hwmRange := PolyTM.listRange hwm (Polynomial.X + Polynomial.C 1) (fun r => by
    simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have h1 := hm_le r; unfold natBitLen; have := Nat.log_le_self 2 (rawAllEdges r.2).length; omega)
  have hwkRange := PolyTM.listRange hwk (Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * Qp + Polynomial.C 3) (fun r => by
    simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 := hn_le r; have h2 := hp_le r
    unfold natBitLen; have := Nat.log_le_self 2 (4 * (r.2.length - 1) + 3 * (rawTriPairs r.2 (List.range r.2.length)).length + 2)
    omega)
  have hw2Range : PolyTM encRawNormConn (encList encNat) (fun _ => List.range 2) :=
    PolyTM.const encRawNormConn (encList encNat) (List.range 2)
  have hoffDepth := PolyTM.comp₂ hn hwn PolyTM.natMul
  have hoffPEdge := PolyTM.comp₂ hoffDepth (PolyTM.comp₂ hn hwn PolyTM.natMul) PolyTM.natAdd
  have hoffCEdge := PolyTM.comp₂ hoffPEdge (PolyTM.comp₂ hn hwm PolyTM.natMul) PolyTM.natAdd
  have hoffZRe := PolyTM.comp₂ hoffCEdge (PolyTM.comp₂ hn hwm PolyTM.natMul) PolyTM.natAdd
  have hoffZIm := PolyTM.comp₂ hoffZRe (PolyTM.comp₂ hn (PolyTM.comp hbz PolyTM.natSucc) PolyTM.natMul) PolyTM.natAdd
  have hoffKappa := PolyTM.comp₂ hoffZIm (PolyTM.comp₂ hn (PolyTM.comp hbz PolyTM.natSucc) PolyTM.natMul) PolyTM.natAdd
  have hoffAlpha := PolyTM.comp₂ hoffKappa (PolyTM.comp₂ hn hbz PolyTM.natMul) PolyTM.natAdd
  have hoffOwner := PolyTM.comp₂ hoffAlpha (PolyTM.comp₂ hn hm PolyTM.natMul) PolyTM.natAdd
  have hoffSide := PolyTM.comp₂ hoffOwner hp PolyTM.natAdd
  have hoffRows := PolyTM.comp₂ hoffSide (PolyTM.comp₂ hp (PolyTM.const _ encNat 2) PolyTM.natMul) PolyTM.natAdd
  have hoffDelta := PolyTM.comp₂ hoffRows (PolyTM.comp₂ hd hwk PolyTM.natMul) PolyTM.natAdd
  have hoffX := PolyTM.comp₂ hoffDelta (PolyTM.comp hbx PolyTM.natSucc) PolyTM.natAdd
  have hwit := PolyTM.comp₂ hoffX
    (PolyTM.comp₂ (PolyTM.comp₂ hd hd PolyTM.natMul) (PolyTM.comp hbx PolyTM.natSucc) PolyTM.natMul) PolyTM.natAdd
  have hdims : PolyTM encRawNormConn encRawDims _ :=
    PolyTM.pair (PolyTM.pair hn hm) (PolyTM.pair (PolyTM.pair hp hk) (PolyTM.pair hd hwit))
  have hwidths : PolyTM encRawNormConn encRawWidths _ :=
    PolyTM.pair (PolyTM.pair hbz hbx) (PolyTM.pair (PolyTM.pair hw hwn) (PolyTM.pair hwm hwk))
  have hoffs1 : PolyTM encRawNormConn encRawOffs1 _ :=
    PolyTM.pair (PolyTM.pair hoffDepth hoffPEdge) (PolyTM.pair (PolyTM.pair hoffCEdge hoffZRe) (PolyTM.pair hoffZIm hoffKappa))
  have hoffs2 : PolyTM encRawNormConn encRawOffs2 _ :=
    PolyTM.pair (PolyTM.pair hoffAlpha hoffOwner) (PolyTM.pair (PolyTM.pair hoffSide hoffRows) (PolyTM.pair hoffDelta hoffX))
  have htabs : PolyTM encRawNormConn encRawTables _ :=
    PolyTM.pair
      (PolyTM.pair (PolyTM.pair (PolyTM.comp hpolys rawEdgeOffsets_polyTM) (PolyTM.comp hpolys rawEdgeEnds_polyTM)) hallEdges)
      (PolyTM.pair htriPairs hpolys)
  have hrngs : PolyTM encRawNormConn encRawRanges _ :=
    PolyTM.pair
      (PolyTM.pair (PolyTM.pair hnRange hn1Range) (PolyTM.pair hmRange hpRange))
      (PolyTM.pair (PolyTM.pair (PolyTM.pair hkRange hdRange) (PolyTM.pair hwRange hwnRange))
        (PolyTM.pair (PolyTM.pair hwmRange hwkRange) hw2Range))
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (PolyTM.pair (PolyTM.pair hdims hwidths) (PolyTM.pair hoffs1 hoffs2)) (PolyTM.pair htabs hrngs))

/-- Exact parameter agreement on `normConnToRaw inst`. -/
lemma buildRawParams_eq_dims (inst : NormalizedConnInstance) :
    let P := buildRawParams (normConnToRaw inst)
    rpN P = inst.n ∧ rpM P = inst.numEdges ∧ rpP P = PolyWit.PCount inst ∧
    rpK P = PolyWit.KRows inst ∧ rpD P = PolyWit.dDim inst ∧ rpWit P = PolyWit.witnessLen inst ∧
    rpBz P = BzOf inst ∧ rpBx P = BxOf inst ∧ rpW P = WOf inst ∧
    rpWN P = PolyWit.wN inst ∧ rpWM P = PolyWit.wM inst ∧ rpWK P = PolyWit.wK inst := by
  have hn : (normConnToRaw inst).2.length = inst.n := by simp [normConnToRaw]
  have hm : (rawAllEdges (normConnToRaw inst).2).length = inst.numEdges := by
    rw [rawAllEdges_eq]; simp [NormalizedConnInstance.numEdges]
  have hp : (rawTriPairs (normConnToRaw inst).2 (List.range inst.n)).length =
      PolyWit.PCount inst := by
    rw [rawTriPairs_eq]; simp [PolyWit.PCount]
  have hbs : rawNormConnBitSize (normConnToRaw inst).2 = normConnBitSize inst := rawNormConnBitSize_eq inst
  refine ⟨hn, hm, by dsimp only [buildRawParams, rpP]; rw [hn]; exact hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [buildRawParams, rpK, rpD, rpWit, rpBz, rpBx, rpW, rpWN, rpWM, rpWK,
      hn, hm, hp, hbs, PolyWit.KRows, polytopeNumRows, PolyWit.PCount,
      PolyWit.dDim, PolyWit.witnessLen, PolyWit.offX, PolyWit.offDelta, PolyWit.offRows,
      PolyWit.offSide, PolyWit.offOwner, PolyWit.offAlpha, PolyWit.offKappa, PolyWit.offZIm,
      PolyWit.offZRe, PolyWit.offCEdge, PolyWit.offPEdge, PolyWit.offDepth,
      PolyWit.wN, PolyWit.wM, PolyWit.wK, BzOf, BaOf, BbOf, BxOf, WOf]

lemma buildRawParams_eq_offs (inst : NormalizedConnInstance) :
    let P := buildRawParams (normConnToRaw inst)
    rpOffDepth P = PolyWit.offDepth inst ∧ rpOffPEdge P = PolyWit.offPEdge inst ∧
    rpOffCEdge P = PolyWit.offCEdge inst ∧ rpOffZRe P = PolyWit.offZRe inst ∧
    rpOffZIm P = PolyWit.offZIm inst ∧ rpOffKappa P = PolyWit.offKappa inst ∧
    rpOffAlpha P = PolyWit.offAlpha inst ∧ rpOffOwner P = PolyWit.offOwner inst ∧
    rpOffSide P = PolyWit.offSide inst ∧ rpOffRows P = PolyWit.offRows inst ∧
    rpOffDelta P = PolyWit.offDelta inst ∧ rpOffX P = PolyWit.offX inst := by
  have hn : (normConnToRaw inst).2.length = inst.n := by simp [normConnToRaw]
  have hm : (rawAllEdges (normConnToRaw inst).2).length = inst.numEdges := by
    rw [rawAllEdges_eq]; simp [NormalizedConnInstance.numEdges]
  have hp : (rawTriPairs (normConnToRaw inst).2 (List.range inst.n)).length =
      PolyWit.PCount inst := by
    rw [rawTriPairs_eq]; simp [PolyWit.PCount]
  have hbs : rawNormConnBitSize (normConnToRaw inst).2 = normConnBitSize inst := rawNormConnBitSize_eq inst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [buildRawParams, rpOffDepth, rpOffPEdge, rpOffCEdge, rpOffZRe, rpOffZIm, rpOffKappa,
      rpOffAlpha, rpOffOwner, rpOffSide, rpOffRows, rpOffDelta, rpOffX,
      hn, hm, hp, hbs, polytopeNumRows, PolyWit.PCount,
      PolyWit.dDim, PolyWit.offX, PolyWit.offDelta, PolyWit.offRows,
      PolyWit.offSide, PolyWit.offOwner, PolyWit.offAlpha, PolyWit.offKappa, PolyWit.offZIm,
      PolyWit.offZRe, PolyWit.offCEdge, PolyWit.offPEdge, PolyWit.offDepth,
      PolyWit.wN, PolyWit.wM, PolyWit.wK, BzOf, BaOf, BxOf]

/-! ## Section 5: Witness Wire Slice Helpers -/

def rawSliceWires (off : ℕ) (wRange : List ℕ) : List ℕ :=
  wRange.map (fun i => off + i)

def rawSignExtWires (off w0 : ℕ) (wRange : List ℕ) : List ℕ :=
  wRange.map (fun i => if i < w0 then off + i else off + (w0 - 1))

def rawZeroExtWires (off w0 zW : ℕ) (wRange : List ℕ) : List ℕ :=
  wRange.map (fun i => if i < w0 then off + i else zW)

lemma rawSliceWires_polyTM :
    PolyTM (encProd encNat (encList encNat)) (encList encNat) (fun p => rawSliceWires p.1 p.2) :=
  PolyTM.listMap splitEncNat PolyTM.natAdd

lemma rawSignExtWires_polyTM :
    PolyTM (encProd (encProd encNat encNat) (encList encNat)) (encList encNat)
      (fun p => rawSignExtWires p.1.1 p.1.2 p.2) := by
  let E := encProd (encProd encNat encNat) encNat
  have hcond : PolyTM E encBool (fun p => decide (p.2 < p.1.2)) :=
    PolyTM.comp₂ PolyTM.snd (PolyTM.snd_of PolyTM.fst) PolyTM.natBlt
  have hthen : PolyTM E encNat (fun p => p.1.1 + p.2) :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst) PolyTM.snd PolyTM.natAdd
  have helse : PolyTM E encNat (fun p => p.1.1 + (p.1.2 - 1)) :=
    PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst) (PolyTM.comp (PolyTM.snd_of PolyTM.fst) PolyTM.natPred) PolyTM.natAdd
  exact PolyTM.listMap splitEncNat (f := fun c i => if i < c.2 then c.1 + i else c.1 + (c.2 - 1))
    (PolyTM.of_eq (fun p => by simp) (PolyTM.ite hcond hthen helse))

lemma rawZeroExtWires_polyTM :
    PolyTM (encProd (encProd (encProd encNat encNat) encNat) (encList encNat)) (encList encNat)
      (fun p => rawZeroExtWires p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let E := encProd (encProd (encProd encNat encNat) encNat) encNat
  have hcond : PolyTM E encBool (fun p => decide (p.2 < p.1.1.2)) :=
    PolyTM.comp₂ PolyTM.snd (PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)) PolyTM.natBlt
  have hthen : PolyTM E encNat (fun p => p.1.1.1 + p.2) :=
    PolyTM.comp₂ (PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)) PolyTM.snd PolyTM.natAdd
  have helse : PolyTM E encNat (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  exact PolyTM.listMap splitEncNat (f := fun c i => if i < c.1.2 then c.1.1 + i else c.2)
    (PolyTM.of_eq (fun p => by simp) (PolyTM.ite hcond hthen helse))

lemma rawSliceWires_eq (off W : ℕ) :
    rawSliceWires off (List.range W) = vecToList (PolyWit.sliceWires off W) := by
  unfold rawSliceWires vecToList PolyWit.sliceWires
  rw [← finRange_map_val W, List.map_map]; rfl

lemma rawSignExtWires_eq (off w0 W : ℕ) :
    rawSignExtWires off w0 (List.range W) = vecToList (PolyWit.signExtWires off w0 W) := by
  unfold rawSignExtWires vecToList PolyWit.signExtWires
  rw [← finRange_map_val W, List.map_map]; rfl

lemma rawZeroExtWires_eq (off w0 zW W : ℕ) :
    rawZeroExtWires off w0 zW (List.range W) = vecToList (PolyWit.zeroExtWires off w0 W zW) := by
  unfold rawZeroExtWires vecToList PolyWit.zeroExtWires
  rw [← finRange_map_val W, List.map_map]; rfl

/-! ## Section 6: Polynomial Bound on `numInputs` of `connToRowSystemPoly` -/

theorem connToRowSystemPoly_numInputs_bound :
    ∃ P : Polynomial ℕ, ∀ inst : NormalizedConnInstance,
      (connToRowSystemPoly inst).circuit.numInputs ≤
        P.eval (encodeLengthProductRowSystem (connToRowSystemPoly inst)).length := by
  refine ⟨Polynomial.C 20 * Polynomial.X * Polynomial.X * Polynomial.X +
    Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 20 * Polynomial.X + Polynomial.C 20, fun inst => ?_⟩
  set S := connToRowSystemPoly inst
  set L := (encodeLengthProductRowSystem S).length
  have hnumIn : S.circuit.numInputs = PolyWit.witnessLen inst := rfl
  rw [hnumIn]
  have hvecs_le : inst.numEdges ≤ L := by
    have h1 := encList_length_ge encIntVec2 (List.ofFn S.vecs)
    have hlen : (List.ofFn S.vecs).length = inst.numEdges := by simp [S, connToRowSystemPoly, fullCircuitToRowSystem]
    have h2 : (encList encIntVec2 (List.ofFn S.vecs)).length ≤ L := by
      dsimp only [L]; unfold encodeLengthProductRowSystem encFinFun
      simp only [List.length_append]; omega
    omega
  have hK_le : PolyWit.KRows inst ≤ L := by
    have h1 := encList_length_ge (encList encRowTermSpec) (List.ofFn S.rowTerms)
    have hlen : (List.ofFn S.rowTerms).length = PolyWit.KRows inst := by
      simp [S, connToRowSystemPoly, fullCircuitToRowSystem]
    have h2 : (encList (encList encRowTermSpec) (List.ofFn S.rowTerms)).length ≤ L := by
      dsimp only [L]; unfold encodeLengthProductRowSystem encFinFun
      simp only [List.length_append]; omega
    omega
  have hsr : ∃ ts, S.strictRow = some ts ∧ ts.length = inst.n ∧
      ∀ t ∈ ts, (encRowTermSpec t).length ≥ WOf inst := by
    refine ⟨(List.finRange inst.n).map fun m =>
      { coeffWires := fun b => ⟨(PolyWit.buildFullCircuit inst).strictW m b, _⟩
        alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e, _⟩ }, rfl, by simp, fun t _ => ?_⟩
    unfold encRowTermSpec encFinFun
    rw [List.length_append]
    have h1 := encList_length_ge (fun i : Fin _ => encNat i.1) (List.ofFn t.coeffWires)
    simp only [List.length_ofFn] at h1
    have hcw : S.coeffWidth = WOf inst := rfl
    omega
  rcases hsr with ⟨ts, hts_eq, hts_len, hts_w⟩
  have hts_enc_le : (encList encRowTermSpec ts).length ≤ L := by
    dsimp only [L]; unfold encodeLengthProductRowSystem
    rw [hts_eq]; simp only [encOption, List.length_append, List.length_cons]; omega
  have hn_le : inst.n ≤ L := by
    have h1 := encList_length_ge encRowTermSpec ts
    omega
  have hW_le : WOf inst ≤ L := by
    have hmem : ts[0]'(by rw [hts_len]; exact inst.hn) ∈ ts := List.getElem_mem _
    have h1 := encA_le_encList encRowTermSpec hmem
    have h2 := hts_w _ hmem
    omega
  have hP_le : PolyWit.PCount inst ≤ L := by
    have : 3 * PolyWit.PCount inst ≤ PolyWit.KRows inst := by
      unfold PolyWit.KRows polytopeNumRows PolyWit.PCount; omega
    omega
  have hd_le : PolyWit.dDim inst ≤ 2 * L := by unfold PolyWit.dDim; omega
  have hBz_le : BzOf inst ≤ L := by
    have hmul : BzOf inst ≤ (inst.n + 1) * BzOf inst := Nat.le_mul_of_pos_left _ (by omega)
    unfold WOf at hW_le; omega
  have hBx_le : BxOf inst ≤ L := by unfold WOf at hW_le; omega
  have hwN_le : PolyWit.wN inst ≤ L + 1 := by
    unfold PolyWit.wN natBitLen; have := Nat.log_le_self 2 inst.n; omega
  have hwM_le : PolyWit.wM inst ≤ L + 1 := by
    unfold PolyWit.wM natBitLen; have := Nat.log_le_self 2 inst.numEdges; omega
  have hwK_le : PolyWit.wK inst ≤ L + 1 := by
    unfold PolyWit.wK natBitLen; unfold PolyWit.KRows at hK_le
    have := Nat.log_le_self 2 (polytopeNumRows inst); omega
  unfold PolyWit.witnessLen PolyWit.offX PolyWit.offDelta PolyWit.offRows PolyWit.offSide
    PolyWit.offOwner PolyWit.offAlpha PolyWit.offKappa PolyWit.offZIm PolyWit.offZRe
    PolyWit.offCEdge PolyWit.offPEdge PolyWit.offDepth
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have h1 : inst.n * PolyWit.wN inst ≤ L * (L + 1) := Nat.mul_le_mul hn_le hwN_le
  have h2 : inst.n * PolyWit.wM inst ≤ L * (L + 1) := Nat.mul_le_mul hn_le hwM_le
  have h3 : inst.n * (BzOf inst + 1) ≤ L * (L + 1) := Nat.mul_le_mul hn_le (by omega)
  have h4 : inst.n * BzOf inst ≤ L * L := Nat.mul_le_mul hn_le hBz_le
  have h5 : inst.n * inst.numEdges ≤ L * L := Nat.mul_le_mul hn_le hvecs_le
  have h6 : PolyWit.dDim inst * PolyWit.wK inst ≤ (2 * L) * (L + 1) := Nat.mul_le_mul hd_le hwK_le
  have h7 : PolyWit.dDim inst * PolyWit.dDim inst * (BxOf inst + 1) ≤ (2 * L) * (2 * L) * (L + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hd_le hd_le) (by omega)
  nlinarith

end ConnLean
