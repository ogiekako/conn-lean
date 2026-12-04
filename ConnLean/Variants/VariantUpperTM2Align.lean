import ConnLean.Variants.VariantUpperTM2Base

/-!
# Alignment Lemmas Between `RawVFParams` and Typed `VariantUpperFormula` / `VariantUpperCert`

Defines `rawParamsOf (N : NormalizedConnInstance) : RawVFParams` and proves exact
agreement between all raw scalars, bounds, ranges, tables, geometric accessors,
variable indices, slot bases, polynomial builders, and row formula helpers in
`VariantUpperTM2Base.lean` and their typed counterparts in
`VariantUpperFormula.lean` / `VariantUpperCert.lean`.
-/

namespace ConnLean

/-! ## Section 1: Canonical Raw Parameter Bundle & List/Fold Helpers -/

def rawParamsOf (N : NormalizedConnInstance) : RawVFParams :=
  buildRawVFParams (vfNormConnToRaw N)

private lemma list_foldl_max_acc_eq (l : List ℕ) (acc : ℕ) :
    l.foldl max acc = max acc (l.foldr max 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih, max_assoc]

lemma list_foldl_max_eq_foldr_max (l : List ℕ) :
    l.foldl max 0 = l.foldr max 0 := by
  rw [list_foldl_max_acc_eq, Nat.zero_max]

private lemma rawPrefixSumsRec_getD (acc : ℕ) (xs : List ℕ) (b : ℕ) (hb : b < xs.length) :
    (rawPrefixSumsRec acc xs).getD b 0 =
      acc + ((List.finRange b).map fun i => xs[i.1]'(Nat.lt_trans i.2 hb)).sum := by
  induction xs generalizing acc b with
  | nil => cases hb
  | cons x xs ih =>
    cases b with
    | zero => simp [rawPrefixSumsRec]
    | succ b' =>
      have hb' : b' < xs.length := by simpa using hb
      simp only [rawPrefixSumsRec, List.getD_cons_succ, List.finRange_succ,
        List.map_cons, List.sum_cons]
      rw [ih (acc + x) b' hb']
      simp only [Fin.val_zero, List.getElem_cons_zero, List.map_map]
      have hmap : ((List.finRange b').map (fun i : Fin b' =>
          (x :: xs)[i.1 + 1]'(Nat.lt_trans (Nat.succ_lt_succ i.2) hb))) =
          (List.finRange b').map (fun i : Fin b' => xs[i.1]'(Nat.lt_trans i.2 hb')) := by
        apply List.map_congr_left
        intro i _
        rfl
      change acc + x + ((List.finRange b').map (fun i => xs[i.1]'(Nat.lt_trans i.2 hb'))).sum =
        acc + (x + ((List.finRange b').map (fun i =>
          (x :: xs)[i.1 + 1]'(Nat.lt_trans (Nat.succ_lt_succ i.2) hb))).sum)
      rw [hmap, Nat.add_assoc]

private lemma forall₂_append {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons a b xs ys hab _ ih =>
    exact List.Forall₂.cons hab ih

private lemma forall₂_of_length_eq {α β : Type*} {R : α → β → Prop} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ (i : ℕ) (h1 : i < xs.length) (h2 : i < ys.length), R (xs[i]'h1) (ys[i]'h2)) →
      List.Forall₂ R xs ys
  | [], [], _, _ => List.Forall₂.nil
  | _ :: xs, _ :: ys, hlen, h =>
    List.Forall₂.cons (h 0 (by simp) (by simp))
      (forall₂_of_length_eq xs ys (by simpa using hlen)
        (fun i hi1 hi2 => h (i + 1) (by simp [hi1]) (by simp [hi2])))

lemma list_map_eq_of_forall₂ {α β γ : Type*} {R : α → β → Prop}
    {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hfg : ∀ a b, R a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | @cons a b xs ys hab _ ih =>
    simp only [List.map_cons, hfg a b hab, ih]

lemma forall₂_finRange_range {α β : Type*} {R : α → β → Prop} (k : ℕ)
    (f : Fin k → α) (g : ℕ → β) (h : ∀ i : Fin k, R (f i) (g i.1)) :
    List.Forall₂ R ((List.finRange k).map f) ((List.range k).map g) := by
  apply forall₂_of_length_eq _ _ (by simp)
  intro i hi₁ hi₂
  simp only [List.length_map, List.length_finRange] at hi₁
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_range]
  exact h ⟨i, hi₁⟩

private lemma encAnd_eq_raw {n : ℕ} (φ ψ : QFFormula n) :
    encQFFormula (.and φ ψ) = rawAndBits (encQFFormula φ) (encQFFormula ψ) :=
  rfl

/-! ## Section 2: Bounds, Scalars & Ranges -/

lemma rawVertBound_eq (N : NormalizedConnInstance) :
    rawVertBound (vfNormConnToRaw N).2 = vertBound N := by
  unfold rawVertBound vertBound vfNormConnToRaw
  dsimp only
  rw [list_foldl_max_eq_foldr_max, list_foldl_max_eq_foldr_max]
  congr 1
  · congr 1
    rw [List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [Function.comp_def, vfNormPolyToRaw, List.map_map]
    rfl
  · congr 1
    rw [List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [vfNormPolyToRaw, List.flatMap_map]
    apply List.flatMap_congr
    intro Δ _
    simp only [vfIntTriToRaw, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil]
    rfl

lemma rawGeomBound_eq (N : NormalizedConnInstance) :
    rawGeomBound (vfNormConnToRaw N).2 = geomBound N := by
  unfold rawGeomBound geomBound vfNormConnToRaw
  dsimp only
  rw [list_foldl_max_eq_foldr_max, list_foldl_max_eq_foldr_max]
  congr 1
  · congr 1
    rw [List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [Function.comp_def, vfNormPolyToRaw, List.map_map]
    apply List.map_congr_left
    intro e _
    rfl
  · congr 1
    rw [List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [vfNormPolyToRaw, List.flatMap_map]
    apply List.flatMap_congr
    intro Δ _
    simp only [vfIntTriToRaw, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, IntTriangle.sideVec]
    rfl

lemma vfPolys_eq (N : NormalizedConnInstance) :
    vfPolys (rawParamsOf N) = (List.finRange N.n).map (fun i => vfNormPolyToRaw (N.pieces i)) :=
  rfl

lemma vfN_eq (N : NormalizedConnInstance) :
    vfN (rawParamsOf N) = N.n := by
  simp [rawParamsOf, buildRawVFParams, vfNormConnToRaw]

lemma vfAllEdges_eq (N : NormalizedConnInstance) :
    vfAllEdges (rawParamsOf N) = N.allEdges.map vfIntEdgeToRaw := by
  change vfAllEdgesList (vfNormConnToRaw N).2 = _
  unfold vfAllEdgesList vfNormConnToRaw NormalizedConnInstance.allEdges
  rw [List.flatMap_map, List.map_flatMap]
  rfl

lemma vfM_eq (N : NormalizedConnInstance) :
    vfM (rawParamsOf N) = N.numEdges := by
  change (vfAllEdges (rawParamsOf N)).length = N.numEdges
  rw [vfAllEdges_eq, List.length_map]
  rfl

lemma vfTriPairs_eq (N : NormalizedConnInstance) :
    vfTriPairs (rawParamsOf N) =
      N.triPairs.map (fun tp => ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1))) := by
  change vfTriPairsList (vfNormConnToRaw N).2 (List.range (vfNormConnToRaw N).2.length) = _
  have hlen : (vfNormConnToRaw N).2.length = N.n := by simp [vfNormConnToRaw]
  rw [hlen]
  unfold vfTriPairsList NormalizedConnInstance.triPairs
  rw [← vf_finRange_map_val N.n, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro i _
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr; intro j _
  by_cases h : i < j
  · have hv : i.1 < j.1 := h
    rw [if_pos hv, dif_pos h]
    have hgi : ((vfNormConnToRaw N).2.getD i.1 ([], [])).2.length = (N.pieces i).triangles.length := by
      unfold vfNormConnToRaw
      rw [List.getD_eq_getElem _ _ (by simp [i.2])]
      simp [vfNormPolyToRaw]
    have hgj : ((vfNormConnToRaw N).2.getD j.1 ([], [])).2.length = (N.pieces j).triangles.length := by
      unfold vfNormConnToRaw
      rw [List.getD_eq_getElem _ _ (by simp [j.2])]
      simp [vfNormPolyToRaw]
    dsimp only
    rw [hgi, hgj]
    rw [← vf_finRange_map_val (N.pieces i).triangles.length, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr; intro ti _
    rw [← vf_finRange_map_val (N.pieces j).triangles.length, List.map_map, List.map_map]
    rfl
  · have hv : ¬ i.1 < j.1 := h
    rw [if_neg hv, dif_neg h]; rfl

lemma vfP_eq (N : NormalizedConnInstance) :
    vfP (rawParamsOf N) = N.triPairs.length := by
  change (vfTriPairs (rawParamsOf N)).length = N.triPairs.length
  rw [vfTriPairs_eq, List.length_map]

lemma vfPolyRows_eq (N : NormalizedConnInstance) :
    vfPolyRows (rawParamsOf N) = polytopeNumRows N := by
  change 4 * (vfN (rawParamsOf N) - 1) + 3 * vfP (rawParamsOf N) + 2 = polytopeNumRows N
  rw [vfN_eq, vfP_eq]
  rfl

lemma vfRefRows_eq (N : NormalizedConnInstance) :
    vfRefRows (rawParamsOf N) = refinedNumRows N := by
  change vfPolyRows (rawParamsOf N) + 10 * (vfM (rawParamsOf N)) ^ 2 = refinedNumRows N
  rw [vfPolyRows_eq, vfM_eq]
  rfl

lemma vfD_eq (N : NormalizedConnInstance) :
    vfD (rawParamsOf N) = 2 * N.n - 1 := by
  change 2 * vfN (rawParamsOf N) - 1 = 2 * N.n - 1
  rw [vfN_eq]

lemma vfW_eq (N : NormalizedConnInstance) :
    vfW (rawParamsOf N) = variantIntWidth N := by
  unfold rawParamsOf buildRawVFParams variantIntWidth refinedMaxEntry
  dsimp only [vfW]
  have hn : (vfNormConnToRaw N).2.length = N.n := by simp [vfNormConnToRaw]
  rw [hn, rawGeomBound_eq, rawVertBound_eq]

lemma rawVarBlockSizesList_eq (N : NormalizedConnInstance) :
    rawVarBlockSizesList N.n N.numEdges N.triPairs.length (refinedNumRows N) (2 * N.n - 1)
      (variantIntWidth N) = varBlockSizesList N :=
  rfl

private lemma vfSzs_eq (N : NormalizedConnInstance) :
    rawVarBlockSizesList (vfN (rawParamsOf N)) (vfM (rawParamsOf N)) (vfP (rawParamsOf N))
      (vfRefRows (rawParamsOf N)) (vfD (rawParamsOf N)) (vfW (rawParamsOf N)) =
      varBlockSizesList N := by
  rw [vfN_eq, vfM_eq, vfP_eq, vfRefRows_eq, vfD_eq, vfW_eq, rawVarBlockSizesList_eq]

lemma vfOff_eq (N : NormalizedConnInstance) (b : Fin numVarBlocks) :
    vfOff b.1 (rawParamsOf N) = blockOffset (varBlockSizes N) b := by
  unfold vfOff vfBlockOffs rawParamsOf buildRawVFParams
  dsimp only
  have hszs : rawVarBlockSizesList (vfNormConnToRaw N).2.length
      (vfAllEdgesList (vfNormConnToRaw N).2).length
      (vfTriPairsList (vfNormConnToRaw N).2 (List.range (vfNormConnToRaw N).2.length)).length
      (4 * ((vfNormConnToRaw N).2.length - 1) +
        3 * (vfTriPairsList (vfNormConnToRaw N).2 (List.range (vfNormConnToRaw N).2.length)).length + 2 +
        10 * (vfAllEdgesList (vfNormConnToRaw N).2).length ^ 2)
      (2 * (vfNormConnToRaw N).2.length - 1)
      (10 + (2 * (vfNormConnToRaw N).2.length - 1 + 2) *
          (natBitLen (2 * (vfNormConnToRaw N).2.length - 1) +
            natBitLen (1 + 4 * (4 * rawGeomBound (vfNormConnToRaw N).2 ^ 2) ^ (vfNormConnToRaw N).2.length *
              rawGeomBound (vfNormConnToRaw N).2) + 1) +
        (5 * (vfNormConnToRaw N).2.length + 4) *
          ((vfNormConnToRaw N).2.length * (natBitLen (rawGeomBound (vfNormConnToRaw N).2) + 1) + 1) +
        natBitLen (rawGeomBound (vfNormConnToRaw N).2) +
        natBitLen (rawVertBound (vfNormConnToRaw N).2)) = varBlockSizesList N :=
    vfSzs_eq N
  rw [hszs, rawPrefixSums_eq_rec]
  have hb : b.1 < (varBlockSizesList N).length := by
    rw [varBlockSizesList_length]; exact b.2
  rw [rawPrefixSumsRec_getD 0 (varBlockSizesList N) b.1 hb, zero_add]
  rfl

lemma vfBoolCount_eq (N : NormalizedConnInstance) :
    vfBoolCount (rawParamsOf N) = boolVarCount N := by
  have h := vfOff_eq N ⟨33, by decide⟩
  simpa [vfBoolCount, vfOff, boolVarCount, rawParamsOf, buildRawVFParams] using h

lemma vfVarCount_eq (N : NormalizedConnInstance) :
    vfVarCount (rawParamsOf N) = varCount N := by
  have hbc : vfBoolCount (rawParamsOf N) = boolVarCount N := vfBoolCount_eq N
  have hsz33 : (rawVarBlockSizesList (vfN (rawParamsOf N)) (vfM (rawParamsOf N))
      (vfP (rawParamsOf N)) (vfRefRows (rawParamsOf N)) (vfD (rawParamsOf N))
      (vfW (rawParamsOf N))).getD 33 0 = varBlockSizes N ⟨33, by decide⟩ := by
    rw [vfSzs_eq]
    rw [List.getD_eq_getElem _ _ (by rw [varBlockSizesList_length]; decide)]
    rfl
  have hvc : vfVarCount (rawParamsOf N) = vfBoolCount (rawParamsOf N) +
      (rawVarBlockSizesList (vfN (rawParamsOf N)) (vfM (rawParamsOf N))
        (vfP (rawParamsOf N)) (vfRefRows (rawParamsOf N)) (vfD (rawParamsOf N))
        (vfW (rawParamsOf N))).getD 33 0 := rfl
  rw [hvc, hbc, hsz33]
  unfold boolVarCount varCount totalVars
  have hsplit : ((List.finRange numVarBlocks).map (varBlockSizes N)) =
      ((List.finRange 33).map fun i => varBlockSizes N ⟨i.1, Nat.lt_trans i.2 (by decide)⟩) ++
      [varBlockSizes N ⟨33, by decide⟩] := by
    apply List.ext_getElem
    · simp [numVarBlocks]
    · intro i hi1 _
      simp only [List.length_map, List.length_finRange, numVarBlocks] at hi1
      by_cases hi : i < 33
      · rw [List.getElem_append_left (by simp [hi])]; simp
      · have hieq : i = 33 := by omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp
  rw [hsplit, List.sum_append, List.sum_singleton]
  rfl

lemma vfT_eq (N : NormalizedConnInstance) :
    vfT (rawParamsOf N) = 2 * (N.n - 1) := by
  change 2 * (vfN (rawParamsOf N) - 1) = 2 * (N.n - 1)
  rw [vfN_eq]

lemma vfDetBnd_eq (N : NormalizedConnInstance) :
    vfDetBnd (rawParamsOf N) = (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1) := by
  unfold rawParamsOf buildRawVFParams vfDetBnd
  dsimp only
  have hn : (vfNormConnToRaw N).2.length = N.n := by simp [vfNormConnToRaw]
  rw [hn, rawGeomBound_eq]
  change ((((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) : ℕ) : ℤ) = _
  rw [Nat.cast_pow]

lemma vfTwoPowW_eq (N : NormalizedConnInstance) :
    vfTwoPowW (rawParamsOf N) = (2 : ℤ) ^ (variantIntWidth N - 1) := by
  have hW : vfW (rawParamsOf N) = variantIntWidth N := vfW_eq N
  change ((2 ^ (vfW (rawParamsOf N) - 1) : ℕ) : ℤ) = _
  rw [hW, Nat.cast_pow, Nat.cast_ofNat]

lemma vfNRange_eq (N : NormalizedConnInstance) :
    vfNRange (rawParamsOf N) = List.range N.n := by
  change List.range (vfN (rawParamsOf N)) = List.range N.n
  rw [vfN_eq]

lemma vfN1Range_eq (N : NormalizedConnInstance) :
    vfN1Range (rawParamsOf N) = List.range (N.n - 1) := by
  change List.range (vfN (rawParamsOf N) - 1) = List.range (N.n - 1)
  rw [vfN_eq]

lemma vfERange_eq (N : NormalizedConnInstance) :
    vfERange (rawParamsOf N) = List.range N.numEdges := by
  change List.range (vfM (rawParamsOf N)) = List.range N.numEdges
  rw [vfM_eq]

lemma vfE1Range_eq (N : NormalizedConnInstance) :
    vfE1Range (rawParamsOf N) = List.range (N.numEdges + 1) := by
  change List.range (vfM (rawParamsOf N) + 1) = List.range (N.numEdges + 1)
  rw [vfM_eq]

lemma vfPRange_eq (N : NormalizedConnInstance) :
    vfPRange (rawParamsOf N) = List.range N.triPairs.length := by
  change List.range (vfP (rawParamsOf N)) = List.range N.triPairs.length
  rw [vfP_eq]

lemma vfDRange_eq (N : NormalizedConnInstance) :
    vfDRange (rawParamsOf N) = List.range (2 * N.n - 1) := by
  change List.range (vfD (rawParamsOf N)) = List.range (2 * N.n - 1)
  rw [vfD_eq]

lemma vfRRange_eq (N : NormalizedConnInstance) :
    vfRRange (rawParamsOf N) = List.range (refinedNumRows N) := by
  change List.range (vfRefRows (rawParamsOf N)) = List.range (refinedNumRows N)
  rw [vfRefRows_eq]

lemma vfW1Range_eq (N : NormalizedConnInstance) :
    vfW1Range (rawParamsOf N) = List.range (variantIntWidth N - 1) := by
  change List.range (vfW (rawParamsOf N) - 1) = List.range (variantIntWidth N - 1)
  rw [vfW_eq]

lemma vfVarRange_eq (N : NormalizedConnInstance) :
    vfVarRange (rawParamsOf N) = List.range (varCount N) := by
  change List.range (vfVarCount (rawParamsOf N)) = List.range (varCount N)
  rw [vfVarCount_eq]

lemma vfBoolRange_eq (N : NormalizedConnInstance) :
    vfBoolRange (rawParamsOf N) = List.range (boolVarCount N) := by
  change List.range (vfBoolCount (rawParamsOf N)) = List.range (boolVarCount N)
  rw [vfBoolCount_eq]

lemma vfTRange_eq (N : NormalizedConnInstance) :
    vfTRange (rawParamsOf N) = List.range (2 * (N.n - 1)) := by
  change List.range (vfT (rawParamsOf N)) = List.range (2 * (N.n - 1))
  rw [vfT_eq]

/-! ## Section 3: Tables & Geometric Accessors -/

lemma vfEdgeOffs_eq (N : NormalizedConnInstance) :
    vfEdgeOffs (rawParamsOf N) = (List.finRange N.n).map (vfEdgeOffset N) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N.n),
      let r := ((List.finRange k).map (fun i => vfNormPolyToRaw (N.pieces ⟨i.1, by omega⟩))).foldl
        (fun (st : ℕ × List ℕ) P => (st.1 + P.1.length, st.1 :: st.2)) (0, [])
      r.1 = (∑ i : Fin N.n, if i.1 < k then (N.pieces i).edges.length else 0) ∧
      r.2.reverse = (List.finRange k).map (fun i => vfEdgeOffset N ⟨i.1, by omega⟩) := by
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
      have hmap_eq : ((List.finRange k).map Fin.castSucc).map (fun i => vfNormPolyToRaw (N.pieces ⟨i.1, by omega⟩)) =
          (List.finRange k).map (fun i => vfNormPolyToRaw (N.pieces ⟨i.1, by omega⟩)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      dsimp only at h1 h2 ⊢
      constructor
      · rw [h1]
        simp only [vfNormPolyToRaw, List.length_map]
        have hsplit : (∑ i : Fin N.n, if i.1 < k + 1 then (N.pieces i).edges.length else 0) =
            (∑ i : Fin N.n, if i.1 < k then (N.pieces i).edges.length else 0) +
            (N.pieces ⟨k, hk⟩).edges.length := by
          have hite : ∀ i : Fin N.n,
              (if i.1 < k + 1 then (N.pieces i).edges.length else 0) =
              (if i.1 < k then (N.pieces i).edges.length else 0) +
              (if i = ⟨k, hk⟩ then (N.pieces i).edges.length else 0) := fun i => by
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
  change vfEdgeOffsets (vfNormConnToRaw N).2 = _
  unfold vfEdgeOffsets vfNormConnToRaw
  exact (hgen N.n le_rfl).2

lemma vfEdgeOffs_getD (N : NormalizedConnInstance) (i : Fin N.n) :
    (vfEdgeOffs (rawParamsOf N)).getD i.1 0 = vfEdgeOffset N i := by
  rw [vfEdgeOffs_eq, List.getD_eq_getElem _ _ (by simp [i.2])]
  simp

lemma vfGlobalEdgeIdxC_eq (N : NormalizedConnInstance) (j : Fin N.n)
    (kc : Fin (N.pieces j).edges.length) :
    (vfEdgeOffs (rawParamsOf N)).getD j.1 0 + kc.1 = (globalEdgeIdxC N j kc).1 := by
  rw [vfEdgeOffs_getD]
  rfl

lemma vfOwners_eq (N : NormalizedConnInstance) :
    vfOwners (rawParamsOf N) = (List.finRange N.numEdges).map (fun α => (ownerPiece N α).1) := by
  change rawOwnerTable (vfNormConnToRaw N).2 = _
  unfold rawOwnerTable vfNormConnToRaw
  have hzip : ((List.finRange N.n).map (fun i => vfNormPolyToRaw (N.pieces i))).zipIdx =
      (List.finRange N.n).map (fun i => (vfNormPolyToRaw (N.pieces i), i.1)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_zipIdx, List.length_map, List.length_finRange] at hk1
      simp
  rw [hzip, List.flatMap_map]
  have hleft : ((List.finRange N.n).flatMap fun i =>
      (vfNormPolyToRaw (N.pieces i)).1.map fun _ => i.1) =
      ((List.finRange N.n).flatMap fun i =>
        (List.finRange (N.pieces i).edges.length).map fun _ => i.1) := by
    apply List.flatMap_congr
    intro i _
    simp only [vfNormPolyToRaw, List.map_map]
    apply List.ext_getElem <;> simp
  rw [hleft]
  unfold ownerPiece
  have hmap : ((List.finRange N.numEdges).map fun α =>
      ((edgeListIdx N).get ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩).1.1) =
      (edgeListIdx N).map (fun p => p.1.1) := by
    apply List.ext_getElem
    · simp [edgeListIdx_length]
    · intro k hk1 _
      simp only [List.length_map, List.length_finRange] at hk1
      simp
  rw [hmap]
  unfold edgeListIdx
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [List.map_map]
  rfl

lemma vfOwners_getD (N : NormalizedConnInstance) (α : Fin N.numEdges) :
    (vfOwners (rawParamsOf N)).getD α.1 0 = (ownerPiece N α).1 := by
  rw [vfOwners_eq, List.getD_eq_getElem _ _ (by simp [α.2])]
  simp

lemma vfTriPairs_getD (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) :
    (vfTriPairs (rawParamsOf N)).getD pIdx.1 ((0, 0), (0, 0)) =
      let tp := N.triPairs.get pIdx
      ((tp.i.1, tp.ti.1), (tp.j.1, tp.tj.1)) := by
  rw [vfTriPairs_eq, List.getD_eq_getElem _ _ (by simp [pIdx.2])]
  simp

lemma vfTwoPows_getD (N : NormalizedConnInstance) (i : ℕ) (hi : i < variantIntWidth N - 1) :
    (vfTwoPows (rawParamsOf N)).getD i 0 = (2 : ℤ) ^ i := by
  change (rawTwoPows (vfW1Range (rawParamsOf N))).getD i 0 = (2 : ℤ) ^ i
  rw [vfW1Range_eq]
  unfold rawTwoPows
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp [Nat.min_eq_left (le_of_lt hi)]

lemma rawEdgeVec_eq (e : IntEdge) :
    rawEdgeVec (vfIntEdgeToRaw e) = e.vec :=
  rfl

lemma rawReflectEdge_eq (e : IntEdge) :
    rawReflectEdge (vfIntEdgeToRaw e) = vfIntEdgeToRaw e.reflectY :=
  rfl

lemma rawCondReflectEdge_eq (N : NormalizedConnInstance) (α : Fin N.numEdges) (b : Bool) :
    rawCondReflectEdge (vfAllEdges (rawParamsOf N)) α.1 b =
      vfIntEdgeToRaw (condReflectEdge N α b) := by
  unfold rawCondReflectEdge condReflectEdge
  have hlen : α.1 < N.allEdges.length := α.2
  rw [vfAllEdges_eq, List.getD_eq_getElem _ _ (by simp [hlen])]
  cases b <;> simp [vfIntEdgeToRaw, IntEdge.reflectY, rawReflectEdge]

lemma rawEdgeVec_condReflectEdge_eq (N : NormalizedConnInstance) (α : Fin N.numEdges) (b : Bool) :
    rawEdgeVec (rawCondReflectEdge (vfAllEdges (rawParamsOf N)) α.1 b) =
      (condReflectEdge N α b).vec := by
  rw [rawCondReflectEdge_eq, rawEdgeVec_eq]

lemma rawReflectTri_eq (Δ : IntTriangle) :
    rawReflectTri (vfIntTriToRaw Δ) = vfIntTriToRaw Δ.reflectY :=
  rfl

lemma rawCondReflectTri_eq (N : NormalizedConnInstance) (i : Fin N.n)
    (ti : Fin (N.pieces i).triangles.length) (b : Bool) :
    rawCondReflectTri (vfPolys (rawParamsOf N)) i.1 ti.1 b =
      vfIntTriToRaw (condReflectTri N i ti b) := by
  unfold rawCondReflectTri condReflectTri
  have hpi : (vfPolys (rawParamsOf N)).getD i.1 ([], []) = vfNormPolyToRaw (N.pieces i) := by
    rw [vfPolys_eq, List.getD_eq_getElem _ _ (by simp [i.2])]
    simp
  rw [hpi]
  have hti : ti.1 < (vfNormPolyToRaw (N.pieces i)).2.length := by
    simp only [vfNormPolyToRaw, List.length_map]
    exact ti.2
  rw [List.getD_eq_getElem _ _ hti]
  cases b <;> simp [vfNormPolyToRaw, vfIntTriToRaw, IntTriangle.reflectY, rawReflectTri]

lemma vfRawTriVert_eq (Δ : IntTriangle) (q : Fin 3) :
    vfRawTriVert (vfIntTriToRaw Δ) q.1 = Δ.v q := by
  fin_cases q <;> rfl

lemma rawTriSideVec_eq (Δ : IntTriangle) (s : Fin 3) :
    rawTriSideVec (vfIntTriToRaw Δ) s.1 = Δ.sideVec s := by
  fin_cases s <;> rfl

lemma rawAllEdges_normSq_eq (N : NormalizedConnInstance) (α : Fin N.numEdges) :
    let v := rawEdgeVec ((vfAllEdges (rawParamsOf N)).getD α.1 (0, 0))
    v.re ^ 2 + v.im ^ 2 = ((N.edgeVec α).normSq : ℤ) := by
  dsimp only
  have hlen : α.1 < N.allEdges.length := α.2
  rw [vfAllEdges_eq, List.getD_eq_getElem _ _ (by simp [hlen])]
  simp only [List.getElem_map, rawEdgeVec_eq]
  have hns : (N.edgeVec α).normSq = (N.allEdges.get α).vec.normSq := rfl
  rw [hns, GaussianInt.normSq_cast_int]
  rfl

/-! ## Section 4: Variable Accessors & Slot Bases -/

lemma rawTauVar_eq (N : NormalizedConnInstance) (i : Fin N.n) :
    rawTauVar (rawParamsOf N) i.1 = (tauVar N i).1 := by
  change vfOff (⟨0, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + i.1 =
    blockOffset (varBlockSizes N) ⟨0, by decide⟩ + i.1
  rw [vfOff_eq]

lemma rawParentVar_eq (N : NormalizedConnInstance) (j p : Fin N.n) :
    rawParentVar (rawParamsOf N) j.1 p.1 = (parentVar N j p).1 := by
  change vfOff (⟨1, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + (j.1 * vfN (rawParamsOf N) + p.1) =
    blockOffset (varBlockSizes N) ⟨1, by decide⟩ + (j.1 * N.n + p.1)
  rw [vfOff_eq, vfN_eq]

lemma rawDepthVar_eq (N : NormalizedConnInstance) (j d : Fin N.n) :
    rawDepthVar (rawParamsOf N) j.1 d.1 = (depthVar N j d).1 := by
  change vfOff (⟨2, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + (j.1 * vfN (rawParamsOf N) + d.1) =
    blockOffset (varBlockSizes N) ⟨2, by decide⟩ + (j.1 * N.n + d.1)
  rw [vfOff_eq, vfN_eq]

lemma rawPEdgeVar_eq (N : NormalizedConnInstance) (j : Fin N.n) (α : Fin N.numEdges) :
    rawPEdgeVar (rawParamsOf N) j.1 α.1 = (pEdgeVar N j α).1 := by
  change vfOff (⟨3, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + (j.1 * vfM (rawParamsOf N) + α.1) =
    blockOffset (varBlockSizes N) ⟨3, by decide⟩ + (j.1 * N.numEdges + α.1)
  rw [vfOff_eq, vfM_eq]

lemma rawCEdgeVar_eq (N : NormalizedConnInstance) (j : Fin N.n) (α : Fin N.numEdges) :
    rawCEdgeVar (rawParamsOf N) j.1 α.1 = (cEdgeVar N j α).1 := by
  change vfOff (⟨4, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + (j.1 * vfM (rawParamsOf N) + α.1) =
    blockOffset (varBlockSizes N) ⟨4, by decide⟩ + (j.1 * N.numEdges + α.1)
  rw [vfOff_eq, vfM_eq]

lemma rawSideOwnerVar_eq (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) :
    rawSideOwnerVar (rawParamsOf N) pIdx.1 = (sideOwnerVar N pIdx).1 := by
  change vfOff (⟨5, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + pIdx.1 =
    blockOffset (varBlockSizes N) ⟨5, by decide⟩ + pIdx.1
  rw [vfOff_eq]

lemma rawSideIdxVar_eq (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) (s : Fin 3) :
    rawSideIdxVar (rawParamsOf N) pIdx.1 s.1 = (sideIdxVar N pIdx s).1 := by
  change vfOff (⟨6, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + (pIdx.1 * 3 + s.1) =
    blockOffset (varBlockSizes N) ⟨6, by decide⟩ + (pIdx.1 * 3 + s.1)
  rw [vfOff_eq]

lemma rawSignVar_eq (N : NormalizedConnInstance) (tag : Fin 5) (α β : Fin N.numEdges) (s : Fin 3) :
    rawSignVar (rawParamsOf N) tag.1 α.1 β.1 s.1 = (signVar N tag α β s).1 := by
  change vfOff (⟨7, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (((tag.1 * vfM (rawParamsOf N) + α.1) * vfM (rawParamsOf N) + β.1) * 3 + s.1) =
    blockOffset (varBlockSizes N) ⟨7, by decide⟩ +
      (((tag.1 * N.numEdges + α.1) * N.numEdges + β.1) * 3 + s.1)
  rw [vfOff_eq, vfM_eq]

lemma rawSelectIVar_eq (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1))
    (r : Fin (refinedNumRows N)) :
    rawSelectIVar (rawParamsOf N) k.1 r.1 = (selectIVar N k r).1 := by
  change vfOff (⟨8, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfRefRows (rawParamsOf N) + r.1) =
    blockOffset (varBlockSizes N) ⟨8, by decide⟩ + (k.1 * refinedNumRows N + r.1)
  rw [vfOff_eq, vfRefRows_eq]

lemma rawCycLenVar_eq (N : NormalizedConnInstance) (ℓ : Fin (N.numEdges + 1)) :
    rawCycLenVar (rawParamsOf N) ℓ.1 = (cycLenVar N ℓ).1 := by
  change vfOff (⟨9, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + ℓ.1 =
    blockOffset (varBlockSizes N) ⟨9, by decide⟩ + ℓ.1
  rw [vfOff_eq]

lemma rawCycVar_eq (N : NormalizedConnInstance) (k α : Fin N.numEdges) :
    rawCycVar (rawParamsOf N) k.1 α.1 = (cycVar N k α).1 := by
  change vfOff (⟨10, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfM (rawParamsOf N) + α.1) =
    blockOffset (varBlockSizes N) ⟨10, by decide⟩ + (k.1 * N.numEdges + α.1)
  rw [vfOff_eq, vfM_eq]

lemma rawInCycPrefixVar_eq (N : NormalizedConnInstance) (k : Fin N.numEdges) :
    rawInCycPrefixVar (rawParamsOf N) k.1 = (inCycPrefixVar N k).1 := by
  change vfOff (⟨11, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + k.1 =
    blockOffset (varBlockSizes N) ⟨11, by decide⟩ + k.1
  rw [vfOff_eq]

lemma rawExpVar_eq (N : NormalizedConnInstance) (α δ : Fin N.numEdges) :
    rawExpVar (rawParamsOf N) α.1 δ.1 = (expVar N α δ).1 := by
  change vfOff (⟨12, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (α.1 * vfM (rawParamsOf N) + δ.1) =
    blockOffset (varBlockSizes N) ⟨12, by decide⟩ + (α.1 * N.numEdges + δ.1)
  rw [vfOff_eq, vfM_eq]

lemma rawCycAdjVar_eq (N : NormalizedConnInstance) (γ₁ γ₂ : Fin N.numEdges) :
    rawCycAdjVar (rawParamsOf N) γ₁.1 γ₂.1 = (cycAdjVar N γ₁ γ₂).1 := by
  change vfOff (⟨13, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (γ₁.1 * vfM (rawParamsOf N) + γ₂.1) =
    blockOffset (varBlockSizes N) ⟨13, by decide⟩ + (γ₁.1 * N.numEdges + γ₂.1)
  rw [vfOff_eq, vfM_eq]

lemma rawYVar_eq (N : NormalizedConnInstance) (m : Fin N.n) (t : Fin (2 * (N.n - 1))) :
    rawYVar (rawParamsOf N) m.1 t.1 = (yVar N m t).1 := by
  change vfOff (⟨33, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (m.1 * vfT (rawParamsOf N) + t.1) =
    blockOffset (varBlockSizes N) ⟨33, by decide⟩ + (m.1 * (2 * (N.n - 1)) + t.1)
  rw [vfOff_eq, vfT_eq]

lemma zReSlot_val (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zReSlot N j b).1 = rawZReBase (rawParamsOf N) j.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨14, by decide⟩ + (j.1 * variantIntWidth N + b.1) =
    vfOff (⟨14, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + j.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma zImSlot_val (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zImSlot N j b).1 = rawZImBase (rawParamsOf N) j.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨15, by decide⟩ + (j.1 * variantIntWidth N + b.1) =
    vfOff (⟨15, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + j.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma zMidReSlot_val (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zMidReSlot N j b).1 = rawZMidReBase (rawParamsOf N) j.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨16, by decide⟩ + (j.1 * variantIntWidth N + b.1) =
    vfOff (⟨16, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + j.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma zMidImSlot_val (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zMidImSlot N j b).1 = rawZMidImBase (rawParamsOf N) j.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨17, by decide⟩ + (j.1 * variantIntWidth N + b.1) =
    vfOff (⟨17, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + j.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma zProdReSlot_val (N : NormalizedConnInstance) (i j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zProdReSlot N i j b).1 = rawZProdReBase (rawParamsOf N) i.1 j.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨18, by decide⟩ +
      ((i.1 * N.n + j.1) * variantIntWidth N + b.1) =
    vfOff (⟨18, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (i.1 * vfN (rawParamsOf N) + j.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma zProdImSlot_val (N : NormalizedConnInstance) (i j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zProdImSlot N i j b).1 = rawZProdImBase (rawParamsOf N) i.1 j.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨19, by decide⟩ +
      ((i.1 * N.n + j.1) * variantIntWidth N + b.1) =
    vfOff (⟨19, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (i.1 * vfN (rawParamsOf N) + j.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma prefNsSlot_val (N : NormalizedConnInstance) (k : Fin (N.n + 1)) (b : Fin (variantIntWidth N)) :
    (prefNsSlot N k b).1 = rawPrefNsBase (rawParamsOf N) k.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨20, by decide⟩ + (k.1 * variantIntWidth N + b.1) =
    vfOff (⟨20, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + k.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma suffNsSlot_val (N : NormalizedConnInstance) (k : Fin (N.n + 1)) (b : Fin (variantIntWidth N)) :
    (suffNsSlot N k b).1 = rawSuffNsBase (rawParamsOf N) k.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨21, by decide⟩ + (k.1 * variantIntWidth N + b.1) =
    vfOff (⟨21, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + k.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma otherNsSlot_val (N : NormalizedConnInstance) (m : Fin N.n) (b : Fin (variantIntWidth N)) :
    (otherNsSlot N m b).1 = rawOtherNsBase (rawParamsOf N) m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨22, by decide⟩ + (m.1 * variantIntWidth N + b.1) =
    vfOff (⟨22, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + m.1 * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfW_eq, Nat.add_assoc]

lemma aSlot_val (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1))
    (b : Fin (variantIntWidth N)) :
    (aSlot N r k b).1 = rawABase (rawParamsOf N) r.1 k.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨23, by decide⟩ +
      ((r.1 * (2 * N.n - 1) + k.1) * variantIntWidth N + b.1) =
    vfOff (⟨23, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (r.1 * vfD (rawParamsOf N) + k.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfD_eq, vfW_eq, Nat.add_assoc]

lemma bSlot_val (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (bSlot N r m b).1 = rawBBase (rawParamsOf N) r.1 m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨24, by decide⟩ +
      ((r.1 * N.n + m.1) * variantIntWidth N + b.1) =
    vfOff (⟨24, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (r.1 * vfN (rawParamsOf N) + m.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma aiSlot_val (N : NormalizedConnInstance) (k l : Fin (2 * N.n - 1))
    (b : Fin (variantIntWidth N)) :
    (aiSlot N k l b).1 = rawAIBase (rawParamsOf N) k.1 l.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨25, by decide⟩ +
      ((k.1 * (2 * N.n - 1) + l.1) * variantIntWidth N + b.1) =
    vfOff (⟨25, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfD (rawParamsOf N) + l.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfD_eq, vfW_eq, Nat.add_assoc]

lemma biSlot_val (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (biSlot N k m b).1 = rawBIBase (rawParamsOf N) k.1 m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨26, by decide⟩ +
      ((k.1 * N.n + m.1) * variantIntWidth N + b.1) =
    vfOff (⟨26, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfN (rawParamsOf N) + m.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma deltaSlot_val (N : NormalizedConnInstance) (b : Fin (variantIntWidth N)) :
    (deltaSlot N b).1 = rawDeltaBase (rawParamsOf N) + b.1 := by
  change blockOffset (varBlockSizes N) ⟨27, by decide⟩ + b.1 =
    vfOff (⟨27, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) + b.1
  rw [vfOff_eq]

lemma cSlot_val (N : NormalizedConnInstance) (k l : Fin (2 * N.n - 1))
    (b : Fin (variantIntWidth N)) :
    (cSlot N k l b).1 = rawCBase (rawParamsOf N) k.1 l.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨28, by decide⟩ +
      ((k.1 * (2 * N.n - 1) + l.1) * variantIntWidth N + b.1) =
    vfOff (⟨28, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfD (rawParamsOf N) + l.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfD_eq, vfW_eq, Nat.add_assoc]

lemma cbSlot_val (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (cbSlot N k m b).1 = rawCBBase (rawParamsOf N) k.1 m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨29, by decide⟩ +
      ((k.1 * N.n + m.1) * variantIntWidth N + b.1) =
    vfOff (⟨29, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfN (rawParamsOf N) + m.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma xSlot_val (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (xSlot N k m b).1 = rawXBase (rawParamsOf N) k.1 m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨30, by decide⟩ +
      ((k.1 * N.n + m.1) * variantIntWidth N + b.1) =
    vfOff (⟨30, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (k.1 * vfN (rawParamsOf N) + m.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma dbSlot_val (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (dbSlot N r m b).1 = rawDBBase (rawParamsOf N) r.1 m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨31, by decide⟩ +
      ((r.1 * N.n + m.1) * variantIntWidth N + b.1) =
    vfOff (⟨31, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (r.1 * vfN (rawParamsOf N) + m.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma wSlot_val (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (wSlot N r m b).1 = rawWBase (rawParamsOf N) r.1 m.1 + b.1 := by
  change blockOffset (varBlockSizes N) ⟨32, by decide⟩ +
      ((r.1 * N.n + m.1) * variantIntWidth N + b.1) =
    vfOff (⟨32, by decide⟩ : Fin numVarBlocks).1 (rawParamsOf N) +
      (r.1 * vfN (rawParamsOf N) + m.1) * vfW (rawParamsOf N) + b.1
  rw [vfOff_eq, vfN_eq, vfW_eq, Nat.add_assoc]

lemma bSlot_val_row (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (bSlot N r m b).1 = rawBBase (rawParamsOf N) r.1 0 + m.1 * variantIntWidth N + b.1 := by
  rw [bSlot_val]
  unfold rawBBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma dbSlot_val_row (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (dbSlot N r m b).1 = rawDBBase (rawParamsOf N) r.1 0 + m.1 * variantIntWidth N + b.1 := by
  rw [dbSlot_val]
  unfold rawDBBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma wSlot_val_row (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (wSlot N r m b).1 = rawWBase (rawParamsOf N) r.1 0 + m.1 * variantIntWidth N + b.1 := by
  rw [wSlot_val]
  unfold rawWBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma xSlot_val_row (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (xSlot N k m b).1 = rawXBase (rawParamsOf N) k.1 0 + m.1 * variantIntWidth N + b.1 := by
  rw [xSlot_val]
  unfold rawXBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma cbSlot_val_row (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (cbSlot N k m b).1 = rawCBBase (rawParamsOf N) k.1 0 + m.1 * variantIntWidth N + b.1 := by
  rw [cbSlot_val]
  unfold rawCBBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma biSlot_val_row (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (biSlot N k m b).1 = rawBIBase (rawParamsOf N) k.1 0 + m.1 * variantIntWidth N + b.1 := by
  rw [biSlot_val]
  unfold rawBIBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma zProdReSlot_val_row (N : NormalizedConnInstance) (i j : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (zProdReSlot N i j b).1 = rawZProdReBase (rawParamsOf N) i.1 0 + j.1 * variantIntWidth N + b.1 := by
  rw [zProdReSlot_val]
  unfold rawZProdReBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

lemma zProdImSlot_val_row (N : NormalizedConnInstance) (i j : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (zProdImSlot N i j b).1 = rawZProdImBase (rawParamsOf N) i.1 0 + j.1 * variantIntWidth N + b.1 := by
  rw [zProdImSlot_val]
  unfold rawZProdImBase
  rw [vfW_eq]
  simp only [Nat.add_zero, Nat.add_mul, Nat.add_assoc]

/-! ## Section 5: Polynomial & Formula Helper Agreement -/

private lemma spToRaw_smLinear_mon (n : ℕ) (c : ℤ) (v : Fin n) :
    ((smLinear c v).coeff, (List.finRange n).map (smLinear c v).exps) =
      rawSmLinearR (List.range n) c v.1 := by
  have h := spToRaw_smLinear (n := n) c v
  simp only [spToRaw, List.map_singleton, List.singleton_inj] at h
  exact h

private lemma spToRaw_smConst_mon (n : ℕ) (c : ℤ) :
    ((smConst (n := n) c).coeff, (List.finRange n).map (smConst (n := n) c).exps) =
      rawSmConstR (List.range n) c := by
  have h := spToRaw_smConst (n := n) c
  simp only [spToRaw, List.map_singleton, List.singleton_inj] at h
  exact h

private lemma spToRaw_map_smLinear (n K : ℕ) (c : Fin K → ℤ) (v : Fin K → Fin n) :
    spToRaw ((List.finRange K).map fun i => smLinear (c i) (v i)) =
      (List.finRange K).map fun i => rawSmLinearR (List.range n) (c i) (v i).1 := by
  unfold spToRaw
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact spToRaw_smLinear_mon n (c i) (v i)

lemma spToRaw_twoIntPoly (N : NormalizedConnInstance)
    (slot : Fin (variantIntWidth N) → Fin (varCount N)) (base : ℕ)
    (hslot : ∀ b : Fin (variantIntWidth N), (slot b).1 = base + b.1) :
    spToRaw (twoIntPoly (one_le_variantIntWidth N) slot) =
      rawTwoIntPolyP (rawParamsOf N) base := by
  unfold twoIntPoly rawTwoIntPolyP
  rw [spToRaw_append, vfW1Range_eq, vfVarRange_eq, vfTwoPowW_eq, vfW_eq]
  have h1 : spToRaw ((List.finRange (variantIntWidth N - 1)).map fun i =>
        smLinear ((2 : ℤ) ^ i.1) (slot ⟨i.1, by omega⟩)) =
      (List.range (variantIntWidth N - 1)).map fun i =>
        rawSmLinearR (List.range (varCount N)) ((vfTwoPows (rawParamsOf N)).getD i 0) (base + i) := by
    rw [spToRaw_map_smLinear (varCount N) (variantIntWidth N - 1)
        (fun i => (2 : ℤ) ^ i.1) (fun i => slot ⟨i.1, by omega⟩),
      ← vf_finRange_map_val (variantIntWidth N - 1), List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    rw [vfTwoPows_getD N i.1 i.2, hslot ⟨i.1, by omega⟩]
  have h2 : spToRaw [smLinear (-((2 : ℤ) ^ (variantIntWidth N - 1)))
        (slot ⟨variantIntWidth N - 1, by have := one_le_variantIntWidth N; omega⟩), smConst (-1)] =
      [rawSmLinearR (List.range (varCount N)) (-((2 : ℤ) ^ (variantIntWidth N - 1)))
        (base + (variantIntWidth N - 1)), rawSmConstR (List.range (varCount N)) (-1)] := by
    unfold spToRaw
    rw [List.map_cons, List.map_cons, List.map_nil,
      spToRaw_smLinear_mon (varCount N), spToRaw_smConst_mon (varCount N),
      hslot ⟨variantIntWidth N - 1, by have := one_le_variantIntWidth N; omega⟩]
  exact congrArg₂ (· ++ ·) h1 h2

lemma encQFFormula_slotLinEq (N : NormalizedConnInstance)
    (lhsSlot : Fin (variantIntWidth N) → Fin (varCount N)) (lhsBase : ℕ)
    (hlhs : ∀ b, (lhsSlot b).1 = lhsBase + b.1)
    (terms : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))))
    (rawTerms : List (ℤ × ℕ))
    (hterms : List.Forall₂ (fun t rt => t.1 = rt.1 ∧ ∀ b, (t.2 b).1 = rt.2 + b.1) terms rawTerms)
    (c0 : ℤ) :
    encQFFormula (slotLinEq (one_le_variantIntWidth N) lhsSlot terms c0) =
      rawSlotLinEqP (rawParamsOf N) lhsBase rawTerms c0 := by
  unfold slotLinEq rawSlotLinEqP
  rw [encAtomEqZero_eq_raw, spToRaw_polySub, spToRaw_twoIntPoly N lhsSlot lhsBase hlhs,
    spToRaw_append, spToRaw_polySum]
  have hcon := spToRaw_smConst (n := varCount N) (2 * c0)
  rw [vfVarRange_eq, ← hcon]
  have hmap : (terms.map (spToRaw ∘ fun (c, s) => polyScale c (twoIntPoly (one_le_variantIntWidth N) s))) =
      rawTerms.map fun (c, s) => rawPolyScale c (rawTwoIntPolyP (rawParamsOf N) s) :=
    list_map_eq_of_forall₂ hterms (fun t rt h => by
      rcases t with ⟨c, s⟩
      rcases rt with ⟨rc, rs⟩
      obtain ⟨hc, hs⟩ := h
      dsimp only at hc hs
      dsimp only [Function.comp_apply]
      rw [spToRaw_polyScale, hc, spToRaw_twoIntPoly N s rs hs])
  rw [List.map_map, hmap]

lemma encQFFormula_intMulEq (N : NormalizedConnInstance)
    (slotA slotB slotC : Fin (variantIntWidth N) → Fin (varCount N))
    (bA bB bC : ℕ)
    (hA : ∀ b, (slotA b).1 = bA + b.1)
    (hB : ∀ b, (slotB b).1 = bB + b.1)
    (hC : ∀ b, (slotC b).1 = bC + b.1) :
    encQFFormula (intMulEq (one_le_variantIntWidth N) slotA slotB slotC) =
      rawIntMulEqP (rawParamsOf N) bA bB bC := by
  unfold intMulEq rawIntMulEqP
  rw [encAtomEqZero_eq_raw, spToRaw_polySub, spToRaw_polyMul, spToRaw_polyScale,
    vfVarRange_eq, spToRaw_twoIntPoly N slotA bA hA,
    spToRaw_twoIntPoly N slotB bB hB, spToRaw_twoIntPoly N slotC bC hC]

lemma encQFFormula_intSumMulEq (N : NormalizedConnInstance)
    (pairs : List ((Fin (variantIntWidth N) → Fin (varCount N)) ×
      (Fin (variantIntWidth N) → Fin (varCount N))))
    (rawPairs : List (ℕ × ℕ))
    (hpairs : List.Forall₂ (fun p rp =>
      (∀ b, (p.1 b).1 = rp.1 + b.1) ∧ (∀ b, (p.2 b).1 = rp.2 + b.1)) pairs rawPairs)
    (posSign : Bool)
    (rhsSlot : Fin (variantIntWidth N) → Fin (varCount N)) (rhsBase : ℕ)
    (hrhs : ∀ b, (rhsSlot b).1 = rhsBase + b.1) :
    encQFFormula (intSumMulEq (one_le_variantIntWidth N) pairs posSign rhsSlot) =
      rawIntSumMulEqP (rawParamsOf N) rawPairs posSign rhsBase := by
  unfold intSumMulEq rawIntSumMulEqP
  rw [encAtomEqZero_eq_raw, spToRaw_polySub, spToRaw_polySum, spToRaw_polyScale,
    spToRaw_twoIntPoly N rhsSlot rhsBase hrhs]
  congr 1
  congr 1
  congr 1
  rw [List.map_map]
  exact list_map_eq_of_forall₂ hpairs (fun p rp h => by
    rcases p with ⟨sA, sB⟩
    rcases rp with ⟨rA, rB⟩
    dsimp only at h
    dsimp only [Function.comp_apply]
    rw [spToRaw_polyMul, vfVarRange_eq,
      spToRaw_twoIntPoly N sA rA h.1, spToRaw_twoIntPoly N sB rB h.2])

lemma encQFFormula_intSumMulSubProdEq (N : NormalizedConnInstance)
    (pairs : List ((Fin (variantIntWidth N) → Fin (varCount N)) ×
      (Fin (variantIntWidth N) → Fin (varCount N))))
    (rawPairs : List (ℕ × ℕ))
    (hpairs : List.Forall₂ (fun p rp =>
      (∀ b, (p.1 b).1 = rp.1 + b.1) ∧ (∀ b, (p.2 b).1 = rp.2 + b.1)) pairs rawPairs)
    (mulA mulB rhsSlot : Fin (variantIntWidth N) → Fin (varCount N))
    (mulABase mulBBase rhsBase : ℕ)
    (hmulA : ∀ b, (mulA b).1 = mulABase + b.1)
    (hmulB : ∀ b, (mulB b).1 = mulBBase + b.1)
    (hrhs : ∀ b, (rhsSlot b).1 = rhsBase + b.1) :
    encQFFormula (intSumMulSubProdEq (one_le_variantIntWidth N) pairs mulA mulB rhsSlot) =
      rawIntSumMulSubProdEqP (rawParamsOf N) rawPairs mulABase mulBBase rhsBase := by
  unfold intSumMulSubProdEq rawIntSumMulSubProdEqP
  rw [encAtomEqZero_eq_raw, spToRaw_polySub, spToRaw_polySum, spToRaw_append,
    spToRaw_polyMul, spToRaw_polyScale, vfVarRange_eq,
    spToRaw_twoIntPoly N mulA mulABase hmulA,
    spToRaw_twoIntPoly N mulB mulBBase hmulB,
    spToRaw_twoIntPoly N rhsSlot rhsBase hrhs]
  congr 1
  congr 1
  congr 1
  rw [List.map_map]
  exact list_map_eq_of_forall₂ hpairs (fun p rp h => by
    rcases p with ⟨sA, sB⟩
    rcases rp with ⟨rA, rB⟩
    dsimp only at h
    dsimp only [Function.comp_apply]
    rw [spToRaw_polyMul, spToRaw_twoIntPoly N sA rA h.1, spToRaw_twoIntPoly N sB rB h.2])

lemma encQFFormula_intBounds (N : NormalizedConnInstance)
    (lo hi : ℤ) (slot : Fin (variantIntWidth N) → Fin (varCount N)) (base : ℕ)
    (hslot : ∀ b, (slot b).1 = base + b.1) :
    encQFFormula (intBounds (one_le_variantIntWidth N) lo hi slot) =
      rawIntBoundsP (rawParamsOf N) lo hi base := by
  unfold intBounds rawIntBoundsP
  dsimp only
  rw [encAnd_eq_raw, encAtomGeZero_eq_raw, encAtomGeZero_eq_raw,
    spToRaw_polySub, spToRaw_polySub,
    spToRaw_twoIntPoly N slot base hslot,
    spToRaw_smConst (n := varCount N) (2 * lo),
    spToRaw_smConst (n := varCount N) (2 * hi),
    vfVarRange_eq]

private lemma forall₂_eq_pair {α β : Type*} {R : α → β → Prop}
    (a₁ a₂ : α) (b₁ b₂ : β) (h₁ : R a₁ b₁) (h₂ : R a₂ b₂) :
    List.Forall₂ R [a₁, a₂] [b₁, b₂] :=
  List.Forall₂.cons h₁ (List.Forall₂.cons h₂ List.Forall₂.nil)

lemma encQFFormula_diffDotRowConstsEq (N : NormalizedConnInstance)
    (r : Fin (refinedNumRows N)) (g : GaussianInt)
    (i₁ : Fin N.n) (p₁ : GaussianInt) (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) :
    encQFFormula (diffDotRowConstsEq N r g i₁ p₁ i₂ p₂ cζ) =
      rawDiffDotRowConstsEqP (rawParamsOf N) ((r.1, g), ((i₁.1, p₁), ((i₂.1, p₂), cζ))) := by
  unfold diffDotRowConstsEq rawDiffDotRowConstsEqP
  rw [rawBigAndBits_eq_vfBigAnd, List.map_append]
  congr 1
  congr 1
  · rw [vfDRange_eq, vfD_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_map, List.map_map]
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    have haVal : ((if k.1 = 2 * N.n - 1 - 1 then cζ else 0) +
        (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then g.re else 0) +
        (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then g.im else 0) -
        (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then g.re else 0) -
        (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then g.im else 0)) =
        ((if k.1 == 2 * N.n - 1 - 1 then cζ else 0) +
        (if (i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1)) then g.re else 0) +
        (if (i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1) + 1) then g.im else 0) -
        (if (i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1)) then g.re else 0) -
        (if (i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1) + 1) then g.im else 0)) := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    rw [haVal]
    exact encQFFormula_slotLinEq N (aSlot N r k) (rawABase (rawParamsOf N) r.1 k.1)
      (aSlot_val N r k) [] [] List.Forall₂.nil _
  · rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left
    intro m _
    dsimp only [Function.comp_apply]
    have hm1 : (m = i₁) ↔ (m.1 = i₁.1) := Fin.ext_iff
    have hm2 : (m = i₂) ↔ (m.1 = i₂.1) := Fin.ext_iff
    have hterms : List.Forall₂ (fun t rt => t.1 = rt.1 ∧ ∀ b, (t.2 b).1 = rt.2 + b.1)
        ((if m = i₂ then [((g.conj * p₂).re, zReSlot N i₂), (-(g.conj * p₂).im, zImSlot N i₂)] else []) ++
         (if m = i₁ then [(-(g.conj * p₁).re, zReSlot N i₁), ((g.conj * p₁).im, zImSlot N i₁)] else []))
        ((if m.1 == i₂.1 then [((g.conj * p₂).re, rawZReBase (rawParamsOf N) i₂.1),
            (-(g.conj * p₂).im, rawZImBase (rawParamsOf N) i₂.1)] else []) ++
         (if m.1 == i₁.1 then [(-(g.conj * p₁).re, rawZReBase (rawParamsOf N) i₁.1),
            ((g.conj * p₁).im, rawZImBase (rawParamsOf N) i₁.1)] else [])) := by
      apply forall₂_append
      · by_cases h : m = i₂
        · have h' : (m.1 == i₂.1) = true := beq_iff_eq.mpr (hm2.mp h)
          rw [if_pos h, if_pos h']
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zReSlot_val N i₂⟩ ⟨rfl, zImSlot_val N i₂⟩
        · have h' : (m.1 == i₂.1) = false := beq_false_of_ne (fun he => h (hm2.mpr he))
          rw [if_neg h, if_neg (by simp [h'])]
          exact List.Forall₂.nil
      · by_cases h : m = i₁
        · have h' : (m.1 == i₁.1) = true := beq_iff_eq.mpr (hm1.mp h)
          rw [if_pos h, if_pos h']
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zReSlot_val N i₁⟩ ⟨rfl, zImSlot_val N i₁⟩
        · have h' : (m.1 == i₁.1) = false := beq_false_of_ne (fun he => h (hm1.mpr he))
          rw [if_neg h, if_neg (by simp [h'])]
          exact List.Forall₂.nil
    exact encQFFormula_slotLinEq N (bSlot N r m) (rawBBase (rawParamsOf N) r.1 m.1)
      (bSlot_val N r m) _ _ hterms 0

lemma encQFFormula_diffDotRowLinEq (N : NormalizedConnInstance)
    (r : Fin (refinedNumRows N)) (gc : GaussianInt) (ig : Fin N.n)
    (i₁ : Fin N.n) (p₁ : GaussianInt) (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) :
    encQFFormula (diffDotRowLinEq N r gc ig i₁ p₁ i₂ p₂ cζ) =
      rawDiffDotRowLinEqP (rawParamsOf N) ig.1 ((r.1, gc), ((i₁.1, p₁), ((i₂.1, p₂), cζ))) := by
  unfold diffDotRowLinEq rawDiffDotRowLinEqP
  rw [rawBigAndBits_eq_vfBigAnd, List.map_append]
  congr 1
  congr 1
  · rw [vfDRange_eq, vfD_eq, ← vf_finRange_map_val (2 * N.n - 1), List.map_map, List.map_map]
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    have hterms : List.Forall₂ (fun t rt => t.1 = rt.1 ∧ ∀ b, (t.2 b).1 = rt.2 + b.1)
        ((if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then
            [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)] else []) ++
         (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then
            [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)] else []) ++
         (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then
            [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)] else []) ++
         (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then
            [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)] else []))
        ((if (i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1)) then
            [(gc.re, rawZReBase (rawParamsOf N) ig.1), (-gc.im, rawZImBase (rawParamsOf N) ig.1)] else []) ++
         (if (i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1) + 1) then
            [(gc.re, rawZImBase (rawParamsOf N) ig.1), (gc.im, rawZReBase (rawParamsOf N) ig.1)] else []) ++
         (if (i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1)) then
            [(-gc.re, rawZReBase (rawParamsOf N) ig.1), (gc.im, rawZImBase (rawParamsOf N) ig.1)] else []) ++
         (if (i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1) + 1) then
            [(-gc.re, rawZImBase (rawParamsOf N) ig.1), (-gc.im, rawZReBase (rawParamsOf N) ig.1)] else [])) := by
      refine forall₂_append (forall₂_append (forall₂_append ?_ ?_) ?_) ?_
      · by_cases h : i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1)
        · have hb : ((i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact h
          rw [if_pos h, if_pos hb]
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zReSlot_val N ig⟩ ⟨rfl, zImSlot_val N ig⟩
        · have hb : ((i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1))) = false := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]; tauto
          rw [if_neg h, if_neg (by simp only [hb, Bool.false_eq_true, not_false_eq_true])]
          exact List.Forall₂.nil
      · by_cases h : i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1
        · have hb : ((i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1) + 1)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact h
          rw [if_pos h, if_pos hb]
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zImSlot_val N ig⟩ ⟨rfl, zReSlot_val N ig⟩
        · have hb : ((i₁.1 != 0) && (k.1 == 2 * (i₁.1 - 1) + 1)) = false := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]; tauto
          rw [if_neg h, if_neg (by simp only [hb, Bool.false_eq_true, not_false_eq_true])]
          exact List.Forall₂.nil
      · by_cases h : i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1)
        · have hb : ((i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact h
          rw [if_pos h, if_pos hb]
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zReSlot_val N ig⟩ ⟨rfl, zImSlot_val N ig⟩
        · have hb : ((i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1))) = false := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]; tauto
          rw [if_neg h, if_neg (by simp only [hb, Bool.false_eq_true, not_false_eq_true])]
          exact List.Forall₂.nil
      · by_cases h : i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1
        · have hb : ((i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1) + 1)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact h
          rw [if_pos h, if_pos hb]
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zImSlot_val N ig⟩ ⟨rfl, zReSlot_val N ig⟩
        · have hb : ((i₂.1 != 0) && (k.1 == 2 * (i₂.1 - 1) + 1)) = false := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]; tauto
          rw [if_neg h, if_neg (by simp only [hb, Bool.false_eq_true, not_false_eq_true])]
          exact List.Forall₂.nil
    have hc0 : (if k.1 = 2 * N.n - 1 - 1 then cζ else 0) =
        if (k.1 == 2 * N.n - 1 - 1) then cζ else 0 := by
      simp only [beq_iff_eq]
    rw [hc0]
    exact encQFFormula_slotLinEq N (aSlot N r k) (rawABase (rawParamsOf N) r.1 k.1)
      (aSlot_val N r k) _ _ hterms _
  · rw [vfNRange_eq, ← vf_finRange_map_val N.n, List.map_map, List.map_map]
    apply List.map_congr_left
    intro m _
    dsimp only [Function.comp_apply]
    have hm1 : (m = i₁) ↔ (m.1 = i₁.1) := Fin.ext_iff
    have hm2 : (m = i₂) ↔ (m.1 = i₂.1) := Fin.ext_iff
    have hterms : List.Forall₂ (fun t rt => t.1 = rt.1 ∧ ∀ b, (t.2 b).1 = rt.2 + b.1)
        ((if m = i₂ then [((gc.conj * p₂).re, zProdReSlot N ig i₂),
            (-(gc.conj * p₂).im, zProdImSlot N ig i₂)] else []) ++
         (if m = i₁ then [(-(gc.conj * p₁).re, zProdReSlot N ig i₁),
            ((gc.conj * p₁).im, zProdImSlot N ig i₁)] else []))
        ((if m.1 == i₂.1 then [((gc.conj * p₂).re, rawZProdReBase (rawParamsOf N) ig.1 i₂.1),
            (-(gc.conj * p₂).im, rawZProdImBase (rawParamsOf N) ig.1 i₂.1)] else []) ++
         (if m.1 == i₁.1 then [(-(gc.conj * p₁).re, rawZProdReBase (rawParamsOf N) ig.1 i₁.1),
            ((gc.conj * p₁).im, rawZProdImBase (rawParamsOf N) ig.1 i₁.1)] else [])) := by
      apply forall₂_append
      · by_cases h : m = i₂
        · have h' : (m.1 == i₂.1) = true := beq_iff_eq.mpr (hm2.mp h)
          rw [if_pos h, if_pos h']
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zProdReSlot_val N ig i₂⟩ ⟨rfl, zProdImSlot_val N ig i₂⟩
        · have h' : (m.1 == i₂.1) = false := beq_false_of_ne (fun he => h (hm2.mpr he))
          rw [if_neg h, if_neg (by simp only [h', Bool.false_eq_true, not_false_eq_true])]
          exact List.Forall₂.nil
      · by_cases h : m = i₁
        · have h' : (m.1 == i₁.1) = true := beq_iff_eq.mpr (hm1.mp h)
          rw [if_pos h, if_pos h']
          exact forall₂_eq_pair _ _ _ _ ⟨rfl, zProdReSlot_val N ig i₁⟩ ⟨rfl, zProdImSlot_val N ig i₁⟩
        · have h' : (m.1 == i₁.1) = false := beq_false_of_ne (fun he => h (hm1.mpr he))
          rw [if_neg h, if_neg (by simp only [h', Bool.false_eq_true, not_false_eq_true])]
          exact List.Forall₂.nil
    exact encQFFormula_slotLinEq N (bSlot N r m) (rawBBase (rawParamsOf N) r.1 m.1)
      (bSlot_val N r m) _ _ hterms 0

private lemma spToRaw_map_add_exps {n : ℕ} (p : SparsePoly n) (e : Fin n → ℕ) :
    spToRaw (p.map fun mon => { coeff := mon.coeff, exps := fun v => mon.exps v + e v }) =
      (spToRaw p).map fun mon =>
        (mon.1, (List.range n).map fun v => mon.2.getD v 0 + ((List.finRange n).map e).getD v 0) := by
  unfold spToRaw
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro mon _
  dsimp only [Function.comp_apply]
  congr 1
  rw [← vf_finRange_map_val n, List.map_map]
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_apply]
  have h1 : ((List.finRange n).map mon.exps).getD v.1 0 = mon.exps v := by
    rw [List.getD_eq_getElem _ _ (by simp [v.2])]
    simp
  have h2 : ((List.finRange n).map e).getD v.1 0 = e v := by
    rw [List.getD_eq_getElem _ _ (by simp [v.2])]
    simp
  rw [h1, h2]

lemma spToRaw_rowLenProdPoly (N : NormalizedConnInstance)
    (slot : Fin N.n → Fin (variantIntWidth N) → Fin (varCount N)) (base0 : ℕ)
    (hslot : ∀ m b, (slot m b).1 = base0 + m.1 * variantIntWidth N + b.1) :
    spToRaw (rowLenProdPoly N slot) = rawRowLenProdPolyP (rawParamsOf N) base0 := by
  unfold rowLenProdPoly rawRowLenProdPolyP
  rw [vfNRange_eq, vfVarRange_eq, vfTRange_eq, vfW_eq]
  rw [← vf_finRange_map_val N.n, List.flatMap_map]
  unfold spToRaw
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro m _
  dsimp only [Function.comp_apply]
  change spToRaw ((twoIntPoly (one_le_variantIntWidth N) (slot m)).map fun mon =>
      { coeff := mon.coeff, exps := fun v => mon.exps v +
        ((List.finRange (2 * (N.n - 1))).map fun t => if v = yVar N m t then 1 else 0).sum }) = _
  rw [spToRaw_map_add_exps, spToRaw_twoIntPoly N (slot m) (base0 + m.1 * variantIntWidth N) (hslot m)]
  have hyExps : ((List.finRange (varCount N)).map fun v =>
      ((List.finRange (2 * (N.n - 1))).map fun t => if v = yVar N m t then 1 else 0).sum) =
      ((List.range (varCount N)).map fun v =>
        ((List.range (2 * (N.n - 1))).map fun t =>
          if v == rawYVar (rawParamsOf N) m.1 t then 1 else 0).sum) := by
    rw [← vf_finRange_map_val (varCount N), List.map_map]
    apply List.map_congr_left
    intro v _
    dsimp only [Function.comp_apply]
    rw [← vf_finRange_map_val (2 * (N.n - 1)), List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    dsimp only [Function.comp_apply]
    rw [rawYVar_eq N m t]
    by_cases h : v = yVar N m t
    · have h' : (v.1 == (yVar N m t).1) = true := beq_iff_eq.mpr (congrArg Fin.val h)
      rw [if_pos h, if_pos h']
    · have h' : (v.1 == (yVar N m t).1) = false := beq_false_of_ne (fun he => h (Fin.ext he))
      rw [if_neg h, if_neg (by simp only [h', Bool.false_eq_true, not_false_eq_true])]
  rw [hyExps]

end ConnLean
