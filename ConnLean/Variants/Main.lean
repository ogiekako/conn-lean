import ConnLean.Variants.LowerMain
import ConnLean.Variants.VariantUpperTM2
import ConnLean.Section6TM
import ConnLean.Millennium.Bridge

/-!
# End-to-End Formalization of Theorem 20: Reflections & Simple-Polygon / Hole-Free Unions

This module integrates the upper-bound and lower-bound reductions for all five `CONN` variants
introduced in v2 of *The Complexity of Connecting Polygons* (Theorem 20 & Appendix E.3):

1. `CONNRefl.Accepted`: rotations and reflections (`PlaneIsometry` / $\mathrm{O}(2)$), connected
   union interior.
2. `CONNSimple.Accepted`: proper rigid motions ($\mathrm{SO}(2)$), union equal to the closed region
   of a `SimplePolygon` (`Schoenflies.ClosedPolygon`).
3. `CONNSimpleRefl.Accepted`: rotations and reflections ($\mathrm{O}(2)$), union equal to the
   closed region of a `SimplePolygon`.
4. `CONNHoleFree.Accepted`: proper rigid motions ($\mathrm{SO}(2)$), connected union interior and
   connected complement (`(⋃_i M_i(P_i))ᶜ`).
5. `CONNHoleFreeRefl.Accepted`: rotations and reflections ($\mathrm{O}(2)$), connected union
   interior and connected complement.

Every variant is proved:
- computably polynomial-size many-one equivalent (`PolyManyOneEquiv`) to both `PLLETR.Accepted`
  and `CONN.Accepted`,
- polynomial-time Turing-machine many-one equivalent (`PolyTimeTMEquiv` over Mathlib's
  `Turing.TM2ComputableInPolyTime`) to both `PLLETR.Accepted` and `CONN.Accepted`, and
- two-way `Millennium.PolynomialTimeReducible` (`LeanMillenniumPrizeProblems`) to `PLLETR.Accepted`,
together with the sequential single-segment disk-gluing construction (`plletrToConnV2_diskGluing`)
and the $O(P^2)$ / $\le 560$ vertex bounds (`theorem_variants_moreover`,
`theorem_variants_tm_moreover`).
-/

namespace ConnLean

/-! ## 1. Auxiliary Encoding-Length Bounds for `PolyManyOne` -/

private lemma vmain_intBitLen_le_encInt (z : ℤ) : intBitLen z ≤ (encInt z).length := by
  unfold intBitLen encInt
  simp only [List.length_cons]
  have h := natBitLen_le_encNat_length z.natAbs
  omega

private lemma vmain_ratBitLen_le_encRat (q : ℚ) : ratBitLen q ≤ (encRat q).length := by
  unfold ratBitLen encRat
  rw [List.length_append]
  have h1 := vmain_intBitLen_le_encInt q.num
  have h2 := natBitLen_le_encNat_length q.den
  omega

private lemma vmain_encList_sum_le {α : Type*} (ea : α → List Bool) (f : α → ℕ)
    (hf : ∀ a, f a ≤ (ea a).length) (l : List α) :
    l.length + (l.map f).sum ≤ (encList ea l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, encList, List.length_append]
    have ha := hf a
    omega

private lemma vmain_ratSimplePolygon_bitSize_le_enc (P : RatSimplePolygon) :
    Sized.bitSize P ≤ (encRatSimplePolygon P).length := by
  change RatSimplePolygon.bitSize P ≤ (encRatSimplePolygon P).length
  unfold RatSimplePolygon.bitSize encRatSimplePolygon
  rw [List.length_append]
  let g : Fin (P.m + 3) → List Bool := fun i =>
    let v := P.verts (i.1 : ZMod (P.m + 3))
    encRat v.1 ++ encRat v.2
  let f : Fin (P.m + 3) → ℕ := fun i =>
    ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).1 +
    ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).2
  have hfg : ∀ i : Fin (P.m + 3), f i ≤ (g i).length := fun i => by
    dsimp only [f, g]
    rw [List.length_append]
    have h1 := vmain_ratBitLen_le_encRat (P.verts (i.1 : ZMod (P.m + 3))).1
    have h2 := vmain_ratBitLen_le_encRat (P.verts (i.1 : ZMod (P.m + 3))).2
    omega
  have hlist := vmain_encList_sum_le g f hfg (List.finRange (P.m + 3))
  have hlen : (List.finRange (P.m + 3)).length = P.m + 3 := List.length_finRange
  have hsum : ((List.finRange (P.m + 3)).map f).sum = ∑ i : Fin (P.m + 3), f i := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [hlen, hsum] at hlist
  dsimp only [f, g] at hlist ⊢
  omega

private lemma vmain_conn_bitSize_le_encodeConn (inst : ConnInstance) :
    Sized.bitSize inst ≤ (encodeConn inst).length := by
  change inst.n + ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) ≤ (encodeConn inst).length
  unfold encodeConn encFinFun
  rw [List.length_append]
  have hlist := vmain_encList_sum_le encRatSimplePolygon Sized.bitSize
    vmain_ratSimplePolygon_bitSize_le_enc (List.ofFn inst.pieces)
  have hlen : (List.ofFn inst.pieces).length = inst.n := List.length_ofFn
  have hsum : ((List.ofFn inst.pieces).map Sized.bitSize).sum =
      ∑ i : Fin inst.n, Sized.bitSize (inst.pieces i) := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hlen, hsum] at hlist
  omega

private lemma vmain_encInt_le_intBitLen (z : ℤ) : (encInt z).length ≤ 2 * intBitLen z := by
  unfold encInt intBitLen
  simp only [List.length_cons]
  have h := encNat_length_le z.natAbs
  omega

private lemma vmain_encList_le_sum {α : Type*} (ea : α → List Bool) (f : α → ℕ)
    (hf : ∀ a, (ea a).length ≤ f a) (l : List α) :
    (encList ea l).length ≤ 1 + l.length + (l.map f).sum := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    have ha := hf a
    omega

private lemma vmain_encodePLLETRStd_le_bitSize (X : PLLETRInstance) :
    (encodePLLETRStd X).length ≤ 4 * Sized.bitSize X + 4 := by
  have hm : (encNat X.m).length ≤ 2 * X.m + 3 := by
    have h1 := encNat_length_le X.m
    have h2 : Nat.log 2 X.m ≤ X.m := Nat.log_le_self 2 X.m
    unfold natBitLen at h1
    omega
  have hn : (encUnary X.n).length = X.n + 1 := by
    simp [encUnary]
  have hpairs : (encFinFun encIntVec2 X.pairs).length ≤
      1 + X.m + 2 * ∑ e : Fin X.m, intVec2BitLen (X.pairs e) := by
    unfold encFinFun
    have hv : ∀ u : IntVec2, (encIntVec2 u).length ≤ 2 * intVec2BitLen u := fun u => by
      unfold encIntVec2 intVec2BitLen
      rw [List.length_append]
      have ha := vmain_encInt_le_intBitLen u.a
      have hb := vmain_encInt_le_intBitLen u.b
      omega
    have hl := vmain_encList_le_sum encIntVec2 (fun u => 2 * intVec2BitLen u) hv (List.ofFn X.pairs)
    rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at hl
    simp only [Function.comp_def, ← Finset.mul_sum] at hl
    exact hl
  have hform : (encQFFormula X.formula).length ≤ 4 * qfFormulaSize X.formula := by
    have hmon : ∀ {n : ℕ} (mon : SparseMonomial n),
        (encSparseMonomial mon).length ≤ 2 * sparseMonomialSize mon := fun {n} mon => by
      unfold encSparseMonomial sparseMonomialSize encFinFun
      rw [List.length_append]
      have hc := vmain_encInt_le_intBitLen mon.coeff
      have hu : ∀ k : ℕ, (encUnary k).length ≤ k + 1 := fun k => by simp [encUnary]
      have hl := vmain_encList_le_sum encUnary (fun k => k + 1) hu (List.ofFn mon.exps)
      have hsum : ((List.ofFn mon.exps).map (fun k => k + 1)).sum =
          (∑ i : Fin n, mon.exps i) + n := by
        have h0 : ∀ l : List ℕ, (l.map (fun k => k + 1)).sum = l.sum + l.length := by
          intro l; induction l with
          | nil => simp
          | cons a t ih => simp [ih]; omega
        rw [h0, List.sum_ofFn, List.length_ofFn]
      rw [List.length_ofFn, hsum] at hl
      omega
    have hpoly : ∀ {n : ℕ} (f : SparsePoly n),
        (encSparsePoly f).length ≤ 3 * sparsePolySize f := fun f => by
      induction f with
      | nil => simp [encSparsePoly, encList, sparsePolySize]
      | cons m t ih =>
        simp only [encSparsePoly, encList, List.length_cons, List.length_append,
          sparsePolySize, List.map_cons, List.sum_cons] at ih ⊢
        have hm0 := hmon m
        have hms : 1 ≤ sparseMonomialSize m := by unfold sparseMonomialSize; omega
        omega
    have hqf : ∀ {n : ℕ} (φ : QFFormula n),
        (encQFFormula φ).length ≤ 4 * qfFormulaSize φ := fun φ => by
      induction φ with
      | atom a =>
        cases a with
        | eqZero f =>
          simp only [encQFFormula, encQFAtom, List.length_cons, qfFormulaSize]
          have := hpoly f; omega
        | geZero f =>
          simp only [encQFFormula, encQFAtom, List.length_cons, qfFormulaSize]
          have := hpoly f; omega
      | const b => simp [encQFFormula, qfFormulaSize]
      | not ψ ih => simp only [encQFFormula, List.length_cons, qfFormulaSize]; omega
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        simp only [encQFFormula, List.length_cons, List.length_append, qfFormulaSize]; omega
      | or ψ₁ ψ₂ ih₁ ih₂ =>
        simp only [encQFFormula, List.length_cons, List.length_append, qfFormulaSize]; omega
    exact hqf X.formula
  have hlen : (encodePLLETRStd X).length =
      (encNat X.m).length + (encFinFun encIntVec2 X.pairs).length +
      (encUnary X.n).length + (encQFFormula X.formula).length := by
    unfold encodePLLETRStd; simp only [List.length_append]
  dsimp only [Sized.bitSize]
  omega

/-- Polynomial `Sized.bitSize` bound for the v2 lower-bound reduction `plletrToConnV2`. -/
theorem plletrToConnV2_size_bound :
    ∃ C d : ℕ, ∀ X : PLLETRInstance,
      Sized.bitSize (plletrToConnV2 X) ≤ C * (Sized.bitSize X + 1) ^ d := by
  rcases PolyTM.output_poly plletrToConnV2_polyTM_std with ⟨Q, hQ⟩
  let d := Q.natDegree
  refine ⟨(Q.eval 1 + 1) * 5 ^ d, d, fun X => ?_⟩
  set L := (encodePLLETRStd X).length
  have hQ_le : Q.eval L ≤ (Q.eval 1 + 1) * (L + 1) ^ d := by
    have h1 : Q.eval 1 = ∑ i ∈ Finset.range (d + 1), Q.coeff i := by
      dsimp only [d]; rw [Polynomial.eval_eq_sum_range]; simp
    calc Q.eval L
        = ∑ i ∈ Finset.range (d + 1), Q.coeff i * L ^ i := by
          dsimp only [d]; exact Polynomial.eval_eq_sum_range L
      _ ≤ ∑ i ∈ Finset.range (d + 1), Q.coeff i * (L + 1) ^ d :=
          Finset.sum_le_sum fun i hi =>
            Nat.mul_le_mul_left _
              (le_trans (Nat.pow_le_pow_left (Nat.le_succ L) i)
                (Nat.pow_le_pow_right (Nat.succ_pos L) (by simpa [Nat.lt_succ_iff] using hi)))
      _ = Q.eval 1 * (L + 1) ^ d := by rw [h1, Finset.sum_mul]
      _ ≤ (Q.eval 1 + 1) * (L + 1) ^ d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hL : L + 1 ≤ 5 * (Sized.bitSize X + 1) := by
    have := vmain_encodePLLETRStd_le_bitSize X; omega
  calc Sized.bitSize (plletrToConnV2 X)
      ≤ (encodeConn (plletrToConnV2 X)).length := vmain_conn_bitSize_le_encodeConn _
    _ ≤ Q.eval L := hQ X
    _ ≤ (Q.eval 1 + 1) * (L + 1) ^ d := hQ_le
    _ ≤ (Q.eval 1 + 1) * (5 * (Sized.bitSize X + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL d)
    _ = (Q.eval 1 + 1) * 5 ^ d * (Sized.bitSize X + 1) ^ d := by
        rw [mul_pow]; ring

/-! ## 2. Computable Polynomial-Size Many-One Reductions & Equivalences (`PolyManyOne`) -/

def connRefl_le_plletr : PolyManyOne CONNRefl.Accepted PLLETR.Accepted where
  map := variantToPLLETR true false
  correct inst := (variantToPLLETR_accepted_iff true false inst).symm
  sizeBound := by
    rcases variantToPLLETR_size_bound with ⟨C, d, h⟩
    exact ⟨C, d, h true false⟩

def connSimple_le_plletr : PolyManyOne CONNSimple.Accepted PLLETR.Accepted where
  map := variantToPLLETR false true
  correct inst := (variantToPLLETR_accepted_iff false true inst).symm
  sizeBound := by
    rcases variantToPLLETR_size_bound with ⟨C, d, h⟩
    exact ⟨C, d, h false true⟩

def connSimpleRefl_le_plletr : PolyManyOne CONNSimpleRefl.Accepted PLLETR.Accepted where
  map := variantToPLLETR true true
  correct inst := (variantToPLLETR_accepted_iff true true inst).symm
  sizeBound := by
    rcases variantToPLLETR_size_bound with ⟨C, d, h⟩
    exact ⟨C, d, h true true⟩

def connHoleFree_le_plletr : PolyManyOne CONNHoleFree.Accepted PLLETR.Accepted where
  map := variantToPLLETR false true
  correct inst :=
    (connHoleFree_iff_connSimple inst).trans (variantToPLLETR_accepted_iff false true inst).symm
  sizeBound := by
    rcases variantToPLLETR_size_bound with ⟨C, d, h⟩
    exact ⟨C, d, h false true⟩

def connHoleFreeRefl_le_plletr : PolyManyOne CONNHoleFreeRefl.Accepted PLLETR.Accepted where
  map := variantToPLLETR true true
  correct inst :=
    (connHoleFreeRefl_iff_connSimpleRefl inst).trans
      (variantToPLLETR_accepted_iff true true inst).symm
  sizeBound := by
    rcases variantToPLLETR_size_bound with ⟨C, d, h⟩
    exact ⟨C, d, h true true⟩

def plletr_le_connRefl_unmodified : PolyManyOne PLLETR.Accepted CONNRefl.Accepted where
  map := plletrToConn
  correct := plletrToConn_refl_iff
  sizeBound := plletr_le_conn.sizeBound

def plletr_le_connRefl : PolyManyOne PLLETR.Accepted CONNRefl.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connRefl_iff
  sizeBound := plletrToConnV2_size_bound

def plletr_le_connSimple : PolyManyOne PLLETR.Accepted CONNSimple.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connSimple_iff
  sizeBound := plletrToConnV2_size_bound

def plletr_le_connSimpleRefl : PolyManyOne PLLETR.Accepted CONNSimpleRefl.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connSimpleRefl_iff
  sizeBound := plletrToConnV2_size_bound

def plletr_le_connHoleFree : PolyManyOne PLLETR.Accepted CONNHoleFree.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connHoleFree_iff
  sizeBound := plletrToConnV2_size_bound

def plletr_le_connHoleFreeRefl : PolyManyOne PLLETR.Accepted CONNHoleFreeRefl.Accepted where
  map := plletrToConnV2
  correct := plletrToConnV2_connHoleFreeRefl_iff
  sizeBound := plletrToConnV2_size_bound

def connRefl_equiv_plletr : PolyManyOneEquiv CONNRefl.Accepted PLLETR.Accepted :=
  ⟨connRefl_le_plletr, plletr_le_connRefl⟩

def connSimple_equiv_plletr : PolyManyOneEquiv CONNSimple.Accepted PLLETR.Accepted :=
  ⟨connSimple_le_plletr, plletr_le_connSimple⟩

def connSimpleRefl_equiv_plletr : PolyManyOneEquiv CONNSimpleRefl.Accepted PLLETR.Accepted :=
  ⟨connSimpleRefl_le_plletr, plletr_le_connSimpleRefl⟩

def connHoleFree_equiv_plletr : PolyManyOneEquiv CONNHoleFree.Accepted PLLETR.Accepted :=
  ⟨connHoleFree_le_plletr, plletr_le_connHoleFree⟩

def connHoleFreeRefl_equiv_plletr : PolyManyOneEquiv CONNHoleFreeRefl.Accepted PLLETR.Accepted :=
  ⟨connHoleFreeRefl_le_plletr, plletr_le_connHoleFreeRefl⟩

def connRefl_equiv_conn : PolyManyOneEquiv CONNRefl.Accepted CONN.Accepted :=
  ⟨connRefl_le_plletr.trans plletr_le_conn, conn_le_plletr.trans plletr_le_connRefl⟩

def connSimple_equiv_conn : PolyManyOneEquiv CONNSimple.Accepted CONN.Accepted :=
  ⟨connSimple_le_plletr.trans plletr_le_conn, conn_le_plletr.trans plletr_le_connSimple⟩

def connSimpleRefl_equiv_conn : PolyManyOneEquiv CONNSimpleRefl.Accepted CONN.Accepted :=
  ⟨connSimpleRefl_le_plletr.trans plletr_le_conn, conn_le_plletr.trans plletr_le_connSimpleRefl⟩

def connHoleFree_equiv_conn : PolyManyOneEquiv CONNHoleFree.Accepted CONN.Accepted :=
  ⟨connHoleFree_le_plletr.trans plletr_le_conn, conn_le_plletr.trans plletr_le_connHoleFree⟩

def connHoleFreeRefl_equiv_conn : PolyManyOneEquiv CONNHoleFreeRefl.Accepted CONN.Accepted :=
  ⟨connHoleFreeRefl_le_plletr.trans plletr_le_conn, conn_le_plletr.trans plletr_le_connHoleFreeRefl⟩

/-! ## 3. Upper-Bound Polynomial-Time TM Reductions (`V ⪯ₚ PLL-ETR`) -/

/-- `CONNRefl ⪯ₚ PLL-ETR` (`allowRefl = true, reqSimple = false`). -/
noncomputable def connRefl_le_plletr_tm :
    PolyTimeTMReduction encodeConn encodePLLETRStd CONNRefl.Accepted PLLETR.Accepted where
  map := variantToPLLETR true false
  correct inst := (variantToPLLETR_accepted_iff true false inst).symm
  polyTime := Classical.choice (variantToPLLETR_polyTM_std true false)

/-- `CONNSimple ⪯ₚ PLL-ETR` (`allowRefl = false, reqSimple = true`). -/
noncomputable def connSimple_le_plletr_tm :
    PolyTimeTMReduction encodeConn encodePLLETRStd CONNSimple.Accepted PLLETR.Accepted where
  map := variantToPLLETR false true
  correct inst := (variantToPLLETR_accepted_iff false true inst).symm
  polyTime := Classical.choice (variantToPLLETR_polyTM_std false true)

/-- `CONNSimpleRefl ⪯ₚ PLL-ETR` (`allowRefl = true, reqSimple = true`). -/
noncomputable def connSimpleRefl_le_plletr_tm :
    PolyTimeTMReduction encodeConn encodePLLETRStd CONNSimpleRefl.Accepted PLLETR.Accepted where
  map := variantToPLLETR true true
  correct inst := (variantToPLLETR_accepted_iff true true inst).symm
  polyTime := Classical.choice (variantToPLLETR_polyTM_std true true)

/-- `CONNHoleFree ⪯ₚ PLL-ETR` (via topological equivalence `connHoleFree_iff_connSimple`). -/
noncomputable def connHoleFree_le_plletr_tm :
    PolyTimeTMReduction encodeConn encodePLLETRStd CONNHoleFree.Accepted PLLETR.Accepted where
  map := variantToPLLETR false true
  correct inst :=
    (connHoleFree_iff_connSimple inst).trans (variantToPLLETR_accepted_iff false true inst).symm
  polyTime := Classical.choice (variantToPLLETR_polyTM_std false true)

/-- `CONNHoleFreeRefl ⪯ₚ PLL-ETR` (via `connHoleFreeRefl_iff_connSimpleRefl`). -/
noncomputable def connHoleFreeRefl_le_plletr_tm :
    PolyTimeTMReduction encodeConn encodePLLETRStd CONNHoleFreeRefl.Accepted PLLETR.Accepted where
  map := variantToPLLETR true true
  correct inst :=
    (connHoleFreeRefl_iff_connSimpleRefl inst).trans
      (variantToPLLETR_accepted_iff true true inst).symm
  polyTime := Classical.choice (variantToPLLETR_polyTM_std true true)

/-! ## 4. Polynomial-Time TM Equivalences with `PLL-ETR` (`V ≡ₚ PLL-ETR`) -/

/-- **Theorem 20(1)**: `CONNRefl ≡ₚ PLL-ETR` (reflections allowed). -/
noncomputable def connRefl_equiv_plletr_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONNRefl.Accepted PLLETR.Accepted :=
  ⟨connRefl_le_plletr_tm, plletr_le_connRefl_tm⟩

/-- **Theorem 20(1, unmodified lower bound)**: `CONNRefl ≡ₚ PLL-ETR` using unmodified `plletrToConn`. -/
noncomputable def connRefl_equiv_plletr_unmodified_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONNRefl.Accepted PLLETR.Accepted :=
  ⟨connRefl_le_plletr_tm, plletr_le_connRefl_unmodified_tm⟩

/-- **Theorem 20(2)**: `CONNSimple ≡ₚ PLL-ETR` (simple-polygon union, proper rigid motions). -/
noncomputable def connSimple_equiv_plletr_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONNSimple.Accepted PLLETR.Accepted :=
  ⟨connSimple_le_plletr_tm, plletr_le_connSimple_tm⟩

/-- **Theorem 20(3)**: `CONNSimpleRefl ≡ₚ PLL-ETR` (simple-polygon union + reflections). -/
noncomputable def connSimpleRefl_equiv_plletr_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONNSimpleRefl.Accepted PLLETR.Accepted :=
  ⟨connSimpleRefl_le_plletr_tm, plletr_le_connSimpleRefl_tm⟩

/-- **Theorem 20(2')**: `CONNHoleFree ≡ₚ PLL-ETR` (hole-free union, proper rigid motions). -/
noncomputable def connHoleFree_equiv_plletr_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONNHoleFree.Accepted PLLETR.Accepted :=
  ⟨connHoleFree_le_plletr_tm, plletr_le_connHoleFree_tm⟩

/-- **Theorem 20(3')**: `CONNHoleFreeRefl ≡ₚ PLL-ETR` (hole-free union + reflections). -/
noncomputable def connHoleFreeRefl_equiv_plletr_tm :
    PolyTimeTMEquiv encodeConn encodePLLETRStd CONNHoleFreeRefl.Accepted PLLETR.Accepted :=
  ⟨connHoleFreeRefl_le_plletr_tm, plletr_le_connHoleFreeRefl_tm⟩

/-! ## 5. Polynomial-Time TM Equivalences with `CONN` (`V ≡ₚ CONN`) -/

/-- **Theorem 20(1)**: `CONNRefl ≡ₚ CONN`. -/
noncomputable def connRefl_equiv_conn_tm :
    PolyTimeTMEquiv encodeConn encodeConn CONNRefl.Accepted CONN.Accepted :=
  ⟨connRefl_le_plletr_tm.trans plletr_le_conn_tm,
   conn_le_plletr_tm.trans plletr_le_connRefl_tm⟩

/-- **Theorem 20(2)**: `CONNSimple ≡ₚ CONN`. -/
noncomputable def connSimple_equiv_conn_tm :
    PolyTimeTMEquiv encodeConn encodeConn CONNSimple.Accepted CONN.Accepted :=
  ⟨connSimple_le_plletr_tm.trans plletr_le_conn_tm,
   conn_le_plletr_tm.trans plletr_le_connSimple_tm⟩

/-- **Theorem 20(3)**: `CONNSimpleRefl ≡ₚ CONN`. -/
noncomputable def connSimpleRefl_equiv_conn_tm :
    PolyTimeTMEquiv encodeConn encodeConn CONNSimpleRefl.Accepted CONN.Accepted :=
  ⟨connSimpleRefl_le_plletr_tm.trans plletr_le_conn_tm,
   conn_le_plletr_tm.trans plletr_le_connSimpleRefl_tm⟩

/-- **Theorem 20(2')**: `CONNHoleFree ≡ₚ CONN`. -/
noncomputable def connHoleFree_equiv_conn_tm :
    PolyTimeTMEquiv encodeConn encodeConn CONNHoleFree.Accepted CONN.Accepted :=
  ⟨connHoleFree_le_plletr_tm.trans plletr_le_conn_tm,
   conn_le_plletr_tm.trans plletr_le_connHoleFree_tm⟩

/-- **Theorem 20(3')**: `CONNHoleFreeRefl ≡ₚ CONN`. -/
noncomputable def connHoleFreeRefl_equiv_conn_tm :
    PolyTimeTMEquiv encodeConn encodeConn CONNHoleFreeRefl.Accepted CONN.Accepted :=
  ⟨connHoleFreeRefl_le_plletr_tm.trans plletr_le_conn_tm,
   conn_le_plletr_tm.trans plletr_le_connHoleFreeRefl_tm⟩

/-! ## 6. Corollary 19 Consequences Inherited by All Variants (`NP^{PlanarSqrtSum}` & `NP^{PosSLP}`) -/

theorem connRefl_in_np_planarSqrtSum_tm :
    InNPOracleTM encodeConn encodePlanarSqrtSum CONNRefl.Accepted PlanarSqrtSum.Accepted :=
  in_np_planarSqrtSum_of_le_conn_tm CONNRefl.Accepted connRefl_equiv_conn_tm.toFwd

theorem connSimple_in_np_planarSqrtSum_tm :
    InNPOracleTM encodeConn encodePlanarSqrtSum CONNSimple.Accepted PlanarSqrtSum.Accepted :=
  in_np_planarSqrtSum_of_le_conn_tm CONNSimple.Accepted connSimple_equiv_conn_tm.toFwd

theorem connSimpleRefl_in_np_planarSqrtSum_tm :
    InNPOracleTM encodeConn encodePlanarSqrtSum CONNSimpleRefl.Accepted PlanarSqrtSum.Accepted :=
  in_np_planarSqrtSum_of_le_conn_tm CONNSimpleRefl.Accepted connSimpleRefl_equiv_conn_tm.toFwd

theorem connHoleFree_in_np_planarSqrtSum_tm :
    InNPOracleTM encodeConn encodePlanarSqrtSum CONNHoleFree.Accepted PlanarSqrtSum.Accepted :=
  in_np_planarSqrtSum_of_le_conn_tm CONNHoleFree.Accepted connHoleFree_equiv_conn_tm.toFwd

theorem connHoleFreeRefl_in_np_planarSqrtSum_tm :
    InNPOracleTM encodeConn encodePlanarSqrtSum CONNHoleFreeRefl.Accepted PlanarSqrtSum.Accepted :=
  in_np_planarSqrtSum_of_le_conn_tm CONNHoleFreeRefl.Accepted connHoleFreeRefl_equiv_conn_tm.toFwd

theorem connRefl_in_np_posSLP_tm :
    InNPOracleTM encodeConn encodeSLP CONNRefl.Accepted PosSLP.Accepted :=
  in_np_posSLP_of_le_conn_tm CONNRefl.Accepted connRefl_equiv_conn_tm.toFwd

theorem connSimple_in_np_posSLP_tm :
    InNPOracleTM encodeConn encodeSLP CONNSimple.Accepted PosSLP.Accepted :=
  in_np_posSLP_of_le_conn_tm CONNSimple.Accepted connSimple_equiv_conn_tm.toFwd

theorem connSimpleRefl_in_np_posSLP_tm :
    InNPOracleTM encodeConn encodeSLP CONNSimpleRefl.Accepted PosSLP.Accepted :=
  in_np_posSLP_of_le_conn_tm CONNSimpleRefl.Accepted connSimpleRefl_equiv_conn_tm.toFwd

theorem connHoleFree_in_np_posSLP_tm :
    InNPOracleTM encodeConn encodeSLP CONNHoleFree.Accepted PosSLP.Accepted :=
  in_np_posSLP_of_le_conn_tm CONNHoleFree.Accepted connHoleFree_equiv_conn_tm.toFwd

theorem connHoleFreeRefl_in_np_posSLP_tm :
    InNPOracleTM encodeConn encodeSLP CONNHoleFreeRefl.Accepted PosSLP.Accepted :=
  in_np_posSLP_of_le_conn_tm CONNHoleFreeRefl.Accepted connHoleFreeRefl_equiv_conn_tm.toFwd

end ConnLean

/-! ## 7. `LeanMillenniumPrizeProblems` Bridges for All Variants -/

namespace ConnLean.MillenniumBridge

open ConnLean

theorem connRefl_le_plletr_millennium :
    _root_.Millennium.PolynomialTimeReducible connEnc plletrEnc CONNRefl.Accepted PLLETR.Accepted :=
  polynomialTimeReducible_of_tm _ _ connRefl_le_plletr_tm

theorem plletr_le_connRefl_millennium :
    _root_.Millennium.PolynomialTimeReducible plletrEnc connEnc PLLETR.Accepted CONNRefl.Accepted :=
  polynomialTimeReducible_of_tm _ _ plletr_le_connRefl_tm

theorem connSimple_le_plletr_millennium :
    _root_.Millennium.PolynomialTimeReducible connEnc plletrEnc CONNSimple.Accepted PLLETR.Accepted :=
  polynomialTimeReducible_of_tm _ _ connSimple_le_plletr_tm

theorem plletr_le_connSimple_millennium :
    _root_.Millennium.PolynomialTimeReducible plletrEnc connEnc PLLETR.Accepted CONNSimple.Accepted :=
  polynomialTimeReducible_of_tm _ _ plletr_le_connSimple_tm

theorem connSimpleRefl_le_plletr_millennium :
    _root_.Millennium.PolynomialTimeReducible connEnc plletrEnc CONNSimpleRefl.Accepted PLLETR.Accepted :=
  polynomialTimeReducible_of_tm _ _ connSimpleRefl_le_plletr_tm

theorem plletr_le_connSimpleRefl_millennium :
    _root_.Millennium.PolynomialTimeReducible plletrEnc connEnc PLLETR.Accepted CONNSimpleRefl.Accepted :=
  polynomialTimeReducible_of_tm _ _ plletr_le_connSimpleRefl_tm

theorem connHoleFree_le_plletr_millennium :
    _root_.Millennium.PolynomialTimeReducible connEnc plletrEnc CONNHoleFree.Accepted PLLETR.Accepted :=
  polynomialTimeReducible_of_tm _ _ connHoleFree_le_plletr_tm

theorem plletr_le_connHoleFree_millennium :
    _root_.Millennium.PolynomialTimeReducible plletrEnc connEnc PLLETR.Accepted CONNHoleFree.Accepted :=
  polynomialTimeReducible_of_tm _ _ plletr_le_connHoleFree_tm

theorem connHoleFreeRefl_le_plletr_millennium :
    _root_.Millennium.PolynomialTimeReducible connEnc plletrEnc CONNHoleFreeRefl.Accepted PLLETR.Accepted :=
  polynomialTimeReducible_of_tm _ _ connHoleFreeRefl_le_plletr_tm

theorem plletr_le_connHoleFreeRefl_millennium :
    _root_.Millennium.PolynomialTimeReducible plletrEnc connEnc PLLETR.Accepted CONNHoleFreeRefl.Accepted :=
  polynomialTimeReducible_of_tm _ _ plletr_le_connHoleFreeRefl_tm

end ConnLean.MillenniumBridge
