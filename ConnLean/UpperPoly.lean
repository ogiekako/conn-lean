import ConnLean.Defs
import ConnLean.PolyTime
import ConnLean.CircuitBuilder
import ConnLean.UpperBound
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace ConnLean

/-!
# Polynomial-Size Computable Upper Bound (`CONN ≤_m PLL-ETR`)

Upgrades `UpperBound.lean`'s noncomputable truth-table reduction `connToPLLETR` to a
100% computable, polynomial-size `CircuitBuilder` reduction:
- `normConnBitSize : NormalizedConnInstance → ℕ`
- `connToRowSystemPoly : NormalizedConnInstance → LengthProductRowSystem`
- `connToPLLETRPoly : NormalizedConnInstance → PLLETRInstance`
- `connToPLLETRPoly_iff : PLLETR.Accepted (connToPLLETRPoly inst) ↔ ConnAccepted inst`
- `connToPLLETRPoly_size_bound : ∃ C d, ∀ inst, Sized.bitSize (connToPLLETRPoly inst) ≤ C * (normConnBitSize inst + 1) ^ d`
-/

/-! ## Section 1: Encoding Size of `NormalizedConnInstance` -/

/-- Binary encoding size of a Gaussian integer. -/
private def gaussianIntBitLen (g : GaussianInt) : ℕ :=
  intBitLen g.re + intBitLen g.im

/-- Binary encoding size of a directed integer edge. -/
private def intEdgeBitLen (e : IntEdge) : ℕ :=
  gaussianIntBitLen e.a + gaussianIntBitLen e.b + 1

/-- Binary encoding size of an integer triangle. -/
private def intTriangleBitLen (Δ : IntTriangle) : ℕ :=
  gaussianIntBitLen (Δ.v 0) + gaussianIntBitLen (Δ.v 1) + gaussianIntBitLen (Δ.v 2) + 1

/-- Binary encoding size of a normalized polygon. -/
private def normalizedPolygonBitLen (P : NormalizedPolygon) : ℕ :=
  1 + (P.edges.map intEdgeBitLen).sum + (P.triangles.map intTriangleBitLen).sum

/-- Binary encoding size of a `NormalizedConnInstance` (helper function, not a `Sized` instance). -/
def normConnBitSize (inst : NormalizedConnInstance) : ℕ :=
  1 + inst.n + ∑ i : Fin inst.n, normalizedPolygonBitLen (inst.pieces i)

lemma normConnBitSize_eq (inst : NormalizedConnInstance) :
    normConnBitSize inst =
      1 + inst.n + ∑ i : Fin inst.n,
        (1 + ((inst.pieces i).edges.map fun e =>
              (intBitLen e.a.re + intBitLen e.a.im) + (intBitLen e.b.re + intBitLen e.b.im) + 1).sum +
         ((inst.pieces i).triangles.map fun Δ =>
              (intBitLen (Δ.v 0).re + intBitLen (Δ.v 0).im) +
              (intBitLen (Δ.v 1).re + intBitLen (Δ.v 1).im) +
              (intBitLen (Δ.v 2).re + intBitLen (Δ.v 2).im) + 1).sum) := rfl

private lemma natBitLen_pos (n : ℕ) : 1 ≤ natBitLen n := by
  unfold natBitLen; omega

lemma intBitLen_ge_two (z : ℤ) : 2 ≤ intBitLen z := by
  unfold intBitLen natBitLen; omega

lemma nat_lt_two_pow_natBitLen (n : ℕ) : n < 2 ^ natBitLen n := by
  unfold natBitLen
  by_cases h : n = 0
  · subst h; norm_num
  · exact Nat.lt_pow_succ_log_self (by norm_num) n

lemma natAbs_lt_two_pow_intBitLen (z : ℤ) : z.natAbs < 2 ^ intBitLen z := by
  unfold intBitLen
  have h := nat_lt_two_pow_natBitLen z.natAbs
  have h2 : 2 ^ natBitLen z.natAbs ≤ 2 ^ (natBitLen z.natAbs + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  omega

lemma intBitLen_le_of_natAbs_lt {z : ℤ} {k : ℕ} (h : z.natAbs < 2 ^ k) :
    intBitLen z ≤ k + 2 := by
  unfold intBitLen natBitLen
  by_cases hz : z.natAbs = 0
  · simp [hz]
  · have hlog : Nat.log 2 z.natAbs < k := (Nat.log_lt_iff_lt_pow (by norm_num) hz).mpr h
    omega

lemma normConnBitSize_pos (inst : NormalizedConnInstance) : 1 ≤ normConnBitSize inst := by
  unfold normConnBitSize; omega

lemma n_le_normConnBitSize (inst : NormalizedConnInstance) : inst.n ≤ normConnBitSize inst := by
  unfold normConnBitSize; omega

lemma list_length_le_sum_map {α : Type*} (l : List α) (f : α → ℕ) (hf : ∀ a ∈ l, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

lemma piece_edges_len_le_polyBitLen (P : NormalizedPolygon) :
    P.edges.length ≤ normalizedPolygonBitLen P := by
  unfold normalizedPolygonBitLen
  have h := list_length_le_sum_map P.edges intEdgeBitLen (fun e _ => by unfold intEdgeBitLen; omega)
  omega

lemma piece_triangles_len_le_polyBitLen (P : NormalizedPolygon) :
    P.triangles.length ≤ normalizedPolygonBitLen P := by
  unfold normalizedPolygonBitLen
  have h := list_length_le_sum_map P.triangles intTriangleBitLen
    (fun Δ _ => by unfold intTriangleBitLen; omega)
  omega

lemma numEdges_le_normConnBitSize (inst : NormalizedConnInstance) :
    inst.numEdges ≤ normConnBitSize inst := by
  unfold NormalizedConnInstance.numEdges NormalizedConnInstance.allEdges normConnBitSize
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hsum : (∑ i : Fin inst.n, (inst.pieces i).edges.length) ≤
      ∑ i : Fin inst.n, normalizedPolygonBitLen (inst.pieces i) :=
    Finset.sum_le_sum (fun i _ => piece_edges_len_le_polyBitLen (inst.pieces i))
  omega

lemma totalTriangles_le_normConnBitSize (inst : NormalizedConnInstance) :
    (∑ i : Fin inst.n, (inst.pieces i).triangles.length) ≤ normConnBitSize inst := by
  unfold normConnBitSize
  have hsum : (∑ i : Fin inst.n, (inst.pieces i).triangles.length) ≤
      ∑ i : Fin inst.n, normalizedPolygonBitLen (inst.pieces i) :=
    Finset.sum_le_sum (fun i _ => piece_triangles_len_le_polyBitLen (inst.pieces i))
  omega

lemma triPairs_length_le (inst : NormalizedConnInstance) :
    inst.triPairs.length ≤ (normConnBitSize inst) ^ 2 := by
  unfold NormalizedConnInstance.triPairs
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hinner : ∀ i : Fin inst.n,
      ((List.finRange inst.n).flatMap fun j =>
        if h : i < j then
          (List.finRange (inst.pieces i).triangles.length).flatMap fun ti =>
            (List.finRange (inst.pieces j).triangles.length).map fun tj =>
              (⟨i, ti, j, tj, h⟩ : TriPair inst)
        else []).length ≤
      (inst.pieces i).triangles.length * (∑ j : Fin inst.n, (inst.pieces j).triangles.length) := by
    intro i
    rw [List.length_flatMap, ← Fin.sum_univ_def, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · rw [List.length_flatMap]
      simp [List.map_const']
    · simp
  calc ∑ i : Fin inst.n, ((List.finRange inst.n).flatMap fun j =>
          if h : i < j then
            (List.finRange (inst.pieces i).triangles.length).flatMap fun ti =>
              (List.finRange (inst.pieces j).triangles.length).map fun tj =>
                (⟨i, ti, j, tj, h⟩ : TriPair inst)
          else []).length
      ≤ ∑ i : Fin inst.n, (inst.pieces i).triangles.length *
          (∑ j : Fin inst.n, (inst.pieces j).triangles.length) :=
        Finset.sum_le_sum (fun i _ => hinner i)
    _ = (∑ i : Fin inst.n, (inst.pieces i).triangles.length) *
        (∑ j : Fin inst.n, (inst.pieces j).triangles.length) := by rw [← Finset.sum_mul]
    _ ≤ normConnBitSize inst * normConnBitSize inst :=
        Nat.mul_le_mul (totalTriangles_le_normConnBitSize inst) (totalTriangles_le_normConnBitSize inst)
    _ = (normConnBitSize inst) ^ 2 := (sq _).symm

lemma edge_mem_bitLen_le (inst : NormalizedConnInstance) (i : Fin inst.n)
    {e : IntEdge} (he : e ∈ (inst.pieces i).edges) :
    intEdgeBitLen e ≤ normConnBitSize inst := by
  have h1 : intEdgeBitLen e ≤ ((inst.pieces i).edges.map intEdgeBitLen).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  have h2 : normalizedPolygonBitLen (inst.pieces i) ≤
      ∑ k : Fin inst.n, normalizedPolygonBitLen (inst.pieces k) :=
    Finset.single_le_sum (f := fun k => normalizedPolygonBitLen (inst.pieces k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold normConnBitSize normalizedPolygonBitLen at h2 ⊢
  omega

lemma triangle_mem_bitLen_le (inst : NormalizedConnInstance) (i : Fin inst.n)
    {Δ : IntTriangle} (hΔ : Δ ∈ (inst.pieces i).triangles) :
    intTriangleBitLen Δ ≤ normConnBitSize inst := by
  have h1 : intTriangleBitLen Δ ≤ ((inst.pieces i).triangles.map intTriangleBitLen).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨Δ, hΔ, rfl⟩)
  have h2 : normalizedPolygonBitLen (inst.pieces i) ≤
      ∑ k : Fin inst.n, normalizedPolygonBitLen (inst.pieces k) :=
    Finset.single_le_sum (f := fun k => normalizedPolygonBitLen (inst.pieces k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold normConnBitSize normalizedPolygonBitLen at h2 ⊢
  omega

lemma edge_coords_lt (inst : NormalizedConnInstance) (i : Fin inst.n)
    {e : IntEdge} (he : e ∈ (inst.pieces i).edges) :
    e.a.re.natAbs < 2 ^ normConnBitSize inst ∧
    e.a.im.natAbs < 2 ^ normConnBitSize inst ∧
    e.b.re.natAbs < 2 ^ normConnBitSize inst ∧
    e.b.im.natAbs < 2 ^ normConnBitSize inst := by
  have h := edge_mem_bitLen_le inst i he
  unfold intEdgeBitLen gaussianIntBitLen at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact lt_of_lt_of_le (natAbs_lt_two_pow_intBitLen _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma edge_vec_lt (inst : NormalizedConnInstance) (i : Fin inst.n)
    {e : IntEdge} (he : e ∈ (inst.pieces i).edges) :
    e.vec.re.natAbs < 2 ^ (normConnBitSize inst + 1) ∧
    e.vec.im.natAbs < 2 ^ (normConnBitSize inst + 1) ∧
    e.vec.normSq < 2 ^ (2 * normConnBitSize inst + 3) := by
  rcases edge_coords_lt inst i he with ⟨ha1, ha2, hb1, hb2⟩
  have hre : e.vec.re.natAbs < 2 ^ (normConnBitSize inst + 1) := by
    have : (e.b.re - e.a.re).natAbs ≤ e.b.re.natAbs + e.a.re.natAbs := Int.natAbs_sub_le _ _
    rw [pow_succ']; change (e.b.re - e.a.re).natAbs < _; omega
  have him : e.vec.im.natAbs < 2 ^ (normConnBitSize inst + 1) := by
    have : (e.b.im - e.a.im).natAbs ≤ e.b.im.natAbs + e.a.im.natAbs := Int.natAbs_sub_le _ _
    rw [pow_succ']; change (e.b.im - e.a.im).natAbs < _; omega
  refine ⟨hre, him, ?_⟩
  unfold GaussianInt.normSq
  have hsq1 : e.vec.re.natAbs ^ 2 < 2 ^ (2 * normConnBitSize inst + 2) := by
    calc e.vec.re.natAbs ^ 2 < (2 ^ (normConnBitSize inst + 1)) ^ 2 :=
          Nat.pow_lt_pow_left hre (by norm_num)
      _ = 2 ^ (2 * normConnBitSize inst + 2) := by rw [← pow_mul]; congr 1; omega
  have hsq2 : e.vec.im.natAbs ^ 2 < 2 ^ (2 * normConnBitSize inst + 2) := by
    calc e.vec.im.natAbs ^ 2 < (2 ^ (normConnBitSize inst + 1)) ^ 2 :=
          Nat.pow_lt_pow_left him (by norm_num)
      _ = 2 ^ (2 * normConnBitSize inst + 2) := by rw [← pow_mul]; congr 1; omega
  have hpow : 2 ^ (2 * normConnBitSize inst + 3) = 2 * 2 ^ (2 * normConnBitSize inst + 2) := by
    rw [show 2 * normConnBitSize inst + 3 = (2 * normConnBitSize inst + 2) + 1 by omega, pow_succ']
  omega

lemma triangle_coords_lt (inst : NormalizedConnInstance) (i : Fin inst.n)
    {Δ : IntTriangle} (hΔ : Δ ∈ (inst.pieces i).triangles) (k : Fin 3) :
    (Δ.v k).re.natAbs < 2 ^ normConnBitSize inst ∧
    (Δ.v k).im.natAbs < 2 ^ normConnBitSize inst := by
  have h := triangle_mem_bitLen_le inst i hΔ
  unfold intTriangleBitLen gaussianIntBitLen at h
  have hfin : k = 0 ∨ k = 1 ∨ k = 2 := by
    rcases k with ⟨k, hk⟩; interval_cases k <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  rcases hfin with rfl | rfl | rfl <;>
    exact ⟨lt_of_lt_of_le (natAbs_lt_two_pow_intBitLen _) (Nat.pow_le_pow_right (by norm_num) (by omega)),
           lt_of_lt_of_le (natAbs_lt_two_pow_intBitLen _) (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

lemma triangle_sideVec_lt (inst : NormalizedConnInstance) (i : Fin inst.n)
    {Δ : IntTriangle} (hΔ : Δ ∈ (inst.pieces i).triangles) (k : Fin 3) :
    (Δ.sideVec k).re.natAbs < 2 ^ (normConnBitSize inst + 1) ∧
    (Δ.sideVec k).im.natAbs < 2 ^ (normConnBitSize inst + 1) := by
  have h0 := triangle_coords_lt inst i hΔ 0
  have h1 := triangle_coords_lt inst i hΔ 1
  have h2 := triangle_coords_lt inst i hΔ 2
  fin_cases k <;> simp only [IntTriangle.sideVec, GaussianInt.sub_re, GaussianInt.sub_im] <;>
    constructor <;>
    (have := Int.natAbs_sub_le; rw [pow_succ']; omega)

lemma allEdges_vec_bitLen_le (inst : NormalizedConnInstance) (e : Fin inst.numEdges) :
    intVec2BitLen (inst.edgeVec e) ≤ 2 * normConnBitSize inst + 6 := by
  have hmem : inst.allEdges.get e ∈ (List.finRange inst.n).flatMap (fun i => (inst.pieces i).edges) :=
    List.get_mem _ _
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨i, _, hi⟩
  rcases edge_vec_lt inst i hi with ⟨hre, him, _⟩
  have h1 := intBitLen_le_of_natAbs_lt hre
  have h2 := intBitLen_le_of_natAbs_lt him
  change intBitLen (inst.allEdges.get e).vec.re + intBitLen (inst.allEdges.get e).vec.im ≤ _
  omega

/-! ## Section 2: Gate-Count Bounds for `CircuitBuilder` Combinators -/

namespace CircuitBuilder

variable {numInputs : ℕ}

lemma pushGate_size (cb : CircuitBuilder numInputs) (g : RawGate) (hg) :
    (cb.pushGate g hg).1.gates.size = cb.gates.size + 1 := by
  simp [pushGate, Array.size_push]

lemma mkConst_size (cb : CircuitBuilder numInputs) (b : Bool) :
    (cb.mkConst b).cb'.gates.size = cb.gates.size + 1 :=
  pushGate_size cb (.const b) trivial

lemma mkInput_size (cb : CircuitBuilder numInputs) (i : Fin numInputs) :
    (cb.mkInput i).cb'.gates.size = cb.gates.size := rfl

lemma mkNot_size (cb : CircuitBuilder numInputs) (s : ℕ) (hs) {spec} (hspec) :
    (cb.mkNot s hs (spec := spec) hspec).cb'.gates.size = cb.gates.size + 1 :=
  pushGate_size cb (.not s) hs

lemma mkAnd_size (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    (cb.mkAnd s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb'.gates.size =
      cb.gates.size + 1 :=
  pushGate_size cb (.and s₁ s₂) ⟨hs₁, hs₂⟩

lemma mkOr_size (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    (cb.mkOr s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb'.gates.size =
      cb.gates.size + 4 := by
  unfold mkOr
  simp only [mkNot_size, mkAnd_size]

lemma mkXor_size (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    (cb.mkXor s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb'.gates.size =
      cb.gates.size + 7 := by
  unfold mkXor
  simp only [mkOr_size, mkAnd_size, mkNot_size]

lemma mkIff_size (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ hs₂) {spec₁ spec₂} (h₁ h₂) :
    (cb.mkIff s₁ s₂ hs₁ hs₂ (spec₁ := spec₁) (spec₂ := spec₂) h₁ h₂).cb'.gates.size =
      cb.gates.size + 8 := by
  unfold mkIff
  simp only [mkXor_size, mkNot_size]

lemma mkMux_size (cb : CircuitBuilder numInputs) (c t f : ℕ) (hc ht hf) {sc st sf} (hsc hst hsf) :
    (cb.mkMux c t f hc ht hf (sc := sc) (st := st) (sf := sf) hsc hst hsf).cb'.gates.size =
      cb.gates.size + 7 := by
  unfold mkMux
  simp only [mkNot_size, mkAnd_size, mkOr_size]

lemma mkVecOfBits_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (spec : Fin W → (Fin numInputs → Bool) → Bool)
    (build : ∀ (i : Fin W) (c : CircuitBuilder numInputs), WireResult c (spec i))
    (B : ℕ) (hB : ∀ i c, (build i c).cb'.gates.size ≤ c.gates.size + B) :
    (mkVecOfBits cb W spec build).1.1.gates.size ≤ cb.gates.size + W * B := by
  induction W with
  | zero => simp [mkVecOfBits]
  | succ W ih =>
    dsimp only [mkVecOfBits]
    have h1 := ih (fun i => spec i.castSucc) (fun i => build i.castSucc) (fun i => hB i.castSucc)
    have h2 := hB ⟨W, Nat.lt_succ_self W⟩ (mkVecOfBits cb W (fun i => spec i.castSucc) (fun i => build i.castSucc)).1.1
    rw [Nat.succ_mul]
    omega

lemma mkConstVec_size (cb : CircuitBuilder numInputs) (W : ℕ) (v : ℕ) :
    (cb.mkConstVec W v).cb'.gates.size ≤ cb.gates.size + W := by
  unfold mkConstVec
  have h := mkVecOfBits_size cb W (fun i _ => v.testBit i.1)
    (fun i c => c.mkConst (v.testBit i.1)) 1 (fun _ c => by rw [mkConst_size])
  simpa using h

lemma mkMuxVec_go_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    (k : ℕ) (hk : k ≤ W) :
    (mkMuxVec.go cb W c hc hsc a b ha hb k hk).1.1.gates.size = cb.gates.size + 7 * k := by
  induction k with
  | zero => simp [mkMuxVec.go]
  | succ k ih =>
    unfold mkMuxVec.go
    have hprev := ih (by omega)
    rcases h : mkMuxVec.go cb W c hc hsc a b ha hb k (by omega) with ⟨⟨cb1, ws1⟩, ext1, lt1, cor1⟩
    rw [h] at hprev
    dsimp only at hprev ⊢
    rw [mkMux_size, hprev]
    omega

lemma mkMuxVec_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ} (hsa hsb) :
    (cb.mkMuxVec W c hc hsc a b ha hb (sa := sa) (sb := sb) hsa hsb).cb'.gates.size =
      cb.gates.size + 7 * W := by
  unfold mkMuxVec
  have h := mkMuxVec_go_size cb W c hc hsc a b ha hb W le_rfl
  rcases hgo : mkMuxVec.go cb W c hc hsc a b ha hb W le_rfl with ⟨⟨cbF, wsF⟩, extF, ltF, corF⟩
  rw [hgo] at h
  exact h

lemma mkFullAdder_size (cb : CircuitBuilder numInputs) (a b cin : ℕ) (ha hb hcin)
    {sa sb sc} (hsa hsb hsc) :
    (cb.mkFullAdder a b cin ha hb hcin (sa := sa) (sb := sb) (sc := sc) hsa hsb hsc).1.1.gates.size =
      cb.gates.size + 20 := by
  unfold mkFullAdder
  dsimp only
  simp only [mkXor_size, mkAnd_size, mkOr_size]

lemma mkAddVecWithCarry_go_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    (cin : ℕ) (hcin : cin < cb.numWires) {scin : (Fin numInputs → Bool) → Bool}
    (hscin : ∀ w, cb.eval w cin hcin = scin w) (k : ℕ) (hk : k ≤ W) :
    (mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k hk).1.1.gates.size =
      cb.gates.size + 20 * k := by
  induction k with
  | zero => simp [mkAddVecWithCarry.go]
  | succ k ih =>
    unfold mkAddVecWithCarry.go
    have hprev := ih (by omega)
    rcases h : mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k (by omega) with
      ⟨⟨cb1, ws1, c1⟩, ext1, lt1, ltc1, cor1⟩
    rw [h] at hprev
    dsimp only at hprev ⊢
    have hfa := mkFullAdder_size cb1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) c1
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
    omega

lemma mkAddVecWithCarry_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) (cin : ℕ) (hcin) {scin} (hscin) :
    (cb.mkAddVecWithCarry W a b ha hb (sa := sa) (sb := sb) hsa hsb cin hcin (scin := scin) hscin).1.1.gates.size =
      cb.gates.size + 20 * W := by
  unfold mkAddVecWithCarry
  exact mkAddVecWithCarry_go_size cb W a b ha hb cin hcin hscin W le_rfl

lemma mkAddVec_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    (cb.mkAddVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb'.gates.size =
      cb.gates.size + 20 * W + 1 := by
  unfold mkAddVec
  dsimp only
  rw [mkAddVecWithCarry_size, mkConst_size]
  omega

lemma mkEqVec_go_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    (k : ℕ) (hk : k ≤ W) :
    (mkEqVec.go cb W a b ha hb k hk).cb'.gates.size = cb.gates.size + 9 * k + 1 := by
  induction k with
  | zero => unfold mkEqVec.go; dsimp only; rw [mkConst_size]
  | succ k ih =>
    unfold mkEqVec.go
    dsimp only
    rw [mkAnd_size, mkIff_size, ih (by omega)]
    omega

lemma mkEqVec_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    (cb.mkEqVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb'.gates.size =
      cb.gates.size + 9 * W + 1 := by
  unfold mkEqVec
  exact mkEqVec_go_size cb W a b ha hb W le_rfl

lemma mkLeVec_negA_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (k : ℕ) (hk : k ≤ W) :
    (mkLeVec.negA cb W a ha k hk).1.1.gates.size = cb.gates.size + k := by
  induction k with
  | zero => simp [mkLeVec.negA]
  | succ k ih =>
    unfold mkLeVec.negA
    dsimp only
    rw [mkNot_size, ih (by omega)]
    omega

lemma mkLeVec_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    (cb.mkLeVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb'.gates.size =
      cb.gates.size + 21 * W + 1 := by
  unfold mkLeVec
  dsimp only
  rw [mkAddVecWithCarry_size, mkConst_size, mkLeVec_negA_size]
  omega

lemma mkMulVec_go_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (k : ℕ) (hk : k ≤ W) :
    (mkMulVec.go cb W a b ha hb hsa k hk).cb'.gates.size ≤
      cb.gates.size + W + k * (28 * W + 2) := by
  induction k with
  | zero =>
    unfold mkMulVec.go
    dsimp only
    have := mkConstVec_size cb W 0
    omega
  | succ k ih =>
    unfold mkMulVec.go
    dsimp only
    rw [mkAddVec_size, mkMuxVec_size]
    have h1 := mkConstVec_size ((mkMulVec.go cb W a b ha hb hsa k (by omega)).cb'.mkConst false).cb' W 0
    rw [mkConst_size] at h1
    have h2 := ih (by omega)
    have h3 : (k + 1) * (28 * W + 2) = k * (28 * W + 2) + (28 * W + 2) := Nat.add_one_mul k _
    omega

lemma mkMulVec_size (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha hb) {sa sb} (hsa hsb) :
    (cb.mkMulVec W a b ha hb (sa := sa) (sb := sb) hsa hsb).cb'.gates.size ≤
      cb.gates.size + W + W * (28 * W + 2) := by
  unfold mkMulVec
  exact mkMulVec_go_size cb W a b ha hb hsa W le_rfl

end CircuitBuilder

/-! ## Section 3: Two's-Complement Modular Arithmetic & Sized Combinators -/

private lemma intToTwosNat_lt (W : ℕ) (z : ℤ) : CircuitBuilder.intToTwosNat W z < 2 ^ W := by
  unfold CircuitBuilder.intToTwosNat
  split_ifs <;> exact Nat.mod_lt _ (by positivity)

lemma intToTwosNat_eq_emod (W : ℕ) (z : ℤ) :
    (CircuitBuilder.intToTwosNat W z : ℤ) = z % (2 ^ W : ℤ) := by
  unfold CircuitBuilder.intToTwosNat
  have hpos : (0 : ℤ) < (2 ^ W : ℤ) := by positivity
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    have hcast : ((z.toNat % 2 ^ W : ℕ) : ℤ) = (z.toNat : ℤ) % (2 ^ W : ℤ) := by
      push_cast; rfl
    rw [hcast, Int.toNat_of_nonneg hz]
  · rw [if_neg hz]
    have hneg : 0 < -z := by omega
    have hzn : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hr_lt : (-z).toNat % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
    by_cases h0 : (-z).toNat % 2 ^ W = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
      have hdvd : ((2 ^ W : ℕ) : ℤ) ∣ -z := by
        rw [← hzn]
        exact_mod_cast Nat.dvd_of_mod_eq_zero h0
      have hdvd' : (2 ^ W : ℤ) ∣ z := by
        have : (2 ^ W : ℤ) ∣ -z := by exact_mod_cast hdvd
        exact dvd_neg.mp this
      exact (Int.emod_eq_zero_of_dvd hdvd').symm
    · have hsub_lt : 2 ^ W - (-z).toNat % 2 ^ W < 2 ^ W := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.cast_sub (le_of_lt hr_lt)]
      have hmod_neg : (-z) % (2 ^ W : ℤ) = ((-z).toNat % 2 ^ W : ℕ) := by
        rw [← hzn]; push_cast; rfl
      have hdiv_add := Int.mul_ediv_add_emod (-z) (2 ^ W : ℤ)
      have hz_eq : z = (2 ^ W : ℤ) * (-((-z) / (2 ^ W : ℤ)) - 1) +
          ((2 ^ W : ℤ) - ((-z).toNat % 2 ^ W : ℕ)) := by
        linarith [hdiv_add, hmod_neg]
      have hlo : (0 : ℤ) ≤ (2 ^ W : ℤ) - ((-z).toNat % 2 ^ W : ℕ) := by omega
      have hhi : (2 ^ W : ℤ) - ((-z).toNat % 2 ^ W : ℕ) < (2 ^ W : ℤ) := by omega
      have hrem : z % (2 ^ W : ℤ) = (2 ^ W : ℤ) - ((-z).toNat % 2 ^ W : ℕ) := by
        conv_lhs => rw [hz_eq]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlo hhi]
      push_cast
      exact hrem.symm

private lemma intToTwosNat_add (W : ℕ) (x y : ℤ) :
    CircuitBuilder.intToTwosNat W (x + y) =
      (CircuitBuilder.intToTwosNat W x + CircuitBuilder.intToTwosNat W y) % 2 ^ W := by
  have h : ((CircuitBuilder.intToTwosNat W (x + y) : ℕ) : ℤ) =
      (((CircuitBuilder.intToTwosNat W x + CircuitBuilder.intToTwosNat W y) % 2 ^ W : ℕ) : ℤ) := by
    rw [intToTwosNat_eq_emod, Int.natCast_emod, Nat.cast_add, intToTwosNat_eq_emod, intToTwosNat_eq_emod]
    push_cast
    exact (Int.add_emod x y (2 ^ W : ℤ)).trans (by simp)
  exact_mod_cast h

lemma intToTwosNat_mul (W : ℕ) (x y : ℤ) :
    CircuitBuilder.intToTwosNat W (x * y) =
      (CircuitBuilder.intToTwosNat W x * CircuitBuilder.intToTwosNat W y) % 2 ^ W := by
  have h : ((CircuitBuilder.intToTwosNat W (x * y) : ℕ) : ℤ) =
      (((CircuitBuilder.intToTwosNat W x * CircuitBuilder.intToTwosNat W y) % 2 ^ W : ℕ) : ℤ) := by
    rw [intToTwosNat_eq_emod, Int.natCast_emod, Nat.cast_mul, intToTwosNat_eq_emod, intToTwosNat_eq_emod]
    push_cast
    exact (Int.mul_emod x y (2 ^ W : ℤ)).trans (by simp)
  exact_mod_cast h

private lemma intToTwosNat_neg (W : ℕ) (x : ℤ) :
    CircuitBuilder.intToTwosNat W (-x) =
      (2 ^ W - CircuitBuilder.intToTwosNat W x) % 2 ^ W := by
  have hlt := intToTwosNat_lt W x
  have h : ((CircuitBuilder.intToTwosNat W (-x) : ℕ) : ℤ) =
      (((2 ^ W - CircuitBuilder.intToTwosNat W x) % 2 ^ W : ℕ) : ℤ) := by
    rw [intToTwosNat_eq_emod, Int.natCast_emod, Nat.cast_sub (le_of_lt hlt), intToTwosNat_eq_emod]
    push_cast
    have h1 : (-x) % (2 ^ W : ℤ) = (2 ^ W - x % (2 ^ W : ℤ)) % (2 ^ W : ℤ) := by
      have hq := Int.mul_ediv_add_emod x (2 ^ W : ℤ)
      have : -x = (2 ^ W : ℤ) * (-(x / (2 ^ W : ℤ)) - 1) + (2 ^ W - x % (2 ^ W : ℤ)) := by
        linarith
      conv_lhs => rw [this]
      rw [Int.mul_add_emod_self_left]
    exact h1
  exact_mod_cast h

lemma intToTwosNat_of_nat (W : ℕ) (n : ℕ) :
    CircuitBuilder.intToTwosNat W (n : ℤ) = n % 2 ^ W := by
  unfold CircuitBuilder.intToTwosNat
  simp

lemma twosComplement_eq_of_natVal_intToTwosNat {W : ℕ} (hW : 1 ≤ W)
    (bits : Fin W → Bool) (z : ℤ)
    (hlo : -((2 : ℤ) ^ (W - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (W - 1))
    (hval : CircuitBuilder.natVal bits = CircuitBuilder.intToTwosNat W z) :
    twosComplement bits = z := by
  have hbits : bits = fun i : Fin W => (CircuitBuilder.intToTwosNat W z).testBit i.1 := by
    funext i
    rw [← hval, CircuitBuilder.natVal_testBit_eq]
  rw [hbits]
  exact CircuitBuilder.twosComplement_intToTwosNat hW z hlo hhi

lemma intToTwosNat_inj {W : ℕ} (hW : 1 ≤ W) {x y : ℤ}
    (hxlo : -((2 : ℤ) ^ (W - 1)) ≤ x) (hxhi : x < (2 : ℤ) ^ (W - 1))
    (hylo : -((2 : ℤ) ^ (W - 1)) ≤ y) (hyhi : y < (2 : ℤ) ^ (W - 1))
    (heq : CircuitBuilder.intToTwosNat W x = CircuitBuilder.intToTwosNat W y) :
    x = y := by
  have h1 := CircuitBuilder.twosComplement_intToTwosNat hW x hxlo hxhi
  have h2 := CircuitBuilder.twosComplement_intToTwosNat hW y hylo hyhi
  rw [← h1, heq, h2]

lemma intToTwosNat_msb_iff_neg {W : ℕ} (hW : 1 ≤ W) (z : ℤ)
    (hlo : -((2 : ℤ) ^ (W - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (W - 1)) :
    (CircuitBuilder.intToTwosNat W z).testBit (W - 1) = decide (z < 0) := by
  have hlt := intToTwosNat_lt W z
  have htw := CircuitBuilder.twosComplement_intToTwosNat hW z hlo hhi
  rw [CircuitBuilder.twosComplement_eq_natVal_sub hW,
      CircuitBuilder.natVal_testBit _ W hlt] at htw
  have hltZ : (CircuitBuilder.intToTwosNat W z : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hlt
  have hnn : (0 : ℤ) ≤ (CircuitBuilder.intToTwosNat W z : ℤ) := Nat.cast_nonneg _
  cases hb : (CircuitBuilder.intToTwosNat W z).testBit (W - 1)
  · rw [hb] at htw; simp at htw ⊢; linarith
  · rw [hb] at htw; simp at htw ⊢; linarith

private lemma twosComplement_bounds {W : ℕ} (hW : 1 ≤ W) (bits : Fin W → Bool) :
    -((2 : ℤ) ^ (W - 1)) ≤ twosComplement bits ∧ twosComplement bits < (2 : ℤ) ^ (W - 1) := by
  unfold twosComplement
  rw [dif_neg (by omega)]
  have hsum_nn : (0 : ℤ) ≤ ∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0 :=
    Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
  have hsum_lt : (∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) < (2 : ℤ) ^ (W - 1) := by
    have hnat : (∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) < 2 ^ (W - 1) :=
      CircuitBuilder.natVal_lt (fun i : Fin (W - 1) => bits ⟨i.1, by omega⟩)
    exact_mod_cast hnat
  cases bits ⟨W - 1, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact ⟨by linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ (W - 1) by positivity], hsum_lt⟩
  · simp only [↓reduceIte]
    exact ⟨by linarith, by linarith⟩

lemma intToTwosNat_signExt {W₀ W : ℕ} (hW₀ : 1 ≤ W₀) (hW : W₀ ≤ W) (bits : Fin W₀ → Bool) :
    CircuitBuilder.natVal (fun i : Fin W =>
      if h : i.1 < W₀ then bits ⟨i.1, h⟩ else bits ⟨W₀ - 1, by omega⟩) =
    CircuitBuilder.intToTwosNat W (twosComplement bits) := by
  -- Compute natVal of the sign-extended vector directly!
  let extBits : Fin W → Bool := fun i =>
    if h : i.1 < W₀ then bits ⟨i.1, h⟩ else bits ⟨W₀ - 1, by omega⟩
  have hsplit : CircuitBuilder.natVal extBits =
      CircuitBuilder.natVal bits +
      (if bits ⟨W₀ - 1, by omega⟩ then 2 ^ W - 2 ^ W₀ else 0) := by
    unfold CircuitBuilder.natVal
    have hunion : (Finset.univ : Finset (Fin W)) =
        (Finset.univ.filter fun i : Fin W => i.1 < W₀) ∪
        (Finset.univ.filter fun i : Fin W => ¬ i.1 < W₀) := by
      ext i; by_cases h : i.1 < W₀
      · simp [h]
      · simp [h]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; ext; exact congrArg (fun x : Fin W₀ => x.1) h
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      · intro i hi
        have hlt : i.1 < W₀ := (Finset.mem_filter.mp hi).2
        simp [extBits, hlt]
    · cases hb : bits ⟨W₀ - 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply Finset.sum_eq_zero; intro i hi
        have hnot : ¬ i.1 < W₀ := (Finset.mem_filter.mp hi).2
        simp [extBits, hnot, hb]
      · simp only [↓reduceIte]
        have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin W => ¬ i.1 < W₀),
            (if extBits i = true then 2 ^ i.1 else 0) =
            ∑ k ∈ Finset.Ico W₀ W, 2 ^ k := by
          refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi
            have hnot : ¬ i.1 < W₀ := (Finset.mem_filter.mp hi).2
            exact Finset.mem_Ico.mpr ⟨by omega, i.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hge, hlt⟩
            exact ⟨⟨k, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
          · intro i hi
            have hnot : ¬ i.1 < W₀ := (Finset.mem_filter.mp hi).2
            simp [extBits, hnot, hb]
        rw [hsum]
        have hgeom : ∀ a b : ℕ, a ≤ b → (∑ k ∈ Finset.Ico a b, 2 ^ k) + 2 ^ a = 2 ^ b := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
          | succ b ih =>
            by_cases h : a ≤ b
            · rw [Finset.sum_Ico_succ_top h, pow_succ']
              have := ih h; omega
            · have hab' : a = b + 1 := by omega
              subst hab'; simp
        have hg := hgeom W₀ W hW
        omega
  have htw_eq : (CircuitBuilder.intToTwosNat W (twosComplement bits) : ℤ) =
      (CircuitBuilder.natVal extBits : ℤ) := by
    rw [intToTwosNat_eq_emod, hsplit, CircuitBuilder.twosComplement_eq_natVal_sub hW₀]
    have hlt_b := CircuitBuilder.natVal_lt bits
    have hle_pow : 2 ^ W₀ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    cases hb : bits ⟨W₀ - 1, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero]
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt_of_lt_of_le hlt_b hle_pow)]
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hrew : (CircuitBuilder.natVal bits : ℤ) - (2 : ℤ) ^ W₀ =
          (2 : ℤ) ^ W * (-1) + ((CircuitBuilder.natVal bits : ℤ) + ((2 : ℤ) ^ W - (2 : ℤ) ^ W₀)) := by
        ring
      rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt]
      · have hleZ : (2 : ℤ) ^ W₀ ≤ (2 : ℤ) ^ W := by exact_mod_cast hle_pow
        linarith [Nat.cast_nonneg (α := ℤ) (CircuitBuilder.natVal bits)]
      · have hltZ : (CircuitBuilder.natVal bits : ℤ) < (2 : ℤ) ^ W₀ := by exact_mod_cast hlt_b
        linarith
  exact_mod_cast htw_eq.symm

/-! ### Sized Wire & Vector Builders -/

namespace CircuitBuilder

variable {numInputs : ℕ}

/-- A wire-building step with an explicit gate-count budget. -/
structure SWire (cb : CircuitBuilder numInputs) (budget : ℕ)
    (spec : (Fin numInputs → Bool) → Bool) where
  cb' : CircuitBuilder numInputs
  wire : ℕ
  ext : cb.Extends cb'
  lt : wire < cb'.numWires
  correct : ∀ w, cb'.eval w wire lt = spec w
  size_le : cb'.gates.size ≤ cb.gates.size + budget

/-- A `W`-bit unsigned vector-building step with an explicit gate-count budget. -/
structure SVec (cb : CircuitBuilder numInputs) (W budget : ℕ)
    (spec : (Fin numInputs → Bool) → ℕ) where
  cb' : CircuitBuilder numInputs
  wires : Fin W → ℕ
  ext : cb.Extends cb'
  lt : ∀ i, wires i < cb'.numWires
  correct : ∀ w, natVal (fun i => cb'.eval w (wires i) (lt i)) = spec w % 2 ^ W
  size_le : cb'.gates.size ≤ cb.gates.size + budget

/-- A `W`-bit signed two's-complement vector-building step with an explicit gate-count budget. -/
abbrev SIntVec (cb : CircuitBuilder numInputs) (W budget : ℕ)
    (spec : (Fin numInputs → Bool) → ℤ) :=
  SVec cb W budget (fun w => intToTwosNat W (spec w))

lemma eval_vec_ext {cb₁ cb₂ : CircuitBuilder numInputs} {W : ℕ}
    (hext : cb₁.Extends cb₂) (ws : Fin W → ℕ) (hlt : ∀ i, ws i < cb₁.numWires) (w : Fin numInputs → Bool) :
    natVal (fun i => cb₂.eval w (ws i) (Nat.lt_of_lt_of_le (hlt i) hext.1)) =
      natVal (fun i => cb₁.eval w (ws i) (hlt i)) := by
  congr 1
  funext i
  exact hext.2 w (ws i) (hlt i)

def sConst (cb : CircuitBuilder numInputs) (b : Bool) : SWire cb 1 (fun _ => b) :=
  let r := cb.mkConst b
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkConst_size]⟩

def sAnd (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (h₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (h₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    SWire cb 1 (fun w => spec₁ w && spec₂ w) :=
  let r := cb.mkAnd s₁ s₂ hs₁ hs₂ h₁ h₂
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkAnd_size]⟩

def sNot (cb : CircuitBuilder numInputs) (s : ℕ) (hs : s < cb.numWires)
    {spec : (Fin numInputs → Bool) → Bool} (h : ∀ w, cb.eval w s hs = spec w) :
    SWire cb 1 (fun w => !(spec w)) :=
  let r := cb.mkNot s hs h
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkNot_size]⟩

def sXor (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (h₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (h₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    SWire cb 7 (fun w => xor (spec₁ w) (spec₂ w)) :=
  let r := cb.mkXor s₁ s₂ hs₁ hs₂ h₁ h₂
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkXor_size]⟩

def sIff (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ) (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (h₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w) (h₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    SWire cb 8 (fun w => spec₁ w == spec₂ w) :=
  let r := cb.mkIff s₁ s₂ hs₁ hs₂ h₁ h₂
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkIff_size]⟩

def sMux (cb : CircuitBuilder numInputs) (c t f : ℕ)
    (hc : c < cb.numWires) (ht : t < cb.numWires) (hf : f < cb.numWires)
    {sc st sf : (Fin numInputs → Bool) → Bool} (hsc : ∀ w, cb.eval w c hc = sc w)
    (hst : ∀ w, cb.eval w t ht = st w) (hsf : ∀ w, cb.eval w f hf = sf w) :
    SWire cb 7 (fun w => if sc w then st w else sf w) :=
  let r := cb.mkMux c t f hc ht hf hsc hst hsf
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkMux_size]⟩

def sConstVec (cb : CircuitBuilder numInputs) (W : ℕ) (v : ℕ) : SVec cb W W (fun _ => v) :=
  let r := cb.mkConstVec W v
  ⟨r.cb', r.wires, r.ext, r.lt, r.correct, mkConstVec_size cb W v⟩

def sIntConst (cb : CircuitBuilder numInputs) (W : ℕ) (z : ℤ) : SIntVec cb W W (fun _ => z) :=
  cb.sConstVec W (intToTwosNat W z)

def sIntAdd (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℤ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = intToTwosNat W (sa w) % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = intToTwosNat W (sb w) % 2 ^ W) :
    SIntVec cb W (20 * W + 1) (fun w => sa w + sb w) :=
  let r := cb.mkAddVec W a b ha hb hsa hsb
  { cb' := r.cb'
    wires := r.wires
    ext := r.ext
    lt := r.lt
    correct := fun w => by
      rw [r.correct w, intToTwosNat_add, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    size_le := by rw [mkAddVec_size]; omega }

def sIntMul (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℤ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = intToTwosNat W (sa w) % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = intToTwosNat W (sb w) % 2 ^ W) :
    SIntVec cb W (W + W * (28 * W + 2)) (fun w => sa w * sb w) :=
  let r := cb.mkMulVec W a b ha hb hsa hsb
  { cb' := r.cb'
    wires := r.wires
    ext := r.ext
    lt := r.lt
    correct := fun w => by
      rw [r.correct w, intToTwosNat_mul, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    size_le := by
      have h : r.cb'.gates.size ≤ cb.gates.size + W + W * (28 * W + 2) :=
        mkMulVec_size cb W a b ha hb hsa hsb
      omega }

def sMuxVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    SVec cb W (7 * W) (fun w => if sc w then sa w else sb w) :=
  let r := cb.mkMuxVec W c hc hsc a b ha hb hsa hsb
  ⟨r.cb', r.wires, r.ext, r.lt, r.correct, by rw [mkMuxVec_size]⟩

def sIntMux (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℤ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = intToTwosNat W (sa w) % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = intToTwosNat W (sb w) % 2 ^ W) :
    SIntVec cb W (7 * W) (fun w => if sc w then sa w else sb w) :=
  let r := cb.sMuxVec W c hc hsc a b ha hb hsa hsb
  { cb' := r.cb'
    wires := r.wires
    ext := r.ext
    lt := r.lt
    correct := fun w => by rw [r.correct w]; dsimp only; cases sc w <;> rfl
    size_le := r.size_le }

def sEqVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    SWire cb (9 * W + 1) (fun w => decide (sa w % 2 ^ W = sb w % 2 ^ W)) :=
  let r := cb.mkEqVec W a b ha hb hsa hsb
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkEqVec_size]; omega⟩

def sLeVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    SWire cb (21 * W + 1) (fun w => decide (sa w % 2 ^ W ≤ sb w % 2 ^ W)) :=
  let r := cb.mkLeVec W a b ha hb hsa hsb
  ⟨r.cb', r.wire, r.ext, r.lt, r.correct, by rw [mkLeVec_size]; omega⟩

/-- Unsigned `<` comparison `a % 2^W < b % 2^W`, implemented as `!(b ≤ a)`. -/
def sLtVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    SWire cb (21 * W + 2) (fun w => decide (sa w % 2 ^ W < sb w % 2 ^ W)) :=
  let le := cb.sLeVec W b a hb ha hsb hsa
  let res := le.cb'.sNot le.wire le.lt le.correct
  { cb' := res.cb'
    wire := res.wire
    ext := le.ext.trans res.ext
    lt := res.lt
    correct := fun w => by
      rw [res.correct]
      by_cases h : sa w % 2 ^ W < sb w % 2 ^ W
      · have hnot : ¬ (sb w % 2 ^ W ≤ sa w % 2 ^ W) := by omega
        simp [h, hnot]
      · have hle : sb w % 2 ^ W ≤ sa w % 2 ^ W := by omega
        simp [h, hle]
    size_le := by have := le.size_le; have := res.size_le; omega }

/-- Signed two's-complement negation `-a` in `W` bits: `(~a) + 1`. -/
def sIntNeg (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires)
    {sa : (Fin numInputs → Bool) → ℤ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = intToTwosNat W (sa w) % 2 ^ W) :
    SIntVec cb W (22 * W + 1) (fun w => -(sa w)) :=
  let invA := mkLeVec.negA cb W a ha W le_rfl
  let c1 := invA.1.1.sConst true
  let c0v := c1.cb'.sConstVec W 0
  let he := c1.ext.trans c0v.ext
  let hinv' : ∀ i, invA.1.2 i < c0v.cb'.numWires := fun i => Nat.lt_of_lt_of_le (invA.2.2.1 i) he.1
  let addR := c0v.cb'.mkAddVecWithCarry W c0v.wires invA.1.2 c0v.lt hinv'
    (sa := fun _ => 0) (sb := fun w => 2 ^ W - 1 - intToTwosNat W (sa w))
    c0v.correct
    (fun w => by
      rw [eval_vec_ext he invA.1.2 invA.2.2.1 w]
      have hinv := invA.2.2.2 w invA.2.2.1
      rw [hsa w, Nat.mod_eq_of_lt (intToTwosNat_lt W (sa w))] at hinv
      have hlt := intToTwosNat_lt W (sa w)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)
    c1.wire (Nat.lt_of_lt_of_le c1.lt c0v.ext.1)
    (fun w => by rw [c0v.ext.2 w c1.wire c1.lt, c1.correct])
  { cb' := addR.1.1
    wires := addR.1.2.1
    ext := invA.2.1.trans (he.trans addR.2.1)
    lt := addR.2.2.1
    correct := fun w => by
      have h := addR.2.2.2.2 w addR.2.2.1 addR.2.2.2.1
      have hlt_a := intToTwosNat_lt W (sa w)
      have hlt_res := natVal_lt (fun i => addR.1.1.eval w (addR.1.2.1 i) (addR.2.2.1 i))
      simp only [Nat.zero_mod, zero_add, ↓reduceIte] at h
      have hmod1 : (2 ^ W - 1 - intToTwosNat W (sa w)) % 2 ^ W = 2 ^ W - 1 - intToTwosNat W (sa w) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at h
      have hmod2 : (natVal (fun i => addR.1.1.eval w (addR.1.2.1 i) (addR.2.2.1 i)) +
          2 ^ W * (if addR.1.1.eval w addR.1.2.2 addR.2.2.2.1 then 1 else 0)) % 2 ^ W =
          natVal (fun i => addR.1.1.eval w (addR.1.2.1 i) (addR.2.2.1 i)) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_res]
      rw [← hmod2, h, intToTwosNat_neg, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
      congr 1; omega
    size_le := by
      have h1 : invA.1.1.gates.size = cb.gates.size + W := mkLeVec_negA_size cb W a ha W le_rfl
      have h2 := c1.size_le
      have h3 := c0v.size_le
      have h4 : addR.1.1.gates.size = c0v.cb'.gates.size + 20 * W := by
        dsimp only [addR]
        rw [mkAddVecWithCarry_size]
      omega }

/-- Signed two's-complement subtraction `a - b` in `W` bits. -/
def sIntSub (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℤ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = intToTwosNat W (sa w) % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = intToTwosNat W (sb w) % 2 ^ W) :
    SIntVec cb W (42 * W + 2) (fun w => sa w - sb w) :=
  let nb := cb.sIntNeg W b hb hsb
  let ha' : ∀ i, a i < nb.cb'.numWires := fun i => Nat.lt_of_lt_of_le (ha i) nb.ext.1
  let res := nb.cb'.sIntAdd W a nb.wires ha' nb.lt
    (sa := sa) (sb := fun w => -(sb w))
    (fun w => by rw [eval_vec_ext nb.ext a ha w, hsa w]) nb.correct
  { cb' := res.cb'
    wires := res.wires
    ext := nb.ext.trans res.ext
    lt := res.lt
    correct := fun w => by simpa [sub_eq_add_neg] using res.correct w
    size_le := by have := nb.size_le; have := res.size_le; omega }

/-- Dynamic table lookup: select `vals (idx w)` from `N` `W`-bit vectors (`N ≥ 1`, `idx w < N` when valid; defaults to `vals 0`). -/
def sSelectVec (cb : CircuitBuilder numInputs) (W wIdx N : ℕ) (hN : 1 ≤ N)
    (idx : Fin wIdx → ℕ) (hidx : ∀ i, idx i < cb.numWires)
    {sidx : (Fin numInputs → Bool) → ℕ}
    (hsidx : ∀ w, natVal (fun i => cb.eval w (idx i) (hidx i)) = sidx w % 2 ^ wIdx)
    (hNlt : N ≤ 2 ^ wIdx)
    (vals : Fin N → Fin W → ℕ) (hvals : ∀ k i, vals k i < cb.numWires)
    {svals : Fin N → (Fin numInputs → Bool) → ℕ}
    (hsvals : ∀ k w, natVal (fun i => cb.eval w (vals k i) (hvals k i)) = svals k w % 2 ^ W) :
    SVec cb W (N * (10 * wIdx + 7 * W + 1))
      (fun w => if h : sidx w % 2 ^ wIdx < N then svals ⟨sidx w % 2 ^ wIdx, h⟩ w else svals ⟨0, hN⟩ w) :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SVec cb W (k * (10 * wIdx + 7 * W + 1))
        (fun w => if h : sidx w % 2 ^ wIdx < k then svals ⟨sidx w % 2 ^ wIdx, by omega⟩ w else svals ⟨0, hN⟩ w)
    | 0, _ =>
      { cb' := cb
        wires := vals ⟨0, hN⟩
        ext := Extends.refl cb
        lt := hvals ⟨0, hN⟩
        correct := fun w => by simp [hsvals ⟨0, hN⟩ w]
        size_le := by simp }
    | k + 1, hk =>
      let prev := go k (by omega)
      let ck := prev.cb'.sConstVec wIdx k
      let he1 := prev.ext.trans ck.ext
      let eqk := ck.cb'.sEqVec wIdx idx ck.wires
        (fun i => Nat.lt_of_lt_of_le (hidx i) he1.1) ck.lt
        (sa := sidx) (sb := fun _ => k)
        (fun w => by rw [eval_vec_ext he1 idx hidx w, hsidx w]) ck.correct
      let he2 := he1.trans eqk.ext
      let he_prev := ck.ext.trans eqk.ext
      let kIdx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      let mux := eqk.cb'.sMuxVec W eqk.wire eqk.lt eqk.correct
        (vals kIdx) prev.wires
        (fun i => Nat.lt_of_lt_of_le (hvals kIdx i) he2.1)
        (fun i => Nat.lt_of_lt_of_le (prev.lt i) he_prev.1)
        (sa := svals kIdx)
        (sb := fun w => if h : sidx w % 2 ^ wIdx < k then svals ⟨sidx w % 2 ^ wIdx, by omega⟩ w else svals ⟨0, hN⟩ w)
        (fun w => by rw [eval_vec_ext he2 (vals kIdx) (hvals kIdx) w, hsvals kIdx w])
        (fun w => by rw [eval_vec_ext he_prev prev.wires prev.lt w, prev.correct w])
      { cb' := mux.cb'
        wires := mux.wires
        ext := he2.trans mux.ext
        lt := mux.lt
        correct := fun w => by
          rw [mux.correct w]
          have hkmod : k % 2 ^ wIdx = k := Nat.mod_eq_of_lt (by omega)
          rw [hkmod]
          by_cases heq : sidx w % 2 ^ wIdx = k
          · simp [heq, kIdx]
          · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : sidx w % 2 ^ wIdx < k
            · have hlt' : sidx w % 2 ^ wIdx < k + 1 := by omega
              simp [hlt, hlt']
            · have hnot : ¬ (sidx w % 2 ^ wIdx < k + 1) := by omega
              simp [hlt, hnot]
        size_le := by
          have := prev.size_le; have := ck.size_le; have := eqk.size_le; have := mux.size_le
          have hmul : (k + 1) * (10 * wIdx + 7 * W + 1) = k * (10 * wIdx + 7 * W + 1) + (10 * wIdx + 7 * W + 1) :=
            Nat.add_one_mul k _
          omega }
  go N le_rfl

/-- Dynamic table lookup for single Bool wires (`N ≥ 1`). -/
def sSelectWire (cb : CircuitBuilder numInputs) (wIdx N : ℕ) (hN : 1 ≤ N)
    (idx : Fin wIdx → ℕ) (hidx : ∀ i, idx i < cb.numWires)
    {sidx : (Fin numInputs → Bool) → ℕ}
    (hsidx : ∀ w, natVal (fun i => cb.eval w (idx i) (hidx i)) = sidx w % 2 ^ wIdx)
    (hNlt : N ≤ 2 ^ wIdx)
    (vals : Fin N → ℕ) (hvals : ∀ k, vals k < cb.numWires)
    {svals : Fin N → (Fin numInputs → Bool) → Bool}
    (hsvals : ∀ k w, cb.eval w (vals k) (hvals k) = svals k w) :
    SWire cb (N * (10 * wIdx + 8))
      (fun w => if h : sidx w % 2 ^ wIdx < N then svals ⟨sidx w % 2 ^ wIdx, h⟩ w else svals ⟨0, hN⟩ w) :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SWire cb (k * (10 * wIdx + 8))
        (fun w => if h : sidx w % 2 ^ wIdx < k then svals ⟨sidx w % 2 ^ wIdx, by omega⟩ w else svals ⟨0, hN⟩ w)
    | 0, _ =>
      { cb' := cb
        wire := vals ⟨0, hN⟩
        ext := Extends.refl cb
        lt := hvals ⟨0, hN⟩
        correct := fun w => by simp [hsvals ⟨0, hN⟩ w]
        size_le := by simp }
    | k + 1, hk =>
      let prev := go k (by omega)
      let ck := prev.cb'.sConstVec wIdx k
      let he1 := prev.ext.trans ck.ext
      let eqk := ck.cb'.sEqVec wIdx idx ck.wires
        (fun i => Nat.lt_of_lt_of_le (hidx i) he1.1) ck.lt
        (sa := sidx) (sb := fun _ => k)
        (fun w => by rw [eval_vec_ext he1 idx hidx w, hsidx w]) ck.correct
      let he2 := he1.trans eqk.ext
      let he_prev := ck.ext.trans eqk.ext
      let kIdx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      let mux := eqk.cb'.sMux eqk.wire (vals kIdx) prev.wire
        eqk.lt (Nat.lt_of_lt_of_le (hvals kIdx) he2.1) (Nat.lt_of_lt_of_le prev.lt he_prev.1)
        eqk.correct
        (fun w => by rw [he2.2 w (vals kIdx) (hvals kIdx), hsvals kIdx w])
        (fun w => by rw [he_prev.2 w prev.wire prev.lt, prev.correct w])
      { cb' := mux.cb'
        wire := mux.wire
        ext := he2.trans mux.ext
        lt := mux.lt
        correct := fun w => by
          rw [mux.correct w]
          have hkmod : k % 2 ^ wIdx = k := Nat.mod_eq_of_lt (by omega)
          rw [hkmod]
          by_cases heq : sidx w % 2 ^ wIdx = k
          · simp [heq]
          · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : sidx w % 2 ^ wIdx < k
            · have hlt' : sidx w % 2 ^ wIdx < k + 1 := by omega
              simp [hlt, hlt']
            · have hnot : ¬ (sidx w % 2 ^ wIdx < k + 1) := by omega
              simp [hlt, hnot]
        size_le := by
          have := prev.size_le; have := ck.size_le; have := eqk.size_le; have := mux.size_le
          have hmul : (k + 1) * (10 * wIdx + 8) = k * (10 * wIdx + 8) + (10 * wIdx + 8) :=
            Nat.add_one_mul k _
          omega }
  go N le_rfl

/-- Build a conjunction of `N` predicates `Fin N → Bool`. -/
def sAll (cb : CircuitBuilder numInputs) (N perB : ℕ)
    (spec : Fin N → (Fin numInputs → Bool) → Bool)
    (step : ∀ (i : Fin N) (c : CircuitBuilder numInputs), cb.Extends c → SWire c perB (spec i)) :
    SWire cb (1 + N * (perB + 1)) (fun w => decide (∀ i : Fin N, spec i w = true)) :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SWire cb (1 + k * (perB + 1)) (fun w => decide (∀ i : Fin k, spec ⟨i.1, by omega⟩ w = true))
    | 0, _ =>
      let t := cb.sConst true
      { cb' := t.cb', wire := t.wire, ext := t.ext, lt := t.lt,
        correct := fun w => by rw [t.correct]; simp,
        size_le := by have := t.size_le; omega }
    | k + 1, hk =>
      let prev := go k (by omega)
      let cur := step ⟨k, Nat.lt_of_succ_le hk⟩ prev.cb' prev.ext
      let res := cur.cb'.sAnd prev.wire cur.wire
        (Nat.lt_of_lt_of_le prev.lt cur.ext.1) cur.lt
        (fun w => by rw [cur.ext.2 w prev.wire prev.lt, prev.correct]) cur.correct
      { cb' := res.cb'
        wire := res.wire
        ext := prev.ext.trans (cur.ext.trans res.ext)
        lt := res.lt
        correct := fun w => by
          rw [res.correct]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i.1 < k
            · exact h1 ⟨i.1, hi⟩
            · have heq : i.1 = k := by omega
              simpa [heq] using h2
          · intro hall
            exact ⟨fun i => hall i.castSucc, hall ⟨k, Nat.lt_succ_self k⟩⟩
        size_le := by
          have := prev.size_le; have := cur.size_le; have := res.size_le
          have hmul : (k + 1) * (perB + 1) = k * (perB + 1) + (perB + 1) := Nat.add_one_mul k _
          omega }
  go N le_rfl

/-- Build an array of `N` `W`-bit vectors sequentially. -/
structure SVecArray (cb : CircuitBuilder numInputs) (N W budget : ℕ)
    (spec : Fin N → (Fin numInputs → Bool) → ℕ) where
  cb' : CircuitBuilder numInputs
  wires : Fin N → Fin W → ℕ
  ext : cb.Extends cb'
  lt : ∀ k i, wires k i < cb'.numWires
  correct : ∀ k w, natVal (fun i => cb'.eval w (wires k i) (lt k i)) = spec k w % 2 ^ W
  size_le : cb'.gates.size ≤ cb.gates.size + budget

def sBuildVecArray (cb : CircuitBuilder numInputs) (N W perB : ℕ)
    (spec : Fin N → (Fin numInputs → Bool) → ℕ)
    (step : ∀ (k : Fin N) (c : CircuitBuilder numInputs), cb.Extends c → SVec c W perB (spec k)) :
    SVecArray cb N W (N * perB) spec :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SVecArray cb k W (k * perB) (fun j => spec ⟨j.1, by omega⟩)
    | 0, _ =>
      { cb' := cb, wires := Fin.elim0, ext := Extends.refl cb,
        lt := fun j => j.elim0, correct := fun j => j.elim0, size_le := by simp }
    | k + 1, hk =>
      let prev := go k (by omega)
      let cur := step ⟨k, Nat.lt_of_succ_le hk⟩ prev.cb' prev.ext
      let ws : Fin (k + 1) → Fin W → ℕ := fun j =>
        if h : j.1 < k then prev.wires ⟨j.1, h⟩ else cur.wires
      { cb' := cur.cb'
        wires := ws
        ext := prev.ext.trans cur.ext
        lt := fun j i => by
          dsimp only [ws]; split_ifs with h
          · exact Nat.lt_of_lt_of_le (prev.lt ⟨j.1, h⟩ i) cur.ext.1
          · exact cur.lt i
        correct := fun j w => by
          dsimp only [ws]; split_ifs with h
          · have hlt := prev.lt ⟨j.1, h⟩
            have hev : (fun i => cur.cb'.eval w (prev.wires ⟨j.1, h⟩ i)
                (Nat.lt_of_lt_of_le (hlt i) cur.ext.1)) =
                (fun i => prev.cb'.eval w (prev.wires ⟨j.1, h⟩ i) (hlt i)) := by
              funext i; exact cur.ext.2 w _ (hlt i)
            rw [hev, prev.correct ⟨j.1, h⟩ w]
          · have heq : j.1 = k := by omega
            have hfin : (⟨j.1, by omega⟩ : Fin N) = ⟨k, Nat.lt_of_succ_le hk⟩ := Fin.ext heq
            rw [hfin, cur.correct w]
        size_le := by
          have := prev.size_le; have := cur.size_le
          have hmul : (k + 1) * perB = k * perB + perB := Nat.add_one_mul k _
          omega }
  go N le_rfl

/-- Sum of `N` signed `W`-bit integer vectors. -/
def sIntSum (cb : CircuitBuilder numInputs) (N W : ℕ)
    (vals : Fin N → Fin W → ℕ) (hvals : ∀ k i, vals k i < cb.numWires)
    {svals : Fin N → (Fin numInputs → Bool) → ℤ}
    (hsvals : ∀ k w, natVal (fun i => cb.eval w (vals k i) (hvals k i)) =
      intToTwosNat W (svals k w) % 2 ^ W) :
    SIntVec cb W (W + N * (20 * W + 1)) (fun w => ∑ k : Fin N, svals k w) :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SIntVec cb W (W + k * (20 * W + 1)) (fun w => ∑ j : Fin k, svals ⟨j.1, by omega⟩ w)
    | 0, _ =>
      let z := cb.sIntConst W 0
      { cb' := z.cb', wires := z.wires, ext := z.ext, lt := z.lt,
        correct := fun w => by simpa using z.correct w,
        size_le := by have := z.size_le; omega }
    | k + 1, hk =>
      let prev := go k (by omega)
      let kIdx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      let res := prev.cb'.sIntAdd W prev.wires (vals kIdx) prev.lt
        (fun i => Nat.lt_of_lt_of_le (hvals kIdx i) prev.ext.1)
        prev.correct
        (fun w => by rw [eval_vec_ext prev.ext (vals kIdx) (hvals kIdx) w, hsvals kIdx w])
      { cb' := res.cb'
        wires := res.wires
        ext := prev.ext.trans res.ext
        lt := res.lt
        correct := fun w => by
          rw [res.correct w]
          dsimp only
          rw [Fin.sum_univ_castSucc]
          rfl
        size_le := by
          have := prev.size_le; have := res.size_le
          have hmul : (k + 1) * (20 * W + 1) = k * (20 * W + 1) + (20 * W + 1) := Nat.add_one_mul k _
          omega }
  go N le_rfl

/-- Product of `N` signed `W`-bit integer vectors. -/
def sIntProd (cb : CircuitBuilder numInputs) (N W : ℕ)
    (vals : Fin N → Fin W → ℕ) (hvals : ∀ k i, vals k i < cb.numWires)
    {svals : Fin N → (Fin numInputs → Bool) → ℤ}
    (hsvals : ∀ k w, natVal (fun i => cb.eval w (vals k i) (hvals k i)) =
      intToTwosNat W (svals k w) % 2 ^ W) :
    SIntVec cb W (W + N * (W + W * (28 * W + 2))) (fun w => ∏ k : Fin N, svals k w) :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SIntVec cb W (W + k * (W + W * (28 * W + 2))) (fun w => ∏ j : Fin k, svals ⟨j.1, by omega⟩ w)
    | 0, _ =>
      let o := cb.sIntConst W 1
      { cb' := o.cb', wires := o.wires, ext := o.ext, lt := o.lt,
        correct := fun w => by simpa using o.correct w,
        size_le := by have := o.size_le; omega }
    | k + 1, hk =>
      let prev := go k (by omega)
      let kIdx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      let res := prev.cb'.sIntMul W prev.wires (vals kIdx) prev.lt
        (fun i => Nat.lt_of_lt_of_le (hvals kIdx i) prev.ext.1)
        prev.correct
        (fun w => by rw [eval_vec_ext prev.ext (vals kIdx) (hvals kIdx) w, hsvals kIdx w])
      { cb' := res.cb'
        wires := res.wires
        ext := prev.ext.trans res.ext
        lt := res.lt
        correct := fun w => by
          rw [res.correct w]
          dsimp only
          rw [Fin.prod_univ_castSucc]
          rfl
        size_le := by
          have := prev.size_le; have := res.size_le
          have hmul : (k + 1) * (W + W * (28 * W + 2)) =
              k * (W + W * (28 * W + 2)) + (W + W * (28 * W + 2)) := Nat.add_one_mul k _
          omega }
  go N le_rfl

end CircuitBuilder

/-! ## Section 4: Computable Global Edge Indexing, Length Factorization & Integer Bounds -/

/-- Prefix sum of edge counts for pieces `< i`. -/
def edgeOffset (inst : NormalizedConnInstance) (i : Fin inst.n) : ℕ :=
  ∑ k : Fin inst.n, if k.1 < i.1 then (inst.pieces k).edges.length else 0

lemma edgeOffset_add_len_le (inst : NormalizedConnInstance) (i : Fin inst.n) :
    edgeOffset inst i + (inst.pieces i).edges.length ≤ inst.numEdges := by
  unfold edgeOffset NormalizedConnInstance.numEdges NormalizedConnInstance.allEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hle : (∑ k : Fin inst.n, if k.1 < i.1 then (inst.pieces k).edges.length else 0) +
      (inst.pieces i).edges.length =
      ∑ k : Fin inst.n, if k.1 ≤ i.1 then (inst.pieces k).edges.length else 0 := by
    have hsplit : ∀ k : Fin inst.n,
        (if k.1 ≤ i.1 then (inst.pieces k).edges.length else 0) =
        (if k.1 < i.1 then (inst.pieces k).edges.length else 0) +
        (if k = i then (inst.pieces k).edges.length else 0) := by
      intro k
      by_cases h1 : k.1 < i.1
      · have h2 : k.1 ≤ i.1 := le_of_lt h1
        have h3 : k ≠ i := fun h => by subst h; exact lt_irrefl _ h1
        simp [h1, h2, h3]
      · by_cases h2 : k = i
        · subst h2; simp
        · have h3 : ¬ (k.1 ≤ i.1) := by
            intro hle; apply h2; ext; omega
          simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hle]
  exact Finset.sum_le_sum (fun k _ => by split_ifs <;> omega)

/-- Computable global edge index for local edge `(i, eIdx)`. -/
def globalEdgeIdxPoly (inst : NormalizedConnInstance) (i : Fin inst.n)
    (eIdx : Fin (inst.pieces i).edges.length) : Fin inst.numEdges :=
  ⟨edgeOffset inst i + eIdx.1, by
    have := edgeOffset_add_len_le inst i
    omega⟩

lemma list_getElem?_flatMap_finRange {α : Type*} (n : ℕ) (f : Fin n → List α)
    (i : Fin n) (j : ℕ) (hj : j < (f i).length) :
    ((List.finRange n).flatMap f)[(∑ k : Fin n, if k.1 < i.1 then (f k).length else 0) + j]? =
      some ((f i)[j]'hj) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons]
    by_cases hi0 : i.1 = 0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      have hoff0 : (∑ k : Fin (n + 1), if k.1 < (0 : Fin (n + 1)).1 then (f k).length else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _; simp
      rw [hoff0, zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    · let i' : Fin n := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = i'.succ := by ext; simp [i']; omega
      have hoff_eq : (∑ k : Fin (n + 1), if k.1 < i.1 then (f k).length else 0) =
          (f 0).length + ∑ k : Fin n, if k.1 < i'.1 then (f k.succ).length else 0 := by
        rw [Fin.sum_univ_succ]
        have h0 : (0 : Fin (n + 1)).1 < i.1 := Nat.pos_of_ne_zero hi0
        rw [if_pos h0]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        have hiff : k.succ.1 < i.1 ↔ k.1 < i'.1 := by simp [i']; omega
        by_cases hk : k.1 < i'.1
        · rw [if_pos (hiff.mpr hk), if_pos hk]
        · rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk]
      rw [hoff_eq, add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.flatMap_map]
      have hih := ih (fun k => f k.succ) i' (by simpa [hi_eq] using hj)
      simpa [hi_eq, Function.comp_def] using hih

lemma allEdges_get_globalEdgeIdxPoly (inst : NormalizedConnInstance) (i : Fin inst.n)
    (eIdx : Fin (inst.pieces i).edges.length) :
    inst.allEdges.get (globalEdgeIdxPoly inst i eIdx) = (inst.pieces i).edges.get eIdx := by
  have hq := list_getElem?_flatMap_finRange inst.n (fun k => (inst.pieces k).edges) i eIdx.1 eIdx.2
  have hlt : (globalEdgeIdxPoly inst i eIdx).1 < inst.allEdges.length :=
    (globalEdgeIdxPoly inst i eIdx).2
  change inst.allEdges[(globalEdgeIdxPoly inst i eIdx).1]'hlt = (inst.pieces i).edges[eIdx.1]'eIdx.2
  have h1 : inst.allEdges[(globalEdgeIdxPoly inst i eIdx).1]? =
      some (inst.allEdges[(globalEdgeIdxPoly inst i eIdx).1]'hlt) := List.getElem?_eq_getElem hlt
  have h2 : inst.allEdges[(globalEdgeIdxPoly inst i eIdx).1]? =
      some ((inst.pieces i).edges[eIdx.1]'eIdx.2) := hq
  rw [h1] at h2
  exact Option.some.inj h2

lemma edgeVec_len_globalEdgeIdxPoly (inst : NormalizedConnInstance) (i : Fin inst.n)
    (eIdx : Fin (inst.pieces i).edges.length) :
    (inst.edgeVec (globalEdgeIdxPoly inst i eIdx)).len =
      ‖((inst.pieces i).edges.get eIdx).vec.toComplex‖ := by
  unfold NormalizedConnInstance.edgeVec
  rw [allEdges_get_globalEdgeIdxPoly, IntEdge.toIntVec2, GaussianInt.toIntVec2_len]

/-- One-step parity update when multiplying by `|u_{ep}| * |u_{ec}|`. -/
def stepAlpha (m : ℕ) (α : Fin m → Bool) (ep ec : Fin m) : Fin m → Bool :=
  fun e => xor (xor (α e) (decide (e = ep))) (decide (e = ec))

/-- One-step integer factor update when multiplying by `|u_{ep}| * |u_{ec}|`. -/
def stepKappa (inst : NormalizedConnInstance) (κ : ℕ) (α : Fin inst.numEdges → Bool)
    (ep ec : Fin inst.numEdges) : ℕ :=
  let α1 := fun e => xor (α e) (decide (e = ep))
  let κ1 := if α ep then κ * (inst.edgeVec ep).normSq else κ
  if α1 ec then κ1 * (inst.edgeVec ec).normSq else κ1

lemma one_edge_length_step {m : ℕ} (vecs : Fin m → IntVec2) (κ : ℕ) (α : Fin m → Bool) (ep : Fin m) :
    ((if α ep then κ * (vecs ep).normSq else κ : ℕ) : ℝ) *
      (∏ e : Fin m, if xor (α e) (decide (e = ep)) then (vecs e).len else 1) =
    (κ : ℝ) * (∏ e : Fin m, if α e then (vecs e).len else 1) * (vecs ep).len := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ep)]
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ep)]
  have hrest : (∏ e ∈ Finset.univ.erase ep, if xor (α e) (decide (e = ep)) then (vecs e).len else 1) =
      ∏ e ∈ Finset.univ.erase ep, if α e then (vecs e).len else 1 := by
    apply Finset.prod_congr rfl
    intro e he
    have hne : e ≠ ep := (Finset.mem_erase.mp he).1
    simp [hne]
  rw [hrest]
  have hsq : (vecs ep).len * (vecs ep).len = ((vecs ep).normSq : ℝ) := by
    rw [IntVec2.len_eq_sqrt_normSq, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  cases α ep
  · simp; ring
  · simp only [↓reduceIte, decide_true, Bool.xor_self, Bool.false_eq_true, Nat.cast_mul]
    rw [← hsq]; ring

lemma stepKappa_length (inst : NormalizedConnInstance) (κ : ℕ) (α : Fin inst.numEdges → Bool)
    (ep ec : Fin inst.numEdges) :
    (stepKappa inst κ α ep ec : ℝ) *
      (∏ e : Fin inst.numEdges, if stepAlpha inst.numEdges α ep ec e then (inst.edgeVec e).len else 1) =
    (κ : ℝ) * (∏ e : Fin inst.numEdges, if α e then (inst.edgeVec e).len else 1) *
      (inst.edgeVec ep).len * (inst.edgeVec ec).len := by
  unfold stepKappa stepAlpha
  dsimp only
  have h1 := one_edge_length_step inst.edgeVec
    (if α ep then κ * (inst.edgeVec ep).normSq else κ)
    (fun e => xor (α e) (decide (e = ep))) ec
  have h2 := one_edge_length_step inst.edgeVec κ α ep
  rw [h1, h2]

/-- Computable recursive `κ_j` along a `ContactTree` (using `stepKappa`). -/
def treeAlpha {inst : NormalizedConnInstance} (T : ContactTree inst) (j : Fin inst.n) :
    Fin inst.numEdges → Bool :=
  if _ : j = ⟨0, inst.hn⟩ then fun _ => false
  else
    stepAlpha inst.numEdges (treeAlpha T (T.parent j))
      (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j))
      (globalEdgeIdxPoly inst j (T.childEdge j))
termination_by T.depth j
decreasing_by exact T.depth_parent_lt j ‹_›

def treeKappa {inst : NormalizedConnInstance} (T : ContactTree inst) (j : Fin inst.n) : ℕ :=
  if _ : j = ⟨0, inst.hn⟩ then 1
  else
    stepKappa inst (treeKappa T (T.parent j)) (treeAlpha T (T.parent j))
      (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j))
      (globalEdgeIdxPoly inst j (T.childEdge j))
termination_by T.depth j
decreasing_by exact T.depth_parent_lt j ‹_›

lemma treeAlpha_root {inst : NormalizedConnInstance} (T : ContactTree inst) :
    treeAlpha T ⟨0, inst.hn⟩ = fun _ => false := by
  rw [treeAlpha]; simp

lemma treeAlpha_child {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) (hj : j ≠ ⟨0, inst.hn⟩) :
    treeAlpha T j = stepAlpha inst.numEdges (treeAlpha T (T.parent j))
      (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j))
      (globalEdgeIdxPoly inst j (T.childEdge j)) := by
  rw [treeAlpha, dif_neg hj]

lemma treeKappa_root {inst : NormalizedConnInstance} (T : ContactTree inst) :
    treeKappa T ⟨0, inst.hn⟩ = 1 := by
  rw [treeKappa]; simp

lemma treeKappa_child {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) (hj : j ≠ ⟨0, inst.hn⟩) :
    treeKappa T j = stepKappa inst (treeKappa T (T.parent j)) (treeAlpha T (T.parent j))
      (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j))
      (globalEdgeIdxPoly inst j (T.childEdge j)) := by
  rw [treeKappa, dif_neg hj]

lemma norm_stdZ_eq_treeKappa_treeAlpha {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) :
    ‖(T.stdZ j).toComplex‖ =
      (treeKappa T j : ℝ) * ∏ e : Fin inst.numEdges,
        if treeAlpha T j e then (inst.edgeVec e).len else 1 := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj
    simp [ContactTree.stdZ_root, treeKappa_root, treeAlpha_root, GaussianInt.toComplex_one]
  · have hlt := T.depth_parent_lt j hj
    have ih := norm_stdZ_eq_treeKappa_treeAlpha T (T.parent j)
    rw [ContactTree.stdZ_child T j hj, treeKappa_child T j hj, treeAlpha_child T j hj,
        stepKappa_length]
    simp only [GaussianInt.toComplex_neg, GaussianInt.toComplex_mul, GaussianInt.toComplex_conj,
      norm_neg, norm_mul, Complex.norm_conj]
    unfold ContactTree.psiEdge ContactTree.chiEdge
    rw [ih, ← edgeVec_len_globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j),
        ← edgeVec_len_globalEdgeIdxPoly inst j (T.childEdge j)]
termination_by T.depth j

lemma intVec2_len_ge_one (u : IntVec2) : (1 : ℝ) ≤ u.len := by
  rw [IntVec2.len_eq_sqrt_normSq]
  have h : (1 : ℝ) ≤ (u.normSq : ℝ) := by exact_mod_cast u.normSq_pos
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (u.normSq : ℝ) := Real.sqrt_le_sqrt h

lemma treeKappa_le_stdZ_normSq {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) :
    treeKappa T j ≤ (T.stdZ j).normSq := by
  have h1 := norm_stdZ_eq_treeKappa_treeAlpha T j
  have hprod : (1 : ℝ) ≤ ∏ e : Fin inst.numEdges,
      if treeAlpha T j e then (inst.edgeVec e).len else 1 :=
    Finset.one_le_prod (fun e _ => by split_ifs; exact intVec2_len_ge_one _; exact le_rfl)
  have hkle : (treeKappa T j : ℝ) ≤ ‖(T.stdZ j).toComplex‖ := by
    rw [h1]
    have := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) (treeKappa T j))
    linarith
  have hnorm_ge1 : (1 : ℝ) ≤ ‖(T.stdZ j).toComplex‖ := by
    rw [GaussianInt.norm_toComplex]
    have hp : (1 : ℝ) ≤ ((T.stdZ j).normSq : ℝ) := by
      exact_mod_cast (GaussianInt.normSq_pos_iff _).mpr (T.stdZ_ne_zero j)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((T.stdZ j).normSq : ℝ) := Real.sqrt_le_sqrt hp
  have hsq : ‖(T.stdZ j).toComplex‖ ≤ ((T.stdZ j).normSq : ℝ) := by
    rw [← GaussianInt.norm_toComplex_sq]
    nlinarith
  exact_mod_cast le_trans hkle hsq

/-! ### Bit-Width Parameters & Exact Bounds on `stdZ`, `A`, `Bint`, `det`, `adjugate` -/

def BzOf (inst : NormalizedConnInstance) : ℕ :=
  2 * inst.n * (2 * normConnBitSize inst + 3) + 2

def BaOf (inst : NormalizedConnInstance) : ℕ :=
  BzOf inst + 4 * normConnBitSize inst + 10

def BbOf (inst : NormalizedConnInstance) : ℕ :=
  2 * BzOf inst + 4 * normConnBitSize inst + 10

def BxOf (inst : NormalizedConnInstance) : ℕ :=
  (2 * inst.n - 1) * (2 * inst.n - 1) + (2 * inst.n - 1) * BaOf inst + 2

def WOf (inst : NormalizedConnInstance) : ℕ :=
  2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst + (inst.n + 1) * BzOf inst + 10

lemma stdZ_normSq_lt_of_depth {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) (hd : T.depth j < inst.n) :
    (T.stdZ j).normSq < 2 ^ (2 * T.depth j * (2 * normConnBitSize inst + 3) + 1) := by
  by_cases hj : j = ⟨0, inst.hn⟩
  · subst hj; rw [ContactTree.stdZ_root, T.depth_root]; simp [GaussianInt.normSq]
  · have hlt := T.depth_parent_lt j hj
    have ih := stdZ_normSq_lt_of_depth T (T.parent j) (by omega)
    rw [ContactTree.stdZ_child T j hj, GaussianInt.normSq_neg, GaussianInt.normSq_mul,
        GaussianInt.normSq_mul, GaussianInt.normSq_conj]
    have hpsi := (edge_vec_lt inst (T.parent j) (List.get_mem _ (T.parentEdge j))).2.2
    have hchi := (edge_vec_lt inst j (List.get_mem _ (T.childEdge j))).2.2
    have hmul : (T.stdZ (T.parent j)).normSq * (T.psiEdge j).vec.normSq * (T.chiEdge j).vec.normSq <
        2 ^ (2 * T.depth (T.parent j) * (2 * normConnBitSize inst + 3) + 1) *
        2 ^ (2 * normConnBitSize inst + 3) * 2 ^ (2 * normConnBitSize inst + 3) := by
      have h1 : (T.stdZ (T.parent j)).normSq * (T.psiEdge j).vec.normSq <
          2 ^ (2 * T.depth (T.parent j) * (2 * normConnBitSize inst + 3) + 1) *
          2 ^ (2 * normConnBitSize inst + 3) :=
        Nat.mul_lt_mul_of_lt_of_lt ih hpsi
      exact Nat.mul_lt_mul_of_lt_of_lt h1 hchi
    refine lt_of_lt_of_le hmul ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have hle : T.depth (T.parent j) + 1 ≤ T.depth j := hlt
    nlinarith
termination_by T.depth j

lemma stdZ_bounds_of_depth {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) (hd : T.depth j < inst.n) :
    (T.stdZ j).normSq < 2 ^ BzOf inst ∧
    (T.stdZ j).re.natAbs < 2 ^ BzOf inst ∧
    (T.stdZ j).im.natAbs < 2 ^ BzOf inst := by
  have hns := stdZ_normSq_lt_of_depth T j hd
  have hns' : (T.stdZ j).normSq < 2 ^ BzOf inst := by
    refine lt_of_lt_of_le hns (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold BzOf; nlinarith
  have hre : (T.stdZ j).re.natAbs ≤ (T.stdZ j).normSq := by
    unfold GaussianInt.normSq
    have : (T.stdZ j).re.natAbs ≤ (T.stdZ j).re.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have him : (T.stdZ j).im.natAbs ≤ (T.stdZ j).normSq := by
    unfold GaussianInt.normSq
    have : (T.stdZ j).im.natAbs ≤ (T.stdZ j).im.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  exact ⟨hns', lt_of_le_of_lt hre hns', lt_of_le_of_lt him hns'⟩

/-- Integer version of `diffDotRow.b` cleared by `(z m).normSq`. -/
def diffDotBint (inst : NormalizedConnInstance) (z : Fin inst.n → GaussianInt)
    (g : GaussianInt) (i : Fin inst.n) (p₁ : GaussianInt)
    (j : Fin inst.n) (p₂ : GaussianInt) (m : Fin inst.n) : ℤ :=
  (if m = j then (g.conj * z j * p₂).re else 0) -
  (if m = i then (g.conj * z i * p₁).re else 0)

lemma diffDotRow_b_eq_div (inst : NormalizedConnInstance) (z : Fin inst.n → GaussianInt)
    (g : GaussianInt) (i : Fin inst.n) (p₁ : GaussianInt)
    (j : Fin inst.n) (p₂ : GaussianInt) (cζ : ℤ) (m : Fin inst.n) :
    (diffDotRow inst z g i p₁ j p₂ cζ).b m =
      (diffDotBint inst z g i p₁ j p₂ m : ℚ) / ((z m).normSq : ℚ) := by
  unfold diffDotRow diffDotBint
  dsimp only
  split_ifs with h1 h2 <;> subst_vars <;> push_cast <;> ring

/-- Integer matrix `Bint ∈ ℤ^{K × n}` satisfying `B_{ℓ, m} = Bint_{ℓ, m} / (z m).normSq`. -/
def polytopeBintRows (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) : List (Fin inst.n → ℤ) :=
  let contactRows : List (Fin inst.n → ℤ) :=
    (List.finRange (inst.n - 1)).flatMap fun idx =>
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin inst.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ diffDotBint inst z gPerp i eP.a j eC.a,
        diffDotBint inst z gPerp j eC.a i eP.a,
        diffDotBint inst z gPar j eC.a i eP.a,
        diffDotBint inst z gPar i eP.b j eC.b ]
  let sepRows : List (Fin inst.n → ℤ) :=
    (List.finRange inst.triPairs.length).flatMap fun pIdx =>
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx)
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx)
  contactRows ++ sepRows ++ [fun _ => 0, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0]

lemma polytopeBintRows_length (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) :
    (polytopeBintRows inst T z sides).length = polytopeNumRows inst := by
  unfold polytopeBintRows polytopeNumRows
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hc : ((List.finRange (inst.n - 1)).flatMap fun idx =>
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin inst.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ diffDotBint inst z gPerp i eP.a j eC.a,
        diffDotBint inst z gPerp j eC.a i eP.a,
        diffDotBint inst z gPar j eC.a i eP.a,
        diffDotBint inst z gPar i eP.b j eC.b ]).length = 4 * (inst.n - 1) := by
    rw [List.length_flatMap]; simp [List.map_const', mul_comm]
  have hs : ((List.finRange inst.triPairs.length).flatMap fun pIdx =>
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx)
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx)).length =
      3 * inst.triPairs.length := by
    rw [List.length_flatMap]
    have hmap : ∀ pIdx : Fin inst.triPairs.length,
        (let tp := inst.triPairs.get pIdx
         let Δi := (inst.pieces tp.i).triangles.get tp.ti
         let Δj := (inst.pieces tp.j).triangles.get tp.tj
         let (owner, sideIdx) := sides pIdx
         if !owner then
           let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
           (List.finRange 3).map fun q =>
             diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx)
         else
           let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
           (List.finRange 3).map fun q =>
             diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx)).length = 3 := by
      intro pIdx; dsimp only; split_ifs <;> simp
    simp only [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]
  rw [hc, hs]

def polytopeBint (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (sides : ChoiceOfSides inst) :
    Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℤ :=
  fun r => (polytopeBintRows inst T z sides).get ⟨r.1, by rw [polytopeBintRows_length]; exact r.2⟩

lemma polytopeB_eq_polytopeBint_div (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt) (hz0 : z ⟨0, inst.hn⟩ = 1) (sides : ChoiceOfSides inst)
    (r : Fin (polytopeNumRows inst)) (m : Fin inst.n) :
    polytopeB inst T z sides r m =
      (polytopeBint inst T z sides r m : ℚ) / ((z m).normSq : ℚ) := by
  have hmap : (polytopeRows inst T z sides).map (fun row => row.b) =
      (polytopeBintRows inst T z sides).map (fun brow => fun m => (brow m : ℚ) / ((z m).normSq : ℚ)) := by
    unfold polytopeRows polytopeBintRows
    simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
    congr 1
    · congr 1
      · apply List.flatMap_congr; intro idx _
        refine congrArg₂ List.cons (funext fun q => diffDotRow_b_eq_div ..) ?_
        refine congrArg₂ List.cons (funext fun q => diffDotRow_b_eq_div ..) ?_
        refine congrArg₂ List.cons (funext fun q => diffDotRow_b_eq_div ..) ?_
        exact congrArg (fun x => [x]) (funext fun q => diffDotRow_b_eq_div ..)
      · apply List.flatMap_congr; intro pIdx _
        split_ifs <;>
        · rw [List.map_map, List.map_map]
          apply List.map_congr_left; intro q _
          exact funext fun col => diffDotRow_b_eq_div ..
    · refine congrArg₂ List.cons ?_ (congrArg (fun x => [x]) ?_)
      · funext q; simp [marginLowRow]
      · funext q; simp only [marginHighRow]
        by_cases hq : q = ⟨0, inst.hn⟩
        · subst hq; simp [hz0, GaussianInt.normSq]
        · simp [hq]
  have hget := congrArg (fun l => l[r.1]?) hmap
  have hr1 : r.1 < (polytopeRows inst T z sides).length := by rw [polytopeRows_length]; exact r.2
  have hr2 : r.1 < (polytopeBintRows inst T z sides).length := by rw [polytopeBintRows_length]; exact r.2
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  have hcol := congrFun hget m
  simpa [polytopeB, polytopeBint, List.get_eq_getElem] using hcol

/-- Determinant bound: if every entry of `M ∈ ℤ^{d × d}` has `natAbs < 2^B`,
then `|det M| < 2^(d^2 + d*B + 1)`. -/
lemma nat_factorial_le_two_pow_sq (d : ℕ) : Nat.factorial d ≤ 2 ^ (d * d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ]
    have h1 : d + 1 ≤ 2 ^ (d + 1) := by
      have := Nat.lt_two_pow_self (n := d + 1); omega
    calc (d + 1) * d.factorial ≤ 2 ^ (d + 1) * 2 ^ (d * d) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (d + 1 + d * d) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((d + 1) * (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma det_natAbs_lt_of_entry_lt {d B : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ r c, (M r c).natAbs < 2 ^ B) :
    M.det.natAbs < 2 ^ (d * d + d * B + 1) := by
  have hsum : (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natAbs := by
    have h := Finset.abs_sum_le_sum_abs (f := fun σ : Equiv.Perm (Fin d) =>
      Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i) Finset.univ
    have hcast : ∀ z : ℤ, |z| = (z.natAbs : ℤ) := fun z => Int.abs_eq_natAbs z
    simp_rw [hcast] at h
    exact_mod_cast h
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natAbs ≤ 2 ^ (d * B) := by
    intro σ
    have hsgn : (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natAbs =
        (∏ i : Fin d, M (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [hsgn]
    have hprod_abs : (∏ i : Fin d, M (σ i) i).natAbs = ∏ i : Fin d, (M (σ i) i).natAbs := by
      have h := Finset.abs_prod (s := (Finset.univ : Finset (Fin d))) (f := fun i => M (σ i) i)
      have hcast : ∀ z : ℤ, |z| = (z.natAbs : ℤ) := fun z => Int.abs_eq_natAbs z
      simp_rw [hcast] at h
      exact_mod_cast h
    rw [hprod_abs]
    calc ∏ i : Fin d, (M (σ i) i).natAbs
        ≤ ∏ _i : Fin d, 2 ^ B := Finset.prod_le_prod' (fun i _ => le_of_lt (hM (σ i) i))
      _ = (2 ^ B) ^ d := by simp
      _ = 2 ^ (d * B) := by rw [← pow_mul, mul_comm]
  have hle : M.det.natAbs ≤ Nat.factorial d * 2 ^ (d * B) := by
    rw [Matrix.det_apply]
    calc (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natAbs
        ≤ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natAbs := hsum
      _ ≤ ∑ _σ : Equiv.Perm (Fin d), 2 ^ (d * B) := Finset.sum_le_sum (fun σ _ => hterm σ)
      _ = Fintype.card (Equiv.Perm (Fin d)) * 2 ^ (d * B) := by simp
      _ = Nat.factorial d * 2 ^ (d * B) := by rw [Fintype.card_perm, Fintype.card_fin]
  have hfac := nat_factorial_le_two_pow_sq d
  have hle2 : M.det.natAbs ≤ 2 ^ (d * d + d * B) := by
    calc M.det.natAbs ≤ 2 ^ (d * d) * 2 ^ (d * B) := le_trans hle (Nat.mul_le_mul_right _ hfac)
      _ = 2 ^ (d * d + d * B) := (pow_add 2 _ _).symm
  have hlt : 2 ^ (d * d + d * B) < 2 ^ (d * d + d * B + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  omega

lemma adjugate_natAbs_lt_of_entry_lt {d B : ℕ} (hB : 1 ≤ B) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ r c, (M r c).natAbs < 2 ^ B) (i j : Fin d) :
    (M.adjugate i j).natAbs < 2 ^ (d * d + d * B + 1) := by
  rw [Matrix.adjugate_apply]
  apply det_natAbs_lt_of_entry_lt
  intro r c
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · have : 1 < 2 ^ B := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hB; omega
      simpa using this
    · simp
  · simp only [Matrix.updateRow_ne hr]
    exact hM r c

lemma gaussianInt_mul_natAbs_lt {x y : GaussianInt} {Bx By : ℕ}
    (hx1 : x.re.natAbs < 2 ^ Bx) (hx2 : x.im.natAbs < 2 ^ Bx)
    (hy1 : y.re.natAbs < 2 ^ By) (hy2 : y.im.natAbs < 2 ^ By) :
    (x * y).re.natAbs < 2 ^ (Bx + By + 1) ∧ (x * y).im.natAbs < 2 ^ (Bx + By + 1) := by
  have h1 : (x.re * y.re).natAbs < 2 ^ (Bx + By) := by
    rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx1 hy1
  have h2 : (x.im * y.im).natAbs < 2 ^ (Bx + By) := by
    rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx2 hy2
  have h3 : (x.re * y.im).natAbs < 2 ^ (Bx + By) := by
    rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx1 hy2
  have h4 : (x.im * y.re).natAbs < 2 ^ (Bx + By) := by
    rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx2 hy1
  constructor
  · change (x.re * y.re - x.im * y.im).natAbs < _
    have := Int.natAbs_sub_le (x.re * y.re) (x.im * y.im)
    rw [pow_succ']; omega
  · change (x.re * y.im + x.im * y.re).natAbs < _
    have := Int.natAbs_add_le (x.re * y.im) (x.im * y.re)
    rw [pow_succ']; omega

lemma polytopeA_Bint_entry_bounds (inst : NormalizedConnInstance) (T : ContactTree inst)
    (z : Fin inst.n → GaussianInt)
    (hz : ∀ j, (z j).re.natAbs < 2 ^ BzOf inst ∧ (z j).im.natAbs < 2 ^ BzOf inst)
    (sides : ChoiceOfSides inst) :
    (∀ r k, (polytopeA inst T z sides r k).natAbs < 2 ^ BaOf inst) ∧
    (∀ r m, (polytopeBint inst T z sides r m).natAbs < 2 ^ BbOf inst) := by
  have hdiff_a : ∀ (g : GaussianInt) (i : Fin inst.n) (p₁ : GaussianInt) (j : Fin inst.n)
      (p₂ : GaussianInt) (cζ : ℤ) (k : Fin (2 * inst.n - 1)),
      g.re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) →
      g.im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) →
      cζ.natAbs ≤ 1 →
      ((diffDotRow inst z g i p₁ j p₂ cζ).a k).natAbs < 2 ^ BaOf inst := by
    intro g i p₁ j p₂ cζ k hgre hgim hcζ
    unfold diffDotRow; dsimp only
    set t0 : ℤ := if k.1 = 2 * inst.n - 2 then cζ else 0
    set t1 : ℤ := if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) then g.re else 0
    set t2 : ℤ := if i.1 ≠ 0 ∧ k.1 = 2 * (i.1 - 1) + 1 then g.im else 0
    set t3 : ℤ := if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) then g.re else 0
    set t4 : ℤ := if j.1 ≠ 0 ∧ k.1 = 2 * (j.1 - 1) + 1 then g.im else 0
    have h0 : t0.natAbs ≤ 1 := by dsimp [t0]; split_ifs <;> omega
    have h1 : t1.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := by
      dsimp [t1]; split_ifs; exact hgre; positivity
    have h2 : t2.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := by
      dsimp [t2]; split_ifs; exact hgim; positivity
    have h3 : t3.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := by
      dsimp [t3]; split_ifs; exact hgre; positivity
    have h4 : t4.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := by
      dsimp [t4]; split_ifs; exact hgim; positivity
    have htri : (t0 + t1 + t2 - t3 - t4).natAbs ≤
        t0.natAbs + t1.natAbs + t2.natAbs + t3.natAbs + t4.natAbs := by
      have a1 := Int.natAbs_sub_le (t0 + t1 + t2 - t3) t4
      have a2 := Int.natAbs_sub_le (t0 + t1 + t2) t3
      have a3 := Int.natAbs_add_le (t0 + t1) t2
      have a4 := Int.natAbs_add_le t0 t1
      omega
    have hpow : 5 * 2 ^ (BzOf inst + normConnBitSize inst + 3) ≤ 2 ^ BaOf inst := by
      calc 5 * 2 ^ (BzOf inst + normConnBitSize inst + 3)
          ≤ 2 ^ 3 * 2 ^ (BzOf inst + normConnBitSize inst + 3) := by omega
        _ = 2 ^ (BzOf inst + normConnBitSize inst + 6) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ BaOf inst := Nat.pow_le_pow_right (by norm_num) (by unfold BaOf; omega)
    have hge1 : 1 ≤ 2 ^ (BzOf inst + normConnBitSize inst + 3) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hdiff_b : ∀ (g : GaussianInt) (i : Fin inst.n) (p₁ : GaussianInt) (j : Fin inst.n)
      (p₂ : GaussianInt) (m : Fin inst.n),
      g.re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) →
      g.im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) →
      p₁.re.natAbs < 2 ^ normConnBitSize inst →
      p₁.im.natAbs < 2 ^ normConnBitSize inst →
      p₂.re.natAbs < 2 ^ normConnBitSize inst →
      p₂.im.natAbs < 2 ^ normConnBitSize inst →
      (diffDotBint inst z g i p₁ j p₂ m).natAbs < 2 ^ BbOf inst := by
    intro g i p₁ j p₂ m hgre hgim hp1r hp1i hp2r hp2i
    have hprod_bd : ∀ (q : Fin inst.n) (p : GaussianInt),
        p.re.natAbs < 2 ^ normConnBitSize inst → p.im.natAbs < 2 ^ normConnBitSize inst →
        ((g.conj * z q * p).re).natAbs < 2 ^ (2 * BzOf inst + 2 * normConnBitSize inst + 5) := by
      intro q p hpr hpi
      have hgcr : g.conj.re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := hgre
      have hgci : g.conj.im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := by
        simpa [GaussianInt.conj] using hgim
      have hm1 := gaussianInt_mul_natAbs_lt hgcr hgci (hz q).1 (hz q).2
      have hm2 := gaussianInt_mul_natAbs_lt hm1.1 hm1.2 hpr hpi
      refine lt_of_lt_of_le hm2.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    unfold diffDotBint
    have h1 : (if m = j then (g.conj * z j * p₂).re else 0).natAbs <
        2 ^ (2 * BzOf inst + 2 * normConnBitSize inst + 5) := by
      split_ifs; exact hprod_bd j p₂ hp2r hp2i; positivity
    have h2 : (if m = i then (g.conj * z i * p₁).re else 0).natAbs <
        2 ^ (2 * BzOf inst + 2 * normConnBitSize inst + 5) := by
      split_ifs; exact hprod_bd i p₁ hp1r hp1i; positivity
    have htri := Int.natAbs_sub_le (if m = j then (g.conj * z j * p₂).re else 0)
      (if m = i then (g.conj * z i * p₁).re else 0)
    have hpow : 2 * 2 ^ (2 * BzOf inst + 2 * normConnBitSize inst + 5) ≤ 2 ^ BbOf inst := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by unfold BbOf; omega)
    omega
  have hg_bd : ∀ (i : Fin inst.n) (v : GaussianInt),
      v.re.natAbs < 2 ^ (normConnBitSize inst + 1) →
      v.im.natAbs < 2 ^ (normConnBitSize inst + 1) →
      ((z i * v).re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) ∧
       (z i * v).im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3)) ∧
      ((GaussianInt.I * z i * v).re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) ∧
       (GaussianInt.I * z i * v).im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3)) ∧
      ((-GaussianInt.I * z i * v).re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) ∧
       (-GaussianInt.I * z i * v).im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3)) := by
    intro i v hvr hvi
    have hm := gaussianInt_mul_natAbs_lt (hz i).1 (hz i).2 hvr hvi
    have hle : 2 ^ (BzOf inst + (normConnBitSize inst + 1) + 1) ≤
        2 ^ (BzOf inst + normConnBitSize inst + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hzv1 : (z i * v).re.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := lt_of_lt_of_le hm.1 hle
    have hzv2 : (z i * v).im.natAbs < 2 ^ (BzOf inst + normConnBitSize inst + 3) := lt_of_lt_of_le hm.2 hle
    have hIz : GaussianInt.I * z i * v = ⟨-(z i * v).im, (z i * v).re⟩ := by
      ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
    have hmIz : -GaussianInt.I * z i * v = ⟨(z i * v).im, -(z i * v).re⟩ := by
      ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
    refine ⟨⟨hzv1, hzv2⟩, ?_, ?_⟩
    · rw [hIz]; exact ⟨by dsimp only; rw [Int.natAbs_neg]; exact hzv2, hzv1⟩
    · rw [hmIz]; exact ⟨hzv2, by dsimp only; rw [Int.natAbs_neg]; exact hzv1⟩
  constructor
  · intro r k
    have hmem : (polytopeRows inst T z sides).get ⟨r.1, by rw [polytopeRows_length]; exact r.2⟩ ∈
        polytopeRows inst T z sides := List.get_mem _ _
    change (((polytopeRows inst T z sides).get ⟨r.1, by rw [polytopeRows_length]; exact r.2⟩).a k).natAbs < _
    generalize hrow : (polytopeRows inst T z sides).get ⟨r.1, by rw [polytopeRows_length]; exact r.2⟩ = row at hmem ⊢
    unfold polytopeRows at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hmem | hmem) | rfl | rfl
    · rw [List.mem_flatMap] at hmem; rcases hmem with ⟨idx, _, hmem⟩
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      have heP := edge_vec_lt inst (T.parent j) (List.get_mem _ (T.parentEdge j))
      have hg := hg_bd (T.parent j) (T.psiEdge j).vec heP.1 heP.2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hdiff_a _ _ _ _ _ 0 k hg.2.1.1 hg.2.1.2 (by norm_num)
      · exact hdiff_a _ _ _ _ _ 0 k hg.2.1.1 hg.2.1.2 (by norm_num)
      · exact hdiff_a _ _ _ _ _ (-1) k hg.1.1 hg.1.2 (by norm_num)
      · exact hdiff_a _ _ _ _ _ (-1) k hg.1.1 hg.1.2 (by norm_num)
    · rw [List.mem_flatMap] at hmem; rcases hmem with ⟨pIdx, _, hmem⟩
      split_ifs at hmem
      · rw [List.mem_map] at hmem; rcases hmem with ⟨q, _, rfl⟩
        have hsv := triangle_sideVec_lt inst (inst.triPairs.get pIdx).i
          (List.get_mem _ (inst.triPairs.get pIdx).ti) (sides pIdx).2
        have hg := hg_bd (inst.triPairs.get pIdx).i _ hsv.1 hsv.2
        exact hdiff_a _ _ _ _ _ 0 k hg.2.2.1 hg.2.2.2 (by norm_num)
      · rw [List.mem_map] at hmem; rcases hmem with ⟨q, _, rfl⟩
        have hsv := triangle_sideVec_lt inst (inst.triPairs.get pIdx).j
          (List.get_mem _ (inst.triPairs.get pIdx).tj) (sides pIdx).2
        have hg := hg_bd (inst.triPairs.get pIdx).j _ hsv.1 hsv.2
        exact hdiff_a _ _ _ _ _ 0 k hg.2.2.1 hg.2.2.2 (by norm_num)
    · simp only [marginLowRow]; split_ifs <;>
        exact lt_of_lt_of_le (by norm_num : _ < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by unfold BaOf; omega))
    · simp only [marginHighRow]; split_ifs <;>
        exact lt_of_lt_of_le (by norm_num : _ < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by unfold BaOf; omega))
  · intro r m
    have hmem : (polytopeBintRows inst T z sides).get ⟨r.1, by rw [polytopeBintRows_length]; exact r.2⟩ ∈
        polytopeBintRows inst T z sides := List.get_mem _ _
    change ((polytopeBintRows inst T z sides).get ⟨r.1, by rw [polytopeBintRows_length]; exact r.2⟩ m).natAbs < _
    generalize hrow : (polytopeBintRows inst T z sides).get ⟨r.1, by rw [polytopeBintRows_length]; exact r.2⟩ = row at hmem ⊢
    unfold polytopeBintRows at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hmem | hmem) | rfl | rfl
    · rw [List.mem_flatMap] at hmem; rcases hmem with ⟨idx, _, hmem⟩
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      have heP_v := edge_vec_lt inst (T.parent j) (List.get_mem _ (T.parentEdge j))
      have heP_c := edge_coords_lt inst (T.parent j) (List.get_mem _ (T.parentEdge j))
      have heC_c := edge_coords_lt inst j (List.get_mem _ (T.childEdge j))
      have hg := hg_bd (T.parent j) (T.psiEdge j).vec heP_v.1 heP_v.2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hdiff_b _ _ _ _ _ m hg.2.1.1 hg.2.1.2 heP_c.1 heP_c.2.1 heC_c.1 heC_c.2.1
      · exact hdiff_b _ _ _ _ _ m hg.2.1.1 hg.2.1.2 heC_c.1 heC_c.2.1 heP_c.1 heP_c.2.1
      · exact hdiff_b _ _ _ _ _ m hg.1.1 hg.1.2 heC_c.1 heC_c.2.1 heP_c.1 heP_c.2.1
      · exact hdiff_b _ _ _ _ _ m hg.1.1 hg.1.2 heP_c.2.2.1 heP_c.2.2.2 heC_c.2.2.1 heC_c.2.2.2
    · rw [List.mem_flatMap] at hmem; rcases hmem with ⟨pIdx, _, hmem⟩
      split_ifs at hmem
      · rw [List.mem_map] at hmem; rcases hmem with ⟨q, _, rfl⟩
        have hsv := triangle_sideVec_lt inst (inst.triPairs.get pIdx).i
          (List.get_mem _ (inst.triPairs.get pIdx).ti) (sides pIdx).2
        have hg := hg_bd (inst.triPairs.get pIdx).i _ hsv.1 hsv.2
        have hti := triangle_coords_lt inst (inst.triPairs.get pIdx).i
          (List.get_mem _ (inst.triPairs.get pIdx).ti) (sides pIdx).2
        have htj := triangle_coords_lt inst (inst.triPairs.get pIdx).j
          (List.get_mem _ (inst.triPairs.get pIdx).tj) q
        exact hdiff_b _ _ _ _ _ m hg.2.2.1 hg.2.2.2 htj.1 htj.2 hti.1 hti.2
      · rw [List.mem_map] at hmem; rcases hmem with ⟨q, _, rfl⟩
        have hsv := triangle_sideVec_lt inst (inst.triPairs.get pIdx).j
          (List.get_mem _ (inst.triPairs.get pIdx).tj) (sides pIdx).2
        have hg := hg_bd (inst.triPairs.get pIdx).j _ hsv.1 hsv.2
        have hti := triangle_coords_lt inst (inst.triPairs.get pIdx).i
          (List.get_mem _ (inst.triPairs.get pIdx).ti) q
        have htj := triangle_coords_lt inst (inst.triPairs.get pIdx).j
          (List.get_mem _ (inst.triPairs.get pIdx).tj) (sides pIdx).2
        exact hdiff_b _ _ _ _ _ m hg.2.2.1 hg.2.2.2 hti.1 hti.2 htj.1 htj.2
    · simp
    · dsimp only; split_ifs <;>
        exact lt_of_lt_of_le (by norm_num : _ < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by unfold BbOf; omega))

/-! ## Section 5: Witness Layout, Pure Decoders, and Row Specifications -/

namespace PolyWit

/-- Witness bit-width helpers for a normalized instance. -/
def wN (inst : NormalizedConnInstance) : ℕ := natBitLen inst.n
def wM (inst : NormalizedConnInstance) : ℕ := natBitLen inst.numEdges
def wK (inst : NormalizedConnInstance) : ℕ := natBitLen (polytopeNumRows inst)
def dDim (inst : NormalizedConnInstance) : ℕ := 2 * inst.n - 1
def KRows (inst : NormalizedConnInstance) : ℕ := polytopeNumRows inst
def PCount (inst : NormalizedConnInstance) : ℕ := inst.triPairs.length

lemma dDim_pos (inst : NormalizedConnInstance) : 1 ≤ dDim inst := by
  unfold dDim; have := inst.hn; omega

lemma WOf_ge_two (inst : NormalizedConnInstance) : 2 ≤ WOf inst := by
  unfold WOf; omega

/-- Bit offsets of each witness block. -/
def offParent (_ : NormalizedConnInstance) : ℕ := 0
def offDepth (inst : NormalizedConnInstance) : ℕ := inst.n * wN inst
def offPEdge (inst : NormalizedConnInstance) : ℕ := offDepth inst + inst.n * wN inst
def offCEdge (inst : NormalizedConnInstance) : ℕ := offPEdge inst + inst.n * wM inst
def offZRe (inst : NormalizedConnInstance) : ℕ := offCEdge inst + inst.n * wM inst
def offZIm (inst : NormalizedConnInstance) : ℕ := offZRe inst + inst.n * (BzOf inst + 1)
def offKappa (inst : NormalizedConnInstance) : ℕ := offZIm inst + inst.n * (BzOf inst + 1)
def offAlpha (inst : NormalizedConnInstance) : ℕ := offKappa inst + inst.n * BzOf inst
def offOwner (inst : NormalizedConnInstance) : ℕ := offAlpha inst + inst.n * inst.numEdges
def offSide (inst : NormalizedConnInstance) : ℕ := offOwner inst + PCount inst
def offRows (inst : NormalizedConnInstance) : ℕ := offSide inst + PCount inst * 2
def offDelta (inst : NormalizedConnInstance) : ℕ := offRows inst + dDim inst * wK inst
def offX (inst : NormalizedConnInstance) : ℕ := offDelta inst + (BxOf inst + 1)
def witnessLen (inst : NormalizedConnInstance) : ℕ :=
  offX inst + dDim inst * dDim inst * (BxOf inst + 1)

lemma fin_mul_add_lt {a b : ℕ} (i : Fin a) (j : Fin b) : i.1 * b + j.1 < a * b := by
  have h1 : i.1 * b + j.1 < (i.1 + 1) * b := by rw [Nat.add_one_mul]; omega
  have h2 : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.2
  omega

lemma fin_mul_add_le {a b : ℕ} (i : Fin a) : i.1 * b + b ≤ a * b := by
  have h1 : i.1 * b + b = (i.1 + 1) * b := (Nat.add_one_mul i.1 b).symm
  rw [h1]
  exact Nat.mul_le_mul_right b i.2

/-- Extract a contiguous slice of `width` bits from `w` starting at `off`. -/
def slice {N : ℕ} (w : Fin N → Bool) (off width : ℕ) (h : off + width ≤ N) : Fin width → Bool :=
  fun i => w ⟨off + i.1, by omega⟩

/-- Witness wire indices for a slice (each `< witnessLen inst`). -/
def sliceWires (off width : ℕ) : Fin width → ℕ :=
  fun i => off + i.1

/-- Pure decoders on `w : Fin (witnessLen inst) → Bool`. -/
def decParent (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℕ :=
  CircuitBuilder.natVal (slice w (offParent inst + j.1 * wN inst) (wN inst) (by
    have := fin_mul_add_le (b := wN inst) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth offParent
    omega))

def decDepth (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℕ :=
  CircuitBuilder.natVal (slice w (offDepth inst + j.1 * wN inst) (wN inst) (by
    have := fin_mul_add_le (b := wN inst) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth
    omega))

def decPEdge (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℕ :=
  CircuitBuilder.natVal (slice w (offPEdge inst + j.1 * wM inst) (wM inst) (by
    have := fin_mul_add_le (b := wM inst) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge
    omega))

def decCEdge (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℕ :=
  CircuitBuilder.natVal (slice w (offCEdge inst + j.1 * wM inst) (wM inst) (by
    have := fin_mul_add_le (b := wM inst) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge
    omega))

def decZRe (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℤ :=
  twosComplement (slice w (offZRe inst + j.1 * (BzOf inst + 1)) (BzOf inst + 1) (by
    have := fin_mul_add_le (b := BzOf inst + 1) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe
    omega))

def decZIm (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℤ :=
  twosComplement (slice w (offZIm inst + j.1 * (BzOf inst + 1)) (BzOf inst + 1) (by
    have := fin_mul_add_le (b := BzOf inst + 1) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm
    omega))

def decZ (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : GaussianInt :=
  ⟨decZRe inst w j, decZIm inst w j⟩

def decKappa (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : ℕ :=
  CircuitBuilder.natVal (slice w (offKappa inst + j.1 * BzOf inst) (BzOf inst) (by
    have := fin_mul_add_le (b := BzOf inst) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa
    omega))

def decAlpha (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (j : Fin inst.n) (e : Fin inst.numEdges) : Bool :=
  w ⟨offAlpha inst + j.1 * inst.numEdges + e.1, by
    have := fin_mul_add_lt j e
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha
    omega⟩

def decOwner (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (p : Fin (PCount inst)) : Bool :=
  w ⟨offOwner inst + p.1, by
    have := p.2
    unfold witnessLen offX offDelta offRows offSide offOwner
    omega⟩

def decSide (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (p : Fin (PCount inst)) : ℕ :=
  CircuitBuilder.natVal (slice w (offSide inst + p.1 * 2) 2 (by
    have := fin_mul_add_le (b := 2) p
    unfold witnessLen offX offDelta offRows offSide
    omega))

def decRow (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (r : Fin (dDim inst)) : ℕ :=
  CircuitBuilder.natVal (slice w (offRows inst + r.1 * wK inst) (wK inst) (by
    have := fin_mul_add_le (b := wK inst) r
    unfold witnessLen offX offDelta offRows
    omega))

def decDelta (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : ℤ :=
  twosComplement (slice w (offDelta inst) (BxOf inst + 1) (by
    unfold witnessLen offX offDelta
    omega))

def decX (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (r c : Fin (dDim inst)) : ℤ :=
  twosComplement (slice w (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1)) (BxOf inst + 1) (by
    have hrc : r.1 * dDim inst + c.1 < dDim inst * dDim inst := fin_mul_add_lt r c
    have hle : (r.1 * dDim inst + c.1) * (BxOf inst + 1) + (BxOf inst + 1) ≤
        dDim inst * dDim inst * (BxOf inst + 1) :=
      fin_mul_add_le (a := dDim inst * dDim inst) (b := BxOf inst + 1) ⟨r.1 * dDim inst + c.1, hrc⟩
    unfold witnessLen
    omega))

/-- Safe `Fin` decoders matching `sSelectVec`/`sSelectWire`. -/
def decParentFin (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : Fin inst.n :=
  if h : decParent inst w j < inst.n then ⟨decParent inst w j, h⟩ else ⟨0, inst.hn⟩

def decPEdgeFin (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : Fin inst.numEdges :=
  if h : decPEdge inst w j < inst.numEdges then ⟨decPEdge inst w j, h⟩ else ⟨0, inst.numEdges_pos⟩

def decCEdgeFin (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) : Fin inst.numEdges :=
  if h : decCEdge inst w j < inst.numEdges then ⟨decCEdge inst w j, h⟩ else ⟨0, inst.numEdges_pos⟩

def decSideFin (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (p : Fin (PCount inst)) : Fin 3 :=
  if h : decSide inst w p < 3 then ⟨decSide inst w p, h⟩ else 0

def decRowFin (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (r : Fin (dDim inst)) : Fin (KRows inst) :=
  if h : decRow inst w r < KRows inst then ⟨decRow inst w r, h⟩ else ⟨0, polytopeNumRows_pos inst⟩

/-- Automatic bounds on decoded witness integers from their bit-widths. -/
lemma decZ_bounds (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) :
    -((2 : ℤ) ^ BzOf inst) ≤ (decZ inst w j).re ∧ (decZ inst w j).re < (2 : ℤ) ^ BzOf inst ∧
    -((2 : ℤ) ^ BzOf inst) ≤ (decZ inst w j).im ∧ (decZ inst w j).im < (2 : ℤ) ^ BzOf inst := by
  have h1 := twosComplement_bounds (W := BzOf inst + 1) (by omega)
    (slice w (offZRe inst + j.1 * (BzOf inst + 1)) (BzOf inst + 1) (by
      have := fin_mul_add_le (b := BzOf inst + 1) j
      unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe; omega))
  have h2 := twosComplement_bounds (W := BzOf inst + 1) (by omega)
    (slice w (offZIm inst + j.1 * (BzOf inst + 1)) (BzOf inst + 1) (by
      have := fin_mul_add_le (b := BzOf inst + 1) j
      unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm; omega))
  simpa [decZ, decZRe, decZIm] using ⟨h1.1, h1.2, h2.1, h2.2⟩

lemma decParent_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) :
    decParent inst w j < 2 ^ wN inst := CircuitBuilder.natVal_lt _

lemma decDepth_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) :
    decDepth inst w j < 2 ^ wN inst := CircuitBuilder.natVal_lt _

lemma decPEdge_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) :
    decPEdge inst w j < 2 ^ wM inst := CircuitBuilder.natVal_lt _

lemma decCEdge_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) :
    decCEdge inst w j < 2 ^ wM inst := CircuitBuilder.natVal_lt _

lemma decSide_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (p : Fin (PCount inst)) :
    decSide inst w p < 2 ^ 2 := CircuitBuilder.natVal_lt _

lemma decRow_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (r : Fin (dDim inst)) :
    decRow inst w r < 2 ^ wK inst := CircuitBuilder.natVal_lt _

lemma decKappa_lt (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) (j : Fin inst.n) :
    decKappa inst w j < 2 ^ BzOf inst :=
  CircuitBuilder.natVal_lt _

lemma decDelta_bounds (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) :
    -((2 : ℤ) ^ BxOf inst) ≤ decDelta inst w ∧ decDelta inst w < (2 : ℤ) ^ BxOf inst := by
  unfold decDelta
  simpa using twosComplement_bounds (W := BxOf inst + 1) (by omega) _

lemma decX_bounds (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (r c : Fin (dDim inst)) :
    -((2 : ℤ) ^ BxOf inst) ≤ decX inst w r c ∧ decX inst w r c < (2 : ℤ) ^ BxOf inst := by
  unfold decX
  simpa using twosComplement_bounds (W := BxOf inst + 1) (by omega) _

/-- Exact row specifications `specA` and `specBint` for any witness `w`. -/
def specRowData (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) : (Fin (dDim inst) → ℤ) × (Fin inst.n → ℤ) :=
  let z := decZ inst w
  if h1 : ℓ.1 < 4 * (inst.n - 1) then
    let j : Fin inst.n := ⟨ℓ.1 / 4 + 1, by omega⟩
    let sub := ℓ.1 % 4
    let i := decParentFin inst w j
    let eP := inst.allEdges.get (decPEdgeFin inst w j)
    let eC := inst.allEdges.get (decCEdgeFin inst w j)
    let gPar := z i * eP.vec
    let gPerp := GaussianInt.I * z i * eP.vec
    match sub with
    | 0 => ((diffDotRow inst z gPerp i eP.a j eC.a 0).a, diffDotBint inst z gPerp i eP.a j eC.a)
    | 1 => ((diffDotRow inst z gPerp j eC.a i eP.a 0).a, diffDotBint inst z gPerp j eC.a i eP.a)
    | 2 => ((diffDotRow inst z gPar j eC.a i eP.a (-1)).a, diffDotBint inst z gPar j eC.a i eP.a)
    | _ => ((diffDotRow inst z gPar i eP.b j eC.b (-1)).a, diffDotBint inst z gPar i eP.b j eC.b)
  else if h2 : ℓ.1 < 4 * (inst.n - 1) + 3 * PCount inst then
    let rem := ℓ.1 - 4 * (inst.n - 1)
    let pIdx : Fin (PCount inst) := ⟨rem / 3, by omega⟩
    let q : Fin 3 := ⟨rem % 3, Nat.mod_lt _ (by norm_num)⟩
    let tp := inst.triPairs.get pIdx
    let Δi := (inst.pieces tp.i).triangles.get tp.ti
    let Δj := (inst.pieces tp.j).triangles.get tp.tj
    let owner := decOwner inst w pIdx
    let sideIdx := decSideFin inst w pIdx
    if !owner then
      let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
      ((diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0).a,
       diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx))
    else
      let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
      ((diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).a,
       diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx))
  else if ℓ.1 = 4 * (inst.n - 1) + 3 * PCount inst then
    ((marginLowRow inst).a, fun _ => 0)
  else
    ((marginHighRow inst).a, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0)

def specA (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) :
    Matrix (Fin (KRows inst)) (Fin (dDim inst)) ℤ :=
  fun ℓ k => (specRowData inst w ℓ).1 k

def specBint (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) :
    Matrix (Fin (KRows inst)) (Fin inst.n) ℤ :=
  fun ℓ m => (specRowData inst w ℓ).2 m

/-- Helper: indexing into a flatMap of fixed-length `c` lists over `List.finRange m`. -/
lemma list_getElem?_flatMap_const_len {α : Type*} (m c : ℕ) (hc : 0 < c) (f : Fin m → List α)
    (hlen : ∀ i, (f i).length = c) (k : ℕ) (hk : k < m * c) :
    ((List.finRange m).flatMap f)[k]? =
      some ((f ⟨k / c, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)⟩)[k % c]'(by
        rw [hlen]; exact Nat.mod_lt k hc)) := by
  have hidx : (∑ t : Fin m, if t.1 < k / c then (f t).length else 0) + k % c = k := by
    have hsum : (∑ t : Fin m, if t.1 < k / c then (f t).length else 0) = (k / c) * c := by
      simp_rw [hlen]
      have hdiv : k / c < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
      have hfilt : (∑ t : Fin m, if t.1 < k / c then c else 0) =
          (Finset.univ.filter fun t : Fin m => t.1 < k / c).card * c := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hfilt]
      congr 1
      have hbij : (Finset.univ.filter fun t : Fin m => t.1 < k / c).card =
          (Finset.univ : Finset (Fin (k / c))).card := by
        refine Finset.card_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (k / c) => x.1) h)
        · intro b _
          exact ⟨⟨b.1, lt_trans b.2 hdiv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
      rw [hbij, Finset.card_fin]
    rw [hsum, mul_comm]
    exact Nat.div_add_mod k c
  have h := list_getElem?_flatMap_finRange m f
    ⟨k / c, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)⟩ (k % c)
    (by rw [hlen]; exact Nat.mod_lt k hc)
  simpa [hidx] using h

/-- When `w` decodes to `(T, z, sides)`, `specA` and `specBint` coincide with `polytopeA` and `polytopeBint`. -/
lemma specA_specBint_eq_polytope (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (T : ContactTree inst) (sides : ChoiceOfSides inst)
    (hp : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ → decParentFin inst w j = T.parent j)
    (hpe : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      inst.allEdges.get (decPEdgeFin inst w j) = T.psiEdge j)
    (hce : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      inst.allEdges.get (decCEdgeFin inst w j) = T.chiEdge j)
    (hown : ∀ p : Fin (PCount inst), decOwner inst w p = (sides p).1)
    (hsid : ∀ p : Fin (PCount inst), decSideFin inst w p = (sides p).2) :
    specA inst w = polytopeA inst T (decZ inst w) sides ∧
    specBint inst w = polytopeBint inst T (decZ inst w) sides := by
  let z := decZ inst w
  let cRowsA := (List.finRange (inst.n - 1)).flatMap fun idx =>
    let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
    let i := T.parent j; let eP := T.psiEdge j; let eC := T.chiEdge j
    let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
    [ diffDotRow inst z gPerp i eP.a j eC.a 0,
      diffDotRow inst z gPerp j eC.a i eP.a 0,
      diffDotRow inst z gPar j eC.a i eP.a (-1),
      diffDotRow inst z gPar i eP.b j eC.b (-1) ]
  let sRowsA := (List.finRange (PCount inst)).flatMap fun pIdx =>
    let tp := inst.triPairs.get pIdx
    let Δi := (inst.pieces tp.i).triangles.get tp.ti
    let Δj := (inst.pieces tp.j).triangles.get tp.tj
    let (owner, sideIdx) := sides pIdx
    if !owner then
      let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
      (List.finRange 3).map fun q => diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
    else
      let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
      (List.finRange 3).map fun q => diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0
  have hcLenA : cRowsA.length = 4 * (inst.n - 1) := by
    dsimp only [cRowsA]; rw [List.length_flatMap]; simp [List.map_const', mul_comm]
  have hsLenA : sRowsA.length = 3 * PCount inst := by
    dsimp only [sRowsA]; rw [List.length_flatMap]
    have hm : ∀ pIdx : Fin (PCount inst),
        (let tp := inst.triPairs.get pIdx
         let Δi := (inst.pieces tp.i).triangles.get tp.ti
         let Δj := (inst.pieces tp.j).triangles.get tp.tj
         let (owner, sideIdx) := sides pIdx
         if !owner then
           let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
           (List.finRange 3).map fun q => diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
         else
           let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
           (List.finRange 3).map fun q => diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length = 3 := by
      intro pIdx; dsimp only; split_ifs <;> simp
    simp only [hm, List.map_const', List.sum_replicate, smul_eq_mul]
    exact (congrArg (· * 3) (List.length_finRange)).trans (mul_comm _ _)
  let cRowsB := (List.finRange (inst.n - 1)).flatMap fun idx =>
    let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
    let i := T.parent j; let eP := T.psiEdge j; let eC := T.chiEdge j
    let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
    [ diffDotBint inst z gPerp i eP.a j eC.a,
      diffDotBint inst z gPerp j eC.a i eP.a,
      diffDotBint inst z gPar j eC.a i eP.a,
      diffDotBint inst z gPar i eP.b j eC.b ]
  let sRowsB := (List.finRange (PCount inst)).flatMap fun pIdx =>
    let tp := inst.triPairs.get pIdx
    let Δi := (inst.pieces tp.i).triangles.get tp.ti
    let Δj := (inst.pieces tp.j).triangles.get tp.tj
    let (owner, sideIdx) := sides pIdx
    if !owner then
      let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
      (List.finRange 3).map fun q => diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx)
    else
      let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
      (List.finRange 3).map fun q => diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx)
  have hcLenB : cRowsB.length = 4 * (inst.n - 1) := by
    dsimp only [cRowsB]; rw [List.length_flatMap]; simp [List.map_const', mul_comm]
  have hsLenB : sRowsB.length = 3 * PCount inst := by
    dsimp only [sRowsB]; rw [List.length_flatMap]
    have hm : ∀ pIdx : Fin (PCount inst),
        (let tp := inst.triPairs.get pIdx
         let Δi := (inst.pieces tp.i).triangles.get tp.ti
         let Δj := (inst.pieces tp.j).triangles.get tp.tj
         let (owner, sideIdx) := sides pIdx
         if !owner then
           let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
           (List.finRange 3).map fun q => diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx)
         else
           let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
           (List.finRange 3).map fun q => diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx)).length = 3 := by
      intro pIdx; dsimp only; split_ifs <;> simp
    simp only [hm, List.map_const', List.sum_replicate, smul_eq_mul]
    exact (congrArg (· * 3) (List.length_finRange)).trans (mul_comm _ _)
  have hrow_eq : ∀ ℓ : Fin (KRows inst),
      (specRowData inst w ℓ).1 =
        ((polytopeRows inst T z sides).get ⟨ℓ.1, by rw [polytopeRows_length]; exact ℓ.2⟩).a ∧
      (specRowData inst w ℓ).2 =
        (polytopeBintRows inst T z sides).get ⟨ℓ.1, by rw [polytopeBintRows_length]; exact ℓ.2⟩ := by
    intro ℓ
    have hgetA : (polytopeRows inst T z sides)[ℓ.1]? =
        some ((polytopeRows inst T z sides).get ⟨ℓ.1, by rw [polytopeRows_length]; exact ℓ.2⟩) := by
      rw [List.get_eq_getElem, List.getElem?_eq_getElem]
    have hgetB : (polytopeBintRows inst T z sides)[ℓ.1]? =
        some ((polytopeBintRows inst T z sides).get ⟨ℓ.1, by rw [polytopeBintRows_length]; exact ℓ.2⟩) := by
      rw [List.get_eq_getElem, List.getElem?_eq_getElem]
    unfold specRowData
    split_ifs with h1 h2 h3
    · -- Contact row
      have hjne : (⟨ℓ.1 / 4 + 1, by omega⟩ : Fin inst.n) ≠ ⟨0, inst.hn⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hqA : (polytopeRows inst T z sides)[ℓ.1]? = cRowsA[ℓ.1]? := by
        change (cRowsA ++ sRowsA ++ [marginLowRow inst, marginHighRow inst])[ℓ.1]? = _
        rw [List.getElem?_append_left (by rw [List.length_append, hcLenA]; omega),
            List.getElem?_append_left (by rw [hcLenA]; omega)]
      have hqB : (polytopeBintRows inst T z sides)[ℓ.1]? = cRowsB[ℓ.1]? := by
        change (cRowsB ++ sRowsB ++ [fun _ => 0, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0])[ℓ.1]? = _
        rw [List.getElem?_append_left (by rw [List.length_append, hcLenB]; omega),
            List.getElem?_append_left (by rw [hcLenB]; omega)]
      have hfA := list_getElem?_flatMap_const_len (inst.n - 1) 4 (by norm_num)
        (fun idx =>
          let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
          let i := T.parent j; let eP := T.psiEdge j; let eC := T.chiEdge j
          let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
          [ diffDotRow inst z gPerp i eP.a j eC.a 0,
            diffDotRow inst z gPerp j eC.a i eP.a 0,
            diffDotRow inst z gPar j eC.a i eP.a (-1),
            diffDotRow inst z gPar i eP.b j eC.b (-1) ])
        (fun _ => rfl) ℓ.1 (by omega)
      have hfB := list_getElem?_flatMap_const_len (inst.n - 1) 4 (by norm_num)
        (fun idx =>
          let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
          let i := T.parent j; let eP := T.psiEdge j; let eC := T.chiEdge j
          let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
          [ diffDotBint inst z gPerp i eP.a j eC.a,
            diffDotBint inst z gPerp j eC.a i eP.a,
            diffDotBint inst z gPar j eC.a i eP.a,
            diffDotBint inst z gPar i eP.b j eC.b ])
        (fun _ => rfl) ℓ.1 (by omega)
      rw [hqA] at hgetA; rw [hqB] at hgetB
      have heqA := Option.some.inj (hfA.symm.trans hgetA)
      have heqB := Option.some.inj (hfB.symm.trans hgetB)
      rw [← heqA, ← heqB]
      have hcases : ℓ.1 % 4 = 0 ∨ ℓ.1 % 4 = 1 ∨ ℓ.1 % 4 = 2 ∨ ℓ.1 % 4 = 3 := by omega
      have hp' := hp ⟨ℓ.1 / 4 + 1, by omega⟩ hjne
      have hpe' := hpe ⟨ℓ.1 / 4 + 1, by omega⟩ hjne
      have hce' := hce ⟨ℓ.1 / 4 + 1, by omega⟩ hjne
      rw [List.get_eq_getElem] at hpe' hce'
      rcases hcases with hm | hm | hm | hm <;> simp [hm, hp', hpe', hce', z]
    · -- Separation row
      have hrem_lt : ℓ.1 - 4 * (inst.n - 1) < PCount inst * 3 := by omega
      have hqA : (polytopeRows inst T z sides)[ℓ.1]? = sRowsA[ℓ.1 - 4 * (inst.n - 1)]? := by
        change (cRowsA ++ sRowsA ++ [marginLowRow inst, marginHighRow inst])[ℓ.1]? = _
        rw [List.getElem?_append_left (by rw [List.length_append, hcLenA, hsLenA]; omega),
            List.getElem?_append_right (by rw [hcLenA]; omega), hcLenA]
      have hqB : (polytopeBintRows inst T z sides)[ℓ.1]? = sRowsB[ℓ.1 - 4 * (inst.n - 1)]? := by
        change (cRowsB ++ sRowsB ++ [fun _ => 0, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0])[ℓ.1]? = _
        rw [List.getElem?_append_left (by rw [List.length_append, hcLenB, hsLenB]; omega),
            List.getElem?_append_right (by rw [hcLenB]; omega), hcLenB]
      have hfA := list_getElem?_flatMap_const_len (PCount inst) 3 (by norm_num)
        (fun pIdx =>
          let tp := inst.triPairs.get pIdx
          let Δi := (inst.pieces tp.i).triangles.get tp.ti
          let Δj := (inst.pieces tp.j).triangles.get tp.tj
          let (owner, sideIdx) := sides pIdx
          if !owner then
            let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
            (List.finRange 3).map fun q => diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
          else
            let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
            (List.finRange 3).map fun q => diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0)
        (fun pIdx => by dsimp only; split_ifs <;> simp) (ℓ.1 - 4 * (inst.n - 1)) hrem_lt
      have hfB := list_getElem?_flatMap_const_len (PCount inst) 3 (by norm_num)
        (fun pIdx =>
          let tp := inst.triPairs.get pIdx
          let Δi := (inst.pieces tp.i).triangles.get tp.ti
          let Δj := (inst.pieces tp.j).triangles.get tp.tj
          let (owner, sideIdx) := sides pIdx
          if !owner then
            let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
            (List.finRange 3).map fun q => diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx)
          else
            let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
            (List.finRange 3).map fun q => diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx))
        (fun pIdx => by dsimp only; split_ifs <;> simp) (ℓ.1 - 4 * (inst.n - 1)) hrem_lt
      rw [hqA] at hgetA; rw [hqB] at hgetB
      have heqA := Option.some.inj (hfA.symm.trans hgetA)
      have heqB := Option.some.inj (hfB.symm.trans hgetB)
      rw [← heqA, ← heqB]
      have ho := hown ⟨(ℓ.1 - 4 * (inst.n - 1)) / 3, by omega⟩
      have hs := hsid ⟨(ℓ.1 - 4 * (inst.n - 1)) / 3, by omega⟩
      dsimp only
      rw [ho, hs]
      split_ifs <;> simp [List.getElem_map, List.getElem_finRange, z]
    · -- marginLowRow
      have hqA : (polytopeRows inst T z sides)[ℓ.1]? = some (marginLowRow inst) := by
        change (cRowsA ++ sRowsA ++ [marginLowRow inst, marginHighRow inst])[ℓ.1]? = _
        rw [List.getElem?_append_right (by rw [List.length_append, hcLenA, hsLenA]; omega)]
        have hsub : ℓ.1 - (cRowsA ++ sRowsA).length = 0 := by rw [List.length_append, hcLenA, hsLenA]; omega
        rw [hsub]; rfl
      have hqB : (polytopeBintRows inst T z sides)[ℓ.1]? = some (fun _ => 0) := by
        change (cRowsB ++ sRowsB ++ [fun _ => 0, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0])[ℓ.1]? = _
        rw [List.getElem?_append_right (by rw [List.length_append, hcLenB, hsLenB]; omega)]
        have hsub : ℓ.1 - (cRowsB ++ sRowsB).length = 0 := by rw [List.length_append, hcLenB, hsLenB]; omega
        rw [hsub]; rfl
      rw [hqA] at hgetA; rw [hqB] at hgetB
      exact ⟨by rw [← Option.some.inj hgetA], by rw [← Option.some.inj hgetB]⟩
    · -- marginHighRow
      have hℓ_eq : ℓ.1 = 4 * (inst.n - 1) + 3 * PCount inst + 1 := by
        have hlt := ℓ.2; unfold KRows polytopeNumRows at hlt; unfold PCount at h2 h3 ⊢; omega
      have hqA : (polytopeRows inst T z sides)[ℓ.1]? = some (marginHighRow inst) := by
        change (cRowsA ++ sRowsA ++ [marginLowRow inst, marginHighRow inst])[ℓ.1]? = _
        rw [List.getElem?_append_right (by rw [List.length_append, hcLenA, hsLenA]; omega)]
        have hsub : ℓ.1 - (cRowsA ++ sRowsA).length = 1 := by rw [List.length_append, hcLenA, hsLenA]; omega
        rw [hsub]; rfl
      have hqB : (polytopeBintRows inst T z sides)[ℓ.1]? = some (fun m => if m = ⟨0, inst.hn⟩ then -1 else 0) := by
        change (cRowsB ++ sRowsB ++ [fun _ => 0, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0])[ℓ.1]? = _
        rw [List.getElem?_append_right (by rw [List.length_append, hcLenB, hsLenB]; omega)]
        have hsub : ℓ.1 - (cRowsB ++ sRowsB).length = 1 := by rw [List.length_append, hcLenB, hsLenB]; omega
        rw [hsub]; rfl
      rw [hqA] at hgetA; rw [hqB] at hgetB
      exact ⟨by rw [← Option.some.inj hgetA], by rw [← Option.some.inj hgetB]⟩
  constructor
  · ext ℓ k; exact congrFun (hrow_eq ℓ).1 k
  · ext ℓ m; exact congrFun (hrow_eq ℓ).2 m

/-! ## Section 6: Polynomial-Size Circuit Construction -/

section PolyCircuit

open CircuitBuilder

/-- Gate budget for `sIntMul` at width `W`. -/
abbrev mulB (W : ℕ) : ℕ := W + W * (28 * W + 2)
/-- Gate budget for `sIntAdd` at width `W`. -/
abbrev addB (W : ℕ) : ℕ := 20 * W + 1
/-- Gate budget for `sIntNeg` at width `W`. -/
abbrev negB (W : ℕ) : ℕ := 22 * W + 1
/-- Gate budget for `sIntSub` at width `W`. -/
abbrev subB (W : ℕ) : ℕ := 42 * W + 2
/-- Gate budget for `sGaussMul` at width `W`. -/
abbrev gMulB (W : ℕ) : ℕ := 4 * mulB W + subB W + addB W

/-- A pair of `W`-bit signed wires representing a `GaussianInt`. -/
structure SGauss {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W budget : ℕ)
    (spec : (Fin numInputs → Bool) → GaussianInt) where
  cb' : CircuitBuilder numInputs
  reW : Fin W → ℕ
  imW : Fin W → ℕ
  ext : cb.Extends cb'
  ltRe : ∀ i, reW i < cb'.numWires
  ltIm : ∀ i, imW i < cb'.numWires
  corRe : ∀ w, natVal (fun i => cb'.eval w (reW i) (ltRe i)) = intToTwosNat W (spec w).re % 2 ^ W
  corIm : ∀ w, natVal (fun i => cb'.eval w (imW i) (ltIm i)) = intToTwosNat W (spec w).im % 2 ^ W
  size_le : cb'.gates.size ≤ cb.gates.size + budget

def sGaussMul {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (aRe aIm bRe bIm : Fin W → ℕ)
    (haRe : ∀ i, aRe i < cb.numWires) (haIm : ∀ i, aIm i < cb.numWires)
    (hbRe : ∀ i, bRe i < cb.numWires) (hbIm : ∀ i, bIm i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → GaussianInt}
    (hsaRe : ∀ w, natVal (fun i => cb.eval w (aRe i) (haRe i)) = intToTwosNat W (sa w).re % 2 ^ W)
    (hsaIm : ∀ w, natVal (fun i => cb.eval w (aIm i) (haIm i)) = intToTwosNat W (sa w).im % 2 ^ W)
    (hsbRe : ∀ w, natVal (fun i => cb.eval w (bRe i) (hbRe i)) = intToTwosNat W (sb w).re % 2 ^ W)
    (hsbIm : ∀ w, natVal (fun i => cb.eval w (bIm i) (hbIm i)) = intToTwosNat W (sb w).im % 2 ^ W) :
    SGauss cb W (gMulB W) (fun w => sa w * sb w) :=
  match cb.sIntMul W aRe bRe haRe hbRe (sa := fun w => (sa w).re) (sb := fun w => (sb w).re) hsaRe hsbRe with
  | ⟨cb1, w1, ext1, lt1, cor1, sz1⟩ =>
    match cb1.sIntMul W aIm bIm
      (fun i => Nat.lt_of_lt_of_le (haIm i) ext1.1)
      (fun i => Nat.lt_of_lt_of_le (hbIm i) ext1.1)
      (sa := fun w => (sa w).im) (sb := fun w => (sb w).im)
      (fun w => by rw [eval_vec_ext ext1 aIm haIm w, hsaIm w])
      (fun w => by rw [eval_vec_ext ext1 bIm hbIm w, hsbIm w]) with
    | ⟨cb2, w2, ext2, lt2, cor2, sz2⟩ =>
      have e12 := ext1.trans ext2
      match cb2.sIntMul W aRe bIm
        (fun i => Nat.lt_of_lt_of_le (haRe i) e12.1)
        (fun i => Nat.lt_of_lt_of_le (hbIm i) e12.1)
        (sa := fun w => (sa w).re) (sb := fun w => (sb w).im)
        (fun w => by rw [eval_vec_ext e12 aRe haRe w, hsaRe w])
        (fun w => by rw [eval_vec_ext e12 bIm hbIm w, hsbIm w]) with
      | ⟨cb3, w3, ext3, lt3, cor3, sz3⟩ =>
        have e13 := e12.trans ext3
        match cb3.sIntMul W aIm bRe
          (fun i => Nat.lt_of_lt_of_le (haIm i) e13.1)
          (fun i => Nat.lt_of_lt_of_le (hbRe i) e13.1)
          (sa := fun w => (sa w).im) (sb := fun w => (sb w).re)
          (fun w => by rw [eval_vec_ext e13 aIm haIm w, hsaIm w])
          (fun w => by rw [eval_vec_ext e13 bRe hbRe w, hsbRe w]) with
        | ⟨cb4, w4, ext4, lt4, cor4, sz4⟩ =>
          have e_m1 := ext2.trans (ext3.trans ext4)
          have e_m2 := ext3.trans ext4
          match cb4.sIntSub W w1 w2
            (fun i => Nat.lt_of_lt_of_le (lt1 i) e_m1.1)
            (fun i => Nat.lt_of_lt_of_le (lt2 i) e_m2.1)
            (sa := fun w => (sa w).re * (sb w).re) (sb := fun w => (sa w).im * (sb w).im)
            (fun w => by rw [eval_vec_ext e_m1 w1 lt1 w, cor1 w])
            (fun w => by rw [eval_vec_ext e_m2 w2 lt2 w, cor2 w]) with
          | ⟨cb5, wRe, ext5, ltRe, corRe, sz5⟩ =>
            have e_m3 := ext4.trans ext5
            match cb5.sIntAdd W w3 w4
              (fun i => Nat.lt_of_lt_of_le (lt3 i) e_m3.1)
              (fun i => Nat.lt_of_lt_of_le (lt4 i) ext5.1)
              (sa := fun w => (sa w).re * (sb w).im) (sb := fun w => (sa w).im * (sb w).re)
              (fun w => by rw [eval_vec_ext e_m3 w3 lt3 w, cor3 w])
              (fun w => by rw [eval_vec_ext ext5 w4 lt4 w, cor4 w]) with
            | ⟨cb6, wIm, ext6, ltIm, corIm, sz6⟩ =>
              { cb' := cb6
                reW := wRe
                imW := wIm
                ext := e13.trans (ext4.trans (ext5.trans ext6))
                ltRe := fun i => Nat.lt_of_lt_of_le (ltRe i) ext6.1
                ltIm := ltIm
                corRe := fun w => by rw [eval_vec_ext ext6 wRe ltRe w, corRe w]; rfl
                corIm := fun w => corIm w
                size_le := by unfold gMulB mulB subB addB at *; omega }

/-- Input slice evaluation lemma for any `CircuitBuilder`. -/
lemma eval_sliceWires {N : ℕ} (cb : CircuitBuilder N) (off width : ℕ) (h : off + width ≤ N)
    (w : Fin N → Bool) :
    natVal (fun i : Fin width => cb.eval w (sliceWires off width i) (by
      unfold sliceWires numWires; omega)) =
    natVal (slice w off width h) % 2 ^ width := by
  rw [Nat.mod_eq_of_lt (natVal_lt _)]
  congr 1; funext i
  exact eval_input cb w (off + i.1) (by omega)

/-- Sign-extended input wires (0 extra gates). -/
def signExtWires (off w0 W : ℕ) : Fin W → ℕ :=
  fun i => if i.1 < w0 then off + i.1 else off + (w0 - 1)

lemma signExtWires_lt {N : ℕ} (cb : CircuitBuilder N) (off w0 W : ℕ)
    (hw0 : 1 ≤ w0) (h : off + w0 ≤ N) (i : Fin W) :
    signExtWires off w0 W i < cb.numWires := by
  unfold signExtWires numWires; split_ifs <;> omega

lemma eval_signExtWires {N : ℕ} (cb : CircuitBuilder N) (off w0 W : ℕ)
    (hw0 : 1 ≤ w0) (hW : w0 ≤ W) (h : off + w0 ≤ N) (w : Fin N → Bool) :
    natVal (fun i : Fin W => cb.eval w (signExtWires off w0 W i) (signExtWires_lt cb off w0 W hw0 h i)) =
    intToTwosNat W (twosComplement (slice w off w0 h)) % 2 ^ W := by
  rw [Nat.mod_eq_of_lt (intToTwosNat_lt W _)]
  have hbits : (fun i : Fin W => cb.eval w (signExtWires off w0 W i) (signExtWires_lt cb off w0 W hw0 h i)) =
      fun i : Fin W => if hi : i.1 < w0 then slice w off w0 h ⟨i.1, hi⟩
                       else slice w off w0 h ⟨w0 - 1, by omega⟩ := by
    funext i
    dsimp only [signExtWires, slice]
    split_ifs with hi
    · exact eval_input cb w (off + i.1) (by omega)
    · exact eval_input cb w (off + (w0 - 1)) (by omega)
  rw [hbits]
  exact intToTwosNat_signExt hw0 hW _

/-- Zero-extended input wires using a shared `false` wire `zW`. -/
def zeroExtWires (off w0 W zW : ℕ) : Fin W → ℕ :=
  fun i => if i.1 < w0 then off + i.1 else zW

lemma zeroExtWires_lt {N : ℕ} (cb : CircuitBuilder N) (off w0 W zW : ℕ)
    (h : off + w0 ≤ N) (hz : zW < cb.numWires) (i : Fin W) :
    zeroExtWires off w0 W zW i < cb.numWires := by
  unfold zeroExtWires; split_ifs
  · unfold numWires; omega
  · exact hz

lemma eval_zeroExtWires {N : ℕ} (cb : CircuitBuilder N) (off w0 W zW : ℕ)
    (hW : w0 ≤ W) (h : off + w0 ≤ N) (hz : zW < cb.numWires)
    (hzF : ∀ w, cb.eval w zW hz = false) (w : Fin N → Bool) :
    natVal (fun i : Fin W => cb.eval w (zeroExtWires off w0 W zW i) (zeroExtWires_lt cb off w0 W zW h hz i)) =
    intToTwosNat W (natVal (slice w off w0 h) : ℤ) % 2 ^ W := by
  rw [intToTwosNat_of_nat, Nat.mod_mod]
  have hlt : natVal (slice w off w0 h) < 2 ^ W :=
    lt_of_lt_of_le (natVal_lt _) (Nat.pow_le_pow_right (by norm_num) hW)
  rw [Nat.mod_eq_of_lt hlt]
  unfold natVal
  have hunion : (Finset.univ : Finset (Fin W)) =
      (Finset.univ.filter fun i : Fin W => i.1 < w0) ∪
      (Finset.univ.filter fun i : Fin W => ¬ i.1 < w0) := by
    ext i; by_cases hi : i.1 < w0
    · simp [hi]
    · simp [hi]; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin W => ¬ i.1 < w0),
      (if cb.eval w (zeroExtWires off w0 W zW i) (zeroExtWires_lt cb off w0 W zW h hz i) = true
       then 2 ^ i.1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hnot : ¬ i.1 < w0 := (Finset.mem_filter.mp hi).2
    have hev : cb.eval w (zeroExtWires off w0 W zW i) (zeroExtWires_lt cb off w0 W zW h hz i) = false := by
      simp only [zeroExtWires, hnot, ↓reduceIte]; exact hzF w
    simp [hev]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ heq; ext; exact congrArg (fun x : Fin w0 => x.1) heq
  · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · intro i hi
    have hlti : i.1 < w0 := (Finset.mem_filter.mp hi).2
    have hev : cb.eval w (zeroExtWires off w0 W zW i) (zeroExtWires_lt cb off w0 W zW h hz i) =
        slice w off w0 h ⟨i.1, hlti⟩ := by
      simp only [zeroExtWires, hlti, ↓reduceIte]
      exact eval_input cb w (off + i.1) (by omega)
    simp [hev]

/-! ### Stage 0: Base Constant Tables -/

structure BaseTables (inst : NormalizedConnInstance) where
  cb : CircuitBuilder (witnessLen inst)
  falseW : ℕ
  ltFalse : falseW < cb.numWires
  corFalse : ∀ w, cb.eval w falseW ltFalse = false
  edgeOffW : Fin inst.n → Fin (wM inst) → ℕ
  ltEdgeOff : ∀ i b, edgeOffW i b < cb.numWires
  corEdgeOff : ∀ i w, natVal (fun b => cb.eval w (edgeOffW i b) (ltEdgeOff i b)) = edgeOffset inst i % 2 ^ wM inst
  edgeEndW : Fin inst.n → Fin (wM inst) → ℕ
  ltEdgeEnd : ∀ i b, edgeEndW i b < cb.numWires
  corEdgeEnd : ∀ i w, natVal (fun b => cb.eval w (edgeEndW i b) (ltEdgeEnd i b)) =
    (edgeOffset inst i + (inst.pieces i).edges.length) % 2 ^ wM inst
  eAReW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltEARe : ∀ e b, eAReW e b < cb.numWires
  corEARe : ∀ e w, natVal (fun b => cb.eval w (eAReW e b) (ltEARe e b)) =
    intToTwosNat (WOf inst) (inst.allEdges.get e).a.re % 2 ^ WOf inst
  eAImW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltEAIm : ∀ e b, eAImW e b < cb.numWires
  corEAIm : ∀ e w, natVal (fun b => cb.eval w (eAImW e b) (ltEAIm e b)) =
    intToTwosNat (WOf inst) (inst.allEdges.get e).a.im % 2 ^ WOf inst
  eBReW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltEBRe : ∀ e b, eBReW e b < cb.numWires
  corEBRe : ∀ e w, natVal (fun b => cb.eval w (eBReW e b) (ltEBRe e b)) =
    intToTwosNat (WOf inst) (inst.allEdges.get e).b.re % 2 ^ WOf inst
  eBImW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltEBIm : ∀ e b, eBImW e b < cb.numWires
  corEBIm : ∀ e w, natVal (fun b => cb.eval w (eBImW e b) (ltEBIm e b)) =
    intToTwosNat (WOf inst) (inst.allEdges.get e).b.im % 2 ^ WOf inst
  eVReW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltEVRe : ∀ e b, eVReW e b < cb.numWires
  corEVRe : ∀ e w, natVal (fun b => cb.eval w (eVReW e b) (ltEVRe e b)) =
    intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re % 2 ^ WOf inst
  eVImW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltEVIm : ∀ e b, eVImW e b < cb.numWires
  corEVIm : ∀ e w, natVal (fun b => cb.eval w (eVImW e b) (ltEVIm e b)) =
    intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im % 2 ^ WOf inst
  eNSqW : Fin inst.numEdges → Fin (WOf inst) → ℕ
  ltENSq : ∀ e b, eNSqW e b < cb.numWires
  corENSq : ∀ e w, natVal (fun b => cb.eval w (eNSqW e b) (ltENSq e b)) =
    intToTwosNat (WOf inst) ((inst.edgeVec e).normSq : ℤ) % 2 ^ WOf inst
  size_le : cb.gates.size ≤ 1 + 2 * inst.n * wM inst + 7 * inst.numEdges * WOf inst

def buildBaseTables (inst : NormalizedConnInstance) : BaseTables inst :=
  let cb0 := CircuitBuilder.empty (witnessLen inst)
  let W := WOf inst
  match cb0.sConst false with
  | ⟨cb1, wF, _, ltF, corF, szF⟩ =>
  match cb1.sBuildVecArray inst.n (wM inst) (wM inst)
    (fun i _ => edgeOffset inst i) (fun i c _ => c.sConstVec (wM inst) (edgeOffset inst i)) with
  | ⟨cb2, wOff, ext2, ltOff, corOff, szOff⟩ =>
  match cb2.sBuildVecArray inst.n (wM inst) (wM inst)
    (fun i _ => edgeOffset inst i + (inst.pieces i).edges.length)
    (fun i c _ => c.sConstVec (wM inst) (edgeOffset inst i + (inst.pieces i).edges.length)) with
  | ⟨cb3, wEnd, ext3, ltEnd, corEnd, szEnd⟩ =>
  match cb3.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W (inst.allEdges.get e).a.re)
    (fun e c _ => c.sIntConst W (inst.allEdges.get e).a.re) with
  | ⟨cb4, wARe, ext4, ltARe, corARe, szARe⟩ =>
  match cb4.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W (inst.allEdges.get e).a.im)
    (fun e c _ => c.sIntConst W (inst.allEdges.get e).a.im) with
  | ⟨cb5, wAIm, ext5, ltAIm, corAIm, szAIm⟩ =>
  match cb5.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W (inst.allEdges.get e).b.re)
    (fun e c _ => c.sIntConst W (inst.allEdges.get e).b.re) with
  | ⟨cb6, wBRe, ext6, ltBRe, corBRe, szBRe⟩ =>
  match cb6.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W (inst.allEdges.get e).b.im)
    (fun e c _ => c.sIntConst W (inst.allEdges.get e).b.im) with
  | ⟨cb7, wBIm, ext7, ltBIm, corBIm, szBIm⟩ =>
  match cb7.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W (inst.allEdges.get e).vec.re)
    (fun e c _ => c.sIntConst W (inst.allEdges.get e).vec.re) with
  | ⟨cb8, wVRe, ext8, ltVRe, corVRe, szVRe⟩ =>
  match cb8.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W (inst.allEdges.get e).vec.im)
    (fun e c _ => c.sIntConst W (inst.allEdges.get e).vec.im) with
  | ⟨cb9, wVIm, ext9, ltVIm, corVIm, szVIm⟩ =>
  match cb9.sBuildVecArray inst.numEdges W W
    (fun e _ => intToTwosNat W ((inst.edgeVec e).normSq : ℤ))
    (fun e c _ => c.sIntConst W ((inst.edgeVec e).normSq : ℤ)) with
  | ⟨cb10, wNSq, ext10, ltNSq, corNSq, szNSq⟩ =>
  have e_vIm := ext10
  have e_vRe := ext9.trans e_vIm
  have e_bIm := ext8.trans e_vRe
  have e_bRe := ext7.trans e_bIm
  have e_aIm := ext6.trans e_bRe
  have e_aRe := ext5.trans e_aIm
  have e_end := ext4.trans e_aRe
  have e_off := ext3.trans e_end
  have e_f := ext2.trans e_off
  { cb := cb10
    falseW := wF
    ltFalse := Nat.lt_of_lt_of_le ltF e_f.1
    corFalse := fun w => by rw [e_f.2 w wF ltF, corF w]
    edgeOffW := wOff
    ltEdgeOff := fun i b => Nat.lt_of_lt_of_le (ltOff i b) e_off.1
    corEdgeOff := fun i w => by rw [eval_vec_ext e_off (wOff i) (ltOff i) w, corOff i w]
    edgeEndW := wEnd
    ltEdgeEnd := fun i b => Nat.lt_of_lt_of_le (ltEnd i b) e_end.1
    corEdgeEnd := fun i w => by rw [eval_vec_ext e_end (wEnd i) (ltEnd i) w, corEnd i w]
    eAReW := wARe
    ltEARe := fun e b => Nat.lt_of_lt_of_le (ltARe e b) e_aRe.1
    corEARe := fun e w => by rw [eval_vec_ext e_aRe (wARe e) (ltARe e) w, corARe e w]
    eAImW := wAIm
    ltEAIm := fun e b => Nat.lt_of_lt_of_le (ltAIm e b) e_aIm.1
    corEAIm := fun e w => by rw [eval_vec_ext e_aIm (wAIm e) (ltAIm e) w, corAIm e w]
    eBReW := wBRe
    ltEBRe := fun e b => Nat.lt_of_lt_of_le (ltBRe e b) e_bRe.1
    corEBRe := fun e w => by rw [eval_vec_ext e_bRe (wBRe e) (ltBRe e) w, corBRe e w]
    eBImW := wBIm
    ltEBIm := fun e b => Nat.lt_of_lt_of_le (ltBIm e b) e_bIm.1
    corEBIm := fun e w => by rw [eval_vec_ext e_bIm (wBIm e) (ltBIm e) w, corBIm e w]
    eVReW := wVRe
    ltEVRe := fun e b => Nat.lt_of_lt_of_le (ltVRe e b) e_vRe.1
    corEVRe := fun e w => by rw [eval_vec_ext e_vRe (wVRe e) (ltVRe e) w, corVRe e w]
    eVImW := wVIm
    ltEVIm := fun e b => Nat.lt_of_lt_of_le (ltVIm e b) e_vIm.1
    corEVIm := fun e w => by rw [eval_vec_ext e_vIm (wVIm e) (ltVIm e) w, corVIm e w]
    eNSqW := wNSq
    ltENSq := ltNSq
    corENSq := corNSq
    size_le := by
      have h0 : cb0.gates.size = 0 := rfl
      dsimp only [W] at *
      linarith }

/-! ### Stage 1: Tree, Side-Choice, and Row-Index Range Checks -/

def treeOkSpec (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : Bool :=
  decide (decDepth inst w ⟨0, inst.hn⟩ = 0) &&
  decide (∀ j : Fin inst.n, decDepth inst w j < inst.n) &&
  decide (∀ idx : Fin (inst.n - 1),
    let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
    let p := decParentFin inst w j
    decParent inst w j < inst.n ∧
    decDepth inst w p < decDepth inst w j ∧
    edgeOffset inst p ≤ decPEdge inst w j ∧
    decPEdge inst w j < edgeOffset inst p + (inst.pieces p).edges.length ∧
    edgeOffset inst j ≤ decCEdge inst w j ∧
    decCEdge inst w j < edgeOffset inst j + (inst.pieces j).edges.length) &&
  decide (∀ p : Fin (PCount inst), decSide inst w p < 3) &&
  decide (∀ r : Fin (dDim inst), decRow inst w r < KRows inst)

/-- Helper: conjunction of two `SWire` builders without transparent `let` chaining. -/
def sAndThen {numInputs b1 b2 : ℕ} {cb : CircuitBuilder numInputs}
    {s1 s2 : (Fin numInputs → Bool) → Bool}
    (r1 : SWire cb b1 s1)
    (mk2 : (c : CircuitBuilder numInputs) → cb.Extends c → SWire c b2 s2) :
    SWire cb (b1 + b2 + 1) (fun w => s1 w && s2 w) :=
  match r1 with
  | ⟨cb1, w1, ext1, lt1, cor1, sz1⟩ =>
    match mk2 cb1 ext1 with
    | ⟨cb2, w2, ext2, lt2, cor2, sz2⟩ =>
      match cb2.sAnd w1 w2 (Nat.lt_of_lt_of_le lt1 ext2.1) lt2
        (fun w => by rw [ext2.2 w w1 lt1, cor1 w]) cor2 with
      | ⟨cb3, w3, ext3, lt3, cor3, sz3⟩ =>
        ⟨cb3, w3, ext1.trans (ext2.trans ext3), lt3, cor3, by omega⟩

def treeEdgePerB (inst : NormalizedConnInstance) : ℕ :=
  let wn := wN inst; let wm := wM inst
  (wn + (21 * wn + 2)) + (inst.n * (10 * wn + 7 * wn + 1) + (21 * wn + 2)) + 1 +
  (inst.n * (10 * wn + 7 * wm + 1) + (21 * wm + 1)) + 1 +
  (inst.n * (10 * wn + 7 * wm + 1) + (21 * wm + 2)) + 1 +
  (21 * wm + 1) + 1 + (21 * wm + 2) + 1

def treeCheckBudget (inst : NormalizedConnInstance) : ℕ :=
  let wn := wN inst; let wk := wK inst
  (wn + (9 * wn + 1)) +
  (1 + inst.n * (wn + (21 * wn + 2) + 1)) + 1 +
  (1 + (inst.n - 1) * (treeEdgePerB inst + 1)) + 1 +
  (1 + PCount inst * (2 + (21 * 2 + 2) + 1)) + 1 +
  (1 + dDim inst * (wk + (21 * wk + 2) + 1)) + 1

/-- Check parent/depth/edge bounds for a single non-root piece `j = idx + 1`. -/
def buildTreeEdgeCheck (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c)
    (j : Fin inst.n) :
    SWire c (treeEdgePerB inst) (fun w =>
      let p := decParentFin inst w j
      decide (decParent inst w j < inst.n) &&
      decide (decDepth inst w p < decDepth inst w j) &&
      decide (edgeOffset inst p ≤ decPEdge inst w j) &&
      decide (decPEdge inst w j < edgeOffset inst p + (inst.pieces p).edges.length) &&
      decide (edgeOffset inst j ≤ decCEdge inst w j) &&
      decide (decCEdge inst w j < edgeOffset inst j + (inst.pieces j).edges.length)) :=
  have hNlt : inst.n ≤ 2 ^ wN inst := le_of_lt (nat_lt_two_pow_natBitLen inst.n)
  have hPj_lt : ∀ (c' : CircuitBuilder (witnessLen inst)) i, sliceWires (offParent inst + j.1 * wN inst) (wN inst) i < c'.numWires :=
    fun c' i => by
      have := fin_mul_add_le (b := wN inst) j; have := i.2
      unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth offParent
      omega
  have hDj_lt : ∀ (c' : CircuitBuilder (witnessLen inst)) (k : Fin inst.n) i,
      sliceWires (offDepth inst + k.1 * wN inst) (wN inst) i < c'.numWires := fun c' k i => by
    have := fin_mul_add_le (b := wN inst) k; have := i.2
    unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth
    omega
  have hPE_lt : ∀ (c' : CircuitBuilder (witnessLen inst)) i, sliceWires (offPEdge inst + j.1 * wM inst) (wM inst) i < c'.numWires :=
    fun c' i => by
      have := fin_mul_add_le (b := wM inst) j; have := i.2
      unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge
      omega
  have hCE_lt : ∀ (c' : CircuitBuilder (witnessLen inst)) i, sliceWires (offCEdge inst + j.1 * wM inst) (wM inst) i < c'.numWires :=
    fun c' i => by
      have := fin_mul_add_le (b := wM inst) j; have := i.2
      unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge
      omega
  have hmOff : ∀ k, edgeOffset inst k % 2 ^ wM inst = edgeOffset inst k := fun k =>
    Nat.mod_eq_of_lt (lt_of_le_of_lt (by have := edgeOffset_add_len_le inst k; omega)
      (nat_lt_two_pow_natBitLen inst.numEdges))
  have hmEnd : ∀ k, (edgeOffset inst k + (inst.pieces k).edges.length) % 2 ^ wM inst =
      edgeOffset inst k + (inst.pieces k).edges.length := fun k =>
    Nat.mod_eq_of_lt (lt_of_le_of_lt (edgeOffset_add_len_le inst k)
      (nat_lt_two_pow_natBitLen inst.numEdges))
  let rA : SWire c (wN inst + (21 * wN inst + 2)) (fun w => decide (decParent inst w j < inst.n)) :=
    match c.sConstVec (wN inst) inst.n with
    | ⟨c1, wN_, e1, ltN, corN, sz1⟩ =>
      match c1.sLtVec (wN inst) (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) wN_ (hPj_lt c1) ltN
        (sa := fun w => decParent inst w j) (sb := fun _ => inst.n)
        (fun w => eval_sliceWires c1 _ (wN inst) _ w) corN with
      | ⟨c2, wA, e2, ltA, corA, sz2⟩ =>
        ⟨c2, wA, e1.trans e2, ltA, fun w => by
          rw [corA w, Nat.mod_eq_of_lt (decParent_lt inst w j),
              Nat.mod_eq_of_lt (show inst.n < 2 ^ wN inst from nat_lt_two_pow_natBitLen inst.n)],
         by omega⟩
  let rAB := sAndThen rA fun c1 _ =>
    match c1.sSelectVec (wN inst) (wN inst) inst.n inst.hn
      (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (hPj_lt c1)
      (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c1 _ (wN inst) _ w) hNlt
      (fun k => sliceWires (offDepth inst + k.1 * wN inst) (wN inst)) (hDj_lt c1)
      (svals := fun k w => decDepth inst w k) (fun k w => eval_sliceWires c1 _ (wN inst) _ w) with
    | ⟨c2, wDp, e2, ltDp, corDp, sz2⟩ =>
      match c2.sLtVec (wN inst) wDp (sliceWires (offDepth inst + j.1 * wN inst) (wN inst)) ltDp (hDj_lt c2 j)
        (sb := fun w => decDepth inst w j)
        corDp (fun w => eval_sliceWires c2 _ (wN inst) _ w) with
      | ⟨c3, wB, e3, ltB, corB, sz3⟩ =>
        ⟨c3, wB, e2.trans e3, ltB, fun w => by
          rw [corB w, Nat.mod_eq_of_lt (decDepth_lt inst w j)]
          have hpf : (if h : decParent inst w j % 2 ^ wN inst < inst.n then
              decDepth inst w ⟨decParent inst w j % 2 ^ wN inst, h⟩ else decDepth inst w ⟨0, inst.hn⟩) =
              decDepth inst w (decParentFin inst w j) := by
            rw [Nat.mod_eq_of_lt (decParent_lt inst w j)]; unfold decParentFin; split_ifs <;> rfl
          rw [hpf, Nat.mod_eq_of_lt (decDepth_lt inst w _)], by omega⟩
  let rABC := sAndThen rAB fun c1 e1 =>
    have eBase := hec.trans e1
    match c1.sSelectVec (wM inst) (wN inst) inst.n inst.hn
      (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (hPj_lt c1)
      (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c1 _ (wN inst) _ w) hNlt
      bt.edgeOffW (fun k b => Nat.lt_of_lt_of_le (bt.ltEdgeOff k b) eBase.1)
      (svals := fun k _ => edgeOffset inst k)
      (fun k w => by rw [eval_vec_ext eBase (bt.edgeOffW k) (bt.ltEdgeOff k) w, bt.corEdgeOff k w]) with
    | ⟨c2, wOff, e2, ltOff, corOff, sz2⟩ =>
      match c2.sLeVec (wM inst) wOff (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) ltOff (hPE_lt c2)
        (sb := fun w => decPEdge inst w j)
        corOff (fun w => eval_sliceWires c2 _ (wM inst) _ w) with
      | ⟨c3, wC, e3, ltC, corC, sz3⟩ =>
        ⟨c3, wC, e2.trans e3, ltC, fun w => by
          rw [corC w, Nat.mod_eq_of_lt (decPEdge_lt inst w j)]
          have hpf : (if h : decParent inst w j % 2 ^ wN inst < inst.n then
              edgeOffset inst ⟨decParent inst w j % 2 ^ wN inst, h⟩ else edgeOffset inst ⟨0, inst.hn⟩) =
              edgeOffset inst (decParentFin inst w j) := by
            rw [Nat.mod_eq_of_lt (decParent_lt inst w j)]; unfold decParentFin; split_ifs <;> rfl
          rw [hpf, hmOff], by omega⟩
  let rABCD := sAndThen rABC fun c1 e1 =>
    have eBase := hec.trans e1
    match c1.sSelectVec (wM inst) (wN inst) inst.n inst.hn
      (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (hPj_lt c1)
      (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c1 _ (wN inst) _ w) hNlt
      bt.edgeEndW (fun k b => Nat.lt_of_lt_of_le (bt.ltEdgeEnd k b) eBase.1)
      (svals := fun k _ => edgeOffset inst k + (inst.pieces k).edges.length)
      (fun k w => by rw [eval_vec_ext eBase (bt.edgeEndW k) (bt.ltEdgeEnd k) w, bt.corEdgeEnd k w]) with
    | ⟨c2, wEnd, e2, ltEnd, corEnd, sz2⟩ =>
      match c2.sLtVec (wM inst) (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) wEnd (hPE_lt c2) ltEnd
        (sa := fun w => decPEdge inst w j)
        (fun w => eval_sliceWires c2 _ (wM inst) _ w) corEnd with
      | ⟨c3, wD, e3, ltD, corD, sz3⟩ =>
        ⟨c3, wD, e2.trans e3, ltD, fun w => by
          rw [corD w, Nat.mod_eq_of_lt (decPEdge_lt inst w j)]
          have hpf : (if h : decParent inst w j % 2 ^ wN inst < inst.n then
              edgeOffset inst ⟨decParent inst w j % 2 ^ wN inst, h⟩ + (inst.pieces ⟨decParent inst w j % 2 ^ wN inst, h⟩).edges.length
              else edgeOffset inst ⟨0, inst.hn⟩ + (inst.pieces ⟨0, inst.hn⟩).edges.length) =
              edgeOffset inst (decParentFin inst w j) + (inst.pieces (decParentFin inst w j)).edges.length := by
            rw [Nat.mod_eq_of_lt (decParent_lt inst w j)]; unfold decParentFin; split_ifs <;> rfl
          rw [hpf, hmEnd], by omega⟩
  let rABCDE := sAndThen rABCD fun c1 e1 =>
    have eBase := hec.trans e1
    match c1.sLeVec (wM inst) (bt.edgeOffW j) (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst))
      (fun b => Nat.lt_of_lt_of_le (bt.ltEdgeOff j b) eBase.1) (hCE_lt c1)
      (sa := fun _ => edgeOffset inst j) (sb := fun w => decCEdge inst w j)
      (fun w => by rw [eval_vec_ext eBase (bt.edgeOffW j) (bt.ltEdgeOff j) w, bt.corEdgeOff j w])
      (fun w => eval_sliceWires c1 _ (wM inst) _ w) with
    | ⟨c2, wE, e2, ltE, corE, sz2⟩ =>
      ⟨c2, wE, e2, ltE, fun w => by rw [corE w, hmOff, Nat.mod_eq_of_lt (decCEdge_lt inst w j)], sz2⟩
  sAndThen rABCDE fun c1 e1 =>
    have eBase := hec.trans e1
    match c1.sLtVec (wM inst) (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst)) (bt.edgeEndW j)
      (hCE_lt c1) (fun b => Nat.lt_of_lt_of_le (bt.ltEdgeEnd j b) eBase.1)
      (sa := fun w => decCEdge inst w j) (sb := fun _ => edgeOffset inst j + (inst.pieces j).edges.length)
      (fun w => eval_sliceWires c1 _ (wM inst) _ w)
      (fun w => by rw [eval_vec_ext eBase (bt.edgeEndW j) (bt.ltEdgeEnd j) w, bt.corEdgeEnd j w]) with
    | ⟨c2, wF, e2, ltF, corF, sz2⟩ =>
      ⟨c2, wF, e2, ltF, fun w => by rw [corF w, hmEnd, Nat.mod_eq_of_lt (decCEdge_lt inst w j)], sz2⟩

def buildTreeCheck (inst : NormalizedConnInstance) (bt : BaseTables inst) :
    SWire bt.cb (treeCheckBudget inst) (treeOkSpec inst) :=
  let r1 : SWire bt.cb (wN inst + (9 * wN inst + 1)) (fun w => decide (decDepth inst w ⟨0, inst.hn⟩ = 0)) :=
    match bt.cb.sConstVec (wN inst) 0 with
    | ⟨c1, w0, e1, lt0, cor0, sz1⟩ =>
      have hD0_lt : ∀ i, sliceWires (offDepth inst + 0 * wN inst) (wN inst) i < c1.numWires := fun i => by
        have := fin_mul_add_le (b := wN inst) (⟨0, inst.hn⟩ : Fin inst.n); have := i.2
        unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth
        omega
      match c1.sEqVec (wN inst) (sliceWires (offDepth inst + 0 * wN inst) (wN inst)) w0 hD0_lt lt0
        (sa := fun w => decDepth inst w ⟨0, inst.hn⟩) (sb := fun _ => 0)
        (fun w => eval_sliceWires c1 _ (wN inst) _ w) cor0 with
      | ⟨c2, wEq, e2, ltEq, corEq, sz2⟩ =>
        ⟨c2, wEq, e1.trans e2, ltEq, fun w => by
          rw [corEq w, Nat.mod_eq_of_lt (decDepth_lt inst w _), Nat.zero_mod], by omega⟩
  let r12 := sAndThen r1 fun c1 _ =>
    c1.sAll inst.n (wN inst + (21 * wN inst + 2)) (fun j w => decide (decDepth inst w j < inst.n))
      (fun j c _ =>
        match c.sConstVec (wN inst) inst.n with
        | ⟨c', wN_, e', ltN, corN, sz'⟩ =>
          have hDj_lt : ∀ i, sliceWires (offDepth inst + j.1 * wN inst) (wN inst) i < c'.numWires := fun i => by
            have := fin_mul_add_le (b := wN inst) j; have := i.2
            unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth
            omega
          match c'.sLtVec (wN inst) (sliceWires (offDepth inst + j.1 * wN inst) (wN inst)) wN_ hDj_lt ltN
            (sa := fun w => decDepth inst w j) (sb := fun _ => inst.n)
            (fun w => eval_sliceWires c' _ (wN inst) _ w) corN with
          | ⟨c'', wLt, e'', ltLt, corLt, sz''⟩ =>
            ⟨c'', wLt, e'.trans e'', ltLt, fun w => by
              rw [corLt w, Nat.mod_eq_of_lt (decDepth_lt inst w j),
                  Nat.mod_eq_of_lt (show inst.n < 2 ^ wN inst from nat_lt_two_pow_natBitLen inst.n)],
             by omega⟩)
  let r123 := sAndThen r12 fun c1 e1 =>
    c1.sAll (inst.n - 1) (treeEdgePerB inst)
      (fun idx w =>
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        let p := decParentFin inst w j
        decide (decParent inst w j < inst.n) &&
        decide (decDepth inst w p < decDepth inst w j) &&
        decide (edgeOffset inst p ≤ decPEdge inst w j) &&
        decide (decPEdge inst w j < edgeOffset inst p + (inst.pieces p).edges.length) &&
        decide (edgeOffset inst j ≤ decCEdge inst w j) &&
        decide (decCEdge inst w j < edgeOffset inst j + (inst.pieces j).edges.length))
      (fun idx c hec => buildTreeEdgeCheck inst bt c (e1.trans hec) ⟨idx.1 + 1, by omega⟩)
  let r1234 := sAndThen r123 fun c1 _ =>
    c1.sAll (PCount inst) (2 + (21 * 2 + 2)) (fun p w => decide (decSide inst w p < 3))
      (fun p c _ =>
        match c.sConstVec 2 3 with
        | ⟨c', w3, e', lt3, cor3, sz'⟩ =>
          have hSp_lt : ∀ i, sliceWires (offSide inst + p.1 * 2) 2 i < c'.numWires := fun i => by
            have := fin_mul_add_le (b := 2) p; have := i.2
            unfold sliceWires numWires witnessLen offX offDelta offRows offSide; omega
          match c'.sLtVec 2 (sliceWires (offSide inst + p.1 * 2) 2) w3 hSp_lt lt3
            (sa := fun w => decSide inst w p) (sb := fun _ => 3)
            (fun w => eval_sliceWires c' _ 2 _ w) cor3 with
          | ⟨c'', wLt, e'', ltLt, corLt, sz''⟩ =>
            ⟨c'', wLt, e'.trans e'', ltLt, fun w => by
              rw [corLt w, Nat.mod_eq_of_lt (decSide_lt inst w p)]; rfl, by omega⟩)
  let rAll := sAndThen r1234 fun c1 _ =>
    c1.sAll (dDim inst) (wK inst + (21 * wK inst + 2)) (fun r w => decide (decRow inst w r < KRows inst))
      (fun r c _ =>
        match c.sConstVec (wK inst) (KRows inst) with
        | ⟨c', wK_, e', ltK, corK, sz'⟩ =>
          have hRr_lt : ∀ i, sliceWires (offRows inst + r.1 * wK inst) (wK inst) i < c'.numWires := fun i => by
            have := fin_mul_add_le (b := wK inst) r; have := i.2
            unfold sliceWires numWires witnessLen offX offDelta offRows; omega
          match c'.sLtVec (wK inst) (sliceWires (offRows inst + r.1 * wK inst) (wK inst)) wK_ hRr_lt ltK
            (sa := fun w => decRow inst w r) (sb := fun _ => KRows inst)
            (fun w => eval_sliceWires c' _ (wK inst) _ w) corK with
          | ⟨c'', wLt, e'', ltLt, corLt, sz''⟩ =>
            ⟨c'', wLt, e'.trans e'', ltLt, fun w => by
              rw [corLt w, Nat.mod_eq_of_lt (decRow_lt inst w r),
                  Nat.mod_eq_of_lt (show KRows inst < 2 ^ wK inst from nat_lt_two_pow_natBitLen (KRows inst))],
             by omega⟩)
  { cb' := rAll.cb'
    wire := rAll.wire
    ext := rAll.ext
    lt := rAll.lt
    correct := fun w => by
      rw [rAll.correct w]
      unfold treeOkSpec
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        refine ⟨⟨⟨⟨h1, h2⟩, fun idx => ?_⟩, h4⟩, h5⟩
        have := h3 idx; tauto
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        refine ⟨⟨⟨⟨h1, h2⟩, fun idx => ?_⟩, h4⟩, h5⟩
        have := h3 idx; tauto
    size_le := rAll.size_le }

/-! ### Input Wire Shorthands for `z`, `kappa`, `delta`, `X`, `alpha` -/

def zReWires (inst : NormalizedConnInstance) (j : Fin inst.n) : Fin (WOf inst) → ℕ :=
  signExtWires (offZRe inst + j.1 * (BzOf inst + 1)) (BzOf inst + 1) (WOf inst)

def zImWires (inst : NormalizedConnInstance) (j : Fin inst.n) : Fin (WOf inst) → ℕ :=
  signExtWires (offZIm inst + j.1 * (BzOf inst + 1)) (BzOf inst + 1) (WOf inst)

def kappaWires (inst : NormalizedConnInstance) (falseW : ℕ) (j : Fin inst.n) : Fin (WOf inst) → ℕ :=
  zeroExtWires (offKappa inst + j.1 * BzOf inst) (BzOf inst) (WOf inst) falseW

def deltaWires (inst : NormalizedConnInstance) : Fin (WOf inst) → ℕ :=
  signExtWires (offDelta inst) (BxOf inst + 1) (WOf inst)

def xWires (inst : NormalizedConnInstance) (r c : Fin (dDim inst)) : Fin (WOf inst) → ℕ :=
  signExtWires (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1)) (BxOf inst + 1) (WOf inst)

def alphaWireIdx (inst : NormalizedConnInstance) (j : Fin inst.n) (e : Fin inst.numEdges) : ℕ :=
  offAlpha inst + j.1 * inst.numEdges + e.1

lemma zReWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (i : Fin (WOf inst)) : zReWires inst j i < cb.numWires :=
  signExtWires_lt cb _ _ _ (by omega) (by
    have := fin_mul_add_le (b := BzOf inst + 1) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe; omega) i

lemma zImWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (i : Fin (WOf inst)) : zImWires inst j i < cb.numWires :=
  signExtWires_lt cb _ _ _ (by omega) (by
    have := fin_mul_add_le (b := BzOf inst + 1) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm; omega) i

lemma eval_zReWires (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (w : Fin (witnessLen inst) → Bool) :
    natVal (fun i => cb.eval w (zReWires inst j i) (zReWires_lt inst cb j i)) =
    intToTwosNat (WOf inst) (decZ inst w j).re % 2 ^ WOf inst :=
  eval_signExtWires cb _ _ _ (by omega) (by unfold WOf BaOf BbOf BxOf; omega) _ w

lemma eval_zImWires (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (w : Fin (witnessLen inst) → Bool) :
    natVal (fun i => cb.eval w (zImWires inst j i) (zImWires_lt inst cb j i)) =
    intToTwosNat (WOf inst) (decZ inst w j).im % 2 ^ WOf inst :=
  eval_signExtWires cb _ _ _ (by omega) (by unfold WOf BaOf BbOf BxOf; omega) _ w

lemma kappaWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (falseW : ℕ) (hF : falseW < cb.numWires) (j : Fin inst.n) (i : Fin (WOf inst)) :
    kappaWires inst falseW j i < cb.numWires :=
  zeroExtWires_lt cb _ _ _ falseW (by
    have := fin_mul_add_le (b := BzOf inst) j
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa; omega) hF i

lemma eval_kappaWires (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (falseW : ℕ) (hF : falseW < cb.numWires) (hFcor : ∀ w, cb.eval w falseW hF = false)
    (j : Fin inst.n) (w : Fin (witnessLen inst) → Bool) :
    natVal (fun i => cb.eval w (kappaWires inst falseW j i) (kappaWires_lt inst cb falseW hF j i)) =
    intToTwosNat (WOf inst) (decKappa inst w j : ℤ) % 2 ^ WOf inst :=
  eval_zeroExtWires cb _ _ _ falseW (by unfold WOf BaOf BbOf BxOf; omega) _ hF hFcor w

lemma deltaWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (i : Fin (WOf inst)) : deltaWires inst i < cb.numWires :=
  signExtWires_lt cb _ _ _ (by omega) (by unfold witnessLen offX offDelta; omega) i

lemma eval_deltaWires (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (w : Fin (witnessLen inst) → Bool) :
    natVal (fun i => cb.eval w (deltaWires inst i) (deltaWires_lt inst cb i)) =
    intToTwosNat (WOf inst) (decDelta inst w) % 2 ^ WOf inst :=
  eval_signExtWires cb _ _ _ (by omega) (by unfold WOf BaOf BbOf BxOf; omega) _ w

lemma xWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (r c : Fin (dDim inst)) (i : Fin (WOf inst)) : xWires inst r c i < cb.numWires :=
  signExtWires_lt cb _ _ _ (by omega) (by
    have hrc := fin_mul_add_lt r c
    have hle := fin_mul_add_le (a := dDim inst * dDim inst) (b := BxOf inst + 1) ⟨r.1 * dDim inst + c.1, hrc⟩
    dsimp only at hle
    unfold witnessLen; omega) i

lemma parentWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (i : Fin (wN inst)) : sliceWires (offParent inst + j.1 * wN inst) (wN inst) i < cb.numWires := by
  have := fin_mul_add_le (b := wN inst) j; have := i.2
  unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth offParent
  omega

lemma pEdgeWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (i : Fin (wM inst)) : sliceWires (offPEdge inst + j.1 * wM inst) (wM inst) i < cb.numWires := by
  have := fin_mul_add_le (b := wM inst) j; have := i.2
  unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge
  omega

lemma cEdgeWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (i : Fin (wM inst)) : sliceWires (offCEdge inst + j.1 * wM inst) (wM inst) i < cb.numWires := by
  have := fin_mul_add_le (b := wM inst) j; have := i.2
  unfold sliceWires numWires witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge
  omega

lemma rowWires_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (r : Fin (dDim inst)) (i : Fin (wK inst)) : sliceWires (offRows inst + r.1 * wK inst) (wK inst) i < cb.numWires := by
  have := fin_mul_add_le (b := wK inst) r; have := i.2
  unfold sliceWires numWires witnessLen offX offDelta offRows
  omega

lemma eval_xWires (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (r c : Fin (dDim inst)) (w : Fin (witnessLen inst) → Bool) :
    natVal (fun i => cb.eval w (xWires inst r c i) (xWires_lt inst cb r c i)) =
    intToTwosNat (WOf inst) (decX inst w r c) % 2 ^ WOf inst :=
  eval_signExtWires cb _ _ _ (by omega) (by unfold WOf BaOf BbOf BxOf; omega) _ w

lemma select_decParentFin {α : Type*} (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (j : Fin inst.n) (f : Fin inst.n → α) :
    (if h : decParent inst w j % 2 ^ wN inst < inst.n then
      f ⟨decParent inst w j % 2 ^ wN inst, h⟩ else f ⟨0, inst.hn⟩) =
    f (decParentFin inst w j) := by
  rw [Nat.mod_eq_of_lt (decParent_lt inst w j)]; unfold decParentFin; split_ifs <;> rfl

lemma select_decPEdgeFin {α : Type*} (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (j : Fin inst.n) (f : Fin inst.numEdges → α) :
    (if h : decPEdge inst w j % 2 ^ wM inst < inst.numEdges then
      f ⟨decPEdge inst w j % 2 ^ wM inst, h⟩ else f ⟨0, inst.numEdges_pos⟩) =
    f (decPEdgeFin inst w j) := by
  rw [Nat.mod_eq_of_lt (decPEdge_lt inst w j)]; unfold decPEdgeFin; split_ifs <;> rfl

lemma select_decCEdgeFin {α : Type*} (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (j : Fin inst.n) (f : Fin inst.numEdges → α) :
    (if h : decCEdge inst w j % 2 ^ wM inst < inst.numEdges then
      f ⟨decCEdge inst w j % 2 ^ wM inst, h⟩ else f ⟨0, inst.numEdges_pos⟩) =
    f (decCEdgeFin inst w j) := by
  rw [Nat.mod_eq_of_lt (decCEdge_lt inst w j)]; unfold decCEdgeFin; split_ifs <;> rfl

lemma select_decRowFin {α : Type*} (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (r : Fin (dDim inst)) (f : Fin (KRows inst) → α) :
    (if h : decRow inst w r % 2 ^ wK inst < KRows inst then
      f ⟨decRow inst w r % 2 ^ wK inst, h⟩ else f ⟨0, polytopeNumRows_pos inst⟩) =
    f (decRowFin inst w r) := by
  rw [Nat.mod_eq_of_lt (decRow_lt inst w r)]; unfold decRowFin; split_ifs <;> rfl

lemma alphaWireIdx_lt (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (e : Fin inst.numEdges) : alphaWireIdx inst j e < cb.numWires := by
  have := fin_mul_add_lt j e
  unfold alphaWireIdx numWires witnessLen offX offDelta offRows offSide offOwner offAlpha; omega

lemma eval_alphaWireIdx (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (j : Fin inst.n) (e : Fin inst.numEdges) (w : Fin (witnessLen inst) → Bool) :
    cb.eval w (alphaWireIdx inst j e) (alphaWireIdx_lt inst cb j e) = decAlpha inst w j e :=
  eval_input cb w (alphaWireIdx inst j e) (by
    have := fin_mul_add_lt j e
    unfold alphaWireIdx witnessLen offX offDelta offRows offSide offOwner offAlpha; omega)

/-! ### Stage 2: Standard Alignment `stdZ` Verification -/

def stdZStepTarget (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (j : Fin inst.n) : GaussianInt :=
  -(decZ inst w (decParentFin inst w j) *
    (inst.allEdges.get (decPEdgeFin inst w j)).vec *
    (inst.allEdges.get (decCEdgeFin inst w j)).vec.conj)

def stdZOkSpec (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : Bool :=
  let W := WOf inst
  decide (intToTwosNat W (decZ inst w ⟨0, inst.hn⟩).re = intToTwosNat W 1) &&
  decide (intToTwosNat W (decZ inst w ⟨0, inst.hn⟩).im = intToTwosNat W 0) &&
  decide (∀ idx : Fin (inst.n - 1),
    let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
    let rhs := stdZStepTarget inst w j
    intToTwosNat W (decZ inst w j).re = intToTwosNat W rhs.re ∧
    intToTwosNat W (decZ inst w j).im = intToTwosNat W rhs.im)

def stdZStepBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst; let wn := wN inst; let wm := wM inst
  2 * (inst.n * (10 * wn + 7 * W + 1)) +
  4 * (inst.numEdges * (10 * wm + 7 * W + 1)) +
  negB W + 2 * gMulB W + 2 * negB W + 2 * (9 * W + 1) + 1

def stdZCheckBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst
  (W + (9 * W + 1)) + (W + (9 * W + 1)) + 1 + (1 + (inst.n - 1) * (stdZStepBudget inst + 1)) + 1

def buildStdZStep (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c) (j : Fin inst.n) :
    SWire c (stdZStepBudget inst) (fun w =>
      let W := WOf inst
      let rhs := stdZStepTarget inst w j
      decide (intToTwosNat W (decZ inst w j).re = intToTwosNat W rhs.re) &&
      decide (intToTwosNat W (decZ inst w j).im = intToTwosNat W rhs.im)) :=
  have hNlt : inst.n ≤ 2 ^ wN inst := le_of_lt (nat_lt_two_pow_natBitLen inst.n)
  have hMlt : inst.numEdges ≤ 2 ^ wM inst := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)
  -- Select z_p, psi.vec, chi.vec
  match c.sSelectVec (WOf inst) (wN inst) inst.n inst.hn
    (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (parentWires_lt inst c j)
    (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c _ (wN inst) _ w) hNlt
    (zReWires inst) (zReWires_lt inst c) (svals := fun k w => intToTwosNat (WOf inst) (decZ inst w k).re)
    (fun k w => eval_zReWires inst c k w) with
  | ⟨c1, zpRe, e1, ltzpRe, corzpRe, sz1⟩ =>
  match c1.sSelectVec (WOf inst) (wN inst) inst.n inst.hn
    (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (parentWires_lt inst c1 j)
    (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c1 _ (wN inst) _ w) hNlt
    (zImWires inst) (zImWires_lt inst c1) (svals := fun k w => intToTwosNat (WOf inst) (decZ inst w k).im)
    (fun k w => eval_zImWires inst c1 k w) with
  | ⟨c2, zpIm, e2, ltzpIm, corzpIm, sz2⟩ =>
  have eB2 := hec.trans (e1.trans e2)
  match c2.sSelectVec (WOf inst) (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) (pEdgeWires_lt inst c2 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c2 _ (wM inst) _ w) hMlt
    bt.eVReW (fun e b => Nat.lt_of_lt_of_le (bt.ltEVRe e b) eB2.1)
    (svals := fun e _ => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re)
    (fun e w => by rw [eval_vec_ext eB2 (bt.eVReW e) (bt.ltEVRe e) w, bt.corEVRe e w]) with
  | ⟨c3, psiRe, e3, ltpsiRe, corpsiRe, sz3⟩ =>
  have eB3 := eB2.trans e3
  match c3.sSelectVec (WOf inst) (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) (pEdgeWires_lt inst c3 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c3 _ (wM inst) _ w) hMlt
    bt.eVImW (fun e b => Nat.lt_of_lt_of_le (bt.ltEVIm e b) eB3.1)
    (svals := fun e _ => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im)
    (fun e w => by rw [eval_vec_ext eB3 (bt.eVImW e) (bt.ltEVIm e) w, bt.corEVIm e w]) with
  | ⟨c4, psiIm, e4, ltpsiIm, corpsiIm, sz4⟩ =>
  have eB4 := eB3.trans e4
  match c4.sSelectVec (WOf inst) (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst)) (cEdgeWires_lt inst c4 j)
    (sidx := fun w => decCEdge inst w j) (fun w => eval_sliceWires c4 _ (wM inst) _ w) hMlt
    bt.eVReW (fun e b => Nat.lt_of_lt_of_le (bt.ltEVRe e b) eB4.1)
    (svals := fun e _ => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re)
    (fun e w => by rw [eval_vec_ext eB4 (bt.eVReW e) (bt.ltEVRe e) w, bt.corEVRe e w]) with
  | ⟨c5, chiRe, e5, ltchiRe, corchiRe, sz5⟩ =>
  have eB5 := eB4.trans e5
  match c5.sSelectVec (WOf inst) (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst)) (cEdgeWires_lt inst c5 j)
    (sidx := fun w => decCEdge inst w j) (fun w => eval_sliceWires c5 _ (wM inst) _ w) hMlt
    bt.eVImW (fun e b => Nat.lt_of_lt_of_le (bt.ltEVIm e b) eB5.1)
    (svals := fun e _ => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im)
    (fun e w => by rw [eval_vec_ext eB5 (bt.eVImW e) (bt.ltEVIm e) w, bt.corEVIm e w]) with
  | ⟨c6, chiIm, e6, ltchiIm, corchiIm, sz6⟩ =>
  match c6.sIntNeg (WOf inst) chiIm ltchiIm (sa := fun w => (inst.allEdges.get (decCEdgeFin inst w j)).vec.im)
    (fun w => by
      rw [corchiIm w]; congr 1
      exact select_decCEdgeFin inst w j (fun e => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im)) with
  | ⟨c7, chiCIm, e7, ltchiCIm, corchiCIm, sz7⟩ =>
  have e17 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))
  have e27 := e3.trans (e4.trans (e5.trans (e6.trans e7)))
  have e37 := e4.trans (e5.trans (e6.trans e7))
  have e47 := e5.trans (e6.trans e7)
  match sGaussMul c7 (WOf inst) zpRe zpIm psiRe psiIm
    (fun i => Nat.lt_of_lt_of_le (ltzpRe i) e17.1)
    (fun i => Nat.lt_of_lt_of_le (ltzpIm i) e27.1)
    (fun i => Nat.lt_of_lt_of_le (ltpsiRe i) e37.1)
    (fun i => Nat.lt_of_lt_of_le (ltpsiIm i) e47.1)
    (sa := fun w => decZ inst w (decParentFin inst w j))
    (sb := fun w => (inst.allEdges.get (decPEdgeFin inst w j)).vec)
    (fun w => by
      rw [eval_vec_ext e17 zpRe ltzpRe w, corzpRe w]; congr 1
      exact select_decParentFin inst w j (fun k => intToTwosNat (WOf inst) (decZ inst w k).re))
    (fun w => by
      rw [eval_vec_ext e27 zpIm ltzpIm w, corzpIm w]; congr 1
      exact select_decParentFin inst w j (fun k => intToTwosNat (WOf inst) (decZ inst w k).im))
    (fun w => by
      rw [eval_vec_ext e37 psiRe ltpsiRe w, corpsiRe w]; congr 1
      exact select_decPEdgeFin inst w j (fun e => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re))
    (fun w => by
      rw [eval_vec_ext e47 psiIm ltpsiIm w, corpsiIm w]; congr 1
      exact select_decPEdgeFin inst w j (fun e => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.im)) with
  | ⟨c8, p1Re, p1Im, e8, ltp1Re, ltp1Im, corp1Re, corp1Im, sz8⟩ =>
  have e58 := e6.trans (e7.trans e8)
  match sGaussMul c8 (WOf inst) p1Re p1Im chiRe chiCIm ltp1Re ltp1Im
    (fun i => Nat.lt_of_lt_of_le (ltchiRe i) e58.1)
    (fun i => Nat.lt_of_lt_of_le (ltchiCIm i) e8.1)
    (sa := fun w => decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec)
    (sb := fun w => (inst.allEdges.get (decCEdgeFin inst w j)).vec.conj)
    corp1Re corp1Im
    (fun w => by
      rw [eval_vec_ext e58 chiRe ltchiRe w, corchiRe w]; congr 1
      exact select_decCEdgeFin inst w j (fun e => intToTwosNat (WOf inst) (inst.allEdges.get e).vec.re))
    (fun w => by rw [eval_vec_ext e8 chiCIm ltchiCIm w, corchiCIm w]; rfl) with
  | ⟨c9, p2Re, p2Im, e9, ltp2Re, ltp2Im, corp2Re, corp2Im, sz9⟩ =>
  match c9.sIntNeg (WOf inst) p2Re ltp2Re
    (sa := fun w => (decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec *
      (inst.allEdges.get (decCEdgeFin inst w j)).vec.conj).re) corp2Re with
  | ⟨c10, rRe, e10, ltrRe, corrRe, sz10⟩ =>
  match c10.sIntNeg (WOf inst) p2Im (fun i => Nat.lt_of_lt_of_le (ltp2Im i) e10.1)
    (sa := fun w => (decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec *
      (inst.allEdges.get (decCEdgeFin inst w j)).vec.conj).im)
    (fun w => by rw [eval_vec_ext e10 p2Im ltp2Im w, corp2Im w]) with
  | ⟨c11, rIm, e11, ltrIm, corrIm, sz11⟩ =>
  match c11.sEqVec (WOf inst) (zReWires inst j) rRe (zReWires_lt inst c11 j)
    (fun i => Nat.lt_of_lt_of_le (ltrRe i) e11.1)
    (sa := fun w => intToTwosNat (WOf inst) (decZ inst w j).re)
    (sb := fun w => intToTwosNat (WOf inst) (stdZStepTarget inst w j).re)
    (fun w => eval_zReWires inst c11 j w)
    (fun w => by rw [eval_vec_ext e11 rRe ltrRe w, corrRe w]; rfl) with
  | ⟨c12, eqRe, e12, lteqRe, coreqRe, sz12⟩ =>
  match c12.sEqVec (WOf inst) (zImWires inst j) rIm (zImWires_lt inst c12 j)
    (fun i => Nat.lt_of_lt_of_le (ltrIm i) e12.1)
    (sa := fun w => intToTwosNat (WOf inst) (decZ inst w j).im)
    (sb := fun w => intToTwosNat (WOf inst) (stdZStepTarget inst w j).im)
    (fun w => eval_zImWires inst c12 j w)
    (fun w => by rw [eval_vec_ext e12 rIm ltrIm w, corrIm w]; rfl) with
  | ⟨c13, eqIm, e13, lteqIm, coreqIm, sz13⟩ =>
  match c13.sAnd eqRe eqIm (Nat.lt_of_lt_of_le lteqRe e13.1) lteqIm
    (spec₁ := fun w => decide (intToTwosNat (WOf inst) (decZ inst w j).re % 2 ^ WOf inst =
      intToTwosNat (WOf inst) (stdZStepTarget inst w j).re % 2 ^ WOf inst))
    (fun w => by rw [e13.2 w eqRe lteqRe, coreqRe w]) coreqIm with
  | ⟨c14, res, e14, ltRes, corRes, sz14⟩ =>
  { cb' := c14
    wire := res
    ext := e1.trans (e17.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans e14)))))))
    lt := ltRes
    correct := fun w => by
      rw [corRes w]
      simp only [Nat.mod_eq_of_lt (intToTwosNat_lt (WOf inst) _)]
    size_le := by
      unfold stdZStepBudget
      linarith }

def buildStdZCheck (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c) :
    SWire c (stdZCheckBudget inst) (stdZOkSpec inst) :=
  let W := WOf inst
  let rRe0 : SWire c (W + (9 * W + 1)) (fun w => decide (intToTwosNat W (decZ inst w ⟨0, inst.hn⟩).re = intToTwosNat W 1)) :=
    match c.sIntConst W 1 with
    | ⟨c1, w1, e1, lt1, cor1, sz1⟩ =>
      match c1.sEqVec W (zReWires inst ⟨0, inst.hn⟩) w1 (zReWires_lt inst c1 _) lt1
        (sa := fun w => intToTwosNat W (decZ inst w ⟨0, inst.hn⟩).re)
        (sb := fun _ => intToTwosNat W 1)
        (fun w => eval_zReWires inst c1 _ w) cor1 with
      | ⟨c2, wEq, e2, ltEq, corEq, sz2⟩ =>
        ⟨c2, wEq, e1.trans e2, ltEq, fun w => by
          rw [corEq w, Nat.mod_eq_of_lt (intToTwosNat_lt W _), Nat.mod_eq_of_lt (intToTwosNat_lt W _)],
         by omega⟩
  let r0 := sAndThen rRe0 fun c1 _ =>
    match c1.sIntConst W 0 with
    | ⟨c2, w0, e2, lt0, cor0, sz2⟩ =>
      match c2.sEqVec W (zImWires inst ⟨0, inst.hn⟩) w0 (zImWires_lt inst c2 _) lt0
        (sa := fun w => intToTwosNat W (decZ inst w ⟨0, inst.hn⟩).im)
        (sb := fun _ => intToTwosNat W 0)
        (fun w => eval_zImWires inst c2 _ w) cor0 with
      | ⟨c3, wEq, e3, ltEq, corEq, sz3⟩ =>
        ⟨c3, wEq, e2.trans e3, ltEq, fun w => by
          rw [corEq w, Nat.mod_eq_of_lt (intToTwosNat_lt W _), Nat.mod_eq_of_lt (intToTwosNat_lt W _)],
         by omega⟩
  let rAll := sAndThen r0 fun c1 e1 =>
    c1.sAll (inst.n - 1) (stdZStepBudget inst)
      (fun idx w =>
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        let rhs := stdZStepTarget inst w j
        decide (intToTwosNat W (decZ inst w j).re = intToTwosNat W rhs.re) &&
        decide (intToTwosNat W (decZ inst w j).im = intToTwosNat W rhs.im))
      (fun idx c' hc' => buildStdZStep inst bt c' (hec.trans (e1.trans hc')) ⟨idx.1 + 1, by omega⟩)
  { cb' := rAll.cb'
    wire := rAll.wire
    ext := rAll.ext
    lt := rAll.lt
    correct := fun w => by
      rw [rAll.correct w]
      unfold stdZOkSpec
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨⟨h1, h2⟩, fun idx => ?_⟩; exact h3 idx
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨⟨h1, h2⟩, fun idx => ?_⟩; exact h3 idx
    size_le := rAll.size_le }

/-! ### Stage 3: Length Factorization `(κ, α)` Verification -/

def kaOkSpec (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : Bool :=
  let W := WOf inst
  decide (intToTwosNat W (decKappa inst w ⟨0, inst.hn⟩ : ℤ) = intToTwosNat W 1) &&
  decide (∀ e : Fin inst.numEdges, decAlpha inst w ⟨0, inst.hn⟩ e = false) &&
  decide (∀ idx : Fin (inst.n - 1),
    let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
    let p := decParentFin inst w j
    let ep := decPEdgeFin inst w j
    let ec := decCEdgeFin inst w j
    let α1 : Fin inst.numEdges → Bool := fun e => xor (decAlpha inst w p e) (decide (e.1 = decPEdge inst w j))
    let κ1 : ℤ := if decAlpha inst w p ep then (decKappa inst w p : ℤ) * ((inst.edgeVec ep).normSq : ℤ)
                  else (decKappa inst w p : ℤ)
    let κ2 : ℤ := if α1 ec then κ1 * ((inst.edgeVec ec).normSq : ℤ) else κ1
    intToTwosNat W (decKappa inst w j : ℤ) = intToTwosNat W κ2 ∧
    ∀ e : Fin inst.numEdges, decAlpha inst w j e = xor (α1 e) (decide (e.1 = decCEdge inst w j)))

/-- Helper: build an array of `N` single-bit wires sequentially. -/
structure SWireArray {numInputs : ℕ} (cb : CircuitBuilder numInputs) (N budget : ℕ)
    (spec : Fin N → (Fin numInputs → Bool) → Bool) where
  cb' : CircuitBuilder numInputs
  wires : Fin N → ℕ
  ext : cb.Extends cb'
  lt : ∀ k, wires k < cb'.numWires
  correct : ∀ k w, cb'.eval w (wires k) (lt k) = spec k w
  size_le : cb'.gates.size ≤ cb.gates.size + budget

def sBuildWireArray {numInputs : ℕ} (cb : CircuitBuilder numInputs) (N perB : ℕ)
    (spec : Fin N → (Fin numInputs → Bool) → Bool)
    (step : ∀ (k : Fin N) (c : CircuitBuilder numInputs), cb.Extends c → SWire c perB (spec k)) :
    SWireArray cb N (N * perB) spec :=
  let rec go : (k : ℕ) → (hk : k ≤ N) →
      SWireArray cb k (k * perB) (fun j => spec ⟨j.1, by omega⟩)
    | 0, _ =>
      { cb' := cb, wires := Fin.elim0, ext := Extends.refl cb,
        lt := fun j => j.elim0, correct := fun j => j.elim0, size_le := by simp }
    | k + 1, hk =>
      match go k (by omega) with
      | ⟨cb1, ws1, ext1, lt1, cor1, sz1⟩ =>
        match step ⟨k, Nat.lt_of_succ_le hk⟩ cb1 ext1 with
        | ⟨cb2, w2, ext2, lt2, cor2, sz2⟩ =>
          let ws : Fin (k + 1) → ℕ := fun j => if h : j.1 < k then ws1 ⟨j.1, h⟩ else w2
          { cb' := cb2
            wires := ws
            ext := ext1.trans ext2
            lt := fun j => by
              dsimp only [ws]; split_ifs with h
              · exact Nat.lt_of_lt_of_le (lt1 ⟨j.1, h⟩) ext2.1
              · exact lt2
            correct := fun j w => by
              dsimp only [ws]; split_ifs with h
              · rw [ext2.2 w (ws1 ⟨j.1, h⟩) (lt1 ⟨j.1, h⟩), cor1 ⟨j.1, h⟩ w]
              · have heq : (⟨j.1, by omega⟩ : Fin N) = ⟨k, Nat.lt_of_succ_le hk⟩ := Fin.ext (by
                  have := j.2; dsimp only; omega)
                rw [heq, cor2 w]
            size_le := by
              have hmul : (k + 1) * perB = k * perB + perB := Nat.add_one_mul k _
              omega }
  go N le_rfl

def kaStepBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst; let wn := wN inst; let wm := wM inst; let m := inst.numEdges
  (inst.n * (10 * wn + 7 * W + 1)) +
  (m * (inst.n * (10 * wn + 8))) +
  (m * (10 * wm + 8)) +
  (m * (10 * wm + 7 * W + 1)) +
  (mulB W + 7 * W) +
  (m * (wm + (9 * wm + 1) + 7)) +
  (m * (10 * wm + 8)) +
  (m * (10 * wm + 7 * W + 1)) +
  (mulB W + 7 * W) +
  (9 * W + 1) +
  (1 + m * (wm + (9 * wm + 1) + 7 + 8 + 1)) + 1

def kaCheckBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst
  (W + (9 * W + 1)) + (1 + inst.numEdges * (1 + 1)) + 1 +
  (1 + (inst.n - 1) * (kaStepBudget inst + 1)) + 1

def buildKAStep (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c) (j : Fin inst.n) :
    SWire c (kaStepBudget inst) (fun w =>
      let W := WOf inst
      let p := decParentFin inst w j
      let ep := decPEdgeFin inst w j
      let ec := decCEdgeFin inst w j
      let α1 : Fin inst.numEdges → Bool := fun e => xor (decAlpha inst w p e) (decide (e.1 = decPEdge inst w j))
      let κ1 : ℤ := if decAlpha inst w p ep then (decKappa inst w p : ℤ) * ((inst.edgeVec ep).normSq : ℤ)
                    else (decKappa inst w p : ℤ)
      let κ2 : ℤ := if α1 ec then κ1 * ((inst.edgeVec ec).normSq : ℤ) else κ1
      decide (intToTwosNat W (decKappa inst w j : ℤ) = intToTwosNat W κ2) &&
      decide (∀ e : Fin inst.numEdges,
        (decAlpha inst w j e == xor (α1 e) (decide (e.1 = decCEdge inst w j))) = true)) :=
  have hNlt : inst.n ≤ 2 ^ wN inst := le_of_lt (nat_lt_two_pow_natBitLen inst.n)
  have hMlt : inst.numEdges ≤ 2 ^ wM inst := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)
  have hFlt : bt.falseW < c.numWires := Nat.lt_of_lt_of_le bt.ltFalse hec.1
  have hFcor : ∀ w, c.eval w bt.falseW hFlt = false := fun w => by rw [hec.2 w bt.falseW bt.ltFalse, bt.corFalse w]
  -- 1. Select κ_p
  match c.sSelectVec (WOf inst) (wN inst) inst.n inst.hn
    (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (parentWires_lt inst c j)
    (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c _ (wN inst) _ w) hNlt
    (kappaWires inst bt.falseW) (kappaWires_lt inst c bt.falseW hFlt)
    (svals := fun k w => intToTwosNat (WOf inst) (decKappa inst w k : ℤ))
    (fun k w => eval_kappaWires inst c bt.falseW hFlt hFcor k w) with
  | ⟨c1, kpW, e1, ltkp, corkp, sz1⟩ =>
  -- 2. Select α_p : Fin m → ℕ
  match sBuildWireArray c1 inst.numEdges (inst.n * (10 * wN inst + 8))
    (fun e w => decAlpha inst w (decParentFin inst w j) e)
    (fun e c' _ =>
      match c'.sSelectWire (wN inst) inst.n inst.hn
        (sliceWires (offParent inst + j.1 * wN inst) (wN inst)) (parentWires_lt inst c' j)
        (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c' _ (wN inst) _ w) hNlt
        (fun k => alphaWireIdx inst k e) (fun k => alphaWireIdx_lt inst c' k e)
        (svals := fun k w => decAlpha inst w k e) (fun k w => eval_alphaWireIdx inst c' k e w) with
      | ⟨c'', wE, e'', ltE, corE, sz''⟩ =>
        ⟨c'', wE, e'', ltE, fun w => by
          rw [corE w, Nat.mod_eq_of_lt (decParent_lt inst w j)]
          unfold decParentFin; split_ifs <;> rfl, sz''⟩) with
  | ⟨c2, apW, e2, ltap, corap, sz2⟩ =>
  -- 3. Select α_p[ep]
  match c2.sSelectWire (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) (pEdgeWires_lt inst c2 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c2 _ (wM inst) _ w) hMlt
    apW ltap (svals := fun e w => decAlpha inst w (decParentFin inst w j) e) corap with
  | ⟨c3, apEpW, e3, ltapEp, corapEp, sz3⟩ =>
  -- 4. Select normSq[ep]
  have eB3 := hec.trans (e1.trans (e2.trans e3))
  match c3.sSelectVec (WOf inst) (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) (pEdgeWires_lt inst c3 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c3 _ (wM inst) _ w) hMlt
    bt.eNSqW (fun e b => Nat.lt_of_lt_of_le (bt.ltENSq e b) eB3.1)
    (svals := fun e _ => intToTwosNat (WOf inst) ((inst.edgeVec e).normSq : ℤ))
    (fun e w => by rw [eval_vec_ext eB3 (bt.eNSqW e) (bt.ltENSq e) w, bt.corENSq e w]) with
  | ⟨c4, nsqEpW, e4, ltnsqEp, cornsqEp, sz4⟩ =>
  -- 5. κ1 = if α_p[ep] then κ_p * normSq[ep] else κ_p
  have hkp_eq : ∀ w, (if h : decParent inst w j % 2 ^ wN inst < inst.n then
      intToTwosNat (WOf inst) (decKappa inst w ⟨decParent inst w j % 2 ^ wN inst, h⟩ : ℤ)
      else intToTwosNat (WOf inst) (decKappa inst w ⟨0, inst.hn⟩ : ℤ)) =
      intToTwosNat (WOf inst) (decKappa inst w (decParentFin inst w j) : ℤ) := fun w => by
    rw [Nat.mod_eq_of_lt (decParent_lt inst w j)]; unfold decParentFin; split_ifs <;> rfl
  have hapEp_eq : ∀ w, (if h : decPEdge inst w j % 2 ^ wM inst < inst.numEdges then
      decAlpha inst w (decParentFin inst w j) ⟨decPEdge inst w j % 2 ^ wM inst, h⟩
      else decAlpha inst w (decParentFin inst w j) ⟨0, inst.numEdges_pos⟩) =
      decAlpha inst w (decParentFin inst w j) (decPEdgeFin inst w j) := fun w => by
    rw [Nat.mod_eq_of_lt (decPEdge_lt inst w j)]; unfold decPEdgeFin; split_ifs <;> rfl
  have hnsqEp_eq : ∀ w, (if h : decPEdge inst w j % 2 ^ wM inst < inst.numEdges then
      intToTwosNat (WOf inst) ((inst.edgeVec ⟨decPEdge inst w j % 2 ^ wM inst, h⟩).normSq : ℤ)
      else intToTwosNat (WOf inst) ((inst.edgeVec ⟨0, inst.numEdges_pos⟩).normSq : ℤ)) =
      intToTwosNat (WOf inst) ((inst.edgeVec (decPEdgeFin inst w j)).normSq : ℤ) := fun w => by
    rw [Nat.mod_eq_of_lt (decPEdge_lt inst w j)]; unfold decPEdgeFin; split_ifs <;> rfl
  have e14 := e2.trans (e3.trans e4)
  match c4.sIntMul (WOf inst) kpW nsqEpW (fun i => Nat.lt_of_lt_of_le (ltkp i) e14.1) ltnsqEp
    (sa := fun w => (decKappa inst w (decParentFin inst w j) : ℤ))
    (sb := fun w => ((inst.edgeVec (decPEdgeFin inst w j)).normSq : ℤ))
    (fun w => by rw [eval_vec_ext e14 kpW ltkp w, corkp w, hkp_eq w])
    (fun w => by rw [cornsqEp w, hnsqEp_eq w]) with
  | ⟨c5, kpMulW, e5, ltkpMul, corkpMul, sz5⟩ =>
  have e35 := e4.trans e5
  have e15 := e14.trans e5
  let κ1Spec : (Fin (witnessLen inst) → Bool) → ℤ := fun w =>
    if decAlpha inst w (decParentFin inst w j) (decPEdgeFin inst w j) then
      (decKappa inst w (decParentFin inst w j) : ℤ) * ((inst.edgeVec (decPEdgeFin inst w j)).normSq : ℤ)
    else (decKappa inst w (decParentFin inst w j) : ℤ)
  match c5.sIntMux (WOf inst) apEpW (Nat.lt_of_lt_of_le ltapEp e35.1)
    (sc := fun w => decAlpha inst w (decParentFin inst w j) (decPEdgeFin inst w j))
    (fun w => by rw [e35.2 w apEpW ltapEp, corapEp w, hapEp_eq w])
    kpMulW kpW ltkpMul (fun i => Nat.lt_of_lt_of_le (ltkp i) e15.1)
    (sa := fun w => (decKappa inst w (decParentFin inst w j) : ℤ) * ((inst.edgeVec (decPEdgeFin inst w j)).normSq : ℤ))
    (sb := fun w => (decKappa inst w (decParentFin inst w j) : ℤ))
    corkpMul (fun w => by rw [eval_vec_ext e15 kpW ltkp w, corkp w, hkp_eq w]) with
  | ⟨c6, k1W, e6, ltk1, cork1, sz6⟩ =>
  -- 6. α1 e = xor (α_p e) (e.1 == decPEdge j)
  let α1Spec : Fin inst.numEdges → (Fin (witnessLen inst) → Bool) → Bool := fun e w =>
    xor (decAlpha inst w (decParentFin inst w j) e) (decide (e.1 = decPEdge inst w j))
  have e26 := e3.trans (e4.trans (e5.trans e6))
  match sBuildWireArray c6 inst.numEdges (wM inst + (9 * wM inst + 1) + 7) α1Spec
    (fun e c' hc' =>
      match c'.sConstVec (wM inst) e.1 with
      | ⟨c'1, wE, e'1, ltE, corE, sz'1⟩ =>
        match c'1.sEqVec (wM inst) wE
          (sliceWires (offPEdge inst + j.1 * wM inst) (wM inst)) ltE (pEdgeWires_lt inst c'1 j)
          (sa := fun _ => e.1) (sb := fun w => decPEdge inst w j)
          corE (fun w => eval_sliceWires c'1 _ (wM inst) _ w) with
        | ⟨c'2, eqEp, e'2, lteqEp, coreqEp, sz'2⟩ =>
          have eTo := e26.trans (hc'.trans (e'1.trans e'2))
          match c'2.sXor (apW e) eqEp (Nat.lt_of_lt_of_le (ltap e) eTo.1) lteqEp
            (spec₁ := fun w => decAlpha inst w (decParentFin inst w j) e)
            (spec₂ := fun w => decide (e.1 % 2 ^ wM inst = decPEdge inst w j % 2 ^ wM inst))
            (fun w => by rw [eTo.2 w (apW e) (ltap e), corap e w]) coreqEp with
          | ⟨c'3, xW, e'3, ltxW, corxW, sz'3⟩ =>
            ⟨c'3, xW, e'1.trans (e'2.trans e'3), ltxW, fun w => by
              rw [corxW w]
              have he_lt : e.1 < 2 ^ wM inst := lt_trans e.2 (nat_lt_two_pow_natBitLen inst.numEdges)
              rw [Nat.mod_eq_of_lt he_lt, Nat.mod_eq_of_lt (decPEdge_lt inst w j)], by omega⟩) with
  | ⟨c7, a1W, e7, lta1, cora1, sz7⟩ =>
  -- 7. Select α1[ec]
  match c7.sSelectWire (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst)) (cEdgeWires_lt inst c7 j)
    (sidx := fun w => decCEdge inst w j) (fun w => eval_sliceWires c7 _ (wM inst) _ w) hMlt
    a1W lta1 (svals := α1Spec) cora1 with
  | ⟨c8, a1EcW, e8, lta1Ec, cora1Ec, sz8⟩ =>
  -- 8. Select normSq[ec]
  have eB8 := eB3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))
  match c8.sSelectVec (WOf inst) (wM inst) inst.numEdges inst.numEdges_pos
    (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst)) (cEdgeWires_lt inst c8 j)
    (sidx := fun w => decCEdge inst w j) (fun w => eval_sliceWires c8 _ (wM inst) _ w) hMlt
    bt.eNSqW (fun e b => Nat.lt_of_lt_of_le (bt.ltENSq e b) eB8.1)
    (svals := fun e _ => intToTwosNat (WOf inst) ((inst.edgeVec e).normSq : ℤ))
    (fun e w => by rw [eval_vec_ext eB8 (bt.eNSqW e) (bt.ltENSq e) w, bt.corENSq e w]) with
  | ⟨c9, nsqEcW, e9, ltnsqEc, cornsqEc, sz9⟩ =>
  -- 9. κ2 = if α1[ec] then κ1 * normSq[ec] else κ1
  have ha1Ec_eq : ∀ w, (if h : decCEdge inst w j % 2 ^ wM inst < inst.numEdges then
      α1Spec ⟨decCEdge inst w j % 2 ^ wM inst, h⟩ w else α1Spec ⟨0, inst.numEdges_pos⟩ w) =
      α1Spec (decCEdgeFin inst w j) w := fun w => by
    rw [Nat.mod_eq_of_lt (decCEdge_lt inst w j)]; unfold decCEdgeFin; split_ifs <;> rfl
  have hnsqEc_eq : ∀ w, (if h : decCEdge inst w j % 2 ^ wM inst < inst.numEdges then
      intToTwosNat (WOf inst) ((inst.edgeVec ⟨decCEdge inst w j % 2 ^ wM inst, h⟩).normSq : ℤ)
      else intToTwosNat (WOf inst) ((inst.edgeVec ⟨0, inst.numEdges_pos⟩).normSq : ℤ)) =
      intToTwosNat (WOf inst) ((inst.edgeVec (decCEdgeFin inst w j)).normSq : ℤ) := fun w => by
    rw [Nat.mod_eq_of_lt (decCEdge_lt inst w j)]; unfold decCEdgeFin; split_ifs <;> rfl
  have e69 := e7.trans (e8.trans e9)
  match c9.sIntMul (WOf inst) k1W nsqEcW (fun i => Nat.lt_of_lt_of_le (ltk1 i) e69.1) ltnsqEc
    (sa := κ1Spec) (sb := fun w => ((inst.edgeVec (decCEdgeFin inst w j)).normSq : ℤ))
    (fun w => by rw [eval_vec_ext e69 k1W ltk1 w, cork1 w])
    (fun w => by rw [cornsqEc w, hnsqEc_eq w]) with
  | ⟨c10, k1MulW, e10, ltk1Mul, cork1Mul, sz10⟩ =>
  have e810 := e9.trans e10
  have e610 := e69.trans e10
  let κ2Spec : (Fin (witnessLen inst) → Bool) → ℤ := fun w =>
    if α1Spec (decCEdgeFin inst w j) w then
      κ1Spec w * ((inst.edgeVec (decCEdgeFin inst w j)).normSq : ℤ)
    else κ1Spec w
  match c10.sIntMux (WOf inst) a1EcW (Nat.lt_of_lt_of_le lta1Ec e810.1)
    (sc := fun w => α1Spec (decCEdgeFin inst w j) w)
    (fun w => by rw [e810.2 w a1EcW lta1Ec, cora1Ec w, ha1Ec_eq w])
    k1MulW k1W ltk1Mul (fun i => Nat.lt_of_lt_of_le (ltk1 i) e610.1)
    (sa := fun w => κ1Spec w * ((inst.edgeVec (decCEdgeFin inst w j)).normSq : ℤ))
    (sb := κ1Spec)
    cork1Mul (fun w => by rw [eval_vec_ext e610 k1W ltk1 w, cork1 w]) with
  | ⟨c11, k2W, e11, ltk2, cork2, sz11⟩ =>
  -- 10. Check κ_j == κ2
  have eB11 := eB8.trans (e9.trans (e10.trans e11))
  have hF11 : bt.falseW < c11.numWires := Nat.lt_of_lt_of_le bt.ltFalse eB11.1
  have hF11cor : ∀ w, c11.eval w bt.falseW hF11 = false := fun w => by
    rw [eB11.2 w bt.falseW bt.ltFalse, bt.corFalse w]
  match c11.sEqVec (WOf inst) (kappaWires inst bt.falseW j) k2W
    (kappaWires_lt inst c11 bt.falseW hF11 j) ltk2
    (sa := fun w => intToTwosNat (WOf inst) (decKappa inst w j : ℤ))
    (sb := fun w => intToTwosNat (WOf inst) (κ2Spec w))
    (fun w => eval_kappaWires inst c11 bt.falseW hF11 hF11cor j w) cork2 with
  | ⟨c12, eqK, e12, lteqK, coreqK, sz12⟩ =>
  -- 11. Check ∀ e, decAlpha j e == xor (α1 e) (e.1 == decCEdge j)
  have e712 := e8.trans (e9.trans (e10.trans (e11.trans e12)))
  match c12.sAll inst.numEdges (wM inst + (9 * wM inst + 1) + 7 + 8)
    (fun e w => decAlpha inst w j e == xor (α1Spec e w) (decide (e.1 = decCEdge inst w j)))
    (fun e c' hc' =>
      match c'.sConstVec (wM inst) e.1 with
      | ⟨c'1, wE, e'1, ltE, corE, sz'1⟩ =>
        match c'1.sEqVec (wM inst) wE
          (sliceWires (offCEdge inst + j.1 * wM inst) (wM inst)) ltE (cEdgeWires_lt inst c'1 j)
          (sa := fun _ => e.1) (sb := fun w => decCEdge inst w j)
          corE (fun w => eval_sliceWires c'1 _ (wM inst) _ w) with
        | ⟨c'2, eqEc, e'2, lteqEc, coreqEc, sz'2⟩ =>
          have eTo := e712.trans (hc'.trans (e'1.trans e'2))
          match c'2.sXor (a1W e) eqEc (Nat.lt_of_lt_of_le (lta1 e) eTo.1) lteqEc
            (spec₁ := α1Spec e) (spec₂ := fun w => decide (e.1 % 2 ^ wM inst = decCEdge inst w j % 2 ^ wM inst))
            (fun w => by rw [eTo.2 w (a1W e) (lta1 e), cora1 e w]) coreqEc with
          | ⟨c'3, xW, e'3, ltxW, corxW, sz'3⟩ =>
            match c'3.sIff (alphaWireIdx inst j e) xW (alphaWireIdx_lt inst c'3 j e) ltxW
              (spec₁ := fun w => decAlpha inst w j e)
              (spec₂ := fun w => xor (α1Spec e w) (decide (e.1 % 2 ^ wM inst = decCEdge inst w j % 2 ^ wM inst)))
              (fun w => eval_alphaWireIdx inst c'3 j e w) corxW with
            | ⟨c'4, iffW, e'4, ltiffW, coriffW, sz'4⟩ =>
              ⟨c'4, iffW, e'1.trans (e'2.trans (e'3.trans e'4)), ltiffW, fun w => by
                rw [coriffW w]
                have he_lt : e.1 < 2 ^ wM inst := lt_trans e.2 (nat_lt_two_pow_natBitLen inst.numEdges)
                rw [Nat.mod_eq_of_lt he_lt, Nat.mod_eq_of_lt (decCEdge_lt inst w j)], by omega⟩) with
  | ⟨c13, eqA, e13, lteqA, coreqA, sz13⟩ =>
  match c13.sAnd eqK eqA (Nat.lt_of_lt_of_le lteqK e13.1) lteqA
    (spec₁ := fun w => decide (intToTwosNat (WOf inst) (decKappa inst w j : ℤ) % 2 ^ WOf inst =
      intToTwosNat (WOf inst) (κ2Spec w) % 2 ^ WOf inst))
    (fun w => by rw [e13.2 w eqK lteqK, coreqK w]) coreqA with
  | ⟨c14, res, e14, ltRes, corRes, sz14⟩ =>
  { cb' := c14
    wire := res
    ext := e1.trans (e2.trans (e26.trans (e7.trans (e712.trans (e13.trans e14)))))
    lt := ltRes
    correct := fun w => by
      rw [corRes w]
      simp only [Nat.mod_eq_of_lt (intToTwosNat_lt (WOf inst) _)]
      rfl
    size_le := by
      unfold kaStepBudget
      linarith }

def buildKappaAlphaCheck (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c) :
    SWire c (kaCheckBudget inst) (kaOkSpec inst) :=
  let W := WOf inst
  have hFlt : bt.falseW < c.numWires := Nat.lt_of_lt_of_le bt.ltFalse hec.1
  have hFcor : ∀ w, c.eval w bt.falseW hFlt = false := fun w => by rw [hec.2 w bt.falseW bt.ltFalse, bt.corFalse w]
  let rK0 : SWire c (W + (9 * W + 1)) (fun w => decide (intToTwosNat W (decKappa inst w ⟨0, inst.hn⟩ : ℤ) = intToTwosNat W 1)) :=
    match c.sIntConst W 1 with
    | ⟨c1, w1, e1, lt1, cor1, sz1⟩ =>
      have hF1 : bt.falseW < c1.numWires := Nat.lt_of_lt_of_le hFlt e1.1
      have hF1cor : ∀ w, c1.eval w bt.falseW hF1 = false := fun w => by rw [e1.2 w bt.falseW hFlt, hFcor w]
      match c1.sEqVec W (kappaWires inst bt.falseW ⟨0, inst.hn⟩) w1
        (kappaWires_lt inst c1 bt.falseW hF1 _) lt1
        (sa := fun w => intToTwosNat W (decKappa inst w ⟨0, inst.hn⟩ : ℤ))
        (sb := fun _ => intToTwosNat W 1)
        (fun w => eval_kappaWires inst c1 bt.falseW hF1 hF1cor _ w) cor1 with
      | ⟨c2, wEq, e2, ltEq, corEq, sz2⟩ =>
        ⟨c2, wEq, e1.trans e2, ltEq, fun w => by
          rw [corEq w, Nat.mod_eq_of_lt (intToTwosNat_lt W _), Nat.mod_eq_of_lt (intToTwosNat_lt W _)],
         by omega⟩
  let r0 := sAndThen rK0 fun c1 _ =>
    c1.sAll inst.numEdges 1 (fun e w => !(decAlpha inst w ⟨0, inst.hn⟩ e))
      (fun e c' _ =>
        c'.sNot (alphaWireIdx inst ⟨0, inst.hn⟩ e) (alphaWireIdx_lt inst c' _ e)
          (fun w => eval_alphaWireIdx inst c' _ e w))
  let rAll := sAndThen r0 fun c1 e1 =>
    c1.sAll (inst.n - 1) (kaStepBudget inst)
      (fun idx w =>
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        let p := decParentFin inst w j
        let ep := decPEdgeFin inst w j
        let ec := decCEdgeFin inst w j
        let α1 : Fin inst.numEdges → Bool := fun e => xor (decAlpha inst w p e) (decide (e.1 = decPEdge inst w j))
        let κ1 : ℤ := if decAlpha inst w p ep then (decKappa inst w p : ℤ) * ((inst.edgeVec ep).normSq : ℤ)
                      else (decKappa inst w p : ℤ)
        let κ2 : ℤ := if α1 ec then κ1 * ((inst.edgeVec ec).normSq : ℤ) else κ1
        decide (intToTwosNat W (decKappa inst w j : ℤ) = intToTwosNat W κ2) &&
        decide (∀ e : Fin inst.numEdges,
          (decAlpha inst w j e == xor (α1 e) (decide (e.1 = decCEdge inst w j))) = true))
      (fun idx c' hc' => buildKAStep inst bt c' (hec.trans (e1.trans hc')) ⟨idx.1 + 1, by omega⟩)
  { cb' := rAll.cb'
    wire := rAll.wire
    ext := rAll.ext
    lt := rAll.lt
    correct := fun w => by
      rw [rAll.correct w]
      unfold kaOkSpec
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, fun idx => h3 idx⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, fun idx => h3 idx⟩
    size_le := rAll.size_le }

/-! ### Stage 4: Building Polytope Matrices `specA` and `specBint` -/

/-- A single polytope row `(a : Fin d → ℤ, b : Fin n → ℤ)` built in a `CircuitBuilder`. -/
structure SPolyRow (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst))
    (budget : ℕ) (specA1 : (Fin (witnessLen inst) → Bool) → Fin (dDim inst) → ℤ)
    (specB1 : (Fin (witnessLen inst) → Bool) → Fin inst.n → ℤ) where
  cb' : CircuitBuilder (witnessLen inst)
  aW : Fin (dDim inst) → Fin (WOf inst) → ℕ
  bW : Fin inst.n → Fin (WOf inst) → ℕ
  ext : cb.Extends cb'
  ltA : ∀ k b, aW k b < cb'.numWires
  ltB : ∀ m b, bW m b < cb'.numWires
  corA : ∀ k w, natVal (fun b => cb'.eval w (aW k b) (ltA k b)) = intToTwosNat (WOf inst) (specA1 w k) % 2 ^ WOf inst
  corB : ∀ m w, natVal (fun b => cb'.eval w (bW m b) (ltB m b)) = intToTwosNat (WOf inst) (specB1 w m) % 2 ^ WOf inst
  size_le : cb'.gates.size ≤ cb.gates.size + budget

def SPolyRow.weaken {inst : NormalizedConnInstance} {cb : CircuitBuilder (witnessLen inst)}
    {b1 b2 : ℕ} {sA sB} (r : SPolyRow inst cb b1 sA sB) (h : b1 ≤ b2) :
    SPolyRow inst cb b2 sA sB :=
  ⟨r.cb', r.aW, r.bW, r.ext, r.ltA, r.ltB, r.corA, r.corB, le_trans r.size_le (Nat.add_le_add_left h _)⟩

def diffDotRowBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst; let wn := wN inst
  W +
  dDim inst * (W + wn + 2 * (9 * wn + 1) + 2 * (7 * W) + subB W) +
  4 * (inst.n * (10 * wn + 7 * W + 1)) +
  negB W + 4 * gMulB W +
  inst.n * (wn + 2 * (9 * wn + 1) + 2 * (7 * W) + subB W)

/-- Build a single `diffDotRow` (`a` and `Bint`) from dynamic wire vectors `(g, i, p1, j, p2)` and constant `cζ`. -/
def buildDiffDotRow (inst : NormalizedConnInstance) (c : CircuitBuilder (witnessLen inst))
    (gRe gIm : Fin (WOf inst) → ℕ)
    (hgRe : ∀ b, gRe b < c.numWires) (hgIm : ∀ b, gIm b < c.numWires)
    {sg : (Fin (witnessLen inst) → Bool) → GaussianInt}
    (hsgRe : ∀ w, natVal (fun b => c.eval w (gRe b) (hgRe b)) = intToTwosNat (WOf inst) (sg w).re % 2 ^ WOf inst)
    (hsgIm : ∀ w, natVal (fun b => c.eval w (gIm b) (hgIm b)) = intToTwosNat (WOf inst) (sg w).im % 2 ^ WOf inst)
    (iW jW : Fin (wN inst) → ℕ)
    (hiW : ∀ b, iW b < c.numWires) (hjW : ∀ b, jW b < c.numWires)
    {si sj : (Fin (witnessLen inst) → Bool) → Fin inst.n}
    (hsi : ∀ w, natVal (fun b => c.eval w (iW b) (hiW b)) = (si w).1 % 2 ^ wN inst)
    (hsj : ∀ w, natVal (fun b => c.eval w (jW b) (hjW b)) = (sj w).1 % 2 ^ wN inst)
    (p1Re p1Im p2Re p2Im : Fin (WOf inst) → ℕ)
    (hp1Re : ∀ b, p1Re b < c.numWires) (hp1Im : ∀ b, p1Im b < c.numWires)
    (hp2Re : ∀ b, p2Re b < c.numWires) (hp2Im : ∀ b, p2Im b < c.numWires)
    {sp1 sp2 : (Fin (witnessLen inst) → Bool) → GaussianInt}
    (hsp1Re : ∀ w, natVal (fun b => c.eval w (p1Re b) (hp1Re b)) = intToTwosNat (WOf inst) (sp1 w).re % 2 ^ WOf inst)
    (hsp1Im : ∀ w, natVal (fun b => c.eval w (p1Im b) (hp1Im b)) = intToTwosNat (WOf inst) (sp1 w).im % 2 ^ WOf inst)
    (hsp2Re : ∀ w, natVal (fun b => c.eval w (p2Re b) (hp2Re b)) = intToTwosNat (WOf inst) (sp2 w).re % 2 ^ WOf inst)
    (hsp2Im : ∀ w, natVal (fun b => c.eval w (p2Im b) (hp2Im b)) = intToTwosNat (WOf inst) (sp2 w).im % 2 ^ WOf inst)
    (cζ : ℤ) :
    SPolyRow inst c (diffDotRowBudget inst)
      (fun w => (diffDotRow inst (decZ inst w) (sg w) (si w) (sp1 w) (sj w) (sp2 w) cζ).a)
      (fun w => diffDotBint inst (decZ inst w) (sg w) (si w) (sp1 w) (sj w) (sp2 w)) :=
  let W := WOf inst; let wn := wN inst
  have hNlt : inst.n ≤ 2 ^ wn := le_of_lt (nat_lt_two_pow_natBitLen inst.n)
  -- Shared zero vector
  match c.sIntConst W 0 with
  | ⟨c0, zeroW, e0, ltZero, corZero, sz0⟩ =>
  -- 1. Build aW : Fin d → Fin W → ℕ
  let perA := W + wn + 2 * (9 * wn + 1) + 2 * (7 * W) + subB W
  match c0.sBuildVecArray (dDim inst) W perA
    (fun k w => intToTwosNat W ((diffDotRow inst (decZ inst w) (sg w) (si w) (sp1 w) (sj w) (sp2 w) cζ).a k))
    (fun k c' hc' =>
      if hk : k.1 = 2 * inst.n - 2 then
        match c'.sIntConst W cζ with
        | ⟨c1, wC, e1, ltC, corC, sz1⟩ =>
          ⟨c1, wC, e1, ltC, fun w => by
            rw [corC w]
            unfold diffDotRow; dsimp only
            have h1 : ∀ (q : Fin inst.n), ¬ (q.1 ≠ 0 ∧ 2 * inst.n - 2 = 2 * (q.1 - 1)) := fun q ⟨hq0, heq⟩ => by
              have := q.2; omega
            have h2 : ∀ (q : Fin inst.n), ¬ (q.1 ≠ 0 ∧ 2 * inst.n - 2 = 2 * (q.1 - 1) + 1) := fun q ⟨hq0, heq⟩ => by
              have := q.2; omega
            simp only [hk, h1 (si w), h2 (si w), h1 (sj w), h2 (sj w), ↓reduceIte, add_zero, sub_zero], by omega⟩
      else
        let mIdx : ℕ := k.1 / 2 + 1
        have hmLt : mIdx < inst.n := by have := k.2; unfold dDim at this; omega
        have hmPow : mIdx < 2 ^ wn := lt_trans hmLt (nat_lt_two_pow_natBitLen inst.n)
        have eBase := e0.trans hc'
        let valW : Fin W → ℕ := if k.1 % 2 = 0 then gRe else gIm
        let sVal : (Fin (witnessLen inst) → Bool) → ℤ := fun w => if k.1 % 2 = 0 then (sg w).re else (sg w).im
        have hValLt : ∀ b, valW b < c'.numWires := fun b => by
          dsimp only [valW]; split_ifs
          · exact Nat.lt_of_lt_of_le (hgRe b) eBase.1
          · exact Nat.lt_of_lt_of_le (hgIm b) eBase.1
        have hValCor : ∀ w, natVal (fun b => c'.eval w (valW b) (hValLt b)) = intToTwosNat W (sVal w) % 2 ^ W := fun w => by
          dsimp only [valW, sVal]; split_ifs
          · rw [eval_vec_ext eBase gRe hgRe w, hsgRe w]
          · rw [eval_vec_ext eBase gIm hgIm w, hsgIm w]
        match c'.sConstVec wn mIdx with
        | ⟨c1, wM_, e1, ltM, corM, sz1⟩ =>
        have eB1 := eBase.trans e1
        match c1.sEqVec wn iW wM_ (fun b => Nat.lt_of_lt_of_le (hiW b) eB1.1) ltM
          (sa := fun w => (si w).1) (sb := fun _ => mIdx)
          (fun w => by rw [eval_vec_ext eB1 iW hiW w, hsi w]) corM with
        | ⟨c2, eqI, e2, lteqI, coreqI, sz2⟩ =>
        have eB2 := eB1.trans e2
        match c2.sEqVec wn jW wM_ (fun b => Nat.lt_of_lt_of_le (hjW b) eB2.1) (fun b => Nat.lt_of_lt_of_le (ltM b) e2.1)
          (sa := fun w => (sj w).1) (sb := fun _ => mIdx)
          (fun w => by rw [eval_vec_ext eB2 jW hjW w, hsj w])
          (fun w => by rw [eval_vec_ext e2 wM_ ltM w, corM w]) with
        | ⟨c3, eqJ, e3, lteqJ, coreqJ, sz3⟩ =>
        have eC3 := e1.trans (e2.trans e3)
        have e03 := hc'.trans eC3
        match c3.sIntMux W eqI (Nat.lt_of_lt_of_le lteqI e3.1)
          (sc := fun w => decide ((si w).1 % 2 ^ wn = mIdx % 2 ^ wn))
          (fun w => by rw [e3.2 w eqI lteqI, coreqI w])
          valW zeroW (fun b => Nat.lt_of_lt_of_le (hValLt b) eC3.1) (fun b => Nat.lt_of_lt_of_le (ltZero b) e03.1)
          (sa := sVal) (sb := fun _ => 0)
          (fun w => by rw [eval_vec_ext eC3 valW hValLt w, hValCor w])
          (fun w => by rw [eval_vec_ext e03 zeroW ltZero w, corZero w]) with
        | ⟨c4, tI, e4, lttI, cortI, sz4⟩ =>
        have eC4 := eC3.trans e4
        have e04 := e03.trans e4
        match c4.sIntMux W eqJ (Nat.lt_of_lt_of_le lteqJ e4.1)
          (sc := fun w => decide ((sj w).1 % 2 ^ wn = mIdx % 2 ^ wn))
          (fun w => by rw [e4.2 w eqJ lteqJ, coreqJ w])
          valW zeroW (fun b => Nat.lt_of_lt_of_le (hValLt b) eC4.1) (fun b => Nat.lt_of_lt_of_le (ltZero b) e04.1)
          (sa := sVal) (sb := fun _ => 0)
          (fun w => by rw [eval_vec_ext eC4 valW hValLt w, hValCor w])
          (fun w => by rw [eval_vec_ext e04 zeroW ltZero w, corZero w]) with
        | ⟨c5, tJ, e5, lttJ, cortJ, sz5⟩ =>
        match c5.sIntSub W tI tJ (fun b => Nat.lt_of_lt_of_le (lttI b) e5.1) lttJ
          (sa := fun w => if decide ((si w).1 % 2 ^ wn = mIdx % 2 ^ wn) then sVal w else 0)
          (sb := fun w => if decide ((sj w).1 % 2 ^ wn = mIdx % 2 ^ wn) then sVal w else 0)
          (fun w => by rw [eval_vec_ext e5 tI lttI w, cortI w]) cortJ with
        | ⟨c6, diffW, e6, ltdiff, cordiff, sz6⟩ =>
          ⟨c6, diffW, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), ltdiff, fun w => by
            rw [cordiff w]
            congr 1; congr 1
            have hmi : (si w).1 % 2 ^ wn = (si w).1 :=
              Nat.mod_eq_of_lt (lt_trans (si w).2 (nat_lt_two_pow_natBitLen inst.n))
            have hmj : (sj w).1 % 2 ^ wn = (sj w).1 :=
              Nat.mod_eq_of_lt (lt_trans (sj w).2 (nat_lt_two_pow_natBitLen inst.n))
            have hmm : mIdx % 2 ^ wn = mIdx := Nat.mod_eq_of_lt hmPow
            dsimp only
            rw [hmi, hmj, hmm]
            unfold diffDotRow; dsimp only [sVal]
            simp only [hk, ↓reduceIte, zero_add]
            by_cases heven : k.1 % 2 = 0
            · have hi1 : ((si w).1 ≠ 0 ∧ k.1 = 2 * ((si w).1 - 1)) ↔ (si w).1 = mIdx := by dsimp [mIdx]; omega
              have hj1 : ((sj w).1 ≠ 0 ∧ k.1 = 2 * ((sj w).1 - 1)) ↔ (sj w).1 = mIdx := by dsimp [mIdx]; omega
              have hi2 : ¬ ((si w).1 ≠ 0 ∧ k.1 = 2 * ((si w).1 - 1) + 1) := by omega
              have hj2 : ¬ ((sj w).1 ≠ 0 ∧ k.1 = 2 * ((sj w).1 - 1) + 1) := by omega
              simp only [heven, ↓reduceIte, hi1, hj1, hi2, hj2, add_zero, sub_zero, decide_eq_true_eq]
            · have hi2 : ((si w).1 ≠ 0 ∧ k.1 = 2 * ((si w).1 - 1) + 1) ↔ (si w).1 = mIdx := by dsimp [mIdx]; omega
              have hj2 : ((sj w).1 ≠ 0 ∧ k.1 = 2 * ((sj w).1 - 1) + 1) ↔ (sj w).1 = mIdx := by dsimp [mIdx]; omega
              have hi1 : ¬ ((si w).1 ≠ 0 ∧ k.1 = 2 * ((si w).1 - 1)) := by omega
              have hj1 : ¬ ((sj w).1 ≠ 0 ∧ k.1 = 2 * ((sj w).1 - 1)) := by omega
              simp only [heven, ↓reduceIte, hi1, hj1, hi2, hj2, zero_add, sub_zero, decide_eq_true_eq],
           by dsimp only [perA, subB]; omega⟩) with
  | ⟨cA, aW, eA, ltA, corA, szA⟩ =>
  -- 2. Compute v1 = (g.conj * z (si w) * sp1).re and v2 = (g.conj * z (sj w) * sp2).re
  have eBA := e0.trans eA
  match cA.sSelectVec W wn inst.n inst.hn iW (fun b => Nat.lt_of_lt_of_le (hiW b) eBA.1)
    (sidx := fun w => (si w).1) (fun w => by rw [eval_vec_ext eBA iW hiW w, hsi w]) hNlt
    (zReWires inst) (zReWires_lt inst cA) (svals := fun k w => intToTwosNat W (decZ inst w k).re)
    (fun k w => eval_zReWires inst cA k w) with
  | ⟨c1, ziRe, e1, ltziRe, corziRe, sz1⟩ =>
  have eB1 := eBA.trans e1
  match c1.sSelectVec W wn inst.n inst.hn iW (fun b => Nat.lt_of_lt_of_le (hiW b) eB1.1)
    (sidx := fun w => (si w).1) (fun w => by rw [eval_vec_ext eB1 iW hiW w, hsi w]) hNlt
    (zImWires inst) (zImWires_lt inst c1) (svals := fun k w => intToTwosNat W (decZ inst w k).im)
    (fun k w => eval_zImWires inst c1 k w) with
  | ⟨c2, ziIm, e2, ltziIm, corziIm, sz2⟩ =>
  have eB2 := eB1.trans e2
  match c2.sSelectVec W wn inst.n inst.hn jW (fun b => Nat.lt_of_lt_of_le (hjW b) eB2.1)
    (sidx := fun w => (sj w).1) (fun w => by rw [eval_vec_ext eB2 jW hjW w, hsj w]) hNlt
    (zReWires inst) (zReWires_lt inst c2) (svals := fun k w => intToTwosNat W (decZ inst w k).re)
    (fun k w => eval_zReWires inst c2 k w) with
  | ⟨c3, zjRe, e3, ltzjRe, corzjRe, sz3⟩ =>
  have eB3 := eB2.trans e3
  match c3.sSelectVec W wn inst.n inst.hn jW (fun b => Nat.lt_of_lt_of_le (hjW b) eB3.1)
    (sidx := fun w => (sj w).1) (fun w => by rw [eval_vec_ext eB3 jW hjW w, hsj w]) hNlt
    (zImWires inst) (zImWires_lt inst c3) (svals := fun k w => intToTwosNat W (decZ inst w k).im)
    (fun k w => eval_zImWires inst c3 k w) with
  | ⟨c4, zjIm, e4, ltzjIm, corzjIm, sz4⟩ =>
  have eB4 := eB3.trans e4
  match c4.sIntNeg W gIm (fun b => Nat.lt_of_lt_of_le (hgIm b) eB4.1)
    (sa := fun w => (sg w).im) (fun w => by rw [eval_vec_ext eB4 gIm hgIm w, hsgIm w]) with
  | ⟨c5, gcIm, e5, ltgcIm, corgcIm, sz5⟩ =>
  have hsel_fin : ∀ (q : Fin inst.n) (f : Fin inst.n → ℕ),
      (if h : q.1 % 2 ^ wn < inst.n then f ⟨q.1 % 2 ^ wn, h⟩ else f ⟨0, inst.hn⟩) = f q := by
    intro q f
    have hm : q.1 % 2 ^ wn = q.1 := Nat.mod_eq_of_lt (lt_trans q.2 (nat_lt_two_pow_natBitLen inst.n))
    simp [hm]
  have eB5 := eB4.trans e5
  have e15 := e2.trans (e3.trans (e4.trans e5))
  have e25 := e3.trans (e4.trans e5)
  match sGaussMul c5 W gRe gcIm ziRe ziIm
    (fun b => Nat.lt_of_lt_of_le (hgRe b) eB5.1) ltgcIm
    (fun b => Nat.lt_of_lt_of_le (ltziRe b) e15.1)
    (fun b => Nat.lt_of_lt_of_le (ltziIm b) e25.1)
    (sa := fun w => (sg w).conj) (sb := fun w => decZ inst w (si w))
    (fun w => by rw [eval_vec_ext eB5 gRe hgRe w, hsgRe w]; rfl)
    (fun w => by rw [corgcIm w]; rfl)
    (fun w => by
      rw [eval_vec_ext e15 ziRe ltziRe w, corziRe w]
      exact congrArg (· % 2 ^ W) (hsel_fin (si w) (fun r => intToTwosNat W (decZ inst w r).re)))
    (fun w => by
      rw [eval_vec_ext e25 ziIm ltziIm w, corziIm w]
      exact congrArg (· % 2 ^ W) (hsel_fin (si w) (fun r => intToTwosNat W (decZ inst w r).im))) with
  | ⟨c6, gziRe, gziIm, e6, ltgziRe, ltgziIm, corgziRe, corgziIm, sz6⟩ =>
  have eB6 := eB5.trans e6
  match sGaussMul c6 W gziRe gziIm p1Re p1Im ltgziRe ltgziIm
    (fun b => Nat.lt_of_lt_of_le (hp1Re b) eB6.1)
    (fun b => Nat.lt_of_lt_of_le (hp1Im b) eB6.1)
    (sa := fun w => (sg w).conj * decZ inst w (si w)) (sb := sp1)
    corgziRe corgziIm
    (fun w => by rw [eval_vec_ext eB6 p1Re hp1Re w, hsp1Re w])
    (fun w => by rw [eval_vec_ext eB6 p1Im hp1Im w, hsp1Im w]) with
  | ⟨c7, v1Re, _, e7, ltv1Re, _, corv1Re, _, sz7⟩ =>
  have eB7 := eB6.trans e7
  have e57 := e6.trans e7
  have e37 := e4.trans (e5.trans e57)
  have e47 := e5.trans e57
  match sGaussMul c7 W gRe gcIm zjRe zjIm
    (fun b => Nat.lt_of_lt_of_le (hgRe b) eB7.1)
    (fun b => Nat.lt_of_lt_of_le (ltgcIm b) e57.1)
    (fun b => Nat.lt_of_lt_of_le (ltzjRe b) e37.1)
    (fun b => Nat.lt_of_lt_of_le (ltzjIm b) e47.1)
    (sa := fun w => (sg w).conj) (sb := fun w => decZ inst w (sj w))
    (fun w => by rw [eval_vec_ext eB7 gRe hgRe w, hsgRe w]; rfl)
    (fun w => by rw [eval_vec_ext e57 gcIm ltgcIm w, corgcIm w]; rfl)
    (fun w => by
      rw [eval_vec_ext e37 zjRe ltzjRe w, corzjRe w]
      exact congrArg (· % 2 ^ W) (hsel_fin (sj w) (fun r => intToTwosNat W (decZ inst w r).re)))
    (fun w => by
      rw [eval_vec_ext e47 zjIm ltzjIm w, corzjIm w]
      exact congrArg (· % 2 ^ W) (hsel_fin (sj w) (fun r => intToTwosNat W (decZ inst w r).im))) with
  | ⟨c8, gzjRe, gzjIm, e8, ltgzjRe, ltgzjIm, corgzjRe, corgzjIm, sz8⟩ =>
  have eB8 := eB7.trans e8
  match sGaussMul c8 W gzjRe gzjIm p2Re p2Im ltgzjRe ltgzjIm
    (fun b => Nat.lt_of_lt_of_le (hp2Re b) eB8.1)
    (fun b => Nat.lt_of_lt_of_le (hp2Im b) eB8.1)
    (sa := fun w => (sg w).conj * decZ inst w (sj w)) (sb := sp2)
    corgzjRe corgzjIm
    (fun w => by rw [eval_vec_ext eB8 p2Re hp2Re w, hsp2Re w])
    (fun w => by rw [eval_vec_ext eB8 p2Im hp2Im w, hsp2Im w]) with
  | ⟨c9, v2Re, _, e9, ltv2Re, _, corv2Re, _, sz9⟩ =>
  -- 3. Build bW : Fin n → Fin W → ℕ
  let perB := wn + 2 * (9 * wn + 1) + 2 * (7 * W) + subB W
  have eB9 := eB8.trans e9
  have e09 := eA.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))))
  have e79 := e8.trans e9
  match c9.sBuildVecArray inst.n W perB
    (fun m w => intToTwosNat W (diffDotBint inst (decZ inst w) (sg w) (si w) (sp1 w) (sj w) (sp2 w) m))
    (fun m c' hc' =>
      match c'.sConstVec wn m.1 with
      | ⟨c'1, wM_, e'1, ltM, corM, sz'1⟩ =>
      have eTo1 := eB9.trans (hc'.trans e'1)
      match c'1.sEqVec wn jW wM_ (fun b => Nat.lt_of_lt_of_le (hjW b) eTo1.1) ltM
        (sa := fun w => (sj w).1) (sb := fun _ => m.1)
        (fun w => by rw [eval_vec_ext eTo1 jW hjW w, hsj w]) corM with
      | ⟨c'2, eqJ, e'2, lteqJ, coreqJ, sz'2⟩ =>
      have eTo2 := eTo1.trans e'2
      match c'2.sEqVec wn iW wM_ (fun b => Nat.lt_of_lt_of_le (hiW b) eTo2.1)
        (fun b => Nat.lt_of_lt_of_le (ltM b) e'2.1)
        (sa := fun w => (si w).1) (sb := fun _ => m.1)
        (fun w => by rw [eval_vec_ext eTo2 iW hiW w, hsi w])
        (fun w => by rw [eval_vec_ext e'2 wM_ ltM w, corM w]) with
      | ⟨c'3, eqI, e'3, lteqI, coreqI, sz'3⟩ =>
      have e93 := hc'.trans (e'1.trans (e'2.trans e'3))
      have e03 := e09.trans e93
      match c'3.sIntMux W eqJ (Nat.lt_of_lt_of_le lteqJ e'3.1)
        (sc := fun w => decide ((sj w).1 % 2 ^ wn = m.1 % 2 ^ wn))
        (fun w => by rw [e'3.2 w eqJ lteqJ, coreqJ w])
        v2Re zeroW (fun b => Nat.lt_of_lt_of_le (ltv2Re b) e93.1) (fun b => Nat.lt_of_lt_of_le (ltZero b) e03.1)
        (sa := fun w => ((sg w).conj * decZ inst w (sj w) * sp2 w).re) (sb := fun _ => 0)
        (fun w => by rw [eval_vec_ext e93 v2Re ltv2Re w, corv2Re w])
        (fun w => by rw [eval_vec_ext e03 zeroW ltZero w, corZero w]) with
      | ⟨c'4, tJ, e'4, lttJ, cortJ, sz'4⟩ =>
      have e74 := e79.trans (e93.trans e'4)
      have e04 := e03.trans e'4
      match c'4.sIntMux W eqI (Nat.lt_of_lt_of_le lteqI e'4.1)
        (sc := fun w => decide ((si w).1 % 2 ^ wn = m.1 % 2 ^ wn))
        (fun w => by rw [e'4.2 w eqI lteqI, coreqI w])
        v1Re zeroW (fun b => Nat.lt_of_lt_of_le (ltv1Re b) e74.1) (fun b => Nat.lt_of_lt_of_le (ltZero b) e04.1)
        (sa := fun w => ((sg w).conj * decZ inst w (si w) * sp1 w).re) (sb := fun _ => 0)
        (fun w => by rw [eval_vec_ext e74 v1Re ltv1Re w, corv1Re w])
        (fun w => by rw [eval_vec_ext e04 zeroW ltZero w, corZero w]) with
      | ⟨c'5, tI, e'5, lttI, cortI, sz'5⟩ =>
      match c'5.sIntSub W tJ tI (fun b => Nat.lt_of_lt_of_le (lttJ b) e'5.1) lttI
        (sa := fun w => if decide ((sj w).1 % 2 ^ wn = m.1 % 2 ^ wn) then ((sg w).conj * decZ inst w (sj w) * sp2 w).re else 0)
        (sb := fun w => if decide ((si w).1 % 2 ^ wn = m.1 % 2 ^ wn) then ((sg w).conj * decZ inst w (si w) * sp1 w).re else 0)
        (fun w => by rw [eval_vec_ext e'5 tJ lttJ w, cortJ w]) cortI with
      | ⟨c'6, diffW, e'6, ltdiff, cordiff, sz'6⟩ =>
        ⟨c'6, diffW, e'1.trans (e'2.trans (e'3.trans (e'4.trans (e'5.trans e'6)))), ltdiff, fun w => by
          rw [cordiff w]
          congr 1; congr 1
          have hmi : (si w).1 % 2 ^ wn = (si w).1 :=
            Nat.mod_eq_of_lt (lt_trans (si w).2 (nat_lt_two_pow_natBitLen inst.n))
          have hmj : (sj w).1 % 2 ^ wn = (sj w).1 :=
            Nat.mod_eq_of_lt (lt_trans (sj w).2 (nat_lt_two_pow_natBitLen inst.n))
          have hmm : m.1 % 2 ^ wn = m.1 :=
            Nat.mod_eq_of_lt (lt_trans m.2 (nat_lt_two_pow_natBitLen inst.n))
          dsimp only
          rw [hmi, hmj, hmm]
          unfold diffDotBint
          have hfi : ((si w).1 = m.1) ↔ (m = si w) := ⟨fun h => Fin.ext h.symm, fun h => by subst h; rfl⟩
          have hfj : ((sj w).1 = m.1) ↔ (m = sj w) := ⟨fun h => Fin.ext h.symm, fun h => by subst h; rfl⟩
          simp [hfi, hfj], by dsimp only [perB, subB]; omega⟩) with
  | ⟨cB, bW, eB, ltB, corB, szB⟩ =>
  have eAB := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans eB))))))))
  { cb' := cB
    aW := aW
    bW := bW
    ext := e0.trans (eA.trans eAB)
    ltA := fun k b => Nat.lt_of_lt_of_le (ltA k b) eAB.1
    ltB := ltB
    corA := fun k w => by rw [eval_vec_ext eAB (aW k) (ltA k) w, corA k w]
    corB := corB
    size_le := by
      unfold diffDotRowBudget
      dsimp only [W, wn, perA, perB] at *
      linarith }

/-- Row budget covering all 4 row kinds (contact, separation, marginLow, marginHigh). -/
def polyRowBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst; let wn := wN inst; let wm := wM inst
  let contactB :=
    2 * (inst.n * (10 * wn + 7 * W + 1)) +
    6 * (inst.numEdges * (10 * wm + 7 * W + 1)) +
    gMulB W + negB W + wn + (2 * wn + (21 * wn + 2) + 7 * wn) + diffDotRowBudget inst
  let sepB :=
    8 * (3 * W + 3 * (10 * 2 + 7 * W + 1)) +
    2 * (gMulB W + negB W) +
    6 * (7 * W) + 2 * wn + 2 * (7 * wn) + 4 * W + diffDotRowBudget inst
  let marginB := (dDim inst + inst.n) * W
  contactB + sepB + marginB

/-- Build a single contact row (`ℓ < 4*(n-1)`). -/
def buildContactRow (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c)
    (j : Fin inst.n) (sub : ℕ) :
    SPolyRow inst c (polyRowBudget inst)
      (fun w =>
        let z := decZ inst w; let i := decParentFin inst w j
        let eP := inst.allEdges.get (decPEdgeFin inst w j)
        let eC := inst.allEdges.get (decCEdgeFin inst w j)
        let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
        match sub with
        | 0 => (diffDotRow inst z gPerp i eP.a j eC.a 0).a
        | 1 => (diffDotRow inst z gPerp j eC.a i eP.a 0).a
        | 2 => (diffDotRow inst z gPar j eC.a i eP.a (-1)).a
        | _ => (diffDotRow inst z gPar i eP.b j eC.b (-1)).a)
      (fun w =>
        let z := decZ inst w; let i := decParentFin inst w j
        let eP := inst.allEdges.get (decPEdgeFin inst w j)
        let eC := inst.allEdges.get (decCEdgeFin inst w j)
        let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
        match sub with
        | 0 => diffDotBint inst z gPerp i eP.a j eC.a
        | 1 => diffDotBint inst z gPerp j eC.a i eP.a
        | 2 => diffDotBint inst z gPar j eC.a i eP.a
        | _ => diffDotBint inst z gPar i eP.b j eC.b) :=
  let W := WOf inst; let wn := wN inst; let wm := wM inst
  have hNlt : inst.n ≤ 2 ^ wn := le_of_lt (nat_lt_two_pow_natBitLen inst.n)
  have hMlt : inst.numEdges ≤ 2 ^ wm := le_of_lt (nat_lt_two_pow_natBitLen inst.numEdges)
  -- Select z_i, eP.vec, eP.a/b, eC.a/b
  match c.sSelectVec W wn inst.n inst.hn
    (sliceWires (offParent inst + j.1 * wn) wn) (parentWires_lt inst c j)
    (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c _ wn _ w) hNlt
    (zReWires inst) (zReWires_lt inst c) (svals := fun k w => intToTwosNat W (decZ inst w k).re)
    (fun k w => eval_zReWires inst c k w) with
  | ⟨c1, ziRe, e1, ltziRe, corziRe, sz1⟩ =>
  match c1.sSelectVec W wn inst.n inst.hn
    (sliceWires (offParent inst + j.1 * wn) wn) (parentWires_lt inst c1 j)
    (sidx := fun w => decParent inst w j) (fun w => eval_sliceWires c1 _ wn _ w) hNlt
    (zImWires inst) (zImWires_lt inst c1) (svals := fun k w => intToTwosNat W (decZ inst w k).im)
    (fun k w => eval_zImWires inst c1 k w) with
  | ⟨c2, ziIm, e2, ltziIm, corziIm, sz2⟩ =>
  have eB2 := hec.trans (e1.trans e2)
  match c2.sSelectVec W wm inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wm) wm) (pEdgeWires_lt inst c2 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c2 _ wm _ w) hMlt
    bt.eVReW (fun e b => Nat.lt_of_lt_of_le (bt.ltEVRe e b) eB2.1)
    (svals := fun e _ => intToTwosNat W (inst.allEdges.get e).vec.re)
    (fun e w => by rw [eval_vec_ext eB2 (bt.eVReW e) (bt.ltEVRe e) w, bt.corEVRe e w]) with
  | ⟨c3, vRe, e3, ltvRe, corvRe, sz3⟩ =>
  have eB3 := eB2.trans e3
  match c3.sSelectVec W wm inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wm) wm) (pEdgeWires_lt inst c3 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c3 _ wm _ w) hMlt
    bt.eVImW (fun e b => Nat.lt_of_lt_of_le (bt.ltEVIm e b) eB3.1)
    (svals := fun e _ => intToTwosNat W (inst.allEdges.get e).vec.im)
    (fun e w => by rw [eval_vec_ext eB3 (bt.eVImW e) (bt.ltEVIm e) w, bt.corEVIm e w]) with
  | ⟨c4, vIm, e4, ltvIm, corvIm, sz4⟩ =>
  have eB4 := eB3.trans e4
  -- Select eP endpoint (a for sub=0,1,2; b for sub≥3) and eC endpoint (a for sub=0,1,2; b for sub≥3)
  let useB : Bool := decide (sub ≥ 3)
  let pTabRe := if useB then bt.eBReW else bt.eAReW
  let pTabIm := if useB then bt.eBImW else bt.eAImW
  have hpTabRe_lt : ∀ e b, pTabRe e b < c4.numWires := fun e b => by
    dsimp only [pTabRe]; split_ifs
    · exact Nat.lt_of_lt_of_le (bt.ltEBRe e b) eB4.1
    · exact Nat.lt_of_lt_of_le (bt.ltEARe e b) eB4.1
  have hpTabIm_lt : ∀ e b, pTabIm e b < c4.numWires := fun e b => by
    dsimp only [pTabIm]; split_ifs
    · exact Nat.lt_of_lt_of_le (bt.ltEBIm e b) eB4.1
    · exact Nat.lt_of_lt_of_le (bt.ltEAIm e b) eB4.1
  let ePt (e : IntEdge) : GaussianInt := if useB then e.b else e.a
  have hpTabRe_cor : ∀ e w, natVal (fun b => c4.eval w (pTabRe e b) (hpTabRe_lt e b)) =
      intToTwosNat W (ePt (inst.allEdges.get e)).re % 2 ^ W := fun e w => by
    dsimp only [pTabRe, ePt]; split_ifs
    · rw [eval_vec_ext eB4 (bt.eBReW e) (bt.ltEBRe e) w, bt.corEBRe e w]
    · rw [eval_vec_ext eB4 (bt.eAReW e) (bt.ltEARe e) w, bt.corEARe e w]
  have hpTabIm_cor : ∀ e w, natVal (fun b => c4.eval w (pTabIm e b) (hpTabIm_lt e b)) =
      intToTwosNat W (ePt (inst.allEdges.get e)).im % 2 ^ W := fun e w => by
    dsimp only [pTabIm, ePt]; split_ifs
    · rw [eval_vec_ext eB4 (bt.eBImW e) (bt.ltEBIm e) w, bt.corEBIm e w]
    · rw [eval_vec_ext eB4 (bt.eAImW e) (bt.ltEAIm e) w, bt.corEAIm e w]
  match c4.sSelectVec W wm inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wm) wm) (pEdgeWires_lt inst c4 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c4 _ wm _ w) hMlt
    pTabRe hpTabRe_lt (svals := fun e _ => intToTwosNat W (ePt (inst.allEdges.get e)).re) hpTabRe_cor with
  | ⟨c5, epRe, e5, ltepRe, corepRe, sz5⟩ =>
  match c5.sSelectVec W wm inst.numEdges inst.numEdges_pos
    (sliceWires (offPEdge inst + j.1 * wm) wm) (pEdgeWires_lt inst c5 j)
    (sidx := fun w => decPEdge inst w j) (fun w => eval_sliceWires c5 _ wm _ w) hMlt
    pTabIm (fun e b => Nat.lt_of_lt_of_le (hpTabIm_lt e b) e5.1)
    (svals := fun e _ => intToTwosNat W (ePt (inst.allEdges.get e)).im)
    (fun e w => by rw [eval_vec_ext e5 (pTabIm e) (hpTabIm_lt e) w, hpTabIm_cor e w]) with
  | ⟨c6, epIm, e6, ltepIm, corepIm, sz6⟩ =>
  have e46 := e5.trans e6
  match c6.sSelectVec W wm inst.numEdges inst.numEdges_pos
    (sliceWires (offCEdge inst + j.1 * wm) wm) (cEdgeWires_lt inst c6 j)
    (sidx := fun w => decCEdge inst w j) (fun w => eval_sliceWires c6 _ wm _ w) hMlt
    pTabRe (fun e b => Nat.lt_of_lt_of_le (hpTabRe_lt e b) e46.1)
    (svals := fun e _ => intToTwosNat W (ePt (inst.allEdges.get e)).re)
    (fun e w => by rw [eval_vec_ext e46 (pTabRe e) (hpTabRe_lt e) w, hpTabRe_cor e w]) with
  | ⟨c7, ecRe, e7, ltecRe, corecRe, sz7⟩ =>
  have e47 := e46.trans e7
  match c7.sSelectVec W wm inst.numEdges inst.numEdges_pos
    (sliceWires (offCEdge inst + j.1 * wm) wm) (cEdgeWires_lt inst c7 j)
    (sidx := fun w => decCEdge inst w j) (fun w => eval_sliceWires c7 _ wm _ w) hMlt
    pTabIm (fun e b => Nat.lt_of_lt_of_le (hpTabIm_lt e b) e47.1)
    (svals := fun e _ => intToTwosNat W (ePt (inst.allEdges.get e)).im)
    (fun e w => by rw [eval_vec_ext e47 (pTabIm e) (hpTabIm_lt e) w, hpTabIm_cor e w]) with
  | ⟨c8, ecIm, e8, ltecIm, corecIm, sz8⟩ =>
  -- Compute gPar = z_i * eP.vec
  have e18 := e2.trans (e3.trans (e4.trans (e47.trans e8)))
  have e28 := e3.trans (e4.trans (e47.trans e8))
  have e38 := e4.trans (e47.trans e8)
  have e48 := e47.trans e8
  match sGaussMul c8 W ziRe ziIm vRe vIm
    (fun b => Nat.lt_of_lt_of_le (ltziRe b) e18.1)
    (fun b => Nat.lt_of_lt_of_le (ltziIm b) e28.1)
    (fun b => Nat.lt_of_lt_of_le (ltvRe b) e38.1)
    (fun b => Nat.lt_of_lt_of_le (ltvIm b) e48.1)
    (sa := fun w => decZ inst w (decParentFin inst w j))
    (sb := fun w => (inst.allEdges.get (decPEdgeFin inst w j)).vec)
    (fun w => by
      rw [eval_vec_ext e18 ziRe ltziRe w, corziRe w]
      exact congrArg (· % 2 ^ W) (select_decParentFin inst w j (fun r => intToTwosNat W (decZ inst w r).re)))
    (fun w => by
      rw [eval_vec_ext e28 ziIm ltziIm w, corziIm w]
      exact congrArg (· % 2 ^ W) (select_decParentFin inst w j (fun r => intToTwosNat W (decZ inst w r).im)))
    (fun w => by
      rw [eval_vec_ext e38 vRe ltvRe w, corvRe w]
      exact congrArg (· % 2 ^ W) (select_decPEdgeFin inst w j (fun e => intToTwosNat W (inst.allEdges.get e).vec.re)))
    (fun w => by
      rw [eval_vec_ext e48 vIm ltvIm w, corvIm w]
      exact congrArg (· % 2 ^ W) (select_decPEdgeFin inst w j (fun e => intToTwosNat W (inst.allEdges.get e).vec.im))) with
  | ⟨c9, gpRe, gpIm, e9, ltgpRe, ltgpIm, corgpRe, corgpIm, sz9⟩ =>
  -- Also negate gpIm for gPerp = I * gPar = ⟨-gpIm, gpRe⟩
  match c9.sIntNeg W gpIm ltgpIm
    (sa := fun w => (decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec).im)
    corgpIm with
  | ⟨c10, ngpIm, e10, ltngpIm, corngpIm, sz10⟩ =>
  -- Constant wire vector for j.1
  match c10.sConstVec wn j.1 with
  | ⟨c11, jConstW, e11, ltjC, corjC, sz11⟩ =>
  -- Clamped parent index wire vector: (decParentFin inst w j).1
  match c11.sConstVec wn inst.n with
  | ⟨c12, nConstW, e12, ltnC, cornC, sz12⟩ =>
  match c12.sLtVec wn (sliceWires (offParent inst + j.1 * wn) wn) nConstW
    (parentWires_lt inst c12 j) ltnC
    (sa := fun w => decParent inst w j) (sb := fun _ => inst.n)
    (fun w => eval_sliceWires c12 _ wn _ w) cornC with
  | ⟨c13, ltN, e13, ltltN, corltN, sz13⟩ =>
  match c13.sConstVec wn 0 with
  | ⟨c14, zConstW, e14, ltzC, corzC, sz14⟩ =>
  match c14.sMuxVec wn ltN (Nat.lt_of_lt_of_le ltltN e14.1)
    (sc := fun w => decide (decParent inst w j % 2 ^ wn < inst.n % 2 ^ wn))
    (fun w => by rw [e14.2 w ltN ltltN, corltN w])
    (sliceWires (offParent inst + j.1 * wn) wn) zConstW
    (parentWires_lt inst c14 j) ltzC
    (sa := fun w => decParent inst w j) (sb := fun _ => 0)
    (fun w => eval_sliceWires c14 _ wn _ w) corzC with
  | ⟨c15, iSafeW, e15, ltiSafe, coriSafe, sz15⟩ =>
  have hiSafe_cor : ∀ w, natVal (fun b => c15.eval w (iSafeW b) (ltiSafe b)) =
      (decParentFin inst w j).1 % 2 ^ wn := fun w => by
    rw [coriSafe w, Nat.mod_eq_of_lt (decParent_lt inst w j),
        Nat.mod_eq_of_lt (show inst.n < 2 ^ wn from nat_lt_two_pow_natBitLen inst.n)]
    congr 1; simp only [decide_eq_true_eq, decParentFin]; split_ifs <;> rfl
  have eTail := e11.trans (e12.trans (e13.trans (e14.trans e15)))
  have e10_15 := eTail
  have e9_15 := e10.trans eTail
  have e8_15 := e9.trans e9_15
  have e7_15 := e8.trans e8_15
  have e6_15 := e7.trans e7_15
  have e5_15 := e6.trans e6_15
  have e11_15 := e12.trans (e13.trans (e14.trans e15))
  have hjC_cor : ∀ w, natVal (fun b => c15.eval w (jConstW b) (Nat.lt_of_lt_of_le (ltjC b) e11_15.1)) =
      j.1 % 2 ^ wn := fun w => by rw [eval_vec_ext e11_15 jConstW ltjC w, corjC w]
  have hgpRe_cor : ∀ w, natVal (fun b => c15.eval w (gpRe b) (Nat.lt_of_lt_of_le (ltgpRe b) e9_15.1)) =
      intToTwosNat W (decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec).re % 2 ^ W :=
    fun w => by rw [eval_vec_ext e9_15 gpRe ltgpRe w, corgpRe w]
  have hgpIm_cor : ∀ w, natVal (fun b => c15.eval w (gpIm b) (Nat.lt_of_lt_of_le (ltgpIm b) e9_15.1)) =
      intToTwosNat W (decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec).im % 2 ^ W :=
    fun w => by rw [eval_vec_ext e9_15 gpIm ltgpIm w, corgpIm w]
  have hngpIm_cor : ∀ w, natVal (fun b => c15.eval w (ngpIm b) (Nat.lt_of_lt_of_le (ltngpIm b) e10_15.1)) =
      intToTwosNat W (GaussianInt.I * decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec).re % 2 ^ W :=
    fun w => by
      rw [eval_vec_ext e10_15 ngpIm ltngpIm w, corngpIm w]
      congr 1; congr 1
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.I_re, GaussianInt.I_im]; ring
  have hgpRe_perp : ∀ w, natVal (fun b => c15.eval w (gpRe b) (Nat.lt_of_lt_of_le (ltgpRe b) e9_15.1)) =
      intToTwosNat W (GaussianInt.I * decZ inst w (decParentFin inst w j) * (inst.allEdges.get (decPEdgeFin inst w j)).vec).im % 2 ^ W :=
    fun w => by
      rw [hgpRe_cor w]
      congr 1; congr 1
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.I_re, GaussianInt.I_im]; ring
  have hepRe_cor : ∀ w, natVal (fun b => c15.eval w (epRe b) (Nat.lt_of_lt_of_le (ltepRe b) e5_15.1)) =
      intToTwosNat W (ePt (inst.allEdges.get (decPEdgeFin inst w j))).re % 2 ^ W :=
    fun w => by
      rw [eval_vec_ext e5_15 epRe ltepRe w, corepRe w]
      exact congrArg (· % 2 ^ W) (select_decPEdgeFin inst w j (fun e => intToTwosNat W (ePt (inst.allEdges.get e)).re))
  have hepIm_cor : ∀ w, natVal (fun b => c15.eval w (epIm b) (Nat.lt_of_lt_of_le (ltepIm b) e6_15.1)) =
      intToTwosNat W (ePt (inst.allEdges.get (decPEdgeFin inst w j))).im % 2 ^ W :=
    fun w => by
      rw [eval_vec_ext e6_15 epIm ltepIm w, corepIm w]
      exact congrArg (· % 2 ^ W) (select_decPEdgeFin inst w j (fun e => intToTwosNat W (ePt (inst.allEdges.get e)).im))
  have hecRe_cor : ∀ w, natVal (fun b => c15.eval w (ecRe b) (Nat.lt_of_lt_of_le (ltecRe b) e7_15.1)) =
      intToTwosNat W (ePt (inst.allEdges.get (decCEdgeFin inst w j))).re % 2 ^ W :=
    fun w => by
      rw [eval_vec_ext e7_15 ecRe ltecRe w, corecRe w]
      exact congrArg (· % 2 ^ W) (select_decCEdgeFin inst w j (fun e => intToTwosNat W (ePt (inst.allEdges.get e)).re))
  have hecIm_cor : ∀ w, natVal (fun b => c15.eval w (ecIm b) (Nat.lt_of_lt_of_le (ltecIm b) e8_15.1)) =
      intToTwosNat W (ePt (inst.allEdges.get (decCEdgeFin inst w j))).im % 2 ^ W :=
    fun w => by
      rw [eval_vec_ext e8_15 ecIm ltecIm w, corecIm w]
      exact congrArg (· % 2 ^ W) (select_decCEdgeFin inst w j (fun e => intToTwosNat W (ePt (inst.allEdges.get e)).im))
  have eAll := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e5_15))))
  let rowRes : SPolyRow inst c15 (diffDotRowBudget inst)
      (fun w =>
        let z := decZ inst w; let i := decParentFin inst w j
        let eP := inst.allEdges.get (decPEdgeFin inst w j)
        let eC := inst.allEdges.get (decCEdgeFin inst w j)
        let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
        match sub with
        | 0 => (diffDotRow inst z gPerp i eP.a j eC.a 0).a
        | 1 => (diffDotRow inst z gPerp j eC.a i eP.a 0).a
        | 2 => (diffDotRow inst z gPar j eC.a i eP.a (-1)).a
        | _ => (diffDotRow inst z gPar i eP.b j eC.b (-1)).a)
      (fun w =>
        let z := decZ inst w; let i := decParentFin inst w j
        let eP := inst.allEdges.get (decPEdgeFin inst w j)
        let eC := inst.allEdges.get (decCEdgeFin inst w j)
        let gPar := z i * eP.vec; let gPerp := GaussianInt.I * z i * eP.vec
        match sub with
        | 0 => diffDotBint inst z gPerp i eP.a j eC.a
        | 1 => diffDotBint inst z gPerp j eC.a i eP.a
        | 2 => diffDotBint inst z gPar j eC.a i eP.a
        | _ => diffDotBint inst z gPar i eP.b j eC.b) :=
    match hsub : sub with
    | 0 =>
      have hu : useB = false := by simp [useB, hsub]
      buildDiffDotRow inst c15 ngpIm gpRe
        (fun b => Nat.lt_of_lt_of_le (ltngpIm b) e10_15.1) (fun b => Nat.lt_of_lt_of_le (ltgpRe b) e9_15.1)
        hngpIm_cor hgpRe_perp iSafeW jConstW ltiSafe (fun b => Nat.lt_of_lt_of_le (ltjC b) e11_15.1)
        hiSafe_cor hjC_cor epRe epIm ecRe ecIm
        (fun b => Nat.lt_of_lt_of_le (ltepRe b) e5_15.1) (fun b => Nat.lt_of_lt_of_le (ltepIm b) e6_15.1)
        (fun b => Nat.lt_of_lt_of_le (ltecRe b) e7_15.1) (fun b => Nat.lt_of_lt_of_le (ltecIm b) e8_15.1)
        (fun w => by simpa [ePt, hu] using hepRe_cor w) (fun w => by simpa [ePt, hu] using hepIm_cor w)
        (fun w => by simpa [ePt, hu] using hecRe_cor w) (fun w => by simpa [ePt, hu] using hecIm_cor w) 0
    | 1 =>
      have hu : useB = false := by simp [useB, hsub]
      buildDiffDotRow inst c15 ngpIm gpRe
        (fun b => Nat.lt_of_lt_of_le (ltngpIm b) e10_15.1) (fun b => Nat.lt_of_lt_of_le (ltgpRe b) e9_15.1)
        hngpIm_cor hgpRe_perp jConstW iSafeW (fun b => Nat.lt_of_lt_of_le (ltjC b) e11_15.1) ltiSafe
        hjC_cor hiSafe_cor ecRe ecIm epRe epIm
        (fun b => Nat.lt_of_lt_of_le (ltecRe b) e7_15.1) (fun b => Nat.lt_of_lt_of_le (ltecIm b) e8_15.1)
        (fun b => Nat.lt_of_lt_of_le (ltepRe b) e5_15.1) (fun b => Nat.lt_of_lt_of_le (ltepIm b) e6_15.1)
        (fun w => by simpa [ePt, hu] using hecRe_cor w) (fun w => by simpa [ePt, hu] using hecIm_cor w)
        (fun w => by simpa [ePt, hu] using hepRe_cor w) (fun w => by simpa [ePt, hu] using hepIm_cor w) 0
    | 2 =>
      have hu : useB = false := by simp [useB, hsub]
      buildDiffDotRow inst c15 gpRe gpIm
        (fun b => Nat.lt_of_lt_of_le (ltgpRe b) e9_15.1) (fun b => Nat.lt_of_lt_of_le (ltgpIm b) e9_15.1)
        hgpRe_cor hgpIm_cor jConstW iSafeW (fun b => Nat.lt_of_lt_of_le (ltjC b) e11_15.1) ltiSafe
        hjC_cor hiSafe_cor ecRe ecIm epRe epIm
        (fun b => Nat.lt_of_lt_of_le (ltecRe b) e7_15.1) (fun b => Nat.lt_of_lt_of_le (ltecIm b) e8_15.1)
        (fun b => Nat.lt_of_lt_of_le (ltepRe b) e5_15.1) (fun b => Nat.lt_of_lt_of_le (ltepIm b) e6_15.1)
        (fun w => by simpa [ePt, hu] using hecRe_cor w) (fun w => by simpa [ePt, hu] using hecIm_cor w)
        (fun w => by simpa [ePt, hu] using hepRe_cor w) (fun w => by simpa [ePt, hu] using hepIm_cor w) (-1)
    | n + 3 =>
      have hu : useB = true := by simp [useB, hsub]
      buildDiffDotRow inst c15 gpRe gpIm
        (fun b => Nat.lt_of_lt_of_le (ltgpRe b) e9_15.1) (fun b => Nat.lt_of_lt_of_le (ltgpIm b) e9_15.1)
        hgpRe_cor hgpIm_cor iSafeW jConstW ltiSafe (fun b => Nat.lt_of_lt_of_le (ltjC b) e11_15.1)
        hiSafe_cor hjC_cor epRe epIm ecRe ecIm
        (fun b => Nat.lt_of_lt_of_le (ltepRe b) e5_15.1) (fun b => Nat.lt_of_lt_of_le (ltepIm b) e6_15.1)
        (fun b => Nat.lt_of_lt_of_le (ltecRe b) e7_15.1) (fun b => Nat.lt_of_lt_of_le (ltecIm b) e8_15.1)
        (fun w => by simpa [ePt, hu] using hepRe_cor w) (fun w => by simpa [ePt, hu] using hepIm_cor w)
        (fun w => by simpa [ePt, hu] using hecRe_cor w) (fun w => by simpa [ePt, hu] using hecIm_cor w) (-1)
  { cb' := rowRes.cb'
    aW := rowRes.aW
    bW := rowRes.bW
    ext := eAll.trans rowRes.ext
    ltA := rowRes.ltA
    ltB := rowRes.ltB
    corA := rowRes.corA
    corB := rowRes.corB
    size_le := by
      have := rowRes.size_le
      unfold polyRowBudget
      dsimp only [W, wn, wm, negB] at *
      omega }

/-- Helper: select one of 3 constant `ℤ` values by `decSideFin inst w pIdx`. -/
def sSelect3Int (inst : NormalizedConnInstance) (c : CircuitBuilder (witnessLen inst))
    (pIdx : Fin (PCount inst)) (vals : Fin 3 → ℤ) :
    SIntVec c (WOf inst) (3 * WOf inst + 3 * (10 * 2 + 7 * WOf inst + 1))
      (fun w => vals (decSideFin inst w pIdx)) :=
  let W := WOf inst
  match c.sBuildVecArray 3 W W (fun s _ => intToTwosNat W (vals s)) (fun s c' _ => c'.sIntConst W (vals s)) with
  | ⟨c1, tabW, e1, ltTab, corTab, sz1⟩ =>
  have hSide_lt : ∀ b : Fin 2, sliceWires (offSide inst + pIdx.1 * 2) 2 b < c1.numWires := fun b => by
    have := fin_mul_add_le (b := 2) pIdx; have := b.2
    unfold sliceWires numWires witnessLen offX offDelta offRows offSide; omega
  match c1.sSelectVec W 2 3 (by norm_num)
    (sliceWires (offSide inst + pIdx.1 * 2) 2) hSide_lt
    (sidx := fun w => decSide inst w pIdx) (fun w => eval_sliceWires c1 _ 2 _ w) (by norm_num)
    tabW ltTab (svals := fun s _ => intToTwosNat W (vals s)) corTab with
  | ⟨c2, selW, e2, ltSel, corSel, sz2⟩ =>
  { cb' := c2
    wires := selW
    ext := e1.trans e2
    lt := ltSel
    correct := fun w => by
      rw [corSel w, Nat.mod_eq_of_lt (decSide_lt inst w pIdx)]
      by_cases h : decSide inst w pIdx < 3 <;> simp [decSideFin, h] <;> rfl
    size_le := by omega }

/-- Build a single separation row for `(pIdx, q)`. -/
def buildSepRow (inst : NormalizedConnInstance) (c : CircuitBuilder (witnessLen inst))
    (pIdx : Fin (PCount inst)) (q : Fin 3) :
    SPolyRow inst c (polyRowBudget inst)
      (fun w =>
        let z := decZ inst w; let tp := inst.triPairs.get pIdx
        let Δi := (inst.pieces tp.i).triangles.get tp.ti
        let Δj := (inst.pieces tp.j).triangles.get tp.tj
        let owner := decOwner inst w pIdx; let sideIdx := decSideFin inst w pIdx
        if !owner then
          (diffDotRow inst z (-GaussianInt.I * z tp.i * Δi.sideVec sideIdx) tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0).a
        else
          (diffDotRow inst z (-GaussianInt.I * z tp.j * Δj.sideVec sideIdx) tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).a)
      (fun w =>
        let z := decZ inst w; let tp := inst.triPairs.get pIdx
        let Δi := (inst.pieces tp.i).triangles.get tp.ti
        let Δj := (inst.pieces tp.j).triangles.get tp.tj
        let owner := decOwner inst w pIdx; let sideIdx := decSideFin inst w pIdx
        if !owner then
          diffDotBint inst z (-GaussianInt.I * z tp.i * Δi.sideVec sideIdx) tp.j (Δj.v q) tp.i (Δi.v sideIdx)
        else
          diffDotBint inst z (-GaussianInt.I * z tp.j * Δj.sideVec sideIdx) tp.i (Δi.v q) tp.j (Δj.v sideIdx)) :=
  let W := WOf inst; let wn := wN inst
  let tp := inst.triPairs.get pIdx
  let Δi := (inst.pieces tp.i).triangles.get tp.ti
  let Δj := (inst.pieces tp.j).triangles.get tp.tj
  -- Select Δi.sideVec, Δj.sideVec, Δi.v sideIdx, Δj.v sideIdx
  match sSelect3Int inst c pIdx (fun s => (Δi.sideVec s).re) with
  | ⟨c1, siRe, e1, ltsiRe, corsiRe, sz1⟩ =>
  match sSelect3Int inst c1 pIdx (fun s => (Δi.sideVec s).im) with
  | ⟨c2, siIm, e2, ltsiIm, corsiIm, sz2⟩ =>
  match sSelect3Int inst c2 pIdx (fun s => (Δj.sideVec s).re) with
  | ⟨c3, sjRe, e3, ltsjRe, corsjRe, sz3⟩ =>
  match sSelect3Int inst c3 pIdx (fun s => (Δj.sideVec s).im) with
  | ⟨c4, sjIm, e4, ltsjIm, corsjIm, sz4⟩ =>
  match sSelect3Int inst c4 pIdx (fun s => (Δi.v s).re) with
  | ⟨c5, viRe, e5, ltviRe, corviRe, sz5⟩ =>
  match sSelect3Int inst c5 pIdx (fun s => (Δi.v s).im) with
  | ⟨c6, viIm, e6, ltviIm, corviIm, sz6⟩ =>
  match sSelect3Int inst c6 pIdx (fun s => (Δj.v s).re) with
  | ⟨c7, vjRe, e7, ltvjRe, corvjRe, sz7⟩ =>
  match sSelect3Int inst c7 pIdx (fun s => (Δj.v s).im) with
  | ⟨c8, vjIm, e8, ltvjIm, corvjIm, sz8⟩ =>
  -- Compute gF = -I * z_i * Δi.sideVec and gT = -I * z_j * Δj.sideVec
  have e18 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8)))))
  have e28 := e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))
  match sGaussMul c8 W (zReWires inst tp.i) (zImWires inst tp.i) siRe siIm
    (zReWires_lt inst c8 tp.i) (zImWires_lt inst c8 tp.i)
    (fun b => Nat.lt_of_lt_of_le (ltsiRe b) e18.1) (fun b => Nat.lt_of_lt_of_le (ltsiIm b) e28.1)
    (sa := fun w => decZ inst w tp.i) (sb := fun w => Δi.sideVec (decSideFin inst w pIdx))
    (fun w => eval_zReWires inst c8 tp.i w) (fun w => eval_zImWires inst c8 tp.i w)
    (fun w => by rw [eval_vec_ext e18 siRe ltsiRe w, corsiRe w])
    (fun w => by rw [eval_vec_ext e28 siIm ltsiIm w, corsiIm w]) with
  | ⟨c9, ziSRe, ziSIm, e9, ltziSRe, ltziSIm, corziSRe, corziSIm, sz9⟩ =>
  match c9.sIntNeg W ziSRe ltziSRe
    (sa := fun w => (decZ inst w tp.i * Δi.sideVec (decSideFin inst w pIdx)).re) corziSRe with
  | ⟨c10, nziSRe, e10, ltnziSRe, cornziSRe, sz10⟩ =>
  have e310 := e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))
  have e410 := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10))))
  match sGaussMul c10 W (zReWires inst tp.j) (zImWires inst tp.j) sjRe sjIm
    (zReWires_lt inst c10 tp.j) (zImWires_lt inst c10 tp.j)
    (fun b => Nat.lt_of_lt_of_le (ltsjRe b) e310.1) (fun b => Nat.lt_of_lt_of_le (ltsjIm b) e410.1)
    (sa := fun w => decZ inst w tp.j) (sb := fun w => Δj.sideVec (decSideFin inst w pIdx))
    (fun w => eval_zReWires inst c10 tp.j w) (fun w => eval_zImWires inst c10 tp.j w)
    (fun w => by rw [eval_vec_ext e310 sjRe ltsjRe w, corsjRe w])
    (fun w => by rw [eval_vec_ext e410 sjIm ltsjIm w, corsjIm w]) with
  | ⟨c11, zjSRe, zjSIm, e11, ltzjSRe, ltzjSIm, corzjSRe, corzjSIm, sz11⟩ =>
  match c11.sIntNeg W zjSRe ltzjSRe
    (sa := fun w => (decZ inst w tp.j * Δj.sideVec (decSideFin inst w pIdx)).re) corzjSRe with
  | ⟨c12, nzjSRe, e12, ltnzjSRe, cornzjSRe, sz12⟩ =>
  -- Constants for Δi.v q, Δj.v q, tp.i, tp.j
  match c12.sIntConst W (Δi.v q).re with
  | ⟨c13, viqRe, e13, ltviqRe, corviqRe, sz13⟩ =>
  match c13.sIntConst W (Δi.v q).im with
  | ⟨c14, viqIm, e14, ltviqIm, corviqIm, sz14⟩ =>
  match c14.sIntConst W (Δj.v q).re with
  | ⟨c15, vjqRe, e15, ltvjqRe, corvjqRe, sz15⟩ =>
  match c15.sIntConst W (Δj.v q).im with
  | ⟨c16, vjqIm, e16, ltvjqIm, corvjqIm, sz16⟩ =>
  match c16.sConstVec wn tp.i.1 with
  | ⟨c17, tiW, e17, lttiW, cortiW, sz17⟩ =>
  match c17.sConstVec wn tp.j.1 with
  | ⟨c18, tjW, e18, lttjW, cortjW, sz18⟩ =>
  -- MUX on owner = decOwner inst w pIdx (if owner then T-case else F-case)
  have hOwnLt : ∀ (c' : CircuitBuilder (witnessLen inst)), offOwner inst + pIdx.1 < c'.numWires := fun c' => by
    have := pIdx.2; unfold numWires witnessLen offX offDelta offRows offSide offOwner; omega
  have hOwnCor : ∀ (c' : CircuitBuilder (witnessLen inst)) w,
      c'.eval w (offOwner inst + pIdx.1) (hOwnLt c') = decOwner inst w pIdx := fun c' w =>
    eval_input c' w (offOwner inst + pIdx.1) (by have := pIdx.2; unfold witnessLen offX offDelta offRows offSide offOwner; omega)
  have eTail := e13.trans (e14.trans (e15.trans (e16.trans (e17.trans e18))))
  have e9_18 := e10.trans (e11.trans (e12.trans eTail))
  have e10_18 := e11.trans (e12.trans eTail)
  have e11_18 := e12.trans eTail
  -- gRe: if owner then zjSIm else ziSIm  (since (-I * z * s).re = (z * s).im)
  match c18.sIntMux W (offOwner inst + pIdx.1) (hOwnLt c18) (sc := fun w => decOwner inst w pIdx) (hOwnCor c18)
    zjSIm ziSIm
    (fun b => Nat.lt_of_lt_of_le (ltzjSIm b) e11_18.1) (fun b => Nat.lt_of_lt_of_le (ltziSIm b) e9_18.1)
    (sa := fun w => (-GaussianInt.I * decZ inst w tp.j * Δj.sideVec (decSideFin inst w pIdx)).re)
    (sb := fun w => (-GaussianInt.I * decZ inst w tp.i * Δi.sideVec (decSideFin inst w pIdx)).re)
    (fun w => by
      rw [eval_vec_ext e11_18 zjSIm ltzjSIm w, corzjSIm w]; congr 1; congr 1
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.neg_re, GaussianInt.neg_im, GaussianInt.I_re, GaussianInt.I_im]; ring)
    (fun w => by
      rw [eval_vec_ext e9_18 ziSIm ltziSIm w, corziSIm w]; congr 1; congr 1
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.neg_re, GaussianInt.neg_im, GaussianInt.I_re, GaussianInt.I_im]; ring) with
  | ⟨c19, gReW, e19, ltgReW, corgReW, sz19⟩ =>
  -- gIm: if owner then nzjSRe else nziSRe  (since (-I * z * s).im = -(z * s).re)
  match c19.sIntMux W (offOwner inst + pIdx.1) (hOwnLt c19) (sc := fun w => decOwner inst w pIdx) (hOwnCor c19)
    nzjSRe nziSRe
    (fun b => Nat.lt_of_lt_of_le (ltnzjSRe b) (eTail.trans e19).1)
    (fun b => Nat.lt_of_lt_of_le (ltnziSRe b) (e10_18.trans e19).1)
    (sa := fun w => (-GaussianInt.I * decZ inst w tp.j * Δj.sideVec (decSideFin inst w pIdx)).im)
    (sb := fun w => (-GaussianInt.I * decZ inst w tp.i * Δi.sideVec (decSideFin inst w pIdx)).im)
    (fun w => by
      rw [eval_vec_ext (eTail.trans e19) nzjSRe ltnzjSRe w, cornzjSRe w]; congr 1; congr 1
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.neg_re, GaussianInt.neg_im, GaussianInt.I_re, GaussianInt.I_im]; ring)
    (fun w => by
      rw [eval_vec_ext (e10_18.trans e19) nziSRe ltnziSRe w, cornziSRe w]; congr 1; congr 1
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.neg_re, GaussianInt.neg_im, GaussianInt.I_re, GaussianInt.I_im]; ring) with
  | ⟨c20, gImW, e20, ltgImW, corgImW, sz20⟩ =>
  -- p1Re/Im: if owner then Δi.v q else Δj.v q
  have e13_20 := e14.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans e20)))))
  have e14_20 := e15.trans (e16.trans (e17.trans (e18.trans (e19.trans e20))))
  have e15_20 := e16.trans (e17.trans (e18.trans (e19.trans e20)))
  have e16_20 := e17.trans (e18.trans (e19.trans e20))
  match c20.sIntMux W (offOwner inst + pIdx.1) (hOwnLt c20) (sc := fun w => decOwner inst w pIdx) (hOwnCor c20)
    viqRe vjqRe
    (fun b => Nat.lt_of_lt_of_le (ltviqRe b) e13_20.1) (fun b => Nat.lt_of_lt_of_le (ltvjqRe b) e15_20.1)
    (sa := fun _ => (Δi.v q).re) (sb := fun _ => (Δj.v q).re)
    (fun w => by rw [eval_vec_ext e13_20 viqRe ltviqRe w, corviqRe w])
    (fun w => by rw [eval_vec_ext e15_20 vjqRe ltvjqRe w, corvjqRe w]) with
  | ⟨c21, p1ReW, e21, ltp1ReW, corp1ReW, sz21⟩ =>
  match c21.sIntMux W (offOwner inst + pIdx.1) (hOwnLt c21) (sc := fun w => decOwner inst w pIdx) (hOwnCor c21)
    viqIm vjqIm
    (fun b => Nat.lt_of_lt_of_le (ltviqIm b) (e14_20.trans e21).1)
    (fun b => Nat.lt_of_lt_of_le (ltvjqIm b) (e16_20.trans e21).1)
    (sa := fun _ => (Δi.v q).im) (sb := fun _ => (Δj.v q).im)
    (fun w => by rw [eval_vec_ext (e14_20.trans e21) viqIm ltviqIm w, corviqIm w])
    (fun w => by rw [eval_vec_ext (e16_20.trans e21) vjqIm ltvjqIm w, corvjqIm w]) with
  | ⟨c22, p1ImW, e22, ltp1ImW, corp1ImW, sz22⟩ =>
  -- p2Re/Im: if owner then Δj.v sideIdx else Δi.v sideIdx
  have e8_22 := e9.trans (e9_18.trans (e19.trans (e20.trans (e21.trans e22))))
  have e7_22 := e8.trans e8_22
  have e6_22 := e7.trans e7_22
  have e5_22 := e6.trans e6_22
  match c22.sIntMux W (offOwner inst + pIdx.1) (hOwnLt c22) (sc := fun w => decOwner inst w pIdx) (hOwnCor c22)
    vjRe viRe
    (fun b => Nat.lt_of_lt_of_le (ltvjRe b) e7_22.1) (fun b => Nat.lt_of_lt_of_le (ltviRe b) e5_22.1)
    (sa := fun w => (Δj.v (decSideFin inst w pIdx)).re) (sb := fun w => (Δi.v (decSideFin inst w pIdx)).re)
    (fun w => by rw [eval_vec_ext e7_22 vjRe ltvjRe w, corvjRe w])
    (fun w => by rw [eval_vec_ext e5_22 viRe ltviRe w, corviRe w]) with
  | ⟨c23, p2ReW, e23, ltp2ReW, corp2ReW, sz23⟩ =>
  match c23.sIntMux W (offOwner inst + pIdx.1) (hOwnLt c23) (sc := fun w => decOwner inst w pIdx) (hOwnCor c23)
    vjIm viIm
    (fun b => Nat.lt_of_lt_of_le (ltvjIm b) (e8_22.trans e23).1)
    (fun b => Nat.lt_of_lt_of_le (ltviIm b) (e6_22.trans e23).1)
    (sa := fun w => (Δj.v (decSideFin inst w pIdx)).im) (sb := fun w => (Δi.v (decSideFin inst w pIdx)).im)
    (fun w => by rw [eval_vec_ext (e8_22.trans e23) vjIm ltvjIm w, corvjIm w])
    (fun w => by rw [eval_vec_ext (e6_22.trans e23) viIm ltviIm w, corviIm w]) with
  | ⟨c24, p2ImW, e24, ltp2ImW, corp2ImW, sz24⟩ =>
  -- iW: if owner then tp.i else tp.j;  jW: if owner then tp.j else tp.i
  have e18_24 := e19.trans (e20.trans (e21.trans (e22.trans (e23.trans e24))))
  have e17_24 := e18.trans e18_24
  match c24.sMuxVec wn (offOwner inst + pIdx.1) (hOwnLt c24) (sc := fun w => decOwner inst w pIdx) (hOwnCor c24)
    tiW tjW
    (fun b => Nat.lt_of_lt_of_le (lttiW b) e17_24.1) (fun b => Nat.lt_of_lt_of_le (lttjW b) e18_24.1)
    (sa := fun _ => tp.i.1) (sb := fun _ => tp.j.1)
    (fun w => by rw [eval_vec_ext e17_24 tiW lttiW w, cortiW w])
    (fun w => by rw [eval_vec_ext e18_24 tjW lttjW w, cortjW w]) with
  | ⟨c25, iW_, e25, ltiW_, coriW_, sz25⟩ =>
  match c25.sMuxVec wn (offOwner inst + pIdx.1) (hOwnLt c25) (sc := fun w => decOwner inst w pIdx) (hOwnCor c25)
    tjW tiW
    (fun b => Nat.lt_of_lt_of_le (lttjW b) (e18_24.trans e25).1)
    (fun b => Nat.lt_of_lt_of_le (lttiW b) (e17_24.trans e25).1)
    (sa := fun _ => tp.j.1) (sb := fun _ => tp.i.1)
    (fun w => by rw [eval_vec_ext (e18_24.trans e25) tjW lttjW w, cortjW w])
    (fun w => by rw [eval_vec_ext (e17_24.trans e25) tiW lttiW w, cortiW w]) with
  | ⟨c26, jW_, e26, ltjW_, corjW_, sz26⟩ =>
  have e24_26 := e25.trans e26
  have e23_26 := e24.trans e24_26
  have e22_26 := e23.trans e23_26
  have e21_26 := e22.trans e22_26
  have e20_26 := e21.trans e21_26
  have e19_26 := e20.trans e20_26
  let sg : (Fin (witnessLen inst) → Bool) → GaussianInt := fun w =>
    if decOwner inst w pIdx then -GaussianInt.I * decZ inst w tp.j * Δj.sideVec (decSideFin inst w pIdx)
    else -GaussianInt.I * decZ inst w tp.i * Δi.sideVec (decSideFin inst w pIdx)
  let si : (Fin (witnessLen inst) → Bool) → Fin inst.n := fun w => if decOwner inst w pIdx then tp.i else tp.j
  let sj : (Fin (witnessLen inst) → Bool) → Fin inst.n := fun w => if decOwner inst w pIdx then tp.j else tp.i
  let sp1 : (Fin (witnessLen inst) → Bool) → GaussianInt := fun w => if decOwner inst w pIdx then Δi.v q else Δj.v q
  let sp2 : (Fin (witnessLen inst) → Bool) → GaussianInt := fun w =>
    if decOwner inst w pIdx then Δj.v (decSideFin inst w pIdx) else Δi.v (decSideFin inst w pIdx)
  match buildDiffDotRow inst c26 gReW gImW
    (fun b => Nat.lt_of_lt_of_le (ltgReW b) e19_26.1) (fun b => Nat.lt_of_lt_of_le (ltgImW b) e20_26.1)
    (sg := sg)
    (fun w => by rw [eval_vec_ext e19_26 gReW ltgReW w, corgReW w]; dsimp only [sg]; cases decOwner inst w pIdx <;> rfl)
    (fun w => by rw [eval_vec_ext e20_26 gImW ltgImW w, corgImW w]; dsimp only [sg]; cases decOwner inst w pIdx <;> rfl)
    iW_ jW_ (fun b => Nat.lt_of_lt_of_le (ltiW_ b) e26.1) ltjW_
    (si := si) (sj := sj)
    (fun w => by rw [eval_vec_ext e26 iW_ ltiW_ w, coriW_ w]; dsimp only [si]; cases decOwner inst w pIdx <;> rfl)
    (fun w => by rw [corjW_ w]; dsimp only [sj]; cases decOwner inst w pIdx <;> rfl)
    p1ReW p1ImW p2ReW p2ImW
    (fun b => Nat.lt_of_lt_of_le (ltp1ReW b) e21_26.1) (fun b => Nat.lt_of_lt_of_le (ltp1ImW b) e22_26.1)
    (fun b => Nat.lt_of_lt_of_le (ltp2ReW b) e23_26.1) (fun b => Nat.lt_of_lt_of_le (ltp2ImW b) e24_26.1)
    (sp1 := sp1) (sp2 := sp2)
    (fun w => by rw [eval_vec_ext e21_26 p1ReW ltp1ReW w, corp1ReW w]; dsimp only [sp1]; cases decOwner inst w pIdx <;> rfl)
    (fun w => by rw [eval_vec_ext e22_26 p1ImW ltp1ImW w, corp1ImW w]; dsimp only [sp1]; cases decOwner inst w pIdx <;> rfl)
    (fun w => by rw [eval_vec_ext e23_26 p2ReW ltp2ReW w, corp2ReW w]; dsimp only [sp2]; cases decOwner inst w pIdx <;> rfl)
    (fun w => by rw [eval_vec_ext e24_26 p2ImW ltp2ImW w, corp2ImW w]; dsimp only [sp2]; cases decOwner inst w pIdx <;> rfl)
    0 with
  | ⟨c27, aW, bW, e27, ltA, ltB, corA, corB, sz27⟩ =>
  have eAll := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e5_22.trans (e23.trans (e24.trans (e24_26.trans e27))))))))
  { cb' := c27
    aW := aW
    bW := bW
    ext := eAll
    ltA := ltA
    ltB := ltB
    corA := fun k w => by rw [corA k w]; dsimp only [sg, si, sj, sp1, sp2]; cases decOwner inst w pIdx <;> rfl
    corB := fun m w => by rw [corB m w]; dsimp only [sg, si, sj, sp1, sp2]; cases decOwner inst w pIdx <;> rfl
    size_le := by
      unfold polyRowBudget
      dsimp only [W, wn, negB] at *
      omega }

/-- Build a constant row (for `marginLowRow` or `marginHighRow`). -/
def buildConstRow (inst : NormalizedConnInstance) (c : CircuitBuilder (witnessLen inst))
    (aFn : Fin (dDim inst) → ℤ) (bFn : Fin inst.n → ℤ) :
    SPolyRow inst c (polyRowBudget inst) (fun _ => aFn) (fun _ => bFn) :=
  let W := WOf inst
  match c.sBuildVecArray (dDim inst) W W (fun k _ => intToTwosNat W (aFn k)) (fun k c' _ => c'.sIntConst W (aFn k)) with
  | ⟨c1, aW, e1, ltA, corA, sz1⟩ =>
  match c1.sBuildVecArray inst.n W W (fun m _ => intToTwosNat W (bFn m)) (fun m c' _ => c'.sIntConst W (bFn m)) with
  | ⟨c2, bW, e2, ltB, corB, sz2⟩ =>
  { cb' := c2
    aW := aW
    bW := bW
    ext := e1.trans e2
    ltA := fun k b => Nat.lt_of_lt_of_le (ltA k b) e2.1
    ltB := ltB
    corA := fun k w => by rw [eval_vec_ext e2 (aW k) (ltA k) w, corA k w]
    corB := corB
    size_le := by
      unfold polyRowBudget
      dsimp only [W] at *
      nlinarith }

private theorem specRowData_lt_contact (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) (h1 : ℓ.1 < 4 * (inst.n - 1)) :
    specRowData inst w ℓ =
      let z := decZ inst w
      let j : Fin inst.n := ⟨ℓ.1 / 4 + 1, by omega⟩
      let i := decParentFin inst w j
      let eP := inst.allEdges.get (decPEdgeFin inst w j)
      let eC := inst.allEdges.get (decCEdgeFin inst w j)
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      match ℓ.1 % 4 with
      | 0 => ((diffDotRow inst z gPerp i eP.a j eC.a 0).a, diffDotBint inst z gPerp i eP.a j eC.a)
      | 1 => ((diffDotRow inst z gPerp j eC.a i eP.a 0).a, diffDotBint inst z gPerp j eC.a i eP.a)
      | 2 => ((diffDotRow inst z gPar j eC.a i eP.a (-1)).a, diffDotBint inst z gPar j eC.a i eP.a)
      | _ => ((diffDotRow inst z gPar i eP.b j eC.b (-1)).a, diffDotBint inst z gPar i eP.b j eC.b) := by
  unfold specRowData; dsimp only; rw [dif_pos h1]

private theorem specRowData_sep (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) (h1 : ¬ ℓ.1 < 4 * (inst.n - 1))
    (h2 : ℓ.1 < 4 * (inst.n - 1) + 3 * PCount inst) :
    specRowData inst w ℓ =
      let z := decZ inst w
      let rem := ℓ.1 - 4 * (inst.n - 1)
      let pIdx : Fin (PCount inst) := ⟨rem / 3, by omega⟩
      let q : Fin 3 := ⟨rem % 3, Nat.mod_lt _ (by norm_num)⟩
      let tp := inst.triPairs.get pIdx
      let Δi := (inst.pieces tp.i).triangles.get tp.ti
      let Δj := (inst.pieces tp.j).triangles.get tp.tj
      let owner := decOwner inst w pIdx
      let sideIdx := decSideFin inst w pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        ((diffDotRow inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0).a,
         diffDotBint inst z g tp.j (Δj.v q) tp.i (Δi.v sideIdx))
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        ((diffDotRow inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).a,
         diffDotBint inst z g tp.i (Δi.v q) tp.j (Δj.v sideIdx)) := by
  unfold specRowData; dsimp only; rw [dif_neg h1, dif_pos h2]; rfl

private theorem specRowData_marginLow (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) (h1 : ¬ ℓ.1 < 4 * (inst.n - 1))
    (h2 : ¬ ℓ.1 < 4 * (inst.n - 1) + 3 * PCount inst)
    (h3 : ℓ.1 = 4 * (inst.n - 1) + 3 * PCount inst) :
    specRowData inst w ℓ = ((marginLowRow inst).a, fun _ => 0) := by
  unfold specRowData; dsimp only; rw [dif_neg h1, dif_neg h2, if_pos h3]; rfl

private theorem specRowData_marginHigh (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) (h1 : ¬ ℓ.1 < 4 * (inst.n - 1))
    (h2 : ¬ ℓ.1 < 4 * (inst.n - 1) + 3 * PCount inst)
    (h3 : ℓ.1 ≠ 4 * (inst.n - 1) + 3 * PCount inst) :
    specRowData inst w ℓ = ((marginHighRow inst).a, fun m => if m = ⟨0, inst.hn⟩ then -1 else 0) := by
  unfold specRowData; dsimp only; rw [dif_neg h1, dif_neg h2, if_neg h3]; rfl

/-- Build row `ℓ` of `specA` and `specBint`. -/
def buildSpecRow (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (c : CircuitBuilder (witnessLen inst)) (hec : bt.cb.Extends c) (ℓ : Fin (KRows inst)) :
    SPolyRow inst c (polyRowBudget inst) (fun w => specA inst w ℓ) (fun w => specBint inst w ℓ) :=
  if h1 : ℓ.1 < 4 * (inst.n - 1) then
    match buildContactRow inst bt c hec ⟨ℓ.1 / 4 + 1, by omega⟩ (ℓ.1 % 4) with
    | ⟨cb', aW, bW, ext, ltA, ltB, corA, corB, sz⟩ =>
      ⟨cb', aW, bW, ext, ltA, ltB,
       fun k w => by
         rw [corA k w]; unfold specA; rw [specRowData_lt_contact inst w ℓ h1]; dsimp only
         rcases ℓ.1 % 4 with _ | _ | _ | _ <;> rfl,
       fun m w => by
         rw [corB m w]; unfold specBint; rw [specRowData_lt_contact inst w ℓ h1]; dsimp only
         rcases ℓ.1 % 4 with _ | _ | _ | _ <;> rfl,
       sz⟩
  else if h2 : ℓ.1 < 4 * (inst.n - 1) + 3 * PCount inst then
    let rem := ℓ.1 - 4 * (inst.n - 1)
    match buildSepRow inst c ⟨rem / 3, by omega⟩ ⟨rem % 3, Nat.mod_lt _ (by norm_num)⟩ with
    | ⟨cb', aW, bW, ext, ltA, ltB, corA, corB, sz⟩ =>
      ⟨cb', aW, bW, ext, ltA, ltB,
       fun k w => by
         rw [corA k w]; unfold specA; rw [specRowData_sep inst w ℓ h1 h2]; dsimp only
         cases decOwner inst w ⟨rem / 3, by omega⟩ <;> rfl,
       fun m w => by
         rw [corB m w]; unfold specBint; rw [specRowData_sep inst w ℓ h1 h2]; dsimp only
         cases decOwner inst w ⟨rem / 3, by omega⟩ <;> rfl,
       sz⟩
  else if h3 : ℓ.1 = 4 * (inst.n - 1) + 3 * PCount inst then
    match buildConstRow inst c (marginLowRow inst).a (fun _ => 0) with
    | ⟨cb', aW, bW, ext, ltA, ltB, corA, corB, sz⟩ =>
      ⟨cb', aW, bW, ext, ltA, ltB,
       fun k w => by rw [corA k w]; unfold specA; rw [specRowData_marginLow inst w ℓ h1 h2 h3],
       fun m w => by rw [corB m w]; unfold specBint; rw [specRowData_marginLow inst w ℓ h1 h2 h3],
       sz⟩
  else
    match buildConstRow inst c (marginHighRow inst).a (fun m => if m = ⟨0, inst.hn⟩ then -1 else 0) with
    | ⟨cb', aW, bW, ext, ltA, ltB, corA, corB, sz⟩ =>
      ⟨cb', aW, bW, ext, ltA, ltB,
       fun k w => by rw [corA k w]; unfold specA; rw [specRowData_marginHigh inst w ℓ h1 h2 h3],
       fun m w => by rw [corB m w]; unfold specBint; rw [specRowData_marginHigh inst w ℓ h1 h2 h3],
       sz⟩

/-- Result of Stage 4: all `K` rows of `specA` and `specBint`. -/
structure ABResult (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst)) where
  cb' : CircuitBuilder (witnessLen inst)
  aW : Fin (KRows inst) → Fin (dDim inst) → Fin (WOf inst) → ℕ
  bW : Fin (KRows inst) → Fin inst.n → Fin (WOf inst) → ℕ
  ext : cb.Extends cb'
  ltA : ∀ ℓ k b, aW ℓ k b < cb'.numWires
  ltB : ∀ ℓ m b, bW ℓ m b < cb'.numWires
  corA : ∀ ℓ k w, natVal (fun b => cb'.eval w (aW ℓ k b) (ltA ℓ k b)) =
    intToTwosNat (WOf inst) (specA inst w ℓ k) % 2 ^ WOf inst
  corB : ∀ ℓ m w, natVal (fun b => cb'.eval w (bW ℓ m b) (ltB ℓ m b)) =
    intToTwosNat (WOf inst) (specBint inst w ℓ m) % 2 ^ WOf inst
  size_le : cb'.gates.size ≤ cb.gates.size + KRows inst * polyRowBudget inst

def buildAB (inst : NormalizedConnInstance) (bt : BaseTables inst)
    (cb : CircuitBuilder (witnessLen inst)) (hcb : bt.cb.Extends cb) :
    ABResult inst cb :=
  let rec go : (k : ℕ) → (hk : k ≤ KRows inst) →
      { r : CircuitBuilder (witnessLen inst) ×
            (Fin k → Fin (dDim inst) → Fin (WOf inst) → ℕ) ×
            (Fin k → Fin inst.n → Fin (WOf inst) → ℕ) //
        cb.Extends r.1 ∧
        (∀ ℓ j b, r.2.1 ℓ j b < r.1.numWires) ∧
        (∀ ℓ m b, r.2.2 ℓ m b < r.1.numWires) ∧
        (∀ ℓ j w (h : ∀ b, r.2.1 ℓ j b < r.1.numWires),
          natVal (fun b => r.1.eval w (r.2.1 ℓ j b) (h b)) =
            intToTwosNat (WOf inst) (specA inst w ⟨ℓ.1, by omega⟩ j) % 2 ^ WOf inst) ∧
        (∀ ℓ m w (h : ∀ b, r.2.2 ℓ m b < r.1.numWires),
          natVal (fun b => r.1.eval w (r.2.2 ℓ m b) (h b)) =
            intToTwosNat (WOf inst) (specBint inst w ⟨ℓ.1, by omega⟩ m) % 2 ^ WOf inst) ∧
        r.1.gates.size ≤ cb.gates.size + k * polyRowBudget inst }
    | 0, _ =>
      ⟨(cb, Fin.elim0, Fin.elim0), Extends.refl cb, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0,
       fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, by simp⟩
    | k + 1, hk =>
      match go k (by omega) with
      | ⟨(cb1, a1, b1), ext1, ltA1, ltB1, corA1, corB1, sz1⟩ =>
        match buildSpecRow inst bt cb1 (hcb.trans ext1) ⟨k, Nat.lt_of_succ_le hk⟩ with
        | ⟨cb2, a2, b2, ext2, ltA2, ltB2, corA2, corB2, sz2⟩ =>
          let aW : Fin (k + 1) → Fin (dDim inst) → Fin (WOf inst) → ℕ := fun ℓ =>
            if h : ℓ.1 < k then a1 ⟨ℓ.1, h⟩ else a2
          let bW : Fin (k + 1) → Fin inst.n → Fin (WOf inst) → ℕ := fun ℓ =>
            if h : ℓ.1 < k then b1 ⟨ℓ.1, h⟩ else b2
          ⟨(cb2, aW, bW), ext1.trans ext2,
           fun ℓ j b => by
             dsimp only [aW]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (ltA1 ⟨ℓ.1, h⟩ j b) ext2.1
             · exact ltA2 j b,
           fun ℓ m b => by
             dsimp only [bW]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (ltB1 ⟨ℓ.1, h⟩ m b) ext2.1
             · exact ltB2 m b,
           fun ℓ j w h => by
             dsimp only [aW] at h ⊢; split_ifs with hlt
             · have := eval_vec_ext ext2 (a1 ⟨ℓ.1, hlt⟩ j) (ltA1 ⟨ℓ.1, hlt⟩ j) w
               rw [this, corA1 ⟨ℓ.1, hlt⟩ j w]
             · have heq : (⟨ℓ.1, by omega⟩ : Fin (KRows inst)) = ⟨k, Nat.lt_of_succ_le hk⟩ :=
                 Fin.ext (by dsimp only; have := ℓ.2; omega)
               rw [heq, corA2 j w],
           fun ℓ m w h => by
             dsimp only [bW] at h ⊢; split_ifs with hlt
             · have := eval_vec_ext ext2 (b1 ⟨ℓ.1, hlt⟩ m) (ltB1 ⟨ℓ.1, hlt⟩ m) w
               rw [this, corB1 ⟨ℓ.1, hlt⟩ m w]
             · have heq : (⟨ℓ.1, by omega⟩ : Fin (KRows inst)) = ⟨k, Nat.lt_of_succ_le hk⟩ :=
                 Fin.ext (by dsimp only; have := ℓ.2; omega)
               rw [heq, corB2 m w],
           by dsimp only at sz1 ⊢
              have hmul : (k + 1) * polyRowBudget inst = k * polyRowBudget inst + polyRowBudget inst :=
                Nat.add_one_mul k _
              omega⟩
  match go (KRows inst) le_rfl with
  | ⟨(cbF, aF, bF), extF, ltAF, ltBF, corAF, corBF, szF⟩ =>
    ⟨cbF, aF, bF, extF, ltAF, ltBF, fun ℓ j w => corAF ℓ j w (ltAF ℓ j),
     fun ℓ m w => corBF ℓ m w (ltBF ℓ m), szF⟩

/-! ### Reusable Matrix & Dot-Product Combinators -/

/-- A 2D array (`R × C`) of `W`-bit signed integer wire vectors with explicit gate budget. -/
structure SIntMat {numInputs : ℕ} (cb : CircuitBuilder numInputs) (R C W budget : ℕ)
    (spec : Fin R → Fin C → (Fin numInputs → Bool) → ℤ) where
  cb' : CircuitBuilder numInputs
  wires : Fin R → Fin C → Fin W → ℕ
  ext : cb.Extends cb'
  lt : ∀ r c b, wires r c b < cb'.numWires
  correct : ∀ r c w, natVal (fun b => cb'.eval w (wires r c b) (lt r c b)) =
    intToTwosNat W (spec r c w) % 2 ^ W
  size_le : cb'.gates.size ≤ cb.gates.size + budget

/-- Build an `R × C` matrix of `W`-bit signed integer wire vectors entry-by-entry. -/
def sBuildIntMat {numInputs : ℕ} (cb : CircuitBuilder numInputs) (R C W perB : ℕ)
    (spec : Fin R → Fin C → (Fin numInputs → Bool) → ℤ)
    (f : (r : Fin R) → (c : Fin C) → (cb' : CircuitBuilder numInputs) → cb.Extends cb' →
      SIntVec cb' W perB (spec r c)) :
    SIntMat cb R C W (R * (C * perB)) spec :=
  let rec goR : (k : ℕ) → (hk : k ≤ R) →
      { p : CircuitBuilder numInputs × (Fin k → Fin C → Fin W → ℕ) //
        cb.Extends p.1 ∧
        (∀ r c b, p.2 r c b < p.1.numWires) ∧
        (∀ r c w (h : ∀ b, p.2 r c b < p.1.numWires),
          natVal (fun b => p.1.eval w (p.2 r c b) (h b)) =
            intToTwosNat W (spec ⟨r.1, by omega⟩ c w) % 2 ^ W) ∧
        p.1.gates.size ≤ cb.gates.size + k * (C * perB) }
    | 0, _ =>
      ⟨(cb, Fin.elim0), Extends.refl cb, fun r => r.elim0, fun r => r.elim0, by simp⟩
    | k + 1, hk =>
      match goR k (by omega) with
      | ⟨(cb1, ws1), ext1, lt1, cor1, sz1⟩ =>
        let rIdx : Fin R := ⟨k, Nat.lt_of_succ_le hk⟩
        match cb1.sBuildVecArray C W perB (fun c w => intToTwosNat W (spec rIdx c w))
          (fun c cb' hcb' =>
            match f rIdx c cb' (ext1.trans hcb') with
            | ⟨cb2, w2, e2, lt2, cor2, sz2⟩ => ⟨cb2, w2, e2, lt2, cor2, sz2⟩) with
        | ⟨cb2, rowW, ext2, ltRow, corRow, sz2⟩ =>
          let ws : Fin (k + 1) → Fin C → Fin W → ℕ := fun r =>
            if h : r.1 < k then ws1 ⟨r.1, h⟩ else rowW
          ⟨(cb2, ws), ext1.trans ext2,
           fun r c b => by
             dsimp only [ws]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (lt1 ⟨r.1, h⟩ c b) ext2.1
             · exact ltRow c b,
           fun r c w h => by
             dsimp only [ws] at h ⊢; split_ifs with hlt
             · have := eval_vec_ext ext2 (ws1 ⟨r.1, hlt⟩ c) (lt1 ⟨r.1, hlt⟩ c) w
               rw [this, cor1 ⟨r.1, hlt⟩ c w]
             · have heq : (⟨r.1, by omega⟩ : Fin R) = rIdx :=
                 Fin.ext (by dsimp only [rIdx]; have := r.2; omega)
               rw [heq, corRow c w],
           by dsimp only at sz1 ⊢
              have hmul : (k + 1) * (C * perB) = k * (C * perB) + C * perB := Nat.add_one_mul k _
              omega⟩
  match goR R le_rfl with
  | ⟨(cbF, wsF), extF, ltF, corF, szF⟩ =>
    ⟨cbF, wsF, extF, ltF, fun r c w => corF r c w (ltF r c), szF⟩

/-- Gate budget for a length-`N` signed `W`-bit dot product. -/
abbrev dotB (N W : ℕ) : ℕ := N * mulB W + (W + N * addB W)

/-- Signed `W`-bit dot product `∑ k : Fin N, sa k * sb k`. -/
def sIntDot {numInputs : ℕ} (cb : CircuitBuilder numInputs) (N W : ℕ)
    (a b : Fin N → Fin W → ℕ)
    (ha : ∀ k i, a k i < cb.numWires) (hb : ∀ k i, b k i < cb.numWires)
    {sa sb : Fin N → (Fin numInputs → Bool) → ℤ}
    (hsa : ∀ k w, natVal (fun i => cb.eval w (a k i) (ha k i)) = intToTwosNat W (sa k w) % 2 ^ W)
    (hsb : ∀ k w, natVal (fun i => cb.eval w (b k i) (hb k i)) = intToTwosNat W (sb k w) % 2 ^ W) :
    SIntVec cb W (dotB N W) (fun w => ∑ k : Fin N, sa k w * sb k w) :=
  match cb.sBuildVecArray N W (mulB W) (fun k w => intToTwosNat W (sa k w * sb k w))
    (fun k c' hc' =>
      match c'.sIntMul W (a k) (b k)
        (fun i => Nat.lt_of_lt_of_le (ha k i) hc'.1)
        (fun i => Nat.lt_of_lt_of_le (hb k i) hc'.1)
        (sa := sa k) (sb := sb k)
        (fun w => by rw [eval_vec_ext hc' (a k) (ha k) w, hsa k w])
        (fun w => by rw [eval_vec_ext hc' (b k) (hb k) w, hsb k w]) with
      | ⟨c1, pW, e1, ltP, corP, sz1⟩ => ⟨c1, pW, e1, ltP, corP, sz1⟩) with
  | ⟨c1, prodW, e1, ltProd, corProd, sz1⟩ =>
  match c1.sIntSum N W prodW ltProd (svals := fun k w => sa k w * sb k w) corProd with
  | ⟨c2, sumW, e2, ltSum, corSum, sz2⟩ =>
    ⟨c2, sumW, e1.trans e2, ltSum, corSum, by dsimp only [dotB, addB]; omega⟩

/-! ### Stage 5: Active-Row Selection & Inverse Certificate Check (`A_I * X = Δ * I`, `Δ ≠ 0`) -/

def specAI (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (r c : Fin (dDim inst)) : ℤ :=
  specA inst w (decRowFin inst w r) c

def invOkSpec (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : Bool :=
  let W := WOf inst
  decide (intToTwosNat W (decDelta inst w) % 2 ^ W ≠ intToTwosNat W 0 % 2 ^ W) &&
  decide (∀ r : Fin (dDim inst),
    decide (∀ c : Fin (dDim inst),
      decide (intToTwosNat W (∑ k : Fin (dDim inst), specAI inst w r k * decX inst w k c) % 2 ^ W =
              intToTwosNat W (if r = c then decDelta inst w else 0) % 2 ^ W) = true) = true)

/-- Budget for Stage 5 (`buildInvCheck`). -/
def invCheckBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst; let d := dDim inst; let K := KRows inst; let wk := wK inst
  d * (d * (K * (10 * wk + 7 * W + 1))) +
  W + (9 * W + 1) + 1 +
  (1 + d * ((1 + d * (dotB d W + (9 * W + 1) + 1)) + 1)) + 1

/-- Stage 5: verify `Δ ≠ 0` and `A_I * X ≡ Δ * I [mod 2^W]`. -/
def buildInvCheck (inst : NormalizedConnInstance) {cb0 : CircuitBuilder (witnessLen inst)}
    (ab : ABResult inst cb0) (c : CircuitBuilder (witnessLen inst)) (hec : ab.cb'.Extends c) :
    SWire c (invCheckBudget inst) (invOkSpec inst) :=
  let W := WOf inst; let d := dDim inst; let K := KRows inst; let wk := wK inst
  have hKlt : K ≤ 2 ^ wk := le_of_lt (nat_lt_two_pow_natBitLen K)
  have hKpos : 0 < K := by dsimp only [K]; unfold KRows polytopeNumRows; omega
  -- 1. Select AI : d × d
  match sBuildIntMat c d d W (K * (10 * wk + 7 * W + 1)) (fun r col w => specAI inst w r col)
    (fun r col c' hc' =>
      have eAB := hec.trans hc'
      match c'.sSelectVec W wk K hKpos (sliceWires (offRows inst + r.1 * wk) wk)
        (rowWires_lt inst c' r) (sidx := fun w => decRow inst w r)
        (fun w => eval_sliceWires c' _ wk _ w) hKlt
        (fun ℓ => ab.aW ℓ col) (fun ℓ b => Nat.lt_of_lt_of_le (ab.ltA ℓ col b) eAB.1)
        (svals := fun ℓ w => intToTwosNat W (specA inst w ℓ col))
        (fun ℓ w => by rw [eval_vec_ext eAB (ab.aW ℓ col) (ab.ltA ℓ col) w, ab.corA ℓ col w]) with
      | ⟨c1, selW, e1, ltSel, corSel, sz1⟩ =>
        ⟨c1, selW, e1, ltSel, fun w => by
          rw [corSel w]
          exact congrArg (· % 2 ^ W) (select_decRowFin inst w r (fun ℓ => intToTwosNat W (specA inst w ℓ col))),
         sz1⟩) with
  | ⟨c1, aiW, e1, ltAI, corAI, sz1⟩ =>
  -- 2. Check delta ≠ 0
  match c1.sIntConst W 0 with
  | ⟨c2, zeroW, e2, ltZero, corZero, sz2⟩ =>
  match c2.sEqVec W (deltaWires inst) zeroW (deltaWires_lt inst c2) ltZero
    (sa := fun w => intToTwosNat W (decDelta inst w)) (sb := fun _ => intToTwosNat W 0)
    (fun w => eval_deltaWires inst c2 w) corZero with
  | ⟨c3, eqZero, e3, ltEqZ, corEqZ, sz3⟩ =>
  match c3.sNot eqZero ltEqZ
    (spec := fun w => decide (intToTwosNat W (decDelta inst w) % 2 ^ W = intToTwosNat W 0 % 2 ^ W))
    (fun w => by rw [corEqZ w]) with
  | ⟨c4, neZero, e4, ltNeZ, corNeZ, sz4⟩ =>
  -- 3. Check ∀ r c, (A_I * X)_{r,c} ≡ (if r = c then Δ else 0) [mod 2^W]
  have e14 := e2.trans (e3.trans e4)
  have e24 := e3.trans e4
  let perCell := dotB d W + (9 * W + 1)
  match c4.sAll d (1 + d * (perCell + 1))
    (fun r w => decide (∀ col : Fin d,
      decide (intToTwosNat W (∑ k : Fin d, specAI inst w r k * decX inst w k col) % 2 ^ W =
              intToTwosNat W (if r = col then decDelta inst w else 0) % 2 ^ W) = true))
    (fun r cR hcR =>
      cR.sAll d perCell
        (fun col w =>
          decide (intToTwosNat W (∑ k : Fin d, specAI inst w r k * decX inst w k col) % 2 ^ W =
                  intToTwosNat W (if r = col then decDelta inst w else 0) % 2 ^ W))
        (fun col cC hcC =>
          have e1C := e14.trans (hcR.trans hcC)
          have e2C := e24.trans (hcR.trans hcC)
          match sIntDot cC d W (fun k => aiW r k) (fun k => xWires inst k col)
            (fun k b => Nat.lt_of_lt_of_le (ltAI r k b) e1C.1)
            (fun k b => xWires_lt inst cC k col b)
            (sa := fun k w => specAI inst w r k) (sb := fun k w => decX inst w k col)
            (fun k w => by rw [eval_vec_ext e1C (aiW r k) (ltAI r k) w, corAI r k w])
            (fun k w => eval_xWires inst cC k col w) with
          | ⟨c5, dotW, e5, ltDot, corDot, sz5⟩ =>
          let rhsW : Fin W → ℕ := if r = col then deltaWires inst else zeroW
          have hRhsLt : ∀ b, rhsW b < c5.numWires := fun b => by
            dsimp only [rhsW]; split_ifs
            · exact deltaWires_lt inst c5 b
            · exact Nat.lt_of_lt_of_le (ltZero b) (e2C.trans e5).1
          have hRhsCor : ∀ w, natVal (fun b => c5.eval w (rhsW b) (hRhsLt b)) =
              intToTwosNat W (if r = col then decDelta inst w else 0) % 2 ^ W := fun w => by
            dsimp only [rhsW]; split_ifs
            · exact eval_deltaWires inst c5 w
            · rw [eval_vec_ext (e2C.trans e5) zeroW ltZero w, corZero w]
          match c5.sEqVec W dotW rhsW ltDot hRhsLt
            (sa := fun w => intToTwosNat W (∑ k : Fin d, specAI inst w r k * decX inst w k col))
            (sb := fun w => intToTwosNat W (if r = col then decDelta inst w else 0))
            corDot hRhsCor with
          | ⟨c6, eqC, e6, ltEqC, corEqC, sz6⟩ =>
            ⟨c6, eqC, e5.trans e6, ltEqC, corEqC, by dsimp only [perCell]; omega⟩)) with
  | ⟨c5, matOk, e5, ltMatOk, corMatOk, sz5⟩ =>
  match c5.sAnd neZero matOk (Nat.lt_of_lt_of_le ltNeZ e5.1) ltMatOk
    (spec₁ := fun w => !decide (intToTwosNat W (decDelta inst w) % 2 ^ W = intToTwosNat W 0 % 2 ^ W))
    (fun w => by rw [e5.2 w neZero ltNeZ, corNeZ w]) corMatOk with
  | ⟨c6, allOk, e6, ltAll, corAll, sz6⟩ =>
    ⟨c6, allOk, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), ltAll,
     fun w => by
       rw [corAll w]; unfold invOkSpec; dsimp only [W, d]
       congr 1; simp [decide_not],
     by unfold invCheckBudget; dsimp only [W, d, K, wk, perCell] at *; omega⟩

/-! ### Stage 6: Output Coefficients & Complete Polynomial-Size Reduction -/

def specBI (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (r : Fin (dDim inst)) (m : Fin inst.n) : ℤ :=
  specBint inst w (decRowFin inst w r) m

def specR (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (k : Fin (dDim inst)) (m : Fin inst.n) : ℤ :=
  ∑ r : Fin (dDim inst), decX inst w k r * specBI inst w r m

def specD (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (m : Fin inst.n) : ℤ :=
  ((decZ inst w m).normSq : ℤ)

def specPK (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (m : Fin inst.n) : ℤ :=
  (∏ q : Fin inst.n, if q = m then (1 : ℤ) else specD inst w q) * (decKappa inst w m : ℤ)

def specSgnDelta (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : ℤ :=
  if decDelta inst w < 0 then -1 else 1

def specNWeak (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) (m : Fin inst.n) : ℤ :=
  (∑ k : Fin (dDim inst), specA inst w ℓ k * specR inst w k m) - decDelta inst w * specBint inst w ℓ m

def specWeakCoeff (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (ℓ : Fin (KRows inst)) (m : Fin inst.n) : ℤ :=
  specSgnDelta inst w * specNWeak inst w ℓ m * specPK inst w m

def specStrictCoeff (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (m : Fin inst.n) : ℤ :=
  specSgnDelta inst w * specR inst w ⟨2 * inst.n - 2, by unfold dDim; have := inst.hn; omega⟩ m * specPK inst w m

/-- Multiply a `W`-bit signed wire vector by `specSgnDelta inst w`. -/
def sMulSgnDelta (inst : NormalizedConnInstance) (c : CircuitBuilder (witnessLen inst))
    (vW : Fin (WOf inst) → ℕ) (hvW : ∀ b, vW b < c.numWires)
    {sv : (Fin (witnessLen inst) → Bool) → ℤ}
    (hsv : ∀ w, natVal (fun b => c.eval w (vW b) (hvW b)) = intToTwosNat (WOf inst) (sv w) % 2 ^ WOf inst) :
    SIntVec c (WOf inst) (negB (WOf inst) + 7 * WOf inst) (fun w => specSgnDelta inst w * sv w) :=
  let W := WOf inst
  have hWpos : 0 < W := by dsimp only [W]; unfold WOf; omega
  let msbIdx : Fin W := ⟨W - 1, by omega⟩
  match c.sIntNeg W vW hvW hsv with
  | ⟨c1, nvW, e1, ltNV, corNV, sz1⟩ =>
  have hMsbLt : deltaWires inst msbIdx < c1.numWires := deltaWires_lt inst c1 msbIdx
  have hMsbCor : ∀ w, c1.eval w (deltaWires inst msbIdx) hMsbLt = decide (decDelta inst w < 0) := fun w => by
    have hlt := decDelta_bounds inst w
    have hBxW : BxOf inst + 1 ≤ W := by dsimp only [W]; unfold WOf; omega
    have hpow : (2 : ℤ) ^ (BxOf inst) ≤ (2 : ℤ) ^ (W - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlo : -((2 : ℤ) ^ (W - 1)) ≤ decDelta inst w := by linarith
    have hhi : decDelta inst w < (2 : ℤ) ^ (W - 1) := by linarith
    have hev := eval_deltaWires inst c1 w
    have hbit := intToTwosNat_msb_iff_neg (W := W) hWpos (decDelta inst w) hlo hhi
    have hval : natVal (fun b => c1.eval w (deltaWires inst b) (deltaWires_lt inst c1 b)) =
        intToTwosNat W (decDelta inst w) := by
      rw [hev, Nat.mod_eq_of_lt (intToTwosNat_lt W _)]
    have htest : (natVal (fun b => c1.eval w (deltaWires inst b) (deltaWires_lt inst c1 b))).testBit (W - 1) =
        c1.eval w (deltaWires inst msbIdx) hMsbLt :=
      CircuitBuilder.natVal_testBit_eq _ msbIdx
    rw [← htest, hval, hbit]
  match c1.sIntMux W (deltaWires inst msbIdx) hMsbLt
    (sc := fun w => decide (decDelta inst w < 0)) hMsbCor
    nvW vW ltNV (fun b => Nat.lt_of_lt_of_le (hvW b) e1.1)
    (sa := fun w => -sv w) (sb := sv)
    corNV (fun w => by rw [eval_vec_ext e1 vW hvW w, hsv w]) with
  | ⟨c2, resW, e2, ltRes, corRes, sz2⟩ =>
    ⟨c2, resW, e1.trans e2, ltRes, fun w => by
      rw [corRes w]; congr 1; congr 1
      unfold specSgnDelta; by_cases h : decDelta inst w < 0 <;> simp [h],
     by dsimp only [negB] at *; omega⟩

/-- Result of Stage 6: all output coefficient wire arrays. -/
structure OutputResult (inst : NormalizedConnInstance) (cb : CircuitBuilder (witnessLen inst)) where
  cb' : CircuitBuilder (witnessLen inst)
  weakW : Fin (KRows inst) → Fin inst.n → Fin (WOf inst) → ℕ
  strictW : Fin inst.n → Fin (WOf inst) → ℕ
  ext : cb.Extends cb'
  ltWeak : ∀ ℓ m b, weakW ℓ m b < cb'.numWires
  ltStrict : ∀ m b, strictW m b < cb'.numWires
  corWeak : ∀ ℓ m w, natVal (fun b => cb'.eval w (weakW ℓ m b) (ltWeak ℓ m b)) =
    intToTwosNat (WOf inst) (specWeakCoeff inst w ℓ m) % 2 ^ WOf inst
  corStrict : ∀ m w, natVal (fun b => cb'.eval w (strictW m b) (ltStrict m b)) =
    intToTwosNat (WOf inst) (specStrictCoeff inst w m) % 2 ^ WOf inst
  size_le : cb'.gates.size ≤ cb.gates.size +
    let W := WOf inst; let d := dDim inst; let K := KRows inst; let wk := wK inst; let n := inst.n
    d * (n * (K * (10 * wk + 7 * W + 1))) +
    d * (n * dotB d W) +
    n * (2 * mulB W + addB W) +
    W +
    n * (W + n * mulB W + mulB W) +
    K * (n * (mulB W + dotB d W + subB W + (negB W + 7 * W) + mulB W)) +
    n * ((negB W + 7 * W) + mulB W)

/-- Stage 6: compute `BI`, `R = X * BI`, `D`, `PK`, `weakW`, and `strictW`. -/
def buildOutputs (inst : NormalizedConnInstance) (bt : BaseTables inst)
    {cb0 : CircuitBuilder (witnessLen inst)}
    (ab : ABResult inst cb0) (c : CircuitBuilder (witnessLen inst))
    (hbt : bt.cb.Extends c) (hec : ab.cb'.Extends c) :
    OutputResult inst c :=
  let W := WOf inst; let d := dDim inst; let K := KRows inst; let wk := wK inst; let n := inst.n
  have hKlt : K ≤ 2 ^ wk := le_of_lt (nat_lt_two_pow_natBitLen K)
  have hKpos : 0 < K := by dsimp only [K]; unfold KRows polytopeNumRows; omega
  -- 1. Select BI : d × n
  match sBuildIntMat c d n W (K * (10 * wk + 7 * W + 1)) (fun r m w => specBI inst w r m)
    (fun r m c' hc' =>
      have eAB := hec.trans hc'
      match c'.sSelectVec W wk K hKpos (sliceWires (offRows inst + r.1 * wk) wk)
        (rowWires_lt inst c' r) (sidx := fun w => decRow inst w r)
        (fun w => eval_sliceWires c' _ wk _ w) hKlt
        (fun ℓ => ab.bW ℓ m) (fun ℓ b => Nat.lt_of_lt_of_le (ab.ltB ℓ m b) eAB.1)
        (svals := fun ℓ w => intToTwosNat W (specBint inst w ℓ m))
        (fun ℓ w => by rw [eval_vec_ext eAB (ab.bW ℓ m) (ab.ltB ℓ m) w, ab.corB ℓ m w]) with
      | ⟨c1, selW, e1, ltSel, corSel, sz1⟩ =>
        ⟨c1, selW, e1, ltSel, fun w => by
          rw [corSel w]
          exact congrArg (· % 2 ^ W) (select_decRowFin inst w r (fun ℓ => intToTwosNat W (specBint inst w ℓ m))),
         sz1⟩) with
  | ⟨c1, biW, e1, ltBI, corBI, sz1⟩ =>
  -- 2. Compute R = X * BI : d × n
  match sBuildIntMat c1 d n W (dotB d W) (fun k m w => specR inst w k m)
    (fun k m c' hc' =>
      sIntDot c' d W (fun r => xWires inst k r) (fun r => biW r m)
        (fun r b => xWires_lt inst c' k r b)
        (fun r b => Nat.lt_of_lt_of_le (ltBI r m b) hc'.1)
        (sa := fun r w => decX inst w k r) (sb := fun r w => specBI inst w r m)
        (fun r w => eval_xWires inst c' k r w)
        (fun r w => by rw [eval_vec_ext hc' (biW r m) (ltBI r m) w, corBI r m w])) with
  | ⟨c2, rW, e2, ltR, corR, sz2⟩ =>
  -- 3. Compute D m = (z m).re^2 + (z m).im^2 : n
  match c2.sBuildVecArray n W (2 * mulB W + addB W) (fun m w => intToTwosNat W (specD inst w m))
    (fun m c' _ =>
      match c'.sIntMul W (zReWires inst m) (zReWires inst m)
        (zReWires_lt inst c' m) (zReWires_lt inst c' m)
        (sa := fun w => (decZ inst w m).re) (sb := fun w => (decZ inst w m).re)
        (eval_zReWires inst c' m) (eval_zReWires inst c' m) with
      | ⟨c'1, re2, e'1, ltRe2, corRe2, sz'1⟩ =>
      match c'1.sIntMul W (zImWires inst m) (zImWires inst m)
        (zImWires_lt inst c'1 m) (zImWires_lt inst c'1 m)
        (sa := fun w => (decZ inst w m).im) (sb := fun w => (decZ inst w m).im)
        (eval_zImWires inst c'1 m) (eval_zImWires inst c'1 m) with
      | ⟨c'2, im2, e'2, ltIm2, corIm2, sz'2⟩ =>
      match c'2.sIntAdd W re2 im2 (fun b => Nat.lt_of_lt_of_le (ltRe2 b) e'2.1) ltIm2
        (sa := fun w => (decZ inst w m).re * (decZ inst w m).re)
        (sb := fun w => (decZ inst w m).im * (decZ inst w m).im)
        (fun w => by rw [eval_vec_ext e'2 re2 ltRe2 w, corRe2 w]) corIm2 with
      | ⟨c'3, dW_, e'3, ltD_, corD_, sz'3⟩ =>
        ⟨c'3, dW_, e'1.trans (e'2.trans e'3), ltD_, fun w => by
          rw [corD_ w]; congr 1; congr 1
          unfold specD GaussianInt.normSq; simp [sq],
         by dsimp only [W, addB, mulB] at *; omega⟩) with
  | ⟨c3, dW, e3, ltD, corD, sz3⟩ =>
  -- 4. Shared constant 1 wire vector
  match c3.sIntConst W 1 with
  | ⟨c4, oneW, e4, ltOne, corOne, sz4⟩ =>
  -- 5. Compute PK m = (∏ q, if q = m then 1 else D q) * κ m : n
  match c4.sBuildVecArray n W (W + n * mulB W + mulB W) (fun m w => intToTwosNat W (specPK inst w m))
    (fun m c' hc' =>
      have e3' := e4.trans hc'
      let facW : Fin n → Fin W → ℕ := fun q => if q = m then oneW else dW q
      have hFacLt : ∀ q b, facW q b < c'.numWires := fun q b => by
        dsimp only [facW]; split_ifs
        · exact Nat.lt_of_lt_of_le (ltOne b) hc'.1
        · exact Nat.lt_of_lt_of_le (ltD q b) e3'.1
      have hFacCor : ∀ q w, natVal (fun b => c'.eval w (facW q b) (hFacLt q b)) =
          intToTwosNat W (if q = m then (1 : ℤ) else specD inst w q) % 2 ^ W := fun q w => by
        dsimp only [facW]; split_ifs
        · rw [eval_vec_ext hc' oneW ltOne w, corOne w]
        · rw [eval_vec_ext e3' (dW q) (ltD q) w, corD q w]
      match c'.sIntProd n W facW hFacLt
        (svals := fun q w => if q = m then (1 : ℤ) else specD inst w q) hFacCor with
      | ⟨c'1, prodW, e'1, ltProd, corProd, sz'1⟩ =>
      have eBt' := hbt.trans (e1.trans (e2.trans (e3.trans (e4.trans (hc'.trans e'1)))))
      have hFalseLt' : bt.falseW < c'1.numWires := Nat.lt_of_lt_of_le bt.ltFalse eBt'.1
      have hFalseCor' : ∀ w, c'1.eval w bt.falseW hFalseLt' = false := fun w => by
        rw [eBt'.2 w bt.falseW bt.ltFalse, bt.corFalse w]
      match c'1.sIntMul W prodW (kappaWires inst bt.falseW m) ltProd
        (kappaWires_lt inst c'1 bt.falseW hFalseLt' m)
        (sa := fun w => ∏ q : Fin n, if q = m then (1 : ℤ) else specD inst w q)
        (sb := fun w => (decKappa inst w m : ℤ))
        corProd (eval_kappaWires inst c'1 bt.falseW hFalseLt' hFalseCor' m) with
      | ⟨c'2, pkW_, e'2, ltPK_, corPK_, sz'2⟩ =>
        ⟨c'2, pkW_, e'1.trans e'2, ltPK_, corPK_, by dsimp only [W, mulB] at *; omega⟩) with
  | ⟨c5, pkW, e5, ltPK, corPK, sz5⟩ =>
  -- 6. Compute weakW : K × n
  have eAB5 := hec.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))
  have e25 := e3.trans (e4.trans e5)
  match sBuildIntMat c5 K n W (mulB W + dotB d W + subB W + (negB W + 7 * W) + mulB W)
    (fun ℓ m w => specWeakCoeff inst w ℓ m)
    (fun ℓ m c' hc' =>
      have eAB' := eAB5.trans hc'
      have e2' := e25.trans hc'
      match c'.sIntMul W (deltaWires inst) (ab.bW ℓ m)
        (deltaWires_lt inst c') (fun b => Nat.lt_of_lt_of_le (ab.ltB ℓ m b) eAB'.1)
        (sa := decDelta inst) (sb := fun w => specBint inst w ℓ m)
        (eval_deltaWires inst c')
        (fun w => by rw [eval_vec_ext eAB' (ab.bW ℓ m) (ab.ltB ℓ m) w, ab.corB ℓ m w]) with
      | ⟨c'1, dBW, e'1, ltDB, corDB, sz'1⟩ =>
      match sIntDot c'1 d W (fun k => ab.aW ℓ k) (fun k => rW k m)
        (fun k b => Nat.lt_of_lt_of_le (ab.ltA ℓ k b) (eAB'.trans e'1).1)
        (fun k b => Nat.lt_of_lt_of_le (ltR k m b) (e2'.trans e'1).1)
        (sa := fun k w => specA inst w ℓ k) (sb := fun k w => specR inst w k m)
        (fun k w => by rw [eval_vec_ext (eAB'.trans e'1) (ab.aW ℓ k) (ab.ltA ℓ k) w, ab.corA ℓ k w])
        (fun k w => by rw [eval_vec_ext (e2'.trans e'1) (rW k m) (ltR k m) w, corR k m w]) with
      | ⟨c'2, arW, e'2, ltAR, corAR, sz'2⟩ =>
      match c'2.sIntSub W arW dBW ltAR (fun b => Nat.lt_of_lt_of_le (ltDB b) e'2.1)
        (sa := fun w => ∑ k : Fin d, specA inst w ℓ k * specR inst w k m)
        (sb := fun w => decDelta inst w * specBint inst w ℓ m)
        corAR (fun w => by rw [eval_vec_ext e'2 dBW ltDB w, corDB w]) with
      | ⟨c'3, nwW, e'3, ltNW, corNW, sz'3⟩ =>
      match sMulSgnDelta inst c'3 nwW ltNW (sv := fun w => specNWeak inst w ℓ m) corNW with
      | ⟨c'4, snwW, e'4, ltSNW, corSNW, sz'4⟩ =>
      have e54 := hc'.trans (e'1.trans (e'2.trans (e'3.trans e'4)))
      match c'4.sIntMul W snwW (pkW m) ltSNW (fun b => Nat.lt_of_lt_of_le (ltPK m b) e54.1)
        (sa := fun w => specSgnDelta inst w * specNWeak inst w ℓ m)
        (sb := fun w => specPK inst w m)
        corSNW (fun w => by rw [eval_vec_ext e54 (pkW m) (ltPK m) w, corPK m w]) with
      | ⟨c'5, wcW, e'5, ltWC, corWC, sz'5⟩ =>
        ⟨c'5, wcW, e'1.trans (e'2.trans (e'3.trans (e'4.trans e'5))), ltWC, corWC,
         by dsimp only [W, d, mulB, dotB, addB, subB, negB] at *; omega⟩) with
  | ⟨c6, weakW, e6, ltWeak, corWeak, sz6⟩ =>
  -- 7. Compute strictW : n
  let lastK : Fin d := ⟨2 * inst.n - 2, by dsimp only [d]; unfold dDim; have := inst.hn; omega⟩
  have e26 := e25.trans e6
  match c6.sBuildVecArray n W ((negB W + 7 * W) + mulB W)
    (fun m w => intToTwosNat W (specStrictCoeff inst w m))
    (fun m c' hc' =>
      have e2' := e26.trans hc'
      have e5' := e6.trans hc'
      match sMulSgnDelta inst c' (rW lastK m) (fun b => Nat.lt_of_lt_of_le (ltR lastK m b) e2'.1)
        (sv := fun w => specR inst w lastK m)
        (fun w => by rw [eval_vec_ext e2' (rW lastK m) (ltR lastK m) w, corR lastK m w]) with
      | ⟨c'1, srW, e'1, ltSR, corSR, sz'1⟩ =>
      match c'1.sIntMul W srW (pkW m) ltSR (fun b => Nat.lt_of_lt_of_le (ltPK m b) (e5'.trans e'1).1)
        (sa := fun w => specSgnDelta inst w * specR inst w lastK m)
        (sb := fun w => specPK inst w m)
        corSR (fun w => by rw [eval_vec_ext (e5'.trans e'1) (pkW m) (ltPK m) w, corPK m w]) with
      | ⟨c'2, scW, e'2, ltSC, corSC, sz'2⟩ =>
        ⟨c'2, scW, e'1.trans e'2, ltSC, corSC, by dsimp only [W, negB, mulB] at *; omega⟩) with
  | ⟨c7, strictW, e7, ltStrict, corStrict, sz7⟩ =>
  { cb' := c7
    weakW := weakW
    strictW := strictW
    ext := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))
    ltWeak := fun ℓ m b => Nat.lt_of_lt_of_le (ltWeak ℓ m b) e7.1
    ltStrict := ltStrict
    corWeak := fun ℓ m w => by rw [eval_vec_ext e7 (weakW ℓ m) (ltWeak ℓ m) w, corWeak ℓ m w]
    corStrict := corStrict
    size_le := by dsimp only [W, d, K, wk, n] at *; omega }

/-! ### Assembling the Full Circuit and `connToRowSystemPoly` -/

/-- Complete acceptance predicate of the polynomial-size circuit. -/
def fullAccSpec (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool) : Bool :=
  treeOkSpec inst w && stdZOkSpec inst w && kaOkSpec inst w && invOkSpec inst w

/-- Total gate budget of the complete polynomial-size circuit. -/
def fullCircuitBudget (inst : NormalizedConnInstance) : ℕ :=
  let W := WOf inst; let d := dDim inst; let K := KRows inst; let wk := wK inst; let n := inst.n
  (1 + 2 * n * wM inst + 7 * inst.numEdges * W) +
  treeCheckBudget inst +
  stdZCheckBudget inst +
  kaCheckBudget inst +
  K * polyRowBudget inst +
  invCheckBudget inst +
  (d * (n * (K * (10 * wk + 7 * W + 1))) +
   d * (n * dotB d W) +
   n * (2 * mulB W + addB W) +
   W +
   n * (W + n * mulB W + mulB W) +
   K * (n * (mulB W + dotB d W + subB W + (negB W + 7 * W) + mulB W)) +
   n * ((negB W + 7 * W) + mulB W)) +
  3

/-- Complete assembled circuit result. -/
structure FullCircuitResult (inst : NormalizedConnInstance) where
  cb : CircuitBuilder (witnessLen inst)
  accW : ℕ
  weakW : Fin (KRows inst) → Fin inst.n → Fin (WOf inst) → ℕ
  strictW : Fin inst.n → Fin (WOf inst) → ℕ
  ltAcc : accW < cb.numWires
  ltWeak : ∀ ℓ m b, weakW ℓ m b < cb.numWires
  ltStrict : ∀ m b, strictW m b < cb.numWires
  corAcc : ∀ w, cb.eval w accW ltAcc = fullAccSpec inst w
  corWeak : ∀ ℓ m w, natVal (fun b => cb.eval w (weakW ℓ m b) (ltWeak ℓ m b)) =
    intToTwosNat (WOf inst) (specWeakCoeff inst w ℓ m) % 2 ^ WOf inst
  corStrict : ∀ m w, natVal (fun b => cb.eval w (strictW m b) (ltStrict m b)) =
    intToTwosNat (WOf inst) (specStrictCoeff inst w m) % 2 ^ WOf inst
  size_le : cb.gates.size ≤ fullCircuitBudget inst

/-- Helper: combine check wires and outputs after Stages 0–4. -/
def buildFullCircuitTail (inst : NormalizedConnInstance) (bt : BaseTables inst)
    {c3 : CircuitBuilder (witnessLen inst)} (ab : ABResult inst c3)
    (hbt3 : bt.cb.Extends c3)
    (wTree wZ wKA : ℕ)
    (ltTree : wTree < c3.numWires) (ltZ : wZ < c3.numWires) (ltKA : wKA < c3.numWires)
    (corTree : ∀ w, c3.eval w wTree ltTree = treeOkSpec inst w)
    (corZ : ∀ w, c3.eval w wZ ltZ = stdZOkSpec inst w)
    (corKA : ∀ w, c3.eval w wKA ltKA = kaOkSpec inst w)
    (hsz3 : c3.gates.size ≤
      (1 + 2 * inst.n * wM inst + 7 * inst.numEdges * WOf inst) +
      treeCheckBudget inst + stdZCheckBudget inst + kaCheckBudget inst) :
    FullCircuitResult inst :=
  match buildInvCheck inst ab ab.cb' (Extends.refl _) with
  | ⟨c5, wInv, e5, ltInv, corInv, sz5⟩ =>
  match buildOutputs inst bt ab c5 (hbt3.trans (ab.ext.trans e5)) e5 with
  | ⟨c6, weakW, strictW, e6, ltWeak, ltStrict, corWeak, corStrict, sz6⟩ =>
  have e36 := ab.ext.trans (e5.trans e6)
  match c6.sAnd wTree wZ (Nat.lt_of_lt_of_le ltTree e36.1) (Nat.lt_of_lt_of_le ltZ e36.1)
    (spec₁ := treeOkSpec inst) (spec₂ := stdZOkSpec inst)
    (fun w => by rw [e36.2 w wTree ltTree, corTree w])
    (fun w => by rw [e36.2 w wZ ltZ, corZ w]) with
  | ⟨c7, a1, e7, ltA1, corA1, sz7⟩ =>
  match c7.sAnd a1 wKA ltA1 (Nat.lt_of_lt_of_le ltKA (e36.trans e7).1)
    (spec₁ := fun w => treeOkSpec inst w && stdZOkSpec inst w) (spec₂ := kaOkSpec inst)
    corA1 (fun w => by rw [(e36.trans e7).2 w wKA ltKA, corKA w]) with
  | ⟨c8, a2, e8, ltA2, corA2, sz8⟩ =>
  match c8.sAnd a2 wInv ltA2 (Nat.lt_of_lt_of_le ltInv (e6.trans (e7.trans e8)).1)
    (spec₁ := fun w => treeOkSpec inst w && stdZOkSpec inst w && kaOkSpec inst w) (spec₂ := invOkSpec inst)
    corA2 (fun w => by rw [(e6.trans (e7.trans e8)).2 w wInv ltInv, corInv w]) with
  | ⟨c9, accW, e9, ltAcc, corAcc, sz9⟩ =>
  have e69 := e7.trans (e8.trans e9)
  { cb := c9
    accW := accW
    weakW := weakW
    strictW := strictW
    ltAcc := ltAcc
    ltWeak := fun ℓ m b => Nat.lt_of_lt_of_le (ltWeak ℓ m b) e69.1
    ltStrict := fun m b => Nat.lt_of_lt_of_le (ltStrict m b) e69.1
    corAcc := fun w => by rw [corAcc w]; rfl
    corWeak := fun ℓ m w => by rw [eval_vec_ext e69 (weakW ℓ m) (ltWeak ℓ m) w, corWeak ℓ m w]
    corStrict := fun m w => by rw [eval_vec_ext e69 (strictW m) (ltStrict m) w, corStrict m w]
    size_le := by
      have hab := ab.size_le
      unfold fullCircuitBudget
      dsimp only at *
      omega }

/-- Helper: run Stages 1–6 given opaque `BaseTables`. -/
def buildFullCircuitFromBT (inst : NormalizedConnInstance) (bt : BaseTables inst) :
    FullCircuitResult inst :=
  match buildTreeCheck inst bt with
  | ⟨c1, wTree, e1, ltTree, corTree, sz1⟩ =>
  match buildStdZCheck inst bt c1 e1 with
  | ⟨c2, wZ, e2, ltZ, corZ, sz2⟩ =>
  match buildKappaAlphaCheck inst bt c2 (e1.trans e2) with
  | ⟨c3, wKA, e3, ltKA, corKA, sz3⟩ =>
  have e13 := e2.trans e3
  buildFullCircuitTail inst bt (buildAB inst bt c3 (e1.trans e13)) (e1.trans e13)
    wTree wZ wKA
    (Nat.lt_of_lt_of_le ltTree e13.1) (Nat.lt_of_lt_of_le ltZ e3.1) ltKA
    (fun w => by rw [e13.2 w wTree ltTree, corTree w])
    (fun w => by rw [e3.2 w wZ ltZ, corZ w])
    corKA
    (by have hbt := bt.size_le; omega)

/-- Build the complete polynomial-size circuit for `inst`. -/
def buildFullCircuit (inst : NormalizedConnInstance) : FullCircuitResult inst :=
  buildFullCircuitFromBT inst (buildBaseTables inst)

end PolyCircuit

end PolyWit

private lemma toBoolCircuit_numWires {n : ℕ} (cb : CircuitBuilder n) :
    cb.toBoolCircuit.numInputs + cb.toBoolCircuit.numGates = cb.numWires := rfl

/-- Package an assembled `FullCircuitResult` into a `LengthProductRowSystem` without unfolding it. -/
def fullCircuitToRowSystem (inst : NormalizedConnInstance)
    (fc : PolyWit.FullCircuitResult inst) : LengthProductRowSystem :=
  have hnw : fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates = fc.cb.numWires :=
    toBoolCircuit_numWires fc.cb
  { m := inst.numEdges
    hm := inst.numEdges_pos
    vecs := fun e => inst.edgeVec e
    circuit := fc.cb.toBoolCircuit
    accWire := ⟨fc.accW, hnw ▸ fc.ltAcc⟩
    coeffWidth := WOf inst
    k := PolyWit.KRows inst
    hk := by unfold PolyWit.KRows polytopeNumRows; omega
    rowTerms := fun ℓ =>
      (List.finRange inst.n).map fun m =>
        { coeffWires := fun b => ⟨fc.weakW ℓ m b, hnw ▸ fc.ltWeak ℓ m b⟩
          alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e,
            hnw ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ }
    rowNonempty := fun _ => by simp; exact inst.hn
    strictRow := some ((List.finRange inst.n).map fun m =>
      { coeffWires := fun b => ⟨fc.strictW m b, hnw ▸ fc.ltStrict m b⟩
        alphaWires := fun e => ⟨PolyWit.alphaWireIdx inst m e,
          hnw ▸ PolyWit.alphaWireIdx_lt inst fc.cb m e⟩ })
    strictRowNonempty := fun ts h => by
      injection h with h; subst h; simp; exact inst.hn }

/-- Computable polynomial-size reduction from `NormalizedConnInstance` to `LengthProductRowSystem`. -/
def connToRowSystemPoly (inst : NormalizedConnInstance) : LengthProductRowSystem :=
  fullCircuitToRowSystem inst (PolyWit.buildFullCircuit inst)

/-- Computable polynomial-size reduction from `NormalizedConnInstance` to `PLLETRInstance`. -/
def connToPLLETRPoly (inst : NormalizedConnInstance) : PLLETRInstance :=
  rowSystemToPLLETR (connToRowSystemPoly inst)

/-! ## Section 7: Correctness (`connToPLLETRPoly_iff`) -/

section Correctness

open PolyWit

/-- Signed `W`-bit integer equality from modular `intToTwosNat` equality under non-overflow bounds. -/
private lemma abs_lt_two_pow_of_natAbs {z : ℤ} {B : ℕ} (h : z.natAbs < 2 ^ B) :
    |z| < (2 : ℤ) ^ B := by
  rw [← Int.natCast_natAbs]; exact_mod_cast h

private lemma eq_of_intToTwosNat_mod_eq {W : ℕ} (hW : 0 < W) {a b : ℤ}
    (ha1 : -((2 : ℤ) ^ (W - 1)) ≤ a) (ha2 : a < (2 : ℤ) ^ (W - 1))
    (hb1 : -((2 : ℤ) ^ (W - 1)) ≤ b) (hb2 : b < (2 : ℤ) ^ (W - 1))
    (heq : CircuitBuilder.intToTwosNat W a % 2 ^ W = CircuitBuilder.intToTwosNat W b % 2 ^ W) :
    a = b := by
  rw [Nat.mod_eq_of_lt (intToTwosNat_lt W a),
      Nat.mod_eq_of_lt (intToTwosNat_lt W b)] at heq
  exact intToTwosNat_inj hW ha1 ha2 hb1 hb2 heq

/-- Recover exact `twosComplement` from `natVal = intToTwosNat W z % 2 ^ W` under non-overflow bounds. -/
private lemma twosComplement_of_natVal_mod {W : ℕ} (hW : 0 < W) {bits : Fin W → Bool} {z : ℤ}
    (h1 : -((2 : ℤ) ^ (W - 1)) ≤ z) (h2 : z < (2 : ℤ) ^ (W - 1))
    (hval : CircuitBuilder.natVal bits = CircuitBuilder.intToTwosNat W z % 2 ^ W) :
    twosComplement bits = z := by
  rw [Nat.mod_eq_of_lt (intToTwosNat_lt W z)] at hval
  exact twosComplement_eq_of_natVal_intToTwosNat hW bits z h1 h2 hval

/-- Every `T.stdZ j` has positive `normSq`. -/
private lemma stdZ_normSq_pos {inst : NormalizedConnInstance} (T : ContactTree inst)
    (j : Fin inst.n) : 0 < (T.stdZ j).normSq :=
  (GaussianInt.normSq_pos_iff _).mpr (T.stdZ_ne_zero j)

/-- Helper: `intToTwosNat` width comparison `BzOf < WOf - 1`, etc. -/
private lemma WOf_pos (inst : NormalizedConnInstance) : 0 < WOf inst := by
  unfold WOf; omega

/-- Helper: reconstruct a `ContactTree inst` from `treeOkSpec inst w = true`. -/
private def reconstructTree (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) : ContactTree inst :=
  have hparts :
      decDepth inst w ⟨0, inst.hn⟩ = 0 ∧
      (∀ j : Fin inst.n, decDepth inst w j < inst.n) ∧
      (∀ idx : Fin (inst.n - 1),
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        let p := decParentFin inst w j
        decParent inst w j < inst.n ∧
        decDepth inst w p < decDepth inst w j ∧
        edgeOffset inst p ≤ decPEdge inst w j ∧
        decPEdge inst w j < edgeOffset inst p + (inst.pieces p).edges.length ∧
        edgeOffset inst j ≤ decCEdge inst w j ∧
        decCEdge inst w j < edgeOffset inst j + (inst.pieces j).edges.length) ∧
      (∀ p : Fin (PCount inst), decSide inst w p < 3) ∧
      (∀ r : Fin (dDim inst), decRow inst w r < KRows inst) := by
    unfold treeOkSpec at htree
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
    exact ⟨htree.1.1.1.1, htree.1.1.1.2, htree.1.1.2, htree.1.2, htree.2⟩
  { parent := decParentFin inst w
    depth := decDepth inst w
    depth_root := hparts.1
    depth_parent_lt := fun j hj => by
      have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hidx := hparts.2.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
      have heq : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin inst.n) = j := Fin.ext (by dsimp only; omega)
      rw [heq] at hidx
      exact hidx.2.1
    parentEdge := fun j =>
      if hj : j.1 = 0 then ⟨0, (inst.pieces (decParentFin inst w j)).edges_nonempty⟩
      else
        have hidx := hparts.2.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
        have heq : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin inst.n) = j := Fin.ext (by dsimp only; omega)
        ⟨decPEdge inst w j - edgeOffset inst (decParentFin inst w j), by
          rw [heq] at hidx; omega⟩
    childEdge := fun j =>
      if hj : j.1 = 0 then ⟨0, (inst.pieces j).edges_nonempty⟩
      else
        have hidx := hparts.2.2.1 ⟨j.1 - 1, by have := j.2; omega⟩
        have heq : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin inst.n) = j := Fin.ext (by dsimp only; omega)
        ⟨decCEdge inst w j - edgeOffset inst j, by
          rw [heq] at hidx; omega⟩ }

private lemma reconstructTree_props (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) :
    let T := reconstructTree inst w htree
    (∀ j : Fin inst.n, T.depth j < inst.n) ∧
    (∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      decPEdgeFin inst w j = globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j) ∧
      decCEdgeFin inst w j = globalEdgeIdxPoly inst j (T.childEdge j) ∧
      inst.allEdges.get (decPEdgeFin inst w j) = T.psiEdge j ∧
      inst.allEdges.get (decCEdgeFin inst w j) = T.chiEdge j ∧
      decPEdge inst w j = (decPEdgeFin inst w j).1 ∧
      decCEdge inst w j = (decCEdgeFin inst w j).1) := by
  have hparts :
      decDepth inst w ⟨0, inst.hn⟩ = 0 ∧
      (∀ j : Fin inst.n, decDepth inst w j < inst.n) ∧
      (∀ idx : Fin (inst.n - 1),
        let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        let p := decParentFin inst w j
        decParent inst w j < inst.n ∧
        decDepth inst w p < decDepth inst w j ∧
        edgeOffset inst p ≤ decPEdge inst w j ∧
        decPEdge inst w j < edgeOffset inst p + (inst.pieces p).edges.length ∧
        edgeOffset inst j ≤ decCEdge inst w j ∧
        decCEdge inst w j < edgeOffset inst j + (inst.pieces j).edges.length) := by
    unfold treeOkSpec at htree
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
    exact ⟨htree.1.1.1.1, htree.1.1.1.2, htree.1.1.2⟩
  refine ⟨hparts.2.1, fun j hj => ?_⟩
  have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
  have hidx := hparts.2.2 ⟨j.1 - 1, by have := j.2; omega⟩
  have heq : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin inst.n) = j := Fin.ext (by dsimp only; omega)
  rw [heq] at hidx
  have hp_lt_m : decPEdge inst w j < inst.numEdges := by
    have := edgeOffset_add_len_le inst (decParentFin inst w j); omega
  have hc_lt_m : decCEdge inst w j < inst.numEdges := by
    have := edgeOffset_add_len_le inst j; omega
  have hp_val : (decPEdgeFin inst w j).1 = decPEdge inst w j := by
    unfold decPEdgeFin; simp [hp_lt_m]
  have hc_val : (decCEdgeFin inst w j).1 = decCEdge inst w j := by
    unfold decCEdgeFin; simp [hc_lt_m]
  have hp_glob : decPEdgeFin inst w j =
      globalEdgeIdxPoly inst ((reconstructTree inst w htree).parent j)
        ((reconstructTree inst w htree).parentEdge j) := by
    apply Fin.ext
    rw [hp_val]
    change decPEdge inst w j = edgeOffset inst (decParentFin inst w j) +
      (if hj' : j.1 = 0 then (⟨0, _⟩ : Fin _) else ⟨decPEdge inst w j - edgeOffset inst (decParentFin inst w j), _⟩).1
    rw [dif_neg hj0]; dsimp only; omega
  have hc_glob : decCEdgeFin inst w j =
      globalEdgeIdxPoly inst j ((reconstructTree inst w htree).childEdge j) := by
    apply Fin.ext
    rw [hc_val]
    change decCEdge inst w j = edgeOffset inst j +
      (if hj' : j.1 = 0 then (⟨0, _⟩ : Fin _) else ⟨decCEdge inst w j - edgeOffset inst j, _⟩).1
    rw [dif_neg hj0]; dsimp only; omega
  refine ⟨hp_glob, hc_glob, ?_, ?_, hp_val.symm, hc_val.symm⟩
  · rw [hp_glob, allEdges_get_globalEdgeIdxPoly]; rfl
  · rw [hc_glob, allEdges_get_globalEdgeIdxPoly]; rfl

/-- Under `treeOkSpec` and `stdZOkSpec`, `decZ inst w j = (reconstructTree inst w htree).stdZ j`. -/
private lemma decZ_eq_stdZ (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) (hz : stdZOkSpec inst w = true) (j : Fin inst.n) :
    decZ inst w j = (reconstructTree inst w htree).stdZ j := by
  let T := reconstructTree inst w htree
  have hT := reconstructTree_props inst w htree
  have hW : 0 < WOf inst := WOf_pos inst
  have hBzW : BzOf inst + 1 ≤ WOf inst - 1 := by unfold WOf BaOf BbOf BxOf BzOf; omega
  have hpowBz : (2 : ℤ) ^ BzOf inst < (2 : ℤ) ^ (WOf inst - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hz_parts :
      CircuitBuilder.intToTwosNat (WOf inst) (decZ inst w ⟨0, inst.hn⟩).re = CircuitBuilder.intToTwosNat (WOf inst) 1 ∧
      CircuitBuilder.intToTwosNat (WOf inst) (decZ inst w ⟨0, inst.hn⟩).im = CircuitBuilder.intToTwosNat (WOf inst) 0 ∧
      ∀ idx : Fin (inst.n - 1),
        let q : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        CircuitBuilder.intToTwosNat (WOf inst) (decZ inst w q).re =
          CircuitBuilder.intToTwosNat (WOf inst) (stdZStepTarget inst w q).re ∧
        CircuitBuilder.intToTwosNat (WOf inst) (decZ inst w q).im =
          CircuitBuilder.intToTwosNat (WOf inst) (stdZStepTarget inst w q).im := by
    unfold stdZOkSpec at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hdecZ_bnd : ∀ q : Fin inst.n,
      -((2 : ℤ) ^ (WOf inst - 1)) ≤ (decZ inst w q).re ∧ (decZ inst w q).re < (2 : ℤ) ^ (WOf inst - 1) ∧
      -((2 : ℤ) ^ (WOf inst - 1)) ≤ (decZ inst w q).im ∧ (decZ inst w q).im < (2 : ℤ) ^ (WOf inst - 1) := fun q => by
    have hz_b := decZ_bounds inst w q
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hgo : ∀ (d : ℕ) (q : Fin inst.n), T.depth q = d → decZ inst w q = T.stdZ q := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro q hqd
      by_cases hq : q = ⟨0, inst.hn⟩
      · subst hq
        rw [ContactTree.stdZ_root]
        have hb := hdecZ_bnd ⟨0, inst.hn⟩
        have h1lt : (1 : ℤ) < (2 : ℤ) ^ (WOf inst - 1) := by
          have : (2 : ℤ) ^ 0 < (2 : ℤ) ^ (WOf inst - 1) := pow_lt_pow_right₀ (by norm_num) (by unfold WOf; omega)
          simpa using this
        have hre : (decZ inst w ⟨0, inst.hn⟩).re = 1 :=
          intToTwosNat_inj hW hb.1 hb.2.1 (by linarith) h1lt hz_parts.1
        have him : (decZ inst w ⟨0, inst.hn⟩).im = 0 :=
          intToTwosNat_inj hW hb.2.2.1 hb.2.2.2 (by linarith) (by linarith) hz_parts.2.1
        exact GaussianInt.ext hre him
      · have hlt : T.depth (T.parent q) < d := by rw [← hqd]; exact T.depth_parent_lt q hq
        have hpar : decZ inst w (T.parent q) = T.stdZ (T.parent q) := ih _ hlt (T.parent q) rfl
        have hq0 : q.1 ≠ 0 := fun h => hq (Fin.ext h)
        have hstep := hz_parts.2.2 ⟨q.1 - 1, by have := q.2; omega⟩
        have hqeq : (⟨q.1 - 1 + 1, by have := q.2; omega⟩ : Fin inst.n) = q := Fin.ext (by dsimp only; omega)
        dsimp only at hstep
        rw [hqeq] at hstep
        have hpq := hT.2 q hq
        have htgt : stdZStepTarget inst w q = T.stdZ q := by
          unfold stdZStepTarget
          rw [ContactTree.stdZ_child T q hq]
          change -(decZ inst w (T.parent q) * (inst.allEdges.get (decPEdgeFin inst w q)).vec *
                   (inst.allEdges.get (decCEdgeFin inst w q)).vec.conj) = _
          rw [hpar, hpq.2.2.1, hpq.2.2.2.1]
        rw [htgt] at hstep
        have hstd_bnd := (stdZ_bounds_of_depth T q (hT.1 q)).2
        have hb := hdecZ_bnd q
        have hre_abs : |(T.stdZ q).re| < (2 : ℤ) ^ BzOf inst := abs_lt_two_pow_of_natAbs hstd_bnd.1
        have him_abs : |(T.stdZ q).im| < (2 : ℤ) ^ BzOf inst := abs_lt_two_pow_of_natAbs hstd_bnd.2
        have hre : (decZ inst w q).re = (T.stdZ q).re :=
          intToTwosNat_inj hW hb.1 hb.2.1
            (by linarith [neg_abs_le (T.stdZ q).re])
            (by linarith [le_abs_self (T.stdZ q).re]) hstep.1
        have him : (decZ inst w q).im = (T.stdZ q).im :=
          intToTwosNat_inj hW hb.2.2.1 hb.2.2.2
            (by linarith [neg_abs_le (T.stdZ q).im])
            (by linarith [le_abs_self (T.stdZ q).im]) hstep.2
        exact GaussianInt.ext hre him
  exact hgo (T.depth j) j rfl

/-- Under `treeOkSpec` and `kaOkSpec`, `(decKappa, decAlpha)` equals `(treeKappa, treeAlpha)`. -/
private lemma decKappa_decAlpha_eq (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) (hka : kaOkSpec inst w = true) (j : Fin inst.n) :
    decKappa inst w j = treeKappa (reconstructTree inst w htree) j ∧
    decAlpha inst w j = treeAlpha (reconstructTree inst w htree) j := by
  let T := reconstructTree inst w htree
  have hT := reconstructTree_props inst w htree
  have hW : 0 < WOf inst := WOf_pos inst
  have hBzW : BzOf inst + 1 ≤ WOf inst - 1 := by unfold WOf BaOf BbOf BxOf BzOf; omega
  have hpowBz : (2 : ℤ) ^ BzOf inst < (2 : ℤ) ^ (WOf inst - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hka_parts :
      CircuitBuilder.intToTwosNat (WOf inst) (decKappa inst w ⟨0, inst.hn⟩ : ℤ) = CircuitBuilder.intToTwosNat (WOf inst) 1 ∧
      (∀ e : Fin inst.numEdges, decAlpha inst w ⟨0, inst.hn⟩ e = false) ∧
      ∀ idx : Fin (inst.n - 1),
        let q : Fin inst.n := ⟨idx.1 + 1, by omega⟩
        let p := decParentFin inst w q
        let ep := decPEdgeFin inst w q
        let ec := decCEdgeFin inst w q
        let α1 : Fin inst.numEdges → Bool := fun e => xor (decAlpha inst w p e) (decide (e.1 = decPEdge inst w q))
        let κ1 : ℤ := if decAlpha inst w p ep then (decKappa inst w p : ℤ) * ((inst.edgeVec ep).normSq : ℤ)
                      else (decKappa inst w p : ℤ)
        let κ2 : ℤ := if α1 ec then κ1 * ((inst.edgeVec ec).normSq : ℤ) else κ1
        CircuitBuilder.intToTwosNat (WOf inst) (decKappa inst w q : ℤ) = CircuitBuilder.intToTwosNat (WOf inst) κ2 ∧
        ∀ e : Fin inst.numEdges, decAlpha inst w q e = xor (α1 e) (decide (e.1 = decCEdge inst w q)) := by
    unfold kaOkSpec at hka
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
    exact ⟨hka.1.1, hka.1.2, hka.2⟩
  have hpow_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (WOf inst - 1) := by positivity
  have hgo : ∀ (d : ℕ) (q : Fin inst.n), T.depth q = d →
      decKappa inst w q = treeKappa T q ∧ decAlpha inst w q = treeAlpha T q := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro q hqd
      by_cases hq : q = ⟨0, inst.hn⟩
      · subst hq
        rw [treeKappa_root, treeAlpha_root]
        have hk_lt : (decKappa inst w ⟨0, inst.hn⟩ : ℤ) < (2 : ℤ) ^ (WOf inst - 1) := by
          have : (decKappa inst w ⟨0, inst.hn⟩ : ℤ) < (2 : ℤ) ^ BzOf inst := by exact_mod_cast decKappa_lt inst w ⟨0, inst.hn⟩
          linarith
        have h1lt : (1 : ℤ) < (2 : ℤ) ^ (WOf inst - 1) := by
          have : (2 : ℤ) ^ 0 < (2 : ℤ) ^ (WOf inst - 1) := pow_lt_pow_right₀ (by norm_num) (by unfold WOf; omega)
          simpa using this
        have hkeq : (decKappa inst w ⟨0, inst.hn⟩ : ℤ) = 1 :=
          intToTwosNat_inj hW (by linarith [Int.natCast_nonneg (decKappa inst w ⟨0, inst.hn⟩)]) hk_lt
            (by linarith) h1lt hka_parts.1
        exact ⟨by exact_mod_cast hkeq, funext hka_parts.2.1⟩
      · have hlt : T.depth (T.parent q) < d := by rw [← hqd]; exact T.depth_parent_lt q hq
        obtain ⟨ihK, ihA⟩ := ih _ hlt (T.parent q) rfl
        have hq0 : q.1 ≠ 0 := fun h => hq (Fin.ext h)
        have hstep := hka_parts.2.2 ⟨q.1 - 1, by have := q.2; omega⟩
        have hqeq : (⟨q.1 - 1 + 1, by have := q.2; omega⟩ : Fin inst.n) = q := Fin.ext (by dsimp only; omega)
        rw [hqeq] at hstep
        have hpq := hT.2 q hq
        have hαeq : ∀ e : Fin inst.numEdges,
            decAlpha inst w q e = treeAlpha T q e := fun e => by
          rw [hstep.2 e, treeAlpha_child T q hq]
          unfold stepAlpha
          change xor (xor (decAlpha inst w (T.parent q) e) (decide (e.1 = decPEdge inst w q)))
            (decide (e.1 = decCEdge inst w q)) = _
          rw [ihA, hpq.2.2.2.2.1, hpq.2.2.2.2.2, hpq.1, hpq.2.1]
          dsimp only [T]
          simp only [← Fin.ext_iff]
        have hκ2_eq :
            (let p := decParentFin inst w q
             let ep := decPEdgeFin inst w q
             let ec := decCEdgeFin inst w q
             let α1 : Fin inst.numEdges → Bool := fun e => xor (decAlpha inst w p e) (decide (e.1 = decPEdge inst w q))
             let κ1 : ℤ := if decAlpha inst w p ep then (decKappa inst w p : ℤ) * ((inst.edgeVec ep).normSq : ℤ)
                           else (decKappa inst w p : ℤ)
             if α1 ec then κ1 * ((inst.edgeVec ec).normSq : ℤ) else κ1) =
            (treeKappa T q : ℤ) := by
          rw [treeKappa_child T q hq]
          unfold stepKappa
          dsimp only
          change (let ep := decPEdgeFin inst w q
                  let ec := decCEdgeFin inst w q
                  let α1 : Fin inst.numEdges → Bool := fun e => xor (decAlpha inst w (T.parent q) e) (decide (e.1 = decPEdge inst w q))
                  let κ1 : ℤ := if decAlpha inst w (T.parent q) ep then (decKappa inst w (T.parent q) : ℤ) * ((inst.edgeVec ep).normSq : ℤ)
                                else (decKappa inst w (T.parent q) : ℤ)
                  if α1 ec then κ1 * ((inst.edgeVec ec).normSq : ℤ) else κ1) = _
          dsimp only
          rw [ihK, ihA, hpq.2.2.2.2.1, hpq.1, hpq.2.1]
          simp only [Fin.ext_iff]
          split_ifs <;> push_cast <;> rfl
        have hkeq_int := hstep.1
        rw [hκ2_eq] at hkeq_int
        have hk_lt : (decKappa inst w q : ℤ) < (2 : ℤ) ^ (WOf inst - 1) := by
          have : (decKappa inst w q : ℤ) < (2 : ℤ) ^ BzOf inst := by exact_mod_cast decKappa_lt inst w q
          linarith
        have htk_lt : (treeKappa T q : ℤ) < (2 : ℤ) ^ (WOf inst - 1) := by
          have h1 := treeKappa_le_stdZ_normSq T q
          have h2 := stdZ_normSq_lt_of_depth T q (hT.1 q)
          have h3 : 2 * T.depth q * (2 * normConnBitSize inst + 3) + 1 ≤ BzOf inst := by
            unfold BzOf; have := hT.1 q; nlinarith
          have h4 : (T.stdZ q).normSq < 2 ^ BzOf inst :=
            lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h3)
          have h5 : (treeKappa T q : ℤ) < (2 : ℤ) ^ BzOf inst := by exact_mod_cast lt_of_le_of_lt h1 h4
          linarith
        have hkeq : (decKappa inst w q : ℤ) = (treeKappa T q : ℤ) :=
          intToTwosNat_inj hW
            (by linarith [Int.natCast_nonneg (decKappa inst w q)]) hk_lt
            (by linarith [Int.natCast_nonneg (treeKappa T q)]) htk_lt hkeq_int
        exact ⟨by exact_mod_cast hkeq, funext hαeq⟩
  exact hgo (T.depth j) j rfl

/-- Helper: bound `|∑ k : Fin N, f k|` when `∀ k, |f k| ≤ B`. -/
private lemma abs_sum_lt_mul {N : ℕ} (f : Fin N → ℤ) {B : ℤ}
    (hf : ∀ k, |f k| ≤ B) : |∑ k : Fin N, f k| ≤ (N : ℤ) * B := by
  calc |∑ k : Fin N, f k| ≤ ∑ k : Fin N, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin N, B := Finset.sum_le_sum (fun k _ => hf k)
    _ = (N : ℤ) * B := by simp

/-- Helper: `dDim inst ≤ 2 ^ (2 * inst.n - 1)`. -/
private lemma dDim_le_two_pow (inst : NormalizedConnInstance) :
    (dDim inst : ℤ) ≤ (2 : ℤ) ^ (2 * inst.n - 1) := by
  unfold dDim
  have h : 2 * inst.n - 1 ≤ 2 ^ (2 * inst.n - 1) := le_of_lt Nat.lt_two_pow_self
  exact_mod_cast h

/-- Under `treeOkSpec` + `stdZOkSpec` + `invOkSpec`, `Δ ≠ 0` and `AI * X = Δ • 1` in `ℤ`,
so `AI.det ≠ 0` and `(AI.map Int.cast)⁻¹ = (Δ : ℚ)⁻¹ • (X.map Int.cast)`. -/
private lemma inv_eq_of_invOkSpec (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) (hz : stdZOkSpec inst w = true) (hinv : invOkSpec inst w = true) :
    let T := reconstructTree inst w htree
    let sides : ChoiceOfSides inst := fun p => (decOwner inst w p, decSideFin inst w p)
    let I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst) := decRowFin inst w
    let A := polytopeA inst T T.stdZ sides
    let AI := A.submatrix I id
    let X : Matrix (Fin (2 * inst.n - 1)) (Fin (2 * inst.n - 1)) ℤ := decX inst w
    decDelta inst w ≠ 0 ∧
    (∀ r c, ∑ k : Fin (2 * inst.n - 1), AI r k * X k c = if r = c then decDelta inst w else 0) ∧
    AI.det ≠ 0 ∧
    (AI.map (Int.cast (R := ℚ)))⁻¹ = (decDelta inst w : ℚ)⁻¹ • (X.map (Int.cast (R := ℚ))) := by
  let T := reconstructTree inst w htree
  let sides : ChoiceOfSides inst := fun p => (decOwner inst w p, decSideFin inst w p)
  let I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst) := decRowFin inst w
  have hT := reconstructTree_props inst w htree
  have hdecZ : decZ inst w = T.stdZ := funext (decZ_eq_stdZ inst w htree hz)
  have hAB : specA inst w = polytopeA inst T T.stdZ sides ∧
      specBint inst w = polytopeBint inst T T.stdZ sides := by
    have h := specA_specBint_eq_polytope inst w T sides
      (fun _ _ => rfl) (fun j hj => (hT.2 j hj).2.2.1) (fun j hj => (hT.2 j hj).2.2.2.1)
      (fun _ => rfl) (fun _ => rfl)
    rwa [hdecZ] at h
  have hW : 0 < WOf inst := WOf_pos inst
  have hinv_parts :
      CircuitBuilder.intToTwosNat (WOf inst) (decDelta inst w) % 2 ^ WOf inst ≠
        CircuitBuilder.intToTwosNat (WOf inst) 0 % 2 ^ WOf inst ∧
      ∀ r c : Fin (dDim inst),
        CircuitBuilder.intToTwosNat (WOf inst)
          (∑ k : Fin (dDim inst), specAI inst w r k * decX inst w k c) % 2 ^ WOf inst =
        CircuitBuilder.intToTwosNat (WOf inst) (if r = c then decDelta inst w else 0) % 2 ^ WOf inst := by
    unfold invOkSpec at hinv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv
    exact ⟨hinv.1, hinv.2⟩
  have hΔne : decDelta inst w ≠ 0 := fun h0 => by
    apply hinv_parts.1; rw [h0]
  have hBndAB := polytopeA_Bint_entry_bounds inst T T.stdZ (fun q => (stdZ_bounds_of_depth T q (hT.1 q)).2) sides
  have hmul_eq : ∀ r c : Fin (2 * inst.n - 1),
      ∑ k : Fin (2 * inst.n - 1), (polytopeA inst T T.stdZ sides).submatrix I id r k * decX inst w k c =
        if r = c then decDelta inst w else 0 := by
    intro r c
    have hmod := hinv_parts.2 r c
    have hAI_eq : ∀ k, specAI inst w r k = (polytopeA inst T T.stdZ sides).submatrix I id r k := fun k => by
      unfold specAI; rw [hAB.1]; rfl
    simp_rw [hAI_eq] at hmod
    have hsum_abs : |∑ k : Fin (2 * inst.n - 1),
        (polytopeA inst T T.stdZ sides).submatrix I id r k * decX inst w k c| < (2 : ℤ) ^ (WOf inst - 1) := by
      have hterm : ∀ k : Fin (2 * inst.n - 1),
          |(polytopeA inst T T.stdZ sides).submatrix I id r k * decX inst w k c| ≤
            (2 : ℤ) ^ (BaOf inst + BxOf inst) := fun k => by
        rw [abs_mul, pow_add]
        have ha : |(polytopeA inst T T.stdZ sides).submatrix I id r k| ≤ (2 : ℤ) ^ BaOf inst :=
          le_of_lt (abs_lt_two_pow_of_natAbs (hBndAB.1 (I r) k))
        have hx : |decX inst w k c| ≤ (2 : ℤ) ^ BxOf inst := by
          have := decX_bounds inst w k c; rw [abs_le]; exact ⟨this.1, le_of_lt this.2⟩
        exact mul_le_mul ha hx (abs_nonneg _) (by positivity)
      have h1 := abs_sum_lt_mul _ hterm
      have h2 := dDim_le_two_pow inst
      unfold dDim at h2
      have h3 : ((2 * inst.n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (BaOf inst + BxOf inst) ≤
          (2 : ℤ) ^ (2 * inst.n - 1 + BaOf inst + BxOf inst) := by
        rw [show 2 * inst.n - 1 + BaOf inst + BxOf inst = (2 * inst.n - 1) + (BaOf inst + BxOf inst) by omega,
            pow_add (2 : ℤ) (2 * inst.n - 1)]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)
      have h4 : (2 : ℤ) ^ (2 * inst.n - 1 + BaOf inst + BxOf inst) < (2 : ℤ) ^ (WOf inst - 1) :=
        pow_lt_pow_right₀ (by norm_num) (by unfold WOf; omega)
      linarith
    have hrhs_abs : |if r = c then decDelta inst w else 0| < (2 : ℤ) ^ (WOf inst - 1) := by
      split_ifs
      · have h := decDelta_bounds inst w
        have hpow : (2 : ℤ) ^ BxOf inst < (2 : ℤ) ^ (WOf inst - 1) :=
          pow_lt_pow_right₀ (by norm_num) (by unfold WOf; omega)
        rw [abs_lt]; constructor <;> linarith
      · simp
    exact eq_of_intToTwosNat_mod_eq hW
      (by linarith [neg_abs_le (∑ k : Fin (2 * inst.n - 1),
        (polytopeA inst T T.stdZ sides).submatrix I id r k * decX inst w k c)])
      (by linarith [le_abs_self (∑ k : Fin (2 * inst.n - 1),
        (polytopeA inst T T.stdZ sides).submatrix I id r k * decX inst w k c)])
      (by linarith [neg_abs_le (if r = c then decDelta inst w else 0)])
      (by linarith [le_abs_self (if r = c then decDelta inst w else 0)])
      hmod
  let AI := (polytopeA inst T T.stdZ sides).submatrix I id
  let X : Matrix (Fin (2 * inst.n - 1)) (Fin (2 * inst.n - 1)) ℤ := decX inst w
  have hQ_mul : AI.map (Int.cast (R := ℚ)) * ((decDelta inst w : ℚ)⁻¹ • X.map (Int.cast (R := ℚ))) = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    have hsum : ∑ k : Fin (2 * inst.n - 1), (AI r k : ℚ) * ((decDelta inst w : ℚ)⁻¹ * (X k c : ℚ)) =
        (decDelta inst w : ℚ)⁻¹ * ∑ k : Fin (2 * inst.n - 1), (AI r k : ℚ) * (X k c : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hcast : (∑ k : Fin (2 * inst.n - 1), (AI r k : ℚ) * (X k c : ℚ)) =
        ((if r = c then decDelta inst w else 0 : ℤ) : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) (hmul_eq r c)
      dsimp only [AI, X]
      simpa using this
    rw [hcast]
    have hΔq : (decDelta inst w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔne
    split_ifs <;> simp [hΔq]
  have hdetQ : (AI.map (Int.cast (R := ℚ))).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hQ_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetZ : AI.det ≠ 0 := fun h0 => by
    apply hdetQ
    have : (AI.map (Int.cast (R := ℚ))).det = (AI.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) AI).symm
    rw [this, h0]; simp
  have hinvQ : (AI.map (Int.cast (R := ℚ)))⁻¹ = (decDelta inst w : ℚ)⁻¹ • X.map (Int.cast (R := ℚ)) :=
    Matrix.inv_eq_right_inv hQ_mul
  exact ⟨hΔne, hmul_eq, hdetZ, hinvQ⟩

/-- Non-overflow bounds for `specWeakCoeff` and `specStrictCoeff` under valid witness. -/
private lemma specCoeffs_bounds (inst : NormalizedConnInstance) (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) (hz : stdZOkSpec inst w = true) (_hka : kaOkSpec inst w = true) :
    (∀ ℓ m, |specWeakCoeff inst w ℓ m| < (2 : ℤ) ^ (WOf inst - 1)) ∧
    (∀ m, |specStrictCoeff inst w m| < (2 : ℤ) ^ (WOf inst - 1)) := by
  let T := reconstructTree inst w htree
  let sides : ChoiceOfSides inst := fun p => (decOwner inst w p, decSideFin inst w p)
  have hT := reconstructTree_props inst w htree
  have hdecZ : decZ inst w = T.stdZ := funext (decZ_eq_stdZ inst w htree hz)
  have hAB : specA inst w = polytopeA inst T T.stdZ sides ∧
      specBint inst w = polytopeBint inst T T.stdZ sides := by
    have h := specA_specBint_eq_polytope inst w T sides
      (fun _ _ => rfl) (fun j hj => (hT.2 j hj).2.2.1) (fun j hj => (hT.2 j hj).2.2.2.1)
      (fun _ => rfl) (fun _ => rfl)
    rwa [hdecZ] at h
  have hBndAB := polytopeA_Bint_entry_bounds inst T T.stdZ (fun q => (stdZ_bounds_of_depth T q (hT.1 q)).2) sides
  have hR_bnd : ∀ k m, |specR inst w k m| ≤ (2 : ℤ) ^ (2 * inst.n - 1 + BxOf inst + BbOf inst) := fun k m => by
    unfold specR specBI
    have hterm : ∀ r : Fin (dDim inst), |decX inst w k r * specBint inst w (decRowFin inst w r) m| ≤
        (2 : ℤ) ^ (BxOf inst + BbOf inst) := fun r => by
      rw [abs_mul, pow_add]
      have hx : |decX inst w k r| ≤ (2 : ℤ) ^ BxOf inst := by
        have := decX_bounds inst w k r; rw [abs_le]; exact ⟨this.1, le_of_lt this.2⟩
      have hb : |specBint inst w (decRowFin inst w r) m| ≤ (2 : ℤ) ^ BbOf inst := by
        rw [hAB.2]; exact le_of_lt (abs_lt_two_pow_of_natAbs (hBndAB.2 (decRowFin inst w r) m))
      exact mul_le_mul hx hb (abs_nonneg _) (by positivity)
    calc |∑ r : Fin (dDim inst), decX inst w k r * specBint inst w (decRowFin inst w r) m|
        ≤ (dDim inst : ℤ) * (2 : ℤ) ^ (BxOf inst + BbOf inst) := abs_sum_lt_mul _ hterm
      _ ≤ (2 : ℤ) ^ (2 * inst.n - 1) * (2 : ℤ) ^ (BxOf inst + BbOf inst) :=
          mul_le_mul_of_nonneg_right (dDim_le_two_pow inst) (by positivity)
      _ = (2 : ℤ) ^ (2 * inst.n - 1 + BxOf inst + BbOf inst) := by rw [← pow_add]; congr 1; omega
  have hPK_bnd : ∀ m, |specPK inst w m| < (2 : ℤ) ^ (inst.n * BzOf inst) := fun m => by
    unfold specPK specD
    have hD_lt : ∀ q : Fin inst.n, 0 ≤ ((decZ inst w q).normSq : ℤ) ∧
        ((decZ inst w q).normSq : ℤ) < (2 : ℤ) ^ BzOf inst := fun q => by
      rw [hdecZ]
      refine ⟨by positivity, ?_⟩
      have h2 := stdZ_normSq_lt_of_depth T q (hT.1 q)
      have h3 : 2 * T.depth q * (2 * normConnBitSize inst + 3) + 1 ≤ BzOf inst := by
        unfold BzOf; have := hT.1 q; nlinarith
      exact_mod_cast lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h3)
    have hprod_le : (∏ q : Fin inst.n, if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ)) ≤
        (2 : ℤ) ^ ((inst.n - 1) * BzOf inst) := by
      have hfac : ∀ q : Fin inst.n, 0 ≤ (if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ)) ∧
          (if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ)) ≤
            if q = m then (1 : ℤ) else (2 : ℤ) ^ BzOf inst := fun q => by
        split_ifs
        · exact ⟨by norm_num, le_rfl⟩
        · exact ⟨(hD_lt q).1, le_of_lt (hD_lt q).2⟩
      have hle : (∏ q : Fin inst.n, if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ)) ≤
          ∏ q : Fin inst.n, if q = m then (1 : ℤ) else (2 : ℤ) ^ BzOf inst :=
        Finset.prod_le_prod (fun q _ => (hfac q).1) (fun q _ => (hfac q).2)
      have hprod_pow : (∏ q : Fin inst.n, if q = m then (1 : ℤ) else (2 : ℤ) ^ BzOf inst) =
          (2 : ℤ) ^ ((inst.n - 1) * BzOf inst) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        have hcard : (Finset.univ.filter fun q : Fin inst.n => ¬ q = m).card = inst.n - 1 := by
          have : (Finset.univ.filter fun q : Fin inst.n => ¬ q = m) = Finset.univ.erase m := by
            ext q; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
        rw [hcard, ← pow_mul, mul_comm]
      exact hle.trans_eq hprod_pow
    have hprod_nn : 0 ≤ ∏ q : Fin inst.n, if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ) :=
      Finset.prod_nonneg fun q _ => by split_ifs; norm_num; exact (hD_lt q).1
    have hκ_lt : (decKappa inst w m : ℤ) < (2 : ℤ) ^ BzOf inst := by
      exact_mod_cast decKappa_lt inst w m
    have hnn : 0 ≤ (∏ q : Fin inst.n, if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ)) *
        (decKappa inst w m : ℤ) := mul_nonneg hprod_nn (by positivity)
    rw [abs_of_nonneg hnn]
    calc (∏ q : Fin inst.n, if q = m then (1 : ℤ) else ((decZ inst w q).normSq : ℤ)) * (decKappa inst w m : ℤ)
        ≤ (2 : ℤ) ^ ((inst.n - 1) * BzOf inst) * (decKappa inst w m : ℤ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ < (2 : ℤ) ^ ((inst.n - 1) * BzOf inst) * (2 : ℤ) ^ BzOf inst :=
          mul_lt_mul_of_pos_left hκ_lt (by positivity)
      _ = (2 : ℤ) ^ (inst.n * BzOf inst) := by
          rw [← pow_add]; congr 1
          have := inst.hn
          calc (inst.n - 1) * BzOf inst + BzOf inst = (inst.n - 1 + 1) * BzOf inst := by ring
            _ = inst.n * BzOf inst := by rw [Nat.sub_add_cancel this]
  have hsgn_abs : |specSgnDelta inst w| = 1 := by
    unfold specSgnDelta; split_ifs <;> norm_num
  constructor
  · intro ℓ m
    unfold specWeakCoeff
    rw [abs_mul, abs_mul, hsgn_abs, one_mul]
    have hNW : |specNWeak inst w ℓ m| ≤ (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst + 1) := by
      unfold specNWeak
      have h1 : |∑ k : Fin (dDim inst), specA inst w ℓ k * specR inst w k m| ≤
          (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst) := by
        have hterm : ∀ k : Fin (dDim inst), |specA inst w ℓ k * specR inst w k m| ≤
            (2 : ℤ) ^ (BaOf inst + (2 * inst.n - 1 + BxOf inst + BbOf inst)) := fun k => by
          rw [abs_mul, pow_add]
          have ha : |specA inst w ℓ k| ≤ (2 : ℤ) ^ BaOf inst := by
            rw [hAB.1]; exact le_of_lt (abs_lt_two_pow_of_natAbs (hBndAB.1 ℓ k))
          exact mul_le_mul ha (hR_bnd k m) (abs_nonneg _) (by positivity)
        calc |∑ k : Fin (dDim inst), specA inst w ℓ k * specR inst w k m|
            ≤ (dDim inst : ℤ) * (2 : ℤ) ^ (BaOf inst + (2 * inst.n - 1 + BxOf inst + BbOf inst)) :=
              abs_sum_lt_mul _ hterm
          _ ≤ (2 : ℤ) ^ (2 * inst.n - 1) * (2 : ℤ) ^ (BaOf inst + (2 * inst.n - 1 + BxOf inst + BbOf inst)) :=
              mul_le_mul_of_nonneg_right (dDim_le_two_pow inst) (by positivity)
          _ = (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst) := by
              rw [← pow_add]; congr 1; omega
      have h2 : |decDelta inst w * specBint inst w ℓ m| ≤
          (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst) := by
        rw [abs_mul]
        have hΔ : |decDelta inst w| ≤ (2 : ℤ) ^ BxOf inst := by
          have := decDelta_bounds inst w; rw [abs_le]; exact ⟨this.1, le_of_lt this.2⟩
        have hb : |specBint inst w ℓ m| ≤ (2 : ℤ) ^ BbOf inst := by
          rw [hAB.2]; exact le_of_lt (abs_lt_two_pow_of_natAbs (hBndAB.2 ℓ m))
        calc |decDelta inst w| * |specBint inst w ℓ m|
            ≤ (2 : ℤ) ^ BxOf inst * (2 : ℤ) ^ BbOf inst := mul_le_mul hΔ hb (abs_nonneg _) (by positivity)
          _ = (2 : ℤ) ^ (BxOf inst + BbOf inst) := (pow_add _ _ _).symm
          _ ≤ (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
      calc |∑ k : Fin (dDim inst), specA inst w ℓ k * specR inst w k m - decDelta inst w * specBint inst w ℓ m|
          ≤ |∑ k : Fin (dDim inst), specA inst w ℓ k * specR inst w k m| + |decDelta inst w * specBint inst w ℓ m| :=
            abs_sub _ _
        _ ≤ (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst) +
            (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst) := add_le_add h1 h2
        _ = (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst + 1) := by
            rw [pow_succ]; ring
    calc |specNWeak inst w ℓ m| * |specPK inst w m|
        ≤ (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst + 1) * |specPK inst w m| :=
          mul_le_mul_of_nonneg_right hNW (abs_nonneg _)
      _ < (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst + 1) * (2 : ℤ) ^ (inst.n * BzOf inst) :=
          mul_lt_mul_of_pos_left (hPK_bnd m) (by positivity)
      _ = (2 : ℤ) ^ (2 * (2 * inst.n - 1) + BaOf inst + BxOf inst + BbOf inst + 1 + inst.n * BzOf inst) :=
          (pow_add _ _ _).symm
      _ ≤ (2 : ℤ) ^ (WOf inst - 1) := by
          apply pow_le_pow_right₀ (by norm_num)
          unfold WOf
          have : inst.n * BzOf inst ≤ (inst.n + 1) * BzOf inst := Nat.mul_le_mul_right _ (by omega)
          omega
  · intro m
    unfold specStrictCoeff
    rw [abs_mul, abs_mul, hsgn_abs, one_mul]
    calc |specR inst w ⟨2 * inst.n - 2, by unfold dDim; have := inst.hn; omega⟩ m| * |specPK inst w m|
        ≤ (2 : ℤ) ^ (2 * inst.n - 1 + BxOf inst + BbOf inst) * |specPK inst w m| :=
          mul_le_mul_of_nonneg_right (hR_bnd _ m) (abs_nonneg _)
      _ < (2 : ℤ) ^ (2 * inst.n - 1 + BxOf inst + BbOf inst) * (2 : ℤ) ^ (inst.n * BzOf inst) :=
          mul_lt_mul_of_pos_left (hPK_bnd m) (by positivity)
      _ = (2 : ℤ) ^ (2 * inst.n - 1 + BxOf inst + BbOf inst + inst.n * BzOf inst) := (pow_add _ _ _).symm
      _ ≤ (2 : ℤ) ^ (WOf inst - 1) := by
          apply pow_le_pow_right₀ (by norm_num)
          unfold WOf
          have : inst.n * BzOf inst ≤ (inst.n + 1) * BzOf inst := Nat.mul_le_mul_right _ (by omega)
          omega

/-- Exact algebraic identity: under a valid witness `w`, the weak and strict row evaluations of
`connToRowSystemPoly inst` equal a positive scalar `P > 0` times the rational sign tests of
`evalCertificate`. -/
private lemma evalRows_eq_scaled_sign_tests (inst : NormalizedConnInstance)
    (w : Fin (witnessLen inst) → Bool)
    (htree : treeOkSpec inst w = true) (hz : stdZOkSpec inst w = true)
    (hka : kaOkSpec inst w = true) (hinv : invOkSpec inst w = true) :
    let T := reconstructTree inst w htree
    let sides : ChoiceOfSides inst := fun p => (decOwner inst w p, decSideFin inst w p)
    let I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst) := decRowFin inst w
    let c : Certificate inst := ⟨T, sides, I⟩
    let A := polytopeA inst T T.stdZ sides
    let B := polytopeB inst T T.stdZ sides
    let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
      ((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id
    let R_weak : Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℚ :=
      A.map (Int.cast (R := ℚ)) * M_rat - B
    let rStar : Fin inst.n → ℚ := M_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩
    let P : ℝ := |(decDelta inst w : ℝ)| * ∏ q : Fin inst.n, ((T.stdZ q).normSq : ℝ)
    0 < P ∧
    evalCertificate inst c = some (fun ℓ => R_weak ℓ, rStar) ∧
    (∀ ℓ : Fin (polytopeNumRows inst),
      (connToRowSystemPoly inst).evalRow w ℓ =
        P * ∑ m : Fin inst.n, (R_weak ℓ m : ℝ) * ContactTree.muVec T.stdZ m) ∧
    (∀ ts, (connToRowSystemPoly inst).strictRow = some ts →
      (connToRowSystemPoly inst).evalTerms w ts =
        P * ∑ m : Fin inst.n, (rStar m : ℝ) * ContactTree.muVec T.stdZ m) := by
  let T := reconstructTree inst w htree
  let sides : ChoiceOfSides inst := fun p => (decOwner inst w p, decSideFin inst w p)
  let I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst) := decRowFin inst w
  let c : Certificate inst := ⟨T, sides, I⟩
  let A := polytopeA inst T T.stdZ sides
  let B := polytopeB inst T T.stdZ sides
  let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
    ((A.submatrix I id).map (Int.cast (R := ℚ)))⁻¹ * B.submatrix I id
  let R_weak : Matrix (Fin (polytopeNumRows inst)) (Fin inst.n) ℚ :=
    A.map (Int.cast (R := ℚ)) * M_rat - B
  let rStar : Fin inst.n → ℚ := M_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩
  let P : ℝ := |(decDelta inst w : ℝ)| * ∏ q : Fin inst.n, ((T.stdZ q).normSq : ℝ)
  have hT := reconstructTree_props inst w htree
  have hdecZ : decZ inst w = T.stdZ := funext (decZ_eq_stdZ inst w htree hz)
  have hKA := decKappa_decAlpha_eq inst w htree hka
  have hInv := inv_eq_of_invOkSpec inst w htree hz hinv
  have hBndC := specCoeffs_bounds inst w htree hz hka
  have hAB : specA inst w = A ∧ specBint inst w = polytopeBint inst T T.stdZ sides := by
    have h := specA_specBint_eq_polytope inst w T sides
      (fun _ _ => rfl) (fun j hj => (hT.2 j hj).2.2.1) (fun j hj => (hT.2 j hj).2.2.2.1)
      (fun _ => rfl) (fun _ => rfl)
    rwa [hdecZ] at h
  have hDpos : ∀ q : Fin inst.n, (0 : ℝ) < ((T.stdZ q).normSq : ℝ) := fun q =>
    Nat.cast_pos.mpr (stdZ_normSq_pos T q)
  have hPpos : 0 < P :=
    mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hInv.1)) (Finset.prod_pos fun q _ => hDpos q)
  have hevalCert : evalCertificate inst c = some (fun ℓ => R_weak ℓ, rStar) := by
    unfold evalCertificate; dsimp only [c]; rw [if_neg hInv.2.2.1]
  -- Algebraic relation between M_rat, R_weak, and specR / specNWeak
  have hB_div : ∀ ℓ m, (B ℓ m : ℝ) = (specBint inst w ℓ m : ℝ) / ((T.stdZ m).normSq : ℝ) := fun ℓ m => by
    have h := polytopeB_eq_polytopeBint_div inst T T.stdZ (ContactTree.stdZ_root T) sides ℓ m
    have hR := congrArg (Rat.cast (K := ℝ)) h
    rw [hAB.2]
    simpa [B] using hR
  have hMrat_eq : ∀ k m, (M_rat k m : ℝ) =
      (specR inst w k m : ℝ) / ((decDelta inst w : ℝ) * ((T.stdZ m).normSq : ℝ)) := fun k m => by
    have h1 : M_rat k m = (decDelta inst w : ℚ)⁻¹ * ∑ r : Fin (2 * inst.n - 1),
        (decX inst w k r : ℚ) * B (I r) m := by
      dsimp only [M_rat]
      rw [hInv.2.2.2]
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.submatrix_apply, id_eq, smul_eq_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hR := congrArg (Rat.cast (K := ℝ)) h1
    simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_intCast, Rat.cast_sum] at hR
    rw [hR]
    simp_rw [hB_div]
    unfold specR specBI
    push_cast
    rw [Finset.sum_div]
    have hΔr : (decDelta inst w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hInv.1
    have hDm : ((T.stdZ m).normSq : ℝ) ≠ 0 := ne_of_gt (hDpos m)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp [hΔr, hDm]; rfl
  have hRweak_eq : ∀ ℓ m, (R_weak ℓ m : ℝ) =
      (specNWeak inst w ℓ m : ℝ) / ((decDelta inst w : ℝ) * ((T.stdZ m).normSq : ℝ)) := fun ℓ m => by
    have h1 : (R_weak ℓ m : ℝ) = (∑ k : Fin (2 * inst.n - 1), (A ℓ k : ℝ) * (M_rat k m : ℝ)) - (B ℓ m : ℝ) := by
      simp [R_weak, Matrix.mul_apply]
    rw [h1, hB_div ℓ m]
    simp_rw [hMrat_eq, ← mul_div_assoc]
    unfold specNWeak
    rw [hAB.1]
    push_cast
    have hΔr : (decDelta inst w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hInv.1
    have hDm : ((T.stdZ m).normSq : ℝ) ≠ 0 := ne_of_gt (hDpos m)
    rw [← Finset.sum_div]
    field_simp [hΔr, hDm]; rfl
  -- Helper: P * (N / (Δ * D_m)) * |z_m| = (sgn(Δ) * N * PK_m) * (∏_e |u_e|^{α_{m,e}})
  have hterm_id : ∀ (N : ℤ) (m : Fin inst.n),
      ((specSgnDelta inst w * N * specPK inst w m : ℤ) : ℝ) *
        (∏ e : Fin inst.numEdges, if decAlpha inst w m e then (inst.edgeVec e).len else 1) =
      P * ((N : ℝ) / ((decDelta inst w : ℝ) * ((T.stdZ m).normSq : ℝ))) * ContactTree.muVec T.stdZ m := by
    intro N m
    have hprod_split : (∏ q : Fin inst.n, ((T.stdZ q).normSq : ℝ)) =
        (∏ q : Fin inst.n, if q = m then (1 : ℝ) else ((T.stdZ q).normSq : ℝ)) * ((T.stdZ m).normSq : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), mul_comm]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext q; simp
    have hsgn_mul : (specSgnDelta inst w : ℝ) * (decDelta inst w : ℝ) = |(decDelta inst w : ℝ)| := by
      unfold specSgnDelta
      by_cases hneg : decDelta inst w < 0
      · have hnegR : (decDelta inst w : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
        rw [if_pos hneg, abs_of_neg hnegR]; push_cast; ring
      · have hnnR : 0 ≤ (decDelta inst w : ℝ) := by exact_mod_cast not_lt.mp hneg
        rw [if_neg hneg, abs_of_nonneg hnnR]; push_cast; ring
    have hmu : ContactTree.muVec T.stdZ m =
        ((decKappa inst w m : ℤ) : ℝ) *
          ∏ e : Fin inst.numEdges, if decAlpha inst w m e then (inst.edgeVec e).len else 1 := by
      unfold ContactTree.muVec
      rw [norm_stdZ_eq_treeKappa_treeAlpha T m, (hKA m).1, (hKA m).2]
      norm_cast
    have hPK_cast : (specPK inst w m : ℝ) =
        (∏ q : Fin inst.n, if q = m then (1 : ℝ) else ((T.stdZ q).normSq : ℝ)) * ((decKappa inst w m : ℤ) : ℝ) := by
      unfold specPK specD
      rw [hdecZ]; push_cast; rfl
    have hΔr : (decDelta inst w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hInv.1
    have hDm : ((T.stdZ m).normSq : ℝ) ≠ 0 := ne_of_gt (hDpos m)
    push_cast
    rw [hPK_cast, hmu]
    dsimp only [P]
    rw [hprod_split, ← hsgn_mul]
    field_simp [hΔr, hDm]
  -- Now evaluate `connToRowSystemPoly inst` using `buildFullCircuit`
  let fc := PolyWit.buildFullCircuit inst
  have hW : 0 < WOf inst := WOf_pos inst
  have hAlphaEv : ∀ m e (hlt : alphaWireIdx inst m e < fc.cb.toBoolCircuit.numInputs + fc.cb.toBoolCircuit.numGates),
      fc.cb.toBoolCircuit.evalWire w (alphaWireIdx inst m e) hlt = decAlpha inst w m e := fun m e hlt =>
    eval_alphaWireIdx inst fc.cb m e w
  have hWeakEv : ∀ ℓ m,
      twosComplement (fun b => fc.cb.toBoolCircuit.evalWire w (fc.weakW ℓ m b)
        (toBoolCircuit_numWires fc.cb ▸ fc.ltWeak ℓ m b)) = specWeakCoeff inst w ℓ m := fun ℓ m => by
    have hcor := fc.corWeak ℓ m w
    have hb := hBndC.1 ℓ m
    exact twosComplement_of_natVal_mod hW
      (by linarith [neg_abs_le (specWeakCoeff inst w ℓ m)])
      (by linarith [le_abs_self (specWeakCoeff inst w ℓ m)]) hcor
  have hStrictEv : ∀ m,
      twosComplement (fun b => fc.cb.toBoolCircuit.evalWire w (fc.strictW m b)
        (toBoolCircuit_numWires fc.cb ▸ fc.ltStrict m b)) = specStrictCoeff inst w m := fun m => by
    have hcor := fc.corStrict m w
    have hb := hBndC.2 m
    exact twosComplement_of_natVal_mod hW
      (by linarith [neg_abs_le (specStrictCoeff inst w m)])
      (by linarith [le_abs_self (specStrictCoeff inst w m)]) hcor
  refine ⟨hPpos, hevalCert, ?_, ?_⟩
  · intro ℓ
    unfold connToRowSystemPoly fullCircuitToRowSystem WeakRowSystem.evalRow
    dsimp only
    rw [List.map_map]
    change ((List.finRange inst.n).map fun m =>
      (twosComplement (fun b => fc.cb.toBoolCircuit.evalWire w (fc.weakW ℓ m b)
        (toBoolCircuit_numWires fc.cb ▸ fc.ltWeak ℓ m b)) : ℝ) *
      ∏ e : Fin inst.numEdges,
        if fc.cb.toBoolCircuit.evalWire w (alphaWireIdx inst m e)
          (toBoolCircuit_numWires fc.cb ▸ alphaWireIdx_lt inst fc.cb m e)
        then (inst.edgeVec e).len else 1).sum = _
    rw [← Fin.sum_univ_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hWeakEv ℓ m]
    simp_rw [hAlphaEv m]
    rw [hRweak_eq ℓ m]
    unfold specWeakCoeff
    rw [hterm_id (specNWeak inst w ℓ m) m, mul_assoc]
  · intro ts hts
    have hts_eq : ts = (List.finRange inst.n).map fun m =>
        { coeffWires := fun b => ⟨fc.strictW m b, toBoolCircuit_numWires fc.cb ▸ fc.ltStrict m b⟩
          alphaWires := fun e => ⟨alphaWireIdx inst m e,
            toBoolCircuit_numWires fc.cb ▸ alphaWireIdx_lt inst fc.cb m e⟩ } := by
      change some _ = some ts at hts; exact (Option.some.inj hts).symm
    subst hts_eq
    unfold connToRowSystemPoly fullCircuitToRowSystem LengthProductRowSystem.evalTerms
    dsimp only
    rw [List.map_map]
    change ((List.finRange inst.n).map fun m =>
      (twosComplement (fun b => fc.cb.toBoolCircuit.evalWire w (fc.strictW m b)
        (toBoolCircuit_numWires fc.cb ▸ fc.ltStrict m b)) : ℝ) *
      ∏ e : Fin inst.numEdges,
        if fc.cb.toBoolCircuit.evalWire w (alphaWireIdx inst m e)
          (toBoolCircuit_numWires fc.cb ▸ alphaWireIdx_lt inst fc.cb m e)
        then (inst.edgeVec e).len else 1).sum = _
    rw [← Fin.sum_univ_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hStrictEv m]
    simp_rw [hAlphaEv m]
    have hrS : (rStar m : ℝ) =
        (specR inst w ⟨2 * inst.n - 2, by unfold dDim; have := inst.hn; omega⟩ m : ℝ) /
          ((decDelta inst w : ℝ) * ((T.stdZ m).normSq : ℝ)) :=
      hMrat_eq ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ m
    rw [hrS]
    unfold specStrictCoeff
    rw [hterm_id (specR inst w ⟨2 * inst.n - 2, by unfold dDim; have := inst.hn; omega⟩ m) m, mul_assoc]

/-- Soundness: acceptance of `connToRowSystemPoly inst` implies `ConnAccepted inst`. -/
private theorem connToRowSystemPoly_sound (inst : NormalizedConnInstance)
    (h : (connToRowSystemPoly inst).Accepted) : ConnAccepted inst := by
  rcases h with ⟨w, haccW, hweak, hstrict⟩
  let fc := PolyWit.buildFullCircuit inst
  have hacc : fullAccSpec inst w = true := by
    have hev : (connToRowSystemPoly inst).circuit.evalWire w
        (connToRowSystemPoly inst).accWire.1 (connToRowSystemPoly inst).accWire.2 =
        fc.cb.eval w fc.accW fc.ltAcc := rfl
    rw [← fc.corAcc w, ← hev, haccW]
  have hparts : treeOkSpec inst w = true ∧ stdZOkSpec inst w = true ∧
      kaOkSpec inst w = true ∧ invOkSpec inst w = true := by
    unfold fullAccSpec at hacc; simp only [Bool.and_eq_true] at hacc
    exact ⟨hacc.1.1.1, hacc.1.1.2, hacc.1.2, hacc.2⟩
  obtain ⟨hPpos, heval, hrowEq, hstrictEq⟩ :=
    evalRows_eq_scaled_sign_tests inst w hparts.1 hparts.2.1 hparts.2.2.1 hparts.2.2.2
  rw [corollary_2_8_sign_tests]
  refine ⟨_, _, _, heval, ?_, ?_⟩
  · intro ℓ
    have h0 := hweak ℓ
    rw [hrowEq ℓ] at h0
    exact nonneg_of_mul_nonneg_right h0 hPpos
  · have h0 := hstrict _ rfl
    rw [hstrictEq _ rfl] at h0
    exact pos_of_mul_pos_right h0 (le_of_lt hPpos)

/-! ### Completeness: Witness Encoding & Round-Trip Decoding -/

/-- Pack a certificate `(T, sides, I, Δ, X)` into a flat witness bit-vector of length `witnessLen inst`. -/
private def encodeWitness (inst : NormalizedConnInstance)
    (T : ContactTree inst) (sides : ChoiceOfSides inst)
    (I : Fin (dDim inst) → Fin (KRows inst))
    (Δ : ℤ) (X : Matrix (Fin (dDim inst)) (Fin (dDim inst)) ℤ) :
    Fin (witnessLen inst) → Bool := fun i =>
  let idx := i.1
  if h1 : idx < offDepth inst then
    have hw : 0 < wN inst := by unfold wN natBitLen; omega
    let j : Fin inst.n := ⟨idx / wN inst, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offDepth at h1; omega)⟩
    (T.parent j).1.testBit (idx % wN inst)
  else if h2 : idx < offPEdge inst then
    have hw : 0 < wN inst := by unfold wN natBitLen; omega
    let r := idx - offDepth inst
    let j : Fin inst.n := ⟨r / wN inst, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offPEdge at h2; omega)⟩
    (T.depth j).testBit (r % wN inst)
  else if h3 : idx < offCEdge inst then
    have hw : 0 < wM inst := by unfold wM natBitLen; omega
    let r := idx - offPEdge inst
    let j : Fin inst.n := ⟨r / wM inst, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offCEdge at h3; omega)⟩
    (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).1.testBit (r % wM inst)
  else if h4 : idx < offZRe inst then
    have hw : 0 < wM inst := by unfold wM natBitLen; omega
    let r := idx - offCEdge inst
    let j : Fin inst.n := ⟨r / wM inst, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offZRe at h4; omega)⟩
    (globalEdgeIdxPoly inst j (T.childEdge j)).1.testBit (r % wM inst)
  else if h5 : idx < offZIm inst then
    let r := idx - offZRe inst
    let j : Fin inst.n := ⟨r / (BzOf inst + 1), Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offZIm at h5; omega)⟩
    (CircuitBuilder.intToTwosNat (BzOf inst + 1) (T.stdZ j).re).testBit (r % (BzOf inst + 1))
  else if h6 : idx < offKappa inst then
    let r := idx - offZIm inst
    let j : Fin inst.n := ⟨r / (BzOf inst + 1), Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offKappa at h6; omega)⟩
    (CircuitBuilder.intToTwosNat (BzOf inst + 1) (T.stdZ j).im).testBit (r % (BzOf inst + 1))
  else if h7 : idx < offAlpha inst then
    have hw : 0 < BzOf inst := by unfold BzOf; omega
    let r := idx - offKappa inst
    let j : Fin inst.n := ⟨r / BzOf inst, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offAlpha at h7; omega)⟩
    (treeKappa T j).testBit (r % BzOf inst)
  else if h8 : idx < offOwner inst then
    let r := idx - offAlpha inst
    let j : Fin inst.n := ⟨r / inst.numEdges, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offOwner at h8; omega)⟩
    let e : Fin inst.numEdges := ⟨r % inst.numEdges, Nat.mod_lt _ inst.numEdges_pos⟩
    treeAlpha T j e
  else if h9 : idx < offSide inst then
    let r := idx - offOwner inst
    (sides ⟨r, by unfold offSide PCount at h9; omega⟩).1
  else if h10 : idx < offRows inst then
    let r := idx - offSide inst
    let p : Fin (PCount inst) := ⟨r / 2, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offRows at h10; omega)⟩
    (sides p).2.1.testBit (r % 2)
  else if h11 : idx < offDelta inst then
    have hw : 0 < wK inst := by unfold wK natBitLen; omega
    let r := idx - offRows inst
    let k : Fin (dDim inst) := ⟨r / wK inst, Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; unfold offDelta at h11; omega)⟩
    (I k).1.testBit (r % wK inst)
  else if h12 : idx < offX inst then
    let r := idx - offDelta inst
    (CircuitBuilder.intToTwosNat (BxOf inst + 1) Δ).testBit r
  else
    let r := idx - offX inst
    let cell := r / (BxOf inst + 1)
    have hcell : cell < dDim inst * dDim inst := Nat.div_lt_of_lt_mul (by
      have hi := i.2; unfold witnessLen at hi; dsimp only [r, idx] at *; rw [mul_comm (BxOf inst + 1)]; omega)
    have hdpos : 0 < dDim inst := by unfold dDim; have := inst.hn; omega
    let row : Fin (dDim inst) := ⟨cell / dDim inst, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcell)⟩
    let col : Fin (dDim inst) := ⟨cell % dDim inst, Nat.mod_lt _ hdpos⟩
    (CircuitBuilder.intToTwosNat (BxOf inst + 1) (X row col)).testBit (r % (BxOf inst + 1))

/-- Helper: `(a * b + c) / b = a` and `(a * b + c) % b = c` when `c < b`. -/
private lemma mul_add_div_mod {a b c : ℕ} (hc : c < b) :
    (a * b + c) / b = a ∧ (a * b + c) % b = c := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le c) hc
  constructor
  · rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- Round-trip decoding of `encodeWitness`. -/
private lemma encodeWitness_decodes (inst : NormalizedConnInstance)
    (T : ContactTree inst) (hTd : ∀ j : Fin inst.n, T.depth j < inst.n)
    (sides : ChoiceOfSides inst) (I : Fin (dDim inst) → Fin (KRows inst))
    (Δ : ℤ) (hΔ : -((2 : ℤ) ^ BxOf inst) ≤ Δ ∧ Δ < (2 : ℤ) ^ BxOf inst)
    (X : Matrix (Fin (dDim inst)) (Fin (dDim inst)) ℤ)
    (hX : ∀ r c, -((2 : ℤ) ^ BxOf inst) ≤ X r c ∧ X r c < (2 : ℤ) ^ BxOf inst) :
    let w := encodeWitness inst T sides I Δ X
    (∀ j, decParent inst w j = (T.parent j).1) ∧
    (∀ j, decDepth inst w j = T.depth j) ∧
    (∀ j, decPEdge inst w j = (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).1) ∧
    (∀ j, decCEdge inst w j = (globalEdgeIdxPoly inst j (T.childEdge j)).1) ∧
    (∀ j, decZ inst w j = T.stdZ j) ∧
    (∀ j, decKappa inst w j = treeKappa T j) ∧
    (∀ j e, decAlpha inst w j e = treeAlpha T j e) ∧
    (∀ p, decOwner inst w p = (sides p).1) ∧
    (∀ p, decSide inst w p = (sides p).2.1) ∧
    (∀ r, decRow inst w r = (I r).1) ∧
    decDelta inst w = Δ ∧
    (∀ r c, decX inst w r c = X r c) := by
  intro w
  -- Helper for natVal of testBit
  have hnv : ∀ (W v : ℕ), v < 2 ^ W → CircuitBuilder.natVal (fun b : Fin W => v.testBit b.1) = v := fun W v hv =>
    CircuitBuilder.natVal_testBit v W hv
  have htw : ∀ (W : ℕ) (hW : 0 < W) (z : ℤ),
      -((2 : ℤ) ^ (W - 1)) ≤ z → z < (2 : ℤ) ^ (W - 1) →
      twosComplement (fun b : Fin W => (CircuitBuilder.intToTwosNat W z).testBit b.1) = z := fun W hW z h1 h2 =>
    twosComplement_eq_of_natVal_intToTwosNat hW _ z h1 h2
      (CircuitBuilder.natVal_testBit _ W (intToTwosNat_lt W z))
  -- 1. decParent
  have hPar : ∀ j, decParent inst w j = (T.parent j).1 := fun j => by
    unfold decParent slice
    have hbits : (fun b : Fin (wN inst) => w ⟨offParent inst + j.1 * wN inst + b.1, by
        have := fin_mul_add_le (b := wN inst) j; have := b.2
        unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth offParent; omega⟩) =
        fun b : Fin (wN inst) => (T.parent j).1.testBit b.1 := by
      funext b
      have h1 : offParent inst + j.1 * wN inst + b.1 < offDepth inst := by
        have := fin_mul_add_le (b := wN inst) j; have := b.2; unfold offDepth offParent; omega
      dsimp only [w]; unfold encodeWitness; rw [dif_pos h1]
      have hdm := mul_add_div_mod b.2 (a := j.1)
      have hj0 : offParent inst + j.1 * wN inst + b.1 = j.1 * wN inst + b.1 := by unfold offParent; omega
      simp only [hj0, hdm.1, hdm.2, Fin.eta]
    rw [hbits]
    exact hnv _ _ (lt_trans (T.parent j).2 (nat_lt_two_pow_natBitLen inst.n))
  -- 2. decDepth
  have hDep : ∀ j, decDepth inst w j = T.depth j := fun j => by
    unfold decDepth slice
    have hbits : (fun b : Fin (wN inst) => w ⟨offDepth inst + j.1 * wN inst + b.1, by
        have := fin_mul_add_le (b := wN inst) j; have := b.2
        unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth; omega⟩) =
        fun b : Fin (wN inst) => (T.depth j).testBit b.1 := by
      funext b
      have h1 : ¬ (offDepth inst + j.1 * wN inst + b.1 < offDepth inst) := by omega
      have h2 : offDepth inst + j.1 * wN inst + b.1 < offPEdge inst := by
        have := fin_mul_add_le (b := wN inst) j; have := b.2; unfold offPEdge; omega
      dsimp only [w]; unfold encodeWitness; rw [dif_neg h1, dif_pos h2]
      have hsub : offDepth inst + j.1 * wN inst + b.1 - offDepth inst = j.1 * wN inst + b.1 := by omega
      have hdm := mul_add_div_mod b.2 (a := j.1)
      simp only [hsub, hdm.1, hdm.2, Fin.eta]
    rw [hbits]
    exact hnv _ _ (lt_trans (hTd j) (nat_lt_two_pow_natBitLen inst.n))
  -- 3. decPEdge
  have hPE : ∀ j, decPEdge inst w j = (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).1 := fun j => by
    unfold decPEdge slice
    have hbits : (fun b : Fin (wM inst) => w ⟨offPEdge inst + j.1 * wM inst + b.1, by
        have := fin_mul_add_le (b := wM inst) j; have := b.2
        unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega⟩) =
        fun b : Fin (wM inst) => (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).1.testBit b.1 := by
      funext b
      have h1 : ¬ (offPEdge inst + j.1 * wM inst + b.1 < offDepth inst) := by unfold offPEdge; omega
      have h2 : ¬ (offPEdge inst + j.1 * wM inst + b.1 < offPEdge inst) := by omega
      have h3 : offPEdge inst + j.1 * wM inst + b.1 < offCEdge inst := by
        have := fin_mul_add_le (b := wM inst) j; have := b.2; unfold offCEdge; omega
      dsimp only [w]; unfold encodeWitness; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only
      have hsub : offPEdge inst + j.1 * wM inst + b.1 - offPEdge inst = j.1 * wM inst + b.1 := by omega
      have hdm := mul_add_div_mod b.2 (a := j.1)
      have hj : ∀ h, (⟨(offPEdge inst + j.1 * wM inst + b.1 - offPEdge inst) / wM inst, h⟩ : Fin inst.n) = j :=
        fun _ => Fin.ext (by dsimp only; rw [hsub, hdm.1])
      have hf : ∀ q : Fin inst.n, q = j →
          (globalEdgeIdxPoly inst (T.parent q) (T.parentEdge q)).1.testBit b.1 =
          (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).1.testBit b.1 := fun q hq => by subst hq; rfl
      rw [show (offPEdge inst + j.1 * wM inst + b.1 - offPEdge inst) % wM inst = b.1 by rw [hsub, hdm.2]]
      exact hf _ (hj _)
    rw [hbits]
    exact hnv _ _ (lt_trans (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).2
      (nat_lt_two_pow_natBitLen inst.numEdges))
  -- 4. decCEdge
  have hCE : ∀ j, decCEdge inst w j = (globalEdgeIdxPoly inst j (T.childEdge j)).1 := fun j => by
    unfold decCEdge slice
    have hbits : (fun b : Fin (wM inst) => w ⟨offCEdge inst + j.1 * wM inst + b.1, by
        have := fin_mul_add_le (b := wM inst) j; have := b.2
        unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge; omega⟩) =
        fun b : Fin (wM inst) => (globalEdgeIdxPoly inst j (T.childEdge j)).1.testBit b.1 := by
      funext b
      have h1 : ¬ (offCEdge inst + j.1 * wM inst + b.1 < offDepth inst) := by unfold offCEdge offPEdge; omega
      have h2 : ¬ (offCEdge inst + j.1 * wM inst + b.1 < offPEdge inst) := by unfold offCEdge; omega
      have h3 : ¬ (offCEdge inst + j.1 * wM inst + b.1 < offCEdge inst) := by omega
      have h4 : offCEdge inst + j.1 * wM inst + b.1 < offZRe inst := by
        have := fin_mul_add_le (b := wM inst) j; have := b.2; unfold offZRe; omega
      dsimp only [w]; unfold encodeWitness; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]; dsimp only
      have hsub : offCEdge inst + j.1 * wM inst + b.1 - offCEdge inst = j.1 * wM inst + b.1 := by omega
      have hdm := mul_add_div_mod b.2 (a := j.1)
      have hj : ∀ h, (⟨(offCEdge inst + j.1 * wM inst + b.1 - offCEdge inst) / wM inst, h⟩ : Fin inst.n) = j :=
        fun _ => Fin.ext (by dsimp only; rw [hsub, hdm.1])
      have hf : ∀ q : Fin inst.n, q = j →
          (globalEdgeIdxPoly inst q (T.childEdge q)).1.testBit b.1 =
          (globalEdgeIdxPoly inst j (T.childEdge j)).1.testBit b.1 := fun q hq => by subst hq; rfl
      rw [show (offCEdge inst + j.1 * wM inst + b.1 - offCEdge inst) % wM inst = b.1 by rw [hsub, hdm.2]]
      exact hf _ (hj _)
    rw [hbits]
    exact hnv _ _ (lt_trans (globalEdgeIdxPoly inst j (T.childEdge j)).2
      (nat_lt_two_pow_natBitLen inst.numEdges))
  -- 5. decZ
  have hZ : ∀ j, decZ inst w j = T.stdZ j := fun j => by
    have hstd := (stdZ_bounds_of_depth T j (hTd j)).2
    have hre_abs : |(T.stdZ j).re| < (2 : ℤ) ^ BzOf inst := abs_lt_two_pow_of_natAbs hstd.1
    have him_abs : |(T.stdZ j).im| < (2 : ℤ) ^ BzOf inst := abs_lt_two_pow_of_natAbs hstd.2
    apply GaussianInt.ext
    · change decZRe inst w j = (T.stdZ j).re
      unfold decZRe slice
      have hbits : (fun b : Fin (BzOf inst + 1) => w ⟨offZRe inst + j.1 * (BzOf inst + 1) + b.1, by
          have := fin_mul_add_le (b := BzOf inst + 1) j; have := b.2
          unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe; omega⟩) =
          fun b : Fin (BzOf inst + 1) => (CircuitBuilder.intToTwosNat (BzOf inst + 1) (T.stdZ j).re).testBit b.1 := by
        funext b
        have h1 : ¬ (offZRe inst + j.1 * (BzOf inst + 1) + b.1 < offDepth inst) := by unfold offZRe offCEdge offPEdge; omega
        have h2 : ¬ (offZRe inst + j.1 * (BzOf inst + 1) + b.1 < offPEdge inst) := by unfold offZRe offCEdge; omega
        have h3 : ¬ (offZRe inst + j.1 * (BzOf inst + 1) + b.1 < offCEdge inst) := by unfold offZRe; omega
        have h4 : ¬ (offZRe inst + j.1 * (BzOf inst + 1) + b.1 < offZRe inst) := by omega
        have h5 : offZRe inst + j.1 * (BzOf inst + 1) + b.1 < offZIm inst := by
          have := fin_mul_add_le (b := BzOf inst + 1) j; have := b.2; unfold offZIm; omega
        dsimp only [w]; unfold encodeWitness; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
        have hsub : offZRe inst + j.1 * (BzOf inst + 1) + b.1 - offZRe inst = j.1 * (BzOf inst + 1) + b.1 := by omega
        have hdm := mul_add_div_mod b.2 (a := j.1)
        simp only [hsub, hdm.1, hdm.2, Fin.eta]
      rw [hbits]
      exact htw (BzOf inst + 1) (by omega) _
        (by simp; linarith [neg_abs_le (T.stdZ j).re]) (by simp; linarith [le_abs_self (T.stdZ j).re])
    · change decZIm inst w j = (T.stdZ j).im
      unfold decZIm slice
      have hbits : (fun b : Fin (BzOf inst + 1) => w ⟨offZIm inst + j.1 * (BzOf inst + 1) + b.1, by
          have := fin_mul_add_le (b := BzOf inst + 1) j; have := b.2
          unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm; omega⟩) =
          fun b : Fin (BzOf inst + 1) => (CircuitBuilder.intToTwosNat (BzOf inst + 1) (T.stdZ j).im).testBit b.1 := by
        funext b
        have h1 : ¬ (offZIm inst + j.1 * (BzOf inst + 1) + b.1 < offDepth inst) := by unfold offZIm offZRe offCEdge offPEdge; omega
        have h2 : ¬ (offZIm inst + j.1 * (BzOf inst + 1) + b.1 < offPEdge inst) := by unfold offZIm offZRe offCEdge; omega
        have h3 : ¬ (offZIm inst + j.1 * (BzOf inst + 1) + b.1 < offCEdge inst) := by unfold offZIm offZRe; omega
        have h4 : ¬ (offZIm inst + j.1 * (BzOf inst + 1) + b.1 < offZRe inst) := by unfold offZIm; omega
        have h5 : ¬ (offZIm inst + j.1 * (BzOf inst + 1) + b.1 < offZIm inst) := by omega
        have h6 : offZIm inst + j.1 * (BzOf inst + 1) + b.1 < offKappa inst := by
          have := fin_mul_add_le (b := BzOf inst + 1) j; have := b.2; unfold offKappa; omega
        dsimp only [w]; unfold encodeWitness
        rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h6]
        have hsub : offZIm inst + j.1 * (BzOf inst + 1) + b.1 - offZIm inst = j.1 * (BzOf inst + 1) + b.1 := by omega
        have hdm := mul_add_div_mod b.2 (a := j.1)
        simp only [hsub, hdm.1, hdm.2, Fin.eta]
      rw [hbits]
      exact htw (BzOf inst + 1) (by omega) _
        (by simp; linarith [neg_abs_le (T.stdZ j).im]) (by simp; linarith [le_abs_self (T.stdZ j).im])
  -- 6. decKappa
  have hKap : ∀ j, decKappa inst w j = treeKappa T j := fun j => by
    unfold decKappa slice
    have hbits : (fun b : Fin (BzOf inst) => w ⟨offKappa inst + j.1 * BzOf inst + b.1, by
        have := fin_mul_add_le (b := BzOf inst) j; have := b.2
        unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa; omega⟩) =
        fun b : Fin (BzOf inst) => (treeKappa T j).testBit b.1 := by
      funext b
      have h1 : ¬ (offKappa inst + j.1 * BzOf inst + b.1 < offDepth inst) := by unfold offKappa offZIm offZRe offCEdge offPEdge; omega
      have h2 : ¬ (offKappa inst + j.1 * BzOf inst + b.1 < offPEdge inst) := by unfold offKappa offZIm offZRe offCEdge; omega
      have h3 : ¬ (offKappa inst + j.1 * BzOf inst + b.1 < offCEdge inst) := by unfold offKappa offZIm offZRe; omega
      have h4 : ¬ (offKappa inst + j.1 * BzOf inst + b.1 < offZRe inst) := by unfold offKappa offZIm; omega
      have h5 : ¬ (offKappa inst + j.1 * BzOf inst + b.1 < offZIm inst) := by unfold offKappa; omega
      have h6 : ¬ (offKappa inst + j.1 * BzOf inst + b.1 < offKappa inst) := by omega
      have h7 : offKappa inst + j.1 * BzOf inst + b.1 < offAlpha inst := by
        have := fin_mul_add_le (b := BzOf inst) j; have := b.2; unfold offAlpha; omega
      dsimp only [w]; unfold encodeWitness
      rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_pos h7]
      have hsub : offKappa inst + j.1 * BzOf inst + b.1 - offKappa inst = j.1 * BzOf inst + b.1 := by omega
      have hdm := mul_add_div_mod b.2 (a := j.1)
      simp only [hsub, hdm.1, hdm.2, Fin.eta]
    rw [hbits]
    have hkle : treeKappa T j < 2 ^ BzOf inst := by
      have h1 := treeKappa_le_stdZ_normSq T j
      have h2 := stdZ_normSq_lt_of_depth T j (hTd j)
      have h3 : 2 * T.depth j * (2 * normConnBitSize inst + 3) + 1 ≤ BzOf inst := by
        unfold BzOf; have := hTd j; nlinarith
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h3))
    exact hnv _ _ hkle
  -- 7. decAlpha
  have hAlp : ∀ j e, decAlpha inst w j e = treeAlpha T j e := fun j e => by
    unfold decAlpha
    have h1 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offDepth inst) := by unfold offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega
    have h2 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offPEdge inst) := by unfold offAlpha offKappa offZIm offZRe offCEdge; omega
    have h3 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offCEdge inst) := by unfold offAlpha offKappa offZIm offZRe; omega
    have h4 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offZRe inst) := by unfold offAlpha offKappa offZIm; omega
    have h5 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offZIm inst) := by unfold offAlpha offKappa; omega
    have h6 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offKappa inst) := by unfold offAlpha; omega
    have h7 : ¬ (offAlpha inst + j.1 * inst.numEdges + e.1 < offAlpha inst) := by omega
    have h8 : offAlpha inst + j.1 * inst.numEdges + e.1 < offOwner inst := by
      have := fin_mul_add_le (b := inst.numEdges) j; have := e.2; unfold offOwner; omega
    dsimp only [w]; unfold encodeWitness
    rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_pos h8]
    have hsub : offAlpha inst + j.1 * inst.numEdges + e.1 - offAlpha inst = j.1 * inst.numEdges + e.1 := by omega
    have hdm := mul_add_div_mod e.2 (a := j.1)
    simp only [hsub, hdm.1, hdm.2, Fin.eta]
  -- 8. decOwner
  have hOwn : ∀ p, decOwner inst w p = (sides p).1 := fun p => by
    unfold decOwner
    have h1 : ¬ (offOwner inst + p.1 < offDepth inst) := by unfold offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega
    have h2 : ¬ (offOwner inst + p.1 < offPEdge inst) := by unfold offOwner offAlpha offKappa offZIm offZRe offCEdge; omega
    have h3 : ¬ (offOwner inst + p.1 < offCEdge inst) := by unfold offOwner offAlpha offKappa offZIm offZRe; omega
    have h4 : ¬ (offOwner inst + p.1 < offZRe inst) := by unfold offOwner offAlpha offKappa offZIm; omega
    have h5 : ¬ (offOwner inst + p.1 < offZIm inst) := by unfold offOwner offAlpha offKappa; omega
    have h6 : ¬ (offOwner inst + p.1 < offKappa inst) := by unfold offOwner offAlpha; omega
    have h7 : ¬ (offOwner inst + p.1 < offAlpha inst) := by unfold offOwner; omega
    have h8 : ¬ (offOwner inst + p.1 < offOwner inst) := by omega
    have h9 : offOwner inst + p.1 < offSide inst := by have := p.2; unfold offSide; omega
    dsimp only [w]; unfold encodeWitness
    rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_neg h8, dif_pos h9]
    have hsub : offOwner inst + p.1 - offOwner inst = p.1 := by omega
    simp only [hsub, Fin.eta]
  -- 9. decSide
  have hSid : ∀ p, decSide inst w p = (sides p).2.1 := fun p => by
    unfold decSide slice
    have hbits : (fun b : Fin 2 => w ⟨offSide inst + p.1 * 2 + b.1, by
        have := fin_mul_add_le (b := 2) p; have := b.2
        unfold witnessLen offX offDelta offRows offSide; omega⟩) =
        fun b : Fin 2 => (sides p).2.1.testBit b.1 := by
      funext b
      have h1 : ¬ (offSide inst + p.1 * 2 + b.1 < offDepth inst) := by unfold offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega
      have h2 : ¬ (offSide inst + p.1 * 2 + b.1 < offPEdge inst) := by unfold offSide offOwner offAlpha offKappa offZIm offZRe offCEdge; omega
      have h3 : ¬ (offSide inst + p.1 * 2 + b.1 < offCEdge inst) := by unfold offSide offOwner offAlpha offKappa offZIm offZRe; omega
      have h4 : ¬ (offSide inst + p.1 * 2 + b.1 < offZRe inst) := by unfold offSide offOwner offAlpha offKappa offZIm; omega
      have h5 : ¬ (offSide inst + p.1 * 2 + b.1 < offZIm inst) := by unfold offSide offOwner offAlpha offKappa; omega
      have h6 : ¬ (offSide inst + p.1 * 2 + b.1 < offKappa inst) := by unfold offSide offOwner offAlpha; omega
      have h7 : ¬ (offSide inst + p.1 * 2 + b.1 < offAlpha inst) := by unfold offSide offOwner; omega
      have h8 : ¬ (offSide inst + p.1 * 2 + b.1 < offOwner inst) := by unfold offSide; omega
      have h9 : ¬ (offSide inst + p.1 * 2 + b.1 < offSide inst) := by omega
      have h10 : offSide inst + p.1 * 2 + b.1 < offRows inst := by
        have := fin_mul_add_le (b := 2) p; have := b.2; unfold offRows; omega
      dsimp only [w]; unfold encodeWitness
      rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_neg h8, dif_neg h9, dif_pos h10]
      have hsub : offSide inst + p.1 * 2 + b.1 - offSide inst = p.1 * 2 + b.1 := by omega
      have hdm := mul_add_div_mod b.2 (a := p.1)
      simp only [hsub, hdm.1, hdm.2, Fin.eta]
    rw [hbits]
    exact hnv _ _ (by have := (sides p).2.2; omega)
  -- 10. decRow
  have hRow : ∀ r, decRow inst w r = (I r).1 := fun r => by
    unfold decRow slice
    have hbits : (fun b : Fin (wK inst) => w ⟨offRows inst + r.1 * wK inst + b.1, by
        have := fin_mul_add_le (b := wK inst) r; have := b.2
        unfold witnessLen offX offDelta offRows; omega⟩) =
        fun b : Fin (wK inst) => (I r).1.testBit b.1 := by
      funext b
      have h1 : ¬ (offRows inst + r.1 * wK inst + b.1 < offDepth inst) := by unfold offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega
      have h2 : ¬ (offRows inst + r.1 * wK inst + b.1 < offPEdge inst) := by unfold offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge; omega
      have h3 : ¬ (offRows inst + r.1 * wK inst + b.1 < offCEdge inst) := by unfold offRows offSide offOwner offAlpha offKappa offZIm offZRe; omega
      have h4 : ¬ (offRows inst + r.1 * wK inst + b.1 < offZRe inst) := by unfold offRows offSide offOwner offAlpha offKappa offZIm; omega
      have h5 : ¬ (offRows inst + r.1 * wK inst + b.1 < offZIm inst) := by unfold offRows offSide offOwner offAlpha offKappa; omega
      have h6 : ¬ (offRows inst + r.1 * wK inst + b.1 < offKappa inst) := by unfold offRows offSide offOwner offAlpha; omega
      have h7 : ¬ (offRows inst + r.1 * wK inst + b.1 < offAlpha inst) := by unfold offRows offSide offOwner; omega
      have h8 : ¬ (offRows inst + r.1 * wK inst + b.1 < offOwner inst) := by unfold offRows offSide; omega
      have h9 : ¬ (offRows inst + r.1 * wK inst + b.1 < offSide inst) := by unfold offRows; omega
      have h10 : ¬ (offRows inst + r.1 * wK inst + b.1 < offRows inst) := by omega
      have h11 : offRows inst + r.1 * wK inst + b.1 < offDelta inst := by
        have := fin_mul_add_le (b := wK inst) r; have := b.2; unfold offDelta; omega
      dsimp only [w]; unfold encodeWitness
      rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_neg h8, dif_neg h9, dif_neg h10, dif_pos h11]
      have hsub : offRows inst + r.1 * wK inst + b.1 - offRows inst = r.1 * wK inst + b.1 := by omega
      have hdm := mul_add_div_mod b.2 (a := r.1)
      simp only [hsub, hdm.1, hdm.2, Fin.eta]
    rw [hbits]
    exact hnv _ _ (lt_trans (I r).2 (nat_lt_two_pow_natBitLen (KRows inst)))
  -- 11. decDelta
  have hDel : decDelta inst w = Δ := by
    unfold decDelta slice
    have hbits : (fun b : Fin (BxOf inst + 1) => w ⟨offDelta inst + b.1, by
        have := b.2; unfold witnessLen offX offDelta; omega⟩) =
        fun b : Fin (BxOf inst + 1) => (CircuitBuilder.intToTwosNat (BxOf inst + 1) Δ).testBit b.1 := by
      funext b
      have h1 : ¬ (offDelta inst + b.1 < offDepth inst) := by unfold offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega
      have h2 : ¬ (offDelta inst + b.1 < offPEdge inst) := by unfold offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge; omega
      have h3 : ¬ (offDelta inst + b.1 < offCEdge inst) := by unfold offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe; omega
      have h4 : ¬ (offDelta inst + b.1 < offZRe inst) := by unfold offDelta offRows offSide offOwner offAlpha offKappa offZIm; omega
      have h5 : ¬ (offDelta inst + b.1 < offZIm inst) := by unfold offDelta offRows offSide offOwner offAlpha offKappa; omega
      have h6 : ¬ (offDelta inst + b.1 < offKappa inst) := by unfold offDelta offRows offSide offOwner offAlpha; omega
      have h7 : ¬ (offDelta inst + b.1 < offAlpha inst) := by unfold offDelta offRows offSide offOwner; omega
      have h8 : ¬ (offDelta inst + b.1 < offOwner inst) := by unfold offDelta offRows offSide; omega
      have h9 : ¬ (offDelta inst + b.1 < offSide inst) := by unfold offDelta offRows; omega
      have h10 : ¬ (offDelta inst + b.1 < offRows inst) := by unfold offDelta; omega
      have h11 : ¬ (offDelta inst + b.1 < offDelta inst) := by omega
      have h12 : offDelta inst + b.1 < offX inst := by have := b.2; unfold offX; omega
      dsimp only [w]; unfold encodeWitness
      rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_neg h8, dif_neg h9, dif_neg h10, dif_neg h11, dif_pos h12]
      have hsub : offDelta inst + b.1 - offDelta inst = b.1 := by omega
      simp only [hsub]
    rw [hbits]
    exact htw (BxOf inst + 1) (by omega) Δ (by simpa using hΔ.1) (by simpa using hΔ.2)
  -- 12. decX
  have hXdec : ∀ r c, decX inst w r c = X r c := fun r c => by
    unfold decX slice
    have hbits : (fun b : Fin (BxOf inst + 1) => w ⟨offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1, by
        have hrc := fin_mul_add_lt r c
        have hle := fin_mul_add_le (a := dDim inst * dDim inst) (b := BxOf inst + 1) ⟨r.1 * dDim inst + c.1, hrc⟩
        dsimp only at hle; have := b.2; unfold witnessLen; omega⟩) =
        fun b : Fin (BxOf inst + 1) => (CircuitBuilder.intToTwosNat (BxOf inst + 1) (X r c)).testBit b.1 := by
      funext b
      have h1 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offDepth inst) := by unfold offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge; omega
      have h2 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offPEdge inst) := by unfold offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge; omega
      have h3 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offCEdge inst) := by unfold offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe; omega
      have h4 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offZRe inst) := by unfold offX offDelta offRows offSide offOwner offAlpha offKappa offZIm; omega
      have h5 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offZIm inst) := by unfold offX offDelta offRows offSide offOwner offAlpha offKappa; omega
      have h6 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offKappa inst) := by unfold offX offDelta offRows offSide offOwner offAlpha; omega
      have h7 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offAlpha inst) := by unfold offX offDelta offRows offSide offOwner; omega
      have h8 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offOwner inst) := by unfold offX offDelta offRows offSide; omega
      have h9 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offSide inst) := by unfold offX offDelta offRows; omega
      have h10 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offRows inst) := by unfold offX offDelta; omega
      have h11 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offDelta inst) := by unfold offX; omega
      have h12 : ¬ (offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 < offX inst) := by omega
      dsimp only [w]; unfold encodeWitness
      rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_neg h8, dif_neg h9, dif_neg h10, dif_neg h11, dif_neg h12]
      have hsub : offX inst + (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 - offX inst =
          (r.1 * dDim inst + c.1) * (BxOf inst + 1) + b.1 := by omega
      have hdm1 := mul_add_div_mod b.2 (a := r.1 * dDim inst + c.1)
      have hdm2 := mul_add_div_mod c.2 (a := r.1)
      simp only [hsub, hdm1.1, hdm1.2, hdm2.1, hdm2.2, Fin.eta]
    rw [hbits]
    exact htw (BxOf inst + 1) (by omega) (X r c) (by simpa using (hX r c).1) (by simpa using (hX r c).2)
  exact ⟨hPar, hDep, hPE, hCE, hZ, hKap, hAlp, hOwn, hSid, hRow, hDel, hXdec⟩

/-- Completeness: `ConnAccepted inst` implies `(connToRowSystemPoly inst).Accepted`. -/
private theorem connToRowSystemPoly_complete (inst : NormalizedConnInstance)
    (h : ConnAccepted inst) : (connToRowSystemPoly inst).Accepted := by
  rw [corollary_2_8_sign_tests] at h
  rcases h with ⟨c0, r0, rStar0, heval0, hweak0, hstrict0⟩
  -- Replace `c0.tree` with bounded-depth `T := c0.tree.toBounded.toContactTree`
  let T : ContactTree inst := c0.tree.toBounded.toContactTree
  have hTd : ∀ j : Fin inst.n, T.depth j < inst.n := fun j => (c0.tree.toBounded.depth j).2
  have hTstdZ : T.stdZ = c0.tree.stdZ := funext (c0.tree.stdZ_toBounded)
  have hTpar : T.parent = c0.tree.parent := rfl
  have hTpe : T.parentEdge = c0.tree.parentEdge := rfl
  have hTce : T.childEdge = c0.tree.childEdge := rfl
  let sides := c0.sides
  let I : Fin (dDim inst) → Fin (KRows inst) := c0.rows
  let A := polytopeA inst T T.stdZ sides
  let B := polytopeB inst T T.stdZ sides
  let AI := A.submatrix I id
  -- `polytopeA` and `polytopeB` depend only on `(parent, parentEdge, childEdge, stdZ, sides)`
  have hA_eq : A = polytopeA inst c0.tree c0.tree.stdZ sides := by
    dsimp only [A]; rw [hTstdZ]; rfl
  have hB_eq : B = polytopeB inst c0.tree c0.tree.stdZ sides := by
    dsimp only [B]; rw [hTstdZ]; rfl
  have hdet_ne : AI.det ≠ 0 := by
    intro h0
    unfold evalCertificate at heval0
    rw [← hA_eq] at heval0
    change (if AI.det = 0 then none else _) = some _ at heval0
    rw [if_pos h0] at heval0
    cases heval0
  let Δ : ℤ := AI.det
  let X : Matrix (Fin (dDim inst)) (Fin (dDim inst)) ℤ := AI.adjugate
  have hBndAB := polytopeA_Bint_entry_bounds inst T T.stdZ (fun q => (stdZ_bounds_of_depth T q (hTd q)).2) sides
  have hAI_bnd : ∀ r c, (AI r c).natAbs < 2 ^ BaOf inst := fun r c => hBndAB.1 (I r) c
  have hBa_ge1 : 1 ≤ BaOf inst := by unfold BaOf; omega
  have hΔ_nat : Δ.natAbs < 2 ^ BxOf inst := by
    have h1 := det_natAbs_lt_of_entry_lt (d := dDim inst) (B := BaOf inst) AI hAI_bnd
    have hle : dDim inst * dDim inst + dDim inst * BaOf inst + 1 ≤ BxOf inst := by
      unfold BxOf dDim; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
  have hX_nat : ∀ r c, (X r c).natAbs < 2 ^ BxOf inst := fun r c => by
    have h1 := adjugate_natAbs_lt_of_entry_lt (d := dDim inst) (B := BaOf inst) hBa_ge1 AI hAI_bnd r c
    have hle : dDim inst * dDim inst + dDim inst * BaOf inst + 1 ≤ BxOf inst := by
      unfold BxOf dDim; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
  have hΔ_bnd : -((2 : ℤ) ^ BxOf inst) ≤ Δ ∧ Δ < (2 : ℤ) ^ BxOf inst := by
    have h1 : |Δ| < (2 : ℤ) ^ BxOf inst := abs_lt_two_pow_of_natAbs hΔ_nat
    exact ⟨by linarith [neg_abs_le Δ], by linarith [le_abs_self Δ]⟩
  have hX_bnd : ∀ r c, -((2 : ℤ) ^ BxOf inst) ≤ X r c ∧ X r c < (2 : ℤ) ^ BxOf inst := fun r c => by
    have h1 : |X r c| < (2 : ℤ) ^ BxOf inst := abs_lt_two_pow_of_natAbs (hX_nat r c)
    exact ⟨by linarith [neg_abs_le (X r c)], by linarith [le_abs_self (X r c)]⟩
  let w := encodeWitness inst T sides I Δ X
  have hd := encodeWitness_decodes inst T hTd sides I Δ hΔ_bnd X hX_bnd
  -- Helper fin decodings
  have hParFin : ∀ j, decParentFin inst w j = T.parent j := fun j => by
    unfold decParentFin; rw [hd.1 j, dif_pos (T.parent j).2]
  have hPEFin : ∀ j, decPEdgeFin inst w j = globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j) := fun j => by
    unfold decPEdgeFin; rw [hd.2.2.1 j, dif_pos (globalEdgeIdxPoly inst (T.parent j) (T.parentEdge j)).2]
  have hCEFin : ∀ j, decCEdgeFin inst w j = globalEdgeIdxPoly inst j (T.childEdge j) := fun j => by
    unfold decCEdgeFin; rw [hd.2.2.2.1 j, dif_pos (globalEdgeIdxPoly inst j (T.childEdge j)).2]
  have hSidFin : ∀ p, decSideFin inst w p = (sides p).2 := fun p => by
    unfold decSideFin; rw [hd.2.2.2.2.2.2.2.2.1 p, dif_pos (sides p).2.2]
  have hRowFin : ∀ r, decRowFin inst w r = I r := fun r => by
    unfold decRowFin; rw [hd.2.2.2.2.2.2.2.2.2.1 r, dif_pos (I r).2]; exact Fin.eta _ _
  -- 1. treeOkSpec = true
  have htree : treeOkSpec inst w = true := by
    unfold treeOkSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hd.2.1]; exact T.depth_root
    · intro j; rw [hd.2.1]; exact hTd j
    · intro idx
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      have hj0 : j ≠ ⟨0, inst.hn⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j] at this; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd.1 j]; exact (T.parent j).2
      · rw [hParFin j, hd.2.1, hd.2.1]; exact T.depth_parent_lt j hj0
      · rw [hParFin j, hd.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; omega
      · rw [hParFin j, hd.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; have := (T.parentEdge j).2; omega
      · rw [hd.2.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; omega
      · rw [hd.2.2.2.1 j]; unfold globalEdgeIdxPoly; dsimp only [j]; have := (T.childEdge j).2; omega
    · intro p; rw [hd.2.2.2.2.2.2.2.2.1 p]; exact (sides p).2.2
    · intro r; rw [hd.2.2.2.2.2.2.2.2.2.1 r]; exact (I r).2
  -- 2. stdZOkSpec = true
  have hz : stdZOkSpec inst w = true := by
    unfold stdZOkSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hd.2.2.2.2.1, ContactTree.stdZ_root]; rfl
    · rw [hd.2.2.2.2.1, ContactTree.stdZ_root]; rfl
    · intro idx
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      have hj0 : j ≠ ⟨0, inst.hn⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j] at this; omega
      have htgt : stdZStepTarget inst w j = T.stdZ j := by
        unfold stdZStepTarget
        rw [hParFin j, hPEFin j, hCEFin j, hd.2.2.2.2.1,
            allEdges_get_globalEdgeIdxPoly, allEdges_get_globalEdgeIdxPoly,
            ContactTree.stdZ_child T j hj0]
        rfl
      rw [hd.2.2.2.2.1 j, htgt]
      exact ⟨rfl, rfl⟩
  -- 3. kaOkSpec = true
  have hka : kaOkSpec inst w = true := by
    unfold kaOkSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hd.2.2.2.2.2.1, treeKappa_root]; rfl
    · intro e; rw [hd.2.2.2.2.2.2.1, treeAlpha_root]
    · intro idx
      let j : Fin inst.n := ⟨idx.1 + 1, by omega⟩
      have hj0 : j ≠ ⟨0, inst.hn⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp only [j] at this; omega
      constructor
      · have hα : ∀ e, decAlpha inst w (T.parent j) e = treeAlpha T (T.parent j) e := hd.2.2.2.2.2.2.1 (T.parent j)
        rw [hParFin j, hPEFin j, hCEFin j, hd.2.2.1 j,
            hd.2.2.2.2.2.1 j, hd.2.2.2.2.2.1 (T.parent j)]
        simp only [hα]
        congr 1
        rw [treeKappa_child T j hj0]
        unfold stepKappa
        simp only [Fin.ext_iff]
        split_ifs <;> push_cast <;> rfl
      · intro e
        rw [hParFin j, hd.2.2.1 j, hd.2.2.2.1 j, hd.2.2.2.2.2.2.1 j e,
            hd.2.2.2.2.2.2.1 (T.parent j) e, treeAlpha_child T j hj0]
        unfold stepAlpha
        simp only [Fin.ext_iff]
  -- 4. invOkSpec = true
  have hAB : specA inst w = A ∧ specBint inst w = polytopeBint inst T T.stdZ sides := by
    have hsp := specA_specBint_eq_polytope inst w T sides
      (fun j _ => hParFin j)
      (fun j _ => by rw [hPEFin j, allEdges_get_globalEdgeIdxPoly]; rfl)
      (fun j _ => by rw [hCEFin j, allEdges_get_globalEdgeIdxPoly]; rfl)
      hd.2.2.2.2.2.2.2.1 hSidFin
    have hzeq : decZ inst w = T.stdZ := funext hd.2.2.2.2.1
    rwa [hzeq] at hsp
  have hinv : invOkSpec inst w = true := by
    unfold invOkSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hW : 0 < WOf inst := WOf_pos inst
    have hBxW : BxOf inst < WOf inst - 1 := by unfold WOf; omega
    have hpow : (2 : ℤ) ^ BxOf inst < (2 : ℤ) ^ (WOf inst - 1) := pow_lt_pow_right₀ (by norm_num) hBxW
    constructor
    · rw [hd.2.2.2.2.2.2.2.2.2.2.1]
      intro heq
      exact hdet_ne (eq_of_intToTwosNat_mod_eq hW
        (by linarith) (by linarith) (by linarith) (by linarith) heq)
    · intro r c
      have hmul : ∑ k : Fin (dDim inst), specAI inst w r k * decX inst w k c =
          if r = c then decDelta inst w else 0 := by
        have h1 : ∀ k, specAI inst w r k * decX inst w k c = AI r k * X k c := fun k => by
          unfold specAI; rw [hAB.1, hRowFin r, hd.2.2.2.2.2.2.2.2.2.2.2 k c]; rfl
        simp_rw [h1]
        have hma := congrFun (congrFun (Matrix.mul_adjugate AI) r) c
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hma
        rw [hd.2.2.2.2.2.2.2.2.2.2.1]
        exact hma
      rw [hmul]
  have hacc : fullAccSpec inst w = true := by
    unfold fullAccSpec; simp [htree, hz, hka, hinv]
  -- 5. Apply `evalRows_eq_scaled_sign_tests`!
  obtain ⟨hPpos, heval, hrowEq, hstrictEq⟩ := evalRows_eq_scaled_sign_tests inst w htree hz hka hinv
  -- Notice `reconstructTree inst w htree` has identical `(parent, parentEdge, childEdge, stdZ)` as `c0.tree`!
  have hCert_eq : evalCertificate inst ⟨reconstructTree inst w htree, fun p => (decOwner inst w p, decSideFin inst w p), decRowFin inst w⟩ =
      some (r0, rStar0) := by
    have hTree_stdZ : (reconstructTree inst w htree).stdZ = c0.tree.stdZ := by
      ext j
      · rw [← decZ_eq_stdZ inst w htree hz j, hd.2.2.2.2.1 j, hTstdZ]
      · rw [← decZ_eq_stdZ inst w htree hz j, hd.2.2.2.2.1 j, hTstdZ]
    have hSides_eq : (fun p => (decOwner inst w p, decSideFin inst w p)) = c0.sides := by
      funext p; exact Prod.ext (hd.2.2.2.2.2.2.2.1 p) (hSidFin p)
    have hRows_eq : decRowFin inst w = c0.rows := funext hRowFin
    have hTrec := reconstructTree_props inst w htree
    have hA_rec : polytopeA inst (reconstructTree inst w htree) (reconstructTree inst w htree).stdZ
        (fun p => (decOwner inst w p, decSideFin inst w p)) = polytopeA inst c0.tree c0.tree.stdZ c0.sides := by
      have h1 := (specA_specBint_eq_polytope inst w (reconstructTree inst w htree)
        (fun p => (decOwner inst w p, decSideFin inst w p))
        (fun _ _ => rfl) (fun j hj => (hTrec.2 j hj).2.2.1) (fun j hj => (hTrec.2 j hj).2.2.2.1)
        (fun _ => rfl) (fun _ => rfl)).1
      rw [funext (decZ_eq_stdZ inst w htree hz)] at h1
      rw [← h1, hAB.1, hA_eq]
    have hB_rec : polytopeB inst (reconstructTree inst w htree) (reconstructTree inst w htree).stdZ
        (fun p => (decOwner inst w p, decSideFin inst w p)) = polytopeB inst c0.tree c0.tree.stdZ c0.sides := by
      ext ℓ m
      rw [polytopeB_eq_polytopeBint_div inst _ _ (ContactTree.stdZ_root _) _ ℓ m,
          polytopeB_eq_polytopeBint_div inst _ _ (ContactTree.stdZ_root _) _ ℓ m]
      have h1 := (specA_specBint_eq_polytope inst w (reconstructTree inst w htree)
        (fun p => (decOwner inst w p, decSideFin inst w p))
        (fun _ _ => rfl) (fun j hj => (hTrec.2 j hj).2.2.1) (fun j hj => (hTrec.2 j hj).2.2.2.1)
        (fun _ => rfl) (fun _ => rfl)).2
      rw [funext (decZ_eq_stdZ inst w htree hz)] at h1
      rw [← h1, hAB.2, hTree_stdZ]
      have hBint_eq : polytopeBint inst T T.stdZ sides = polytopeBint inst c0.tree c0.tree.stdZ c0.sides := by
        rw [hTstdZ]; rfl
      rw [hBint_eq]
    unfold evalCertificate at heval0 ⊢
    dsimp only at heval0 ⊢
    rw [hA_rec, hB_rec, hRows_eq]
    exact heval0
  rw [hCert_eq] at heval
  injection heval with hp
  rcases Prod.mk.inj hp with ⟨hr_eq, hrStar_eq⟩
  have hTree_stdZ : (reconstructTree inst w htree).stdZ = c0.tree.stdZ := by
    funext j; rw [← decZ_eq_stdZ inst w htree hz j, hd.2.2.2.2.1 j, hTstdZ]
  have hsum_congr : ∀ f g : Fin inst.n → ℚ, f = g →
      (∑ m : Fin inst.n, (f m : ℝ) * ContactTree.muVec (reconstructTree inst w htree).stdZ m) =
      ∑ m : Fin inst.n, (g m : ℝ) * ContactTree.muVec (reconstructTree inst w htree).stdZ m := fun f g h => by rw [h]
  refine ⟨w, ?_, ?_, ?_⟩
  · let fc := PolyWit.buildFullCircuit inst
    change fc.cb.eval w fc.accW fc.ltAcc = true
    rw [fc.corAcc w, hacc]
  · intro ℓ
    rw [hrowEq ℓ]
    refine mul_nonneg (le_of_lt hPpos) ?_
    rw [hsum_congr _ (r0 ℓ) (congrFun hr_eq.symm ℓ), hTree_stdZ]
    exact hweak0 ℓ
  · intro ts hts
    rw [hstrictEq ts hts]
    refine mul_pos hPpos ?_
    rw [hsum_congr _ rStar0 hrStar_eq.symm, hTree_stdZ]
    exact hstrict0

/-- Correctness of the polynomial-size row-system reduction. -/
theorem connToRowSystemPoly_iff (inst : NormalizedConnInstance) :
    (connToRowSystemPoly inst).Accepted ↔ ConnAccepted inst :=
  ⟨connToRowSystemPoly_sound inst, connToRowSystemPoly_complete inst⟩

/-- Main correctness theorem: `connToPLLETRPoly` is an exact reduction from `NormalizedConnInstance`
to `PLLETRInstance`. -/
theorem connToPLLETRPoly_iff (inst : NormalizedConnInstance) :
    PLLETR.Accepted (connToPLLETRPoly inst) ↔ ConnAccepted inst :=
  (lemma_2_11_rows_to_plletr (connToRowSystemPoly inst)).trans (connToRowSystemPoly_iff inst)

end Correctness

/-! ## Section 8: Polynomial Bit-Size Bound (`connToPLLETRPoly_size_bound`) -/

section SizeBound

open PolyWit

private lemma natBitLen_le_add_one (n : ℕ) : natBitLen n ≤ n + 1 := by
  unfold natBitLen
  have : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

private lemma natBitLen_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen
  have := Nat.log_mono_right (b := 2) h
  omega

private lemma natBitLen_pow_two_le (k : ℕ) : natBitLen (2 ^ k) ≤ k + 1 := by
  unfold natBitLen
  rw [Nat.log_pow (by norm_num : 1 < 2)]

private lemma intBitLen_le_of_natAbs_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) :
    intBitLen z ≤ natBitLen B + 1 := by
  unfold intBitLen
  have := natBitLen_mono h
  omega

private lemma list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have ha := hf a List.mem_cons_self
    have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

private lemma qfFormulaSize_bigAnd_gen {n : ℕ} (F : List (QFFormula n) → QFFormula n)
    (h0 : F [] = .const true)
    (h1 : ∀ φ rest, F (φ :: rest) = .and φ (F rest))
    (fs : List (QFFormula n)) :
    qfFormulaSize (F fs) ≤ 1 + (fs.map (fun φ => 1 + qfFormulaSize φ)).sum := by
  induction fs with
  | nil => rw [h0]; simp [qfFormulaSize]
  | cons φ rest ih =>
    rw [h1]; simp only [qfFormulaSize, List.map_cons, List.sum_cons]; omega

private lemma sparseMonomialSize_smConst {n : ℕ} (c : ℤ) :
    sparseMonomialSize (smConst (n := n) c) = intBitLen c + n + 1 := by
  simp [sparseMonomialSize, smConst]

private lemma sparseMonomialSize_smLinear {n : ℕ} (c : ℤ) (v : Fin n) :
    sparseMonomialSize (smLinear c v) = intBitLen c + n + 2 := by
  simp only [sparseMonomialSize, smLinear, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

private lemma sparseMonomialSize_smSq {n : ℕ} (c : ℤ) (v : Fin n) :
    sparseMonomialSize (smSq c v) = intBitLen c + n + 3 := by
  simp only [sparseMonomialSize, smSq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

private lemma sparseMonomialSize_smMul {n : ℕ} (c : ℤ) (u v : Fin n) :
    sparseMonomialSize (smMul c u v) ≤ intBitLen c + n + 3 := by
  unfold sparseMonomialSize smMul
  dsimp only
  have hsum : (∑ i : Fin n, ((if i = u then 1 else 0) + (if i = v then 1 else 0))) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  omega

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma encodeRowTermPoly_size_le (S : LengthProductRowSystem) (sgn : ℤ)
    (hsgn : sgn.natAbs = 1)
    (term : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth) :
    ((encodeRowTermPoly S sgn term).map sparseMonomialSize).sum ≤
      (S.coeffWidth + 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6) := by
  unfold encodeRowTermPoly
  split_ifs with hW
  · simp
  · dsimp only
    rw [List.map_append, List.sum_append]
    have hbase : (∑ v : Fin (rowSysNumVars S),
        ∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) = S.m := by
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq']
    have hlow : (((List.finRange (S.coeffWidth - 1)).map fun i =>
        SparseMonomial.mk (sgn * (2 : ℤ) ^ i.1)
          (fun v => (∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) +
            if v = rowSysWireVar S (term.coeffWires ⟨i.1, by omega⟩) then 1 else 0)).map
        sparseMonomialSize).sum ≤
        (S.coeffWidth - 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6) := by
      rw [List.map_map]
      have hle := list_sum_map_le (List.finRange (S.coeffWidth - 1))
        (sparseMonomialSize ∘ fun i => SparseMonomial.mk (sgn * (2 : ℤ) ^ i.1)
          (fun v => (∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) +
            if v = rowSysWireVar S (term.coeffWires ⟨i.1, by omega⟩) then 1 else 0))
        (S.coeffWidth + S.m + rowSysNumVars S + 6) (fun i _ => by
          dsimp only [Function.comp_apply]
          unfold sparseMonomialSize
          dsimp only
          rw [Finset.sum_add_distrib, hbase]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hna : (sgn * (2 : ℤ) ^ i.1).natAbs = 2 ^ i.1 := by
            rw [Int.natAbs_mul, hsgn, one_mul, Int.natAbs_pow]; norm_num
          have hbl : intBitLen (sgn * (2 : ℤ) ^ i.1) ≤ S.coeffWidth + 2 := by
            unfold intBitLen; rw [hna]
            have := natBitLen_pow_two_le i.1; have := i.2; omega
          omega)
      simpa only [List.length_finRange] using hle
    have hmsb : sparseMonomialSize (SparseMonomial.mk (-sgn * (2 : ℤ) ^ (S.coeffWidth - 1))
        (fun v => (∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0) +
          if v = rowSysWireVar S (term.coeffWires ⟨S.coeffWidth - 1, by omega⟩) then 1 else 0)) ≤
        S.coeffWidth + S.m + rowSysNumVars S + 6 := by
      unfold sparseMonomialSize
      dsimp only
      rw [Finset.sum_add_distrib, hbase]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hna : (-sgn * (2 : ℤ) ^ (S.coeffWidth - 1)).natAbs = 2 ^ (S.coeffWidth - 1) := by
        rw [Int.natAbs_mul, Int.natAbs_neg, hsgn, one_mul, Int.natAbs_pow]; norm_num
      have hbl : intBitLen (-sgn * (2 : ℤ) ^ (S.coeffWidth - 1)) ≤ S.coeffWidth + 2 := by
        unfold intBitLen; rw [hna]
        have := natBitLen_pow_two_le (S.coeffWidth - 1); omega
      omega
    have hconst : sparseMonomialSize (SparseMonomial.mk (-sgn)
        (fun v => ∑ e : Fin S.m, if v = rowSysSelVar S (term.alphaWires e) e then 1 else 0)) ≤
        S.coeffWidth + S.m + rowSysNumVars S + 6 := by
      unfold sparseMonomialSize
      dsimp only
      rw [hbase]
      have hbl : intBitLen (-sgn) ≤ 3 := by
        unfold intBitLen natBitLen; rw [Int.natAbs_neg, hsgn]; simp
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hmul : (S.coeffWidth + 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6) =
        (S.coeffWidth - 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6) +
        2 * (S.coeffWidth + S.m + rowSysNumVars S + 6) := by
      have : S.coeffWidth + 1 = (S.coeffWidth - 1) + 2 := by omega
      rw [this, Nat.add_mul]
    omega

/-- General polynomial bit-size bound on `rowSystemToPLLETR S`. -/
private lemma rowSystemToPLLETR_bitSize_le (S : LengthProductRowSystem)
    {L Bv : ℕ}
    (hL_weak : ∀ j : Fin S.k, (S.rowTerms j).length ≤ L)
    (hL_strict : ∀ ts, S.strictRow = some ts → ts.length ≤ L)
    (hBv : ∀ e : Fin S.m, intVec2BitLen (S.vecs e) ≤ Bv ∧ intBitLen ((S.vecs e).normSq : ℤ) ≤ Bv) :
    let W := S.circuit.numInputs + S.circuit.numGates
    let V := rowSysNumVars S
    let M := S.coeffWidth + S.m + V + 6
    Sized.bitSize (rowSystemToPLLETR S) ≤
      10 + S.m + V + S.m * Bv +
      W * (2 * V + 20) +
      W * (5 * V + 40) +
      (2 * V + 20) +
      W * S.m * (4 * V + 2 * Bv + 40) +
      (S.k + 1) * (5 + L * (S.coeffWidth + 1) * M) := by
  intro W V M
  -- Unfold Sized.bitSize for PLLETRInstance
  change 1 + (1 + S.m) + V +
    (∑ idx : Fin (1 + S.m), intVec2BitLen ((rowSystemToPLLETR S).pairs idx)) +
    qfFormulaSize (rowSystemToPLLETR S).formula ≤ _
  -- 1. Bound ∑ idx, intVec2BitLen (pairs idx)
  have hpairs : (∑ idx : Fin (1 + S.m), intVec2BitLen ((rowSystemToPLLETR S).pairs idx)) ≤ 4 + S.m * Bv := by
    have hsplit : (∑ idx : Fin (1 + S.m), intVec2BitLen ((rowSystemToPLLETR S).pairs idx)) =
        intVec2BitLen ⟨1, 0, Or.inl one_ne_zero⟩ + ∑ e : Fin S.m, intVec2BitLen (S.vecs e) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_one]
      simp [rowSystemToPLLETR]
    rw [hsplit]
    have h1 : intVec2BitLen ⟨1, 0, Or.inl one_ne_zero⟩ = 4 := by decide
    have h2 : (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) ≤ S.m * Bv := by
      calc (∑ e : Fin S.m, intVec2BitLen (S.vecs e))
          ≤ ∑ _e : Fin S.m, Bv := Finset.sum_le_sum fun e _ => (hBv e).1
        _ = S.m * Bv := by simp
    omega
  -- 2. Bound qfFormulaSize (formula) via qfFormulaSize_bigAnd_gen
  have hform : qfFormulaSize (rowSystemToPLLETR S).formula ≤
      1 + W * (2 * V + 20) + W * (5 * V + 40) + (2 * V + 20) +
      W * S.m * (4 * V + 2 * Bv + 40) +
      (S.k + 1) * (5 + L * (S.coeffWidth + 1) * M) := by
    unfold rowSystemToPLLETR
    dsimp only
    refine le_trans (qfFormulaSize_bigAnd_gen _ rfl (fun _ _ => rfl) _) ?_
    simp only [List.map_append, List.sum_append]
    -- 2a. wireSignFs
    have hWire : (((List.finRange W).map fun w =>
        QFFormula.atom (.eqZero [smSq 1 (rowSysWireVar S w), smConst (-1)])).map
        (fun φ => 1 + qfFormulaSize φ)).sum ≤ W * (2 * V + 20) := by
      rw [List.map_map]
      have h := list_sum_map_le (List.finRange W)
        ((fun φ => 1 + qfFormulaSize φ) ∘ fun w =>
          QFFormula.atom (.eqZero [smSq 1 (rowSysWireVar S w), smConst (-1)]))
        (2 * V + 20) (fun w _ => by
          simp only [Function.comp_apply, qfFormulaSize, sparsePolySize, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, sparseMonomialSize_smSq, sparseMonomialSize_smConst]
          have h1 : intBitLen (1 : ℤ) = 2 := by decide
          have h2 : intBitLen (-1 : ℤ) = 2 := by decide
          rw [h1, h2]; omega)
      simpa only [List.length_finRange] using h
    -- 2b. gateFs
    have hGate : (((List.finRange S.circuit.numGates).map fun k =>
        let outVar := rowSysWireVar S ⟨S.circuit.numInputs + k.1, by omega⟩
        match S.circuit.gates k with
        | .const b => QFFormula.atom (.eqZero [smLinear 1 outVar, smConst (if b then -1 else 1)])
        | .not src => QFFormula.atom (.eqZero [smLinear 1 outVar, smLinear 1 (rowSysWireVar S ⟨src.1, by omega⟩)])
        | .and s₁ s₂ => QFFormula.atom (.eqZero [smMul 1 (rowSysWireVar S ⟨s₁.1, by omega⟩) (rowSysWireVar S ⟨s₂.1, by omega⟩),
            smLinear 1 (rowSysWireVar S ⟨s₁.1, by omega⟩), smLinear 1 (rowSysWireVar S ⟨s₂.1, by omega⟩),
            smLinear (-2) outVar, smConst (-1)])).map
        (fun φ => 1 + qfFormulaSize φ)).sum ≤ W * (5 * V + 40) := by
      rw [List.map_map]
      have h1 : intBitLen (1 : ℤ) = 2 := by decide
      have h2 : intBitLen (-1 : ℤ) = 2 := by decide
      have h3 : intBitLen (-2 : ℤ) = 3 := by decide
      have h := list_sum_map_le (List.finRange S.circuit.numGates)
        ((fun φ => 1 + qfFormulaSize φ) ∘ fun k =>
          let outVar := rowSysWireVar S ⟨S.circuit.numInputs + k.1, by omega⟩
          match S.circuit.gates k with
          | .const b => QFFormula.atom (.eqZero [smLinear 1 outVar, smConst (if b then -1 else 1)])
          | .not src => QFFormula.atom (.eqZero [smLinear 1 outVar, smLinear 1 (rowSysWireVar S ⟨src.1, by omega⟩)])
          | .and s₁ s₂ => QFFormula.atom (.eqZero [smMul 1 (rowSysWireVar S ⟨s₁.1, by omega⟩) (rowSysWireVar S ⟨s₂.1, by omega⟩),
              smLinear 1 (rowSysWireVar S ⟨s₁.1, by omega⟩), smLinear 1 (rowSysWireVar S ⟨s₂.1, by omega⟩),
              smLinear (-2) outVar, smConst (-1)]))
        (5 * V + 40) (fun k _ => by
          dsimp only [Function.comp_apply]
          cases S.circuit.gates k with
          | const b =>
            simp only [qfFormulaSize, sparsePolySize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, sparseMonomialSize_smLinear, sparseMonomialSize_smConst]
            cases b <;> rw [h1] <;> simp [h1, h2] <;> omega
          | not src =>
            simp only [qfFormulaSize, sparsePolySize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, sparseMonomialSize_smLinear]
            rw [h1]; omega
          | and s₁ s₂ =>
            simp only [qfFormulaSize, sparsePolySize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, sparseMonomialSize_smLinear, sparseMonomialSize_smConst]
            have hm := sparseMonomialSize_smMul (1 : ℤ) (rowSysWireVar S ⟨s₁.1, by omega⟩) (rowSysWireVar S ⟨s₂.1, by omega⟩)
            rw [h1] at hm; rw [h1, h2, h3]; omega)
      simp only [List.length_finRange] at h
      exact le_trans h (Nat.mul_le_mul_right _ (by dsimp only [W]; omega))
    -- 2c. accF
    have hAcc : (([QFFormula.atom (.eqZero [smLinear 1 (rowSysWireVar S S.accWire), smConst (-1)])] : List (QFFormula V)).map
        (fun φ => 1 + qfFormulaSize φ)).sum ≤ 2 * V + 20 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qfFormulaSize,
        sparsePolySize, sparseMonomialSize_smLinear, sparseMonomialSize_smConst]
      have h1 : intBitLen (1 : ℤ) = 2 := by decide
      have h2 : intBitLen (-1 : ℤ) = 2 := by decide
      rw [h1, h2]; omega
    -- 2d. selFs
    have hSel : (((List.finRange W).flatMap fun w =>
        (List.finRange S.m).flatMap fun e =>
          let d : ℤ := (S.vecs e).normSq
          let yV := rowSysSelVar S w e
          let sV := rowSysWireVar S w
          [ QFFormula.atom (.geZero [smLinear 1 yV]),
            QFFormula.atom (.eqZero [smSq 2 yV, smLinear (-(d - 1)) sV, smConst (-(d + 1))]) ]).map
        (fun φ => 1 + qfFormulaSize φ)).sum ≤ W * S.m * (4 * V + 2 * Bv + 40) := by
      have h1 : intBitLen (1 : ℤ) = 2 := by decide
      have h2 : intBitLen (2 : ℤ) = 3 := by decide
      rw [list_sum_map_flatMap]
      have houter := list_sum_map_le (List.finRange W)
        (fun w => (((List.finRange S.m).flatMap fun e =>
          let d : ℤ := (S.vecs e).normSq
          let yV := rowSysSelVar S w e
          let sV := rowSysWireVar S w
          [ QFFormula.atom (.geZero [smLinear 1 yV]),
            QFFormula.atom (.eqZero [smSq 2 yV, smLinear (-(d - 1)) sV, smConst (-(d + 1))]) ]).map
          (fun φ => 1 + qfFormulaSize φ)).sum)
        (S.m * (4 * V + 2 * Bv + 40)) (fun w _ => by
          rw [list_sum_map_flatMap]
          have hinner := list_sum_map_le (List.finRange S.m)
            (fun e => (([ QFFormula.atom (.geZero [smLinear 1 (rowSysSelVar S w e)]),
              QFFormula.atom (.eqZero [smSq 2 (rowSysSelVar S w e),
                smLinear (-(((S.vecs e).normSq : ℤ) - 1)) (rowSysWireVar S w),
                smConst (-(((S.vecs e).normSq : ℤ) + 1))]) ]).map
              (fun φ => 1 + qfFormulaSize φ)).sum)
            (4 * V + 2 * Bv + 40) (fun e _ => by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                qfFormulaSize, sparsePolySize, sparseMonomialSize_smLinear, sparseMonomialSize_smSq,
                sparseMonomialSize_smConst]
              have hd_bl : intBitLen ((S.vecs e).normSq : ℤ) ≤ Bv := (hBv e).2
              have hd_pos : 1 ≤ (S.vecs e).normSq := (S.vecs e).normSq_pos
              have hd1 : intBitLen (-(((S.vecs e).normSq : ℤ) - 1)) ≤ Bv := by
                have hna : (-(((S.vecs e).normSq : ℤ) - 1)).natAbs ≤ (S.vecs e).normSq := by omega
                have hle := intBitLen_le_of_natAbs_le hna
                unfold intBitLen at hd_bl hle ⊢
                simp only [Int.natAbs_natCast] at hd_bl
                omega
              have hd2 : intBitLen (-(((S.vecs e).normSq : ℤ) + 1)) ≤ Bv + 2 := by
                have hna : (-(((S.vecs e).normSq : ℤ) + 1)).natAbs ≤ 2 * (S.vecs e).normSq := by omega
                have hlog : Nat.log 2 (2 * (S.vecs e).normSq) ≤ Nat.log 2 (S.vecs e).normSq + 1 := by
                  rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
                have hmono := Nat.log_mono_right (b := 2) hna
                unfold intBitLen natBitLen at hd_bl ⊢
                simp only [Int.natAbs_natCast] at hd_bl
                omega
              rw [h1, h2]; omega)
          simpa only [List.length_finRange] using hinner)
      simp only [List.length_finRange] at houter
      simpa [Nat.mul_assoc] using houter
    -- 2e. weakRowFs
    have hWeak : (((List.finRange S.k).map fun j =>
        QFFormula.atom (.geZero ((S.rowTerms j).flatMap (encodeRowTermPoly S 1)))).map
        (fun φ => 1 + qfFormulaSize φ)).sum ≤ S.k * (5 + L * (S.coeffWidth + 1) * M) := by
      rw [List.map_map]
      have h := list_sum_map_le (List.finRange S.k)
        ((fun φ => 1 + qfFormulaSize φ) ∘ fun j =>
          QFFormula.atom (.geZero ((S.rowTerms j).flatMap (encodeRowTermPoly S 1))))
        (5 + L * (S.coeffWidth + 1) * M) (fun j _ => by
          dsimp only [Function.comp_apply, qfFormulaSize, sparsePolySize]
          rw [list_sum_map_flatMap]
          have ht := list_sum_map_le (S.rowTerms j)
            (fun term => ((encodeRowTermPoly S 1 term).map sparseMonomialSize).sum)
            ((S.coeffWidth + 1) * M) (fun term _ =>
              encodeRowTermPoly_size_le S 1 (by norm_num) term)
          have hlen := Nat.mul_le_mul_right ((S.coeffWidth + 1) * M) (hL_weak j)
          have : (S.rowTerms j).length * ((S.coeffWidth + 1) * M) ≤ L * (S.coeffWidth + 1) * M := by
            simpa [Nat.mul_assoc] using hlen
          omega)
      simpa only [List.length_finRange] using h
    -- 2f. strictRowFs
    have hStrict : ((match S.strictRow with
        | none => ([] : List (QFFormula V))
        | some ts => [.not (.atom (.geZero (ts.flatMap (encodeRowTermPoly S (-1)))))]).map
        (fun φ => 1 + qfFormulaSize φ)).sum ≤ 5 + L * (S.coeffWidth + 1) * M := by
      cases hs : S.strictRow with
      | none => simp
      | some ts =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qfFormulaSize, sparsePolySize]
        rw [list_sum_map_flatMap]
        have ht := list_sum_map_le ts
          (fun term => ((encodeRowTermPoly S (-1) term).map sparseMonomialSize).sum)
          ((S.coeffWidth + 1) * M) (fun term _ =>
            encodeRowTermPoly_size_le S (-1) (by norm_num) term)
        have hlen := Nat.mul_le_mul_right ((S.coeffWidth + 1) * M) (hL_strict ts hs)
        have : ts.length * ((S.coeffWidth + 1) * M) ≤ L * (S.coeffWidth + 1) * M := by
          simpa [Nat.mul_assoc] using hlen
        omega
    have hmulK : (S.k + 1) * (5 + L * (S.coeffWidth + 1) * M) =
        S.k * (5 + L * (S.coeffWidth + 1) * M) + (5 + L * (S.coeffWidth + 1) * M) := Nat.add_one_mul S.k _
    have hsumAll := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hWire hGate) hAcc) hSel) hWeak) hStrict
    rw [hmulK]
    exact Nat.le_trans (Nat.add_le_add_left hsumAll 1) (by omega)
  dsimp only [W, V, M] at *; omega

/-- Basic parameter bounds in terms of `P = normConnBitSize inst + 1`. -/
private lemma polyParams_le (inst : NormalizedConnInstance) :
    let P := normConnBitSize inst + 1
    inst.n ≤ P ∧
    inst.numEdges ≤ P ∧
    PCount inst ≤ P ^ 2 ∧
    KRows inst ≤ 10 * P ^ 2 ∧
    dDim inst ≤ 2 * P ∧
    wN inst ≤ 2 * P ∧
    wM inst ≤ 2 * P ∧
    wK inst ≤ 11 * P ^ 2 ∧
    BzOf inst ≤ 10 * P ^ 2 ∧
    BaOf inst ≤ 20 * P ^ 2 ∧
    BbOf inst ≤ 40 * P ^ 2 ∧
    BxOf inst ≤ 50 * P ^ 3 ∧
    WOf inst ≤ 150 * P ^ 3 ∧
    witnessLen inst ≤ 500 * P ^ 5 := by
  intro P
  have hP1 : 1 ≤ P := by omega
  have hP_pow : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := fun h => Nat.pow_le_pow_right hP1 h
  have hP02 : 1 ≤ P ^ 2 := by simpa using hP_pow (a := 0) (b := 2) (by omega)
  have hP12 : P ≤ P ^ 2 := by simpa using hP_pow (a := 1) (b := 2) (by omega)
  have hP03 : 1 ≤ P ^ 3 := by simpa using hP_pow (a := 0) (b := 3) (by omega)
  have hP13 : P ≤ P ^ 3 := by simpa using hP_pow (a := 1) (b := 3) (by omega)
  have hP23 : P ^ 2 ≤ P ^ 3 := hP_pow (by omega)
  have hnP : inst.n ≤ P := by have := n_le_normConnBitSize inst; omega
  have hmP : inst.numEdges ≤ P := by have := numEdges_le_normConnBitSize inst; omega
  have htriP : PCount inst ≤ P ^ 2 := by
    unfold PCount
    calc inst.triPairs.length ≤ (normConnBitSize inst) ^ 2 := triPairs_length_le inst
      _ ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hKP : KRows inst ≤ 10 * P ^ 2 := by
    unfold PCount at htriP
    unfold KRows polytopeNumRows; omega
  have hdP : dDim inst ≤ 2 * P := by unfold dDim; omega
  have hwnP : wN inst ≤ 2 * P := by unfold wN; have := natBitLen_le_add_one inst.n; omega
  have hwmP : wM inst ≤ 2 * P := by unfold wM; have := natBitLen_le_add_one inst.numEdges; omega
  have hwkP : wK inst ≤ 11 * P ^ 2 := by
    unfold wK; have := natBitLen_le_add_one (KRows inst); unfold KRows at this hKP; omega
  have hSP : normConnBitSize inst ≤ P := by dsimp only [P]; omega
  have hBzP : BzOf inst ≤ 10 * P ^ 2 := by
    unfold BzOf
    have h2 : 2 * inst.n * (2 * normConnBitSize inst + 3) ≤ 6 * P ^ 2 := by
      have h3 : 2 * normConnBitSize inst + 3 ≤ 3 * P := by dsimp only [P]; omega
      calc 2 * inst.n * (2 * normConnBitSize inst + 3)
          ≤ (2 * P) * (3 * P) := Nat.mul_le_mul (by omega) h3
        _ = 6 * P ^ 2 := by ring
    omega
  have hBaP : BaOf inst ≤ 20 * P ^ 2 := by unfold BaOf; omega
  have hBbP : BbOf inst ≤ 40 * P ^ 2 := by unfold BbOf; omega
  have hBxP : BxOf inst ≤ 50 * P ^ 3 := by
    unfold BxOf
    have h1 : (2 * inst.n - 1) * (2 * inst.n - 1) ≤ 4 * P ^ 2 := by
      calc (2 * inst.n - 1) * (2 * inst.n - 1) ≤ (2 * P) * (2 * P) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * P ^ 2 := by ring
    have h2 : (2 * inst.n - 1) * BaOf inst ≤ 40 * P ^ 3 := by
      calc (2 * inst.n - 1) * BaOf inst ≤ (2 * P) * (20 * P ^ 2) := Nat.mul_le_mul (by omega) hBaP
        _ = 40 * P ^ 3 := by ring
    omega
  have hWP : WOf inst ≤ 150 * P ^ 3 := by
    unfold WOf
    have h1 : (inst.n + 1) * BzOf inst ≤ 20 * P ^ 3 := by
      calc (inst.n + 1) * BzOf inst ≤ (2 * P) * (10 * P ^ 2) := Nat.mul_le_mul (by omega) hBzP
        _ = 20 * P ^ 3 := by ring
    omega
  have hWitP : witnessLen inst ≤ 500 * P ^ 5 := by
    unfold witnessLen offX offDelta offRows offSide offOwner offAlpha offKappa offZIm offZRe offCEdge offPEdge offDepth
    have h1 : inst.n * wN inst ≤ 2 * P ^ 2 := by
      calc inst.n * wN inst ≤ P * (2 * P) := Nat.mul_le_mul hnP hwnP
        _ = 2 * P ^ 2 := by ring
    have h2 : inst.n * wM inst ≤ 2 * P ^ 2 := by
      calc inst.n * wM inst ≤ P * (2 * P) := Nat.mul_le_mul hnP hwmP
        _ = 2 * P ^ 2 := by ring
    have h3 : inst.n * (BzOf inst + 1) ≤ 11 * P ^ 3 := by
      calc inst.n * (BzOf inst + 1) ≤ P * (11 * P ^ 2) := Nat.mul_le_mul hnP (by omega)
        _ = 11 * P ^ 3 := by ring
    have h4 : inst.n * BzOf inst ≤ 10 * P ^ 3 := by
      calc inst.n * BzOf inst ≤ P * (10 * P ^ 2) := Nat.mul_le_mul hnP hBzP
        _ = 10 * P ^ 3 := by ring
    have h5 : inst.n * inst.numEdges ≤ P ^ 2 := by
      calc inst.n * inst.numEdges ≤ P * P := Nat.mul_le_mul hnP hmP
        _ = P ^ 2 := by ring
    have h6 : dDim inst * wK inst ≤ 22 * P ^ 3 := by
      calc dDim inst * wK inst ≤ (2 * P) * (11 * P ^ 2) := Nat.mul_le_mul hdP hwkP
        _ = 22 * P ^ 3 := by ring
    have h7 : dDim inst * dDim inst * (BxOf inst + 1) ≤ 204 * P ^ 5 := by
      calc dDim inst * dDim inst * (BxOf inst + 1)
          ≤ (2 * P) * (2 * P) * (51 * P ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul hdP hdP) (by omega)
        _ = 204 * P ^ 5 := by ring
    have hp25 : P ^ 2 ≤ P ^ 5 := hP_pow (by omega)
    have hp35 : P ^ 3 ≤ P ^ 5 := hP_pow (by omega)
    have hp05 : 1 ≤ P ^ 5 := by simpa using hP_pow (a := 0) (b := 5) (by omega)
    omega
  exact ⟨hnP, hmP, htriP, hKP, hdP, hwnP, hwmP, hwkP, hBzP, hBaP, hBbP, hBxP, hWP, hWitP⟩

/-- Polynomial bound on `fullCircuitBudget inst`. -/
private lemma fullCircuitBudget_le (inst : NormalizedConnInstance) :
    fullCircuitBudget inst ≤ 2 * 10 ^ 9 * (normConnBitSize inst + 1) ^ 10 := by
  obtain ⟨hnP, hmP, htriP, hKP, hdP, hwnP, hwmP, hwkP, _, _, _, _, hWP, _⟩ := polyParams_le inst
  set P := normConnBitSize inst + 1
  have hP1 : 1 ≤ P := by omega
  have hP_pow : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := fun h => Nat.pow_le_pow_right hP1 h
  have hP03 : 1 ≤ P ^ 3 := by simpa using hP_pow (a := 0) (b := 3) (by omega)
  have hP13 : P ≤ P ^ 3 := by simpa using hP_pow (a := 1) (b := 3) (by omega)
  have hP23 : P ^ 2 ≤ P ^ 3 := hP_pow (by omega)
  have hP36 : P ^ 3 ≤ P ^ 6 := hP_pow (by omega)
  have hP46 : P ^ 4 ≤ P ^ 6 := hP_pow (by omega)
  have hP06 : 1 ≤ P ^ 6 := by simpa using hP_pow (a := 0) (b := 6) (by omega)
  have hP37 : P ^ 3 ≤ P ^ 7 := hP_pow (by omega)
  have hP67 : P ^ 6 ≤ P ^ 7 := hP_pow (by omega)
  have hP07 : 1 ≤ P ^ 7 := by simpa using hP_pow (a := 0) (b := 7) (by omega)
  have hmulBP : mulB (WOf inst) ≤ 700000 * P ^ 6 := by
    unfold mulB
    have h1 : WOf inst * (28 * WOf inst + 2) ≤ (150 * P ^ 3) * (4202 * P ^ 3) :=
      Nat.mul_le_mul hWP (by omega)
    have h2 : (150 * P ^ 3) * (4202 * P ^ 3) = 630300 * P ^ 6 := by ring
    omega
  have haddBP : addB (WOf inst) ≤ 4000 * P ^ 3 := by unfold addB; omega
  have hnegBP : negB (WOf inst) ≤ 4000 * P ^ 3 := by unfold negB; omega
  have hsubBP : subB (WOf inst) ≤ 8000 * P ^ 3 := by unfold subB; omega
  have hgMulBP : gMulB (WOf inst) ≤ 3000000 * P ^ 6 := by unfold gMulB; omega
  have hdotBP : dotB (dDim inst) (WOf inst) ≤ 2000000 * P ^ 7 := by
    unfold dotB
    have h1 : dDim inst * mulB (WOf inst) ≤ (2 * P) * (700000 * P ^ 6) := Nat.mul_le_mul hdP hmulBP
    have h2 : dDim inst * addB (WOf inst) ≤ (2 * P) * (4000 * P ^ 3) := Nat.mul_le_mul hdP haddBP
    have h3 : (2 * P) * (700000 * P ^ 6) = 1400000 * P ^ 7 := by ring
    have h4 : (2 * P) * (4000 * P ^ 3) = 8000 * P ^ 4 := by ring
    have h6 : P ^ 4 ≤ P ^ 7 := hP_pow (by omega)
    omega
  have hselN : inst.n * (10 * wN inst + 7 * WOf inst + 1) ≤ 1100 * P ^ 4 := by
    calc inst.n * _ ≤ P * (1100 * P ^ 3) := Nat.mul_le_mul hnP (by omega)
      _ = 1100 * P ^ 4 := by ring
  have hselM : inst.numEdges * (10 * wM inst + 7 * WOf inst + 1) ≤ 1100 * P ^ 4 := by
    calc inst.numEdges * _ ≤ P * (1100 * P ^ 3) := Nat.mul_le_mul hmP (by omega)
      _ = 1100 * P ^ 4 := by ring
  have hselK : KRows inst * (10 * wK inst + 7 * WOf inst + 1) ≤ 12000 * P ^ 5 := by
    calc KRows inst * _ ≤ (10 * P ^ 2) * (1200 * P ^ 3) := Nat.mul_le_mul hKP (by omega)
      _ = 12000 * P ^ 5 := by ring
  have htreeBP : treeCheckBudget inst ≤ 10 ^ 5 * P ^ 4 := by
    unfold treeCheckBudget treeEdgePerB; dsimp only
    have hP12 : P ≤ P ^ 2 := by simpa using hP_pow (a := 1) (b := 2) (by omega)
    have hP02 : 1 ≤ P ^ 2 := by simpa using hP_pow (a := 0) (b := 2) (by omega)
    have h1 : inst.n * (wN inst + (21 * wN inst + 2) + 1) ≤ 50 * P ^ 2 := by
      calc inst.n * _ ≤ P * (50 * P) := Nat.mul_le_mul hnP (by omega)
        _ = 50 * P ^ 2 := by ring
    have hsub1 : inst.n * (10 * wN inst + 7 * wN inst + 1) ≤ 35 * P ^ 2 := by
      calc inst.n * _ ≤ P * (35 * P) := Nat.mul_le_mul hnP (by omega)
        _ = 35 * P ^ 2 := by ring
    have hsub2 : inst.n * (10 * wN inst + 7 * wM inst + 1) ≤ 35 * P ^ 2 := by
      calc inst.n * _ ≤ P * (35 * P) := Nat.mul_le_mul hnP (by omega)
        _ = 35 * P ^ 2 := by ring
    have hbody : (wN inst + (21 * wN inst + 2)) + (inst.n * (10 * wN inst + 7 * wN inst + 1) + (21 * wN inst + 2)) + 1 +
        (inst.n * (10 * wN inst + 7 * wM inst + 1) + (21 * wM inst + 1)) + 1 +
        (inst.n * (10 * wN inst + 7 * wM inst + 1) + (21 * wM inst + 2)) + 1 +
        (21 * wM inst + 1) + 1 + (21 * wM inst + 2) + 1 + 1 ≤ 500 * P ^ 2 := by omega
    have h2 : (inst.n - 1) * _ ≤ P * (500 * P ^ 2) := Nat.mul_le_mul (by omega) hbody
    have h2' : P * (500 * P ^ 2) = 500 * P ^ 3 := by ring
    have h3 : PCount inst * (2 + (21 * 2 + 2) + 1) ≤ 50 * P ^ 2 := by omega
    have h4 : dDim inst * (wK inst + (21 * wK inst + 2) + 1) ≤ 500 * P ^ 3 := by
      calc dDim inst * _ ≤ (2 * P) * (250 * P ^ 2) := Nat.mul_le_mul hdP (by omega)
        _ = 500 * P ^ 3 := by ring
    have hp14 : P ≤ P ^ 4 := by simpa using hP_pow (a := 1) (b := 4) (by omega)
    have hp24 : P ^ 2 ≤ P ^ 4 := hP_pow (by omega)
    have hp34 : P ^ 3 ≤ P ^ 4 := hP_pow (by omega)
    have hp04 : 1 ≤ P ^ 4 := by simpa using hP_pow (a := 0) (b := 4) (by omega)
    omega
  have hstdZBP : stdZCheckBudget inst ≤ 10 ^ 8 * P ^ 7 := by
    unfold stdZCheckBudget stdZStepBudget; dsimp only
    have hstep : 2 * (inst.n * (10 * wN inst + 7 * WOf inst + 1)) +
        4 * (inst.numEdges * (10 * wM inst + 7 * WOf inst + 1)) +
        negB (WOf inst) + 2 * gMulB (WOf inst) + 2 * negB (WOf inst) + 2 * (9 * WOf inst + 1) + 1 + 1 ≤
        10 ^ 7 * P ^ 6 := by omega
    have hloop : (inst.n - 1) * _ ≤ P * (10 ^ 7 * P ^ 6) := Nat.mul_le_mul (by omega) hstep
    have hloop' : P * (10 ^ 7 * P ^ 6) = 10 ^ 7 * P ^ 7 := by ring
    omega
  have hkaBP : kaCheckBudget inst ≤ 10 ^ 8 * P ^ 7 := by
    unfold kaCheckBudget kaStepBudget; dsimp only
    have h2 : inst.numEdges * (inst.n * (10 * wN inst + 8)) ≤ 30 * P ^ 3 := by
      have : inst.n * (10 * wN inst + 8) ≤ 30 * P ^ 2 := by
        calc inst.n * (10 * wN inst + 8) ≤ P * (30 * P) := Nat.mul_le_mul hnP (by omega)
          _ = 30 * P ^ 2 := by ring
      calc inst.numEdges * _ ≤ P * (30 * P ^ 2) := Nat.mul_le_mul hmP this
        _ = 30 * P ^ 3 := by ring
    have h3 : inst.numEdges * (10 * wM inst + 8) ≤ 30 * P ^ 2 := by
      calc inst.numEdges * _ ≤ P * (30 * P) := Nat.mul_le_mul hmP (by omega)
        _ = 30 * P ^ 2 := by ring
    have h5 : inst.numEdges * (wM inst + (9 * wM inst + 1) + 7) ≤ 30 * P ^ 2 := by
      calc inst.numEdges * _ ≤ P * (30 * P) := Nat.mul_le_mul hmP (by omega)
        _ = 30 * P ^ 2 := by ring
    have h6 : inst.numEdges * (wM inst + (9 * wM inst + 1) + 7 + 8 + 1) ≤ 40 * P ^ 2 := by
      calc inst.numEdges * _ ≤ P * (40 * P) := Nat.mul_le_mul hmP (by omega)
        _ = 40 * P ^ 2 := by ring
    have hp26 : P ^ 2 ≤ P ^ 6 := hP_pow (by omega)
    have hstep : (inst.n * (10 * wN inst + 7 * WOf inst + 1)) +
        (inst.numEdges * (inst.n * (10 * wN inst + 8))) +
        (inst.numEdges * (10 * wM inst + 8)) +
        (inst.numEdges * (10 * wM inst + 7 * WOf inst + 1)) +
        (mulB (WOf inst) + 7 * WOf inst) +
        (inst.numEdges * (wM inst + (9 * wM inst + 1) + 7)) +
        (inst.numEdges * (10 * wM inst + 8)) +
        (inst.numEdges * (10 * wM inst + 7 * WOf inst + 1)) +
        (mulB (WOf inst) + 7 * WOf inst) +
        (9 * WOf inst + 1) +
        (1 + inst.numEdges * (wM inst + (9 * wM inst + 1) + 7 + 8 + 1)) + 1 + 1 ≤
        10 ^ 7 * P ^ 6 := by omega
    have hloop : (inst.n - 1) * _ ≤ P * (10 ^ 7 * P ^ 6) := Nat.mul_le_mul (by omega) hstep
    have hloop' : P * (10 ^ 7 * P ^ 6) = 10 ^ 7 * P ^ 7 := by ring
    have hp17 : P ≤ P ^ 7 := by simpa using hP_pow (a := 1) (b := 7) (by omega)
    omega
  have hpolyRowBP : polyRowBudget inst ≤ 10 ^ 8 * P ^ 6 := by
    unfold polyRowBudget diffDotRowBudget; dsimp only
    have hdPerA : dDim inst * (WOf inst + wN inst + 2 * (9 * wN inst + 1) + 2 * (7 * WOf inst) + subB (WOf inst)) ≤
        30000 * P ^ 4 := by
      calc dDim inst * _ ≤ (2 * P) * (15000 * P ^ 3) := Nat.mul_le_mul hdP (by omega)
        _ = 30000 * P ^ 4 := by ring
    have hnPerB : inst.n * (wN inst + 2 * (9 * wN inst + 1) + 2 * (7 * WOf inst) + subB (WOf inst)) ≤
        15000 * P ^ 4 := by
      calc inst.n * _ ≤ P * (15000 * P ^ 3) := Nat.mul_le_mul hnP (by omega)
        _ = 15000 * P ^ 4 := by ring
    have hmarg : (dDim inst + inst.n) * WOf inst ≤ 450 * P ^ 4 := by
      calc (dDim inst + inst.n) * WOf inst ≤ (3 * P) * (150 * P ^ 3) := Nat.mul_le_mul (by omega) hWP
        _ = 450 * P ^ 4 := by ring
    omega
  have hinvBP : invCheckBudget inst ≤ 10 ^ 8 * P ^ 9 := by
    unfold invCheckBudget; dsimp only
    have hselMat : dDim inst * (dDim inst * (KRows inst * (10 * wK inst + 7 * WOf inst + 1))) ≤ 48000 * P ^ 7 := by
      calc dDim inst * _ ≤ (2 * P) * ((2 * P) * (12000 * P ^ 5)) :=
            Nat.mul_le_mul hdP (Nat.mul_le_mul hdP hselK)
        _ = 48000 * P ^ 7 := by ring
    have hcell : dotB (dDim inst) (WOf inst) + (9 * WOf inst + 1) + 1 ≤ 3000000 * P ^ 7 := by omega
    have hrow : 1 + dDim inst * (dotB (dDim inst) (WOf inst) + (9 * WOf inst + 1) + 1) + 1 ≤ 7000000 * P ^ 8 := by
      have hp08 : 1 ≤ P ^ 8 := by simpa using hP_pow (a := 0) (b := 8) (by omega)
      calc 1 + dDim inst * _ + 1 ≤ 1 + (2 * P) * (3000000 * P ^ 7) + 1 := by
            have := Nat.mul_le_mul hdP hcell; omega
        _ = 6000000 * P ^ 8 + 2 := by ring
        _ ≤ 7000000 * P ^ 8 := by omega
    have hmat : dDim inst * (1 + dDim inst * (dotB (dDim inst) (WOf inst) + (9 * WOf inst + 1) + 1) + 1) ≤
        14000000 * P ^ 9 := by
      calc dDim inst * _ ≤ (2 * P) * (7000000 * P ^ 8) := Nat.mul_le_mul hdP hrow
        _ = 14000000 * P ^ 9 := by ring
    have hp39 : P ^ 3 ≤ P ^ 9 := hP_pow (by omega)
    have hp79 : P ^ 7 ≤ P ^ 9 := hP_pow (by omega)
    have hp09 : 1 ≤ P ^ 9 := by simpa using hP_pow (a := 0) (b := 9) (by omega)
    omega
  -- Combine all stages of fullCircuitBudget
  unfold fullCircuitBudget; dsimp only
  have hp210 : P ^ 2 ≤ P ^ 10 := hP_pow (by omega)
  have hp310 : P ^ 3 ≤ P ^ 10 := hP_pow (by omega)
  have hp410 : P ^ 4 ≤ P ^ 10 := hP_pow (by omega)
  have hp710 : P ^ 7 ≤ P ^ 10 := hP_pow (by omega)
  have hp810 : P ^ 8 ≤ P ^ 10 := hP_pow (by omega)
  have hp910 : P ^ 9 ≤ P ^ 10 := hP_pow (by omega)
  have hp010 : 1 ≤ P ^ 10 := by simpa using hP_pow (a := 0) (b := 10) (by omega)
  have hbt1 : 2 * inst.n * wM inst ≤ 4 * P ^ 2 := by
    calc 2 * inst.n * wM inst ≤ (2 * P) * (2 * P) := Nat.mul_le_mul (by omega) hwmP
      _ = 4 * P ^ 2 := by ring
  have hbt2 : 7 * inst.numEdges * WOf inst ≤ 1050 * P ^ 4 := by
    calc 7 * inst.numEdges * WOf inst ≤ (7 * P) * (150 * P ^ 3) := Nat.mul_le_mul (by omega) hWP
      _ = 1050 * P ^ 4 := by ring
  have hAB : KRows inst * polyRowBudget inst ≤ 10 ^ 9 * P ^ 8 := by
    calc KRows inst * polyRowBudget inst ≤ (10 * P ^ 2) * (10 ^ 8 * P ^ 6) := Nat.mul_le_mul hKP hpolyRowBP
      _ = 10 ^ 9 * P ^ 8 := by ring
  have hselBI : dDim inst * (inst.n * (KRows inst * (10 * wK inst + 7 * WOf inst + 1))) ≤ 24000 * P ^ 7 := by
    calc dDim inst * _ ≤ (2 * P) * (P * (12000 * P ^ 5)) := Nat.mul_le_mul hdP (Nat.mul_le_mul hnP hselK)
      _ = 24000 * P ^ 7 := by ring
  have hR : dDim inst * (inst.n * dotB (dDim inst) (WOf inst)) ≤ 4000000 * P ^ 9 := by
    calc dDim inst * _ ≤ (2 * P) * (P * (2000000 * P ^ 7)) := Nat.mul_le_mul hdP (Nat.mul_le_mul hnP hdotBP)
      _ = 4000000 * P ^ 9 := by ring
  have hD : inst.n * (2 * mulB (WOf inst) + addB (WOf inst)) ≤ 2000000 * P ^ 7 := by
    calc inst.n * _ ≤ P * (2000000 * P ^ 6) := Nat.mul_le_mul hnP (by omega)
      _ = 2000000 * P ^ 7 := by ring
  have hPK : inst.n * (WOf inst + inst.n * mulB (WOf inst) + mulB (WOf inst)) ≤ 2000000 * P ^ 8 := by
    have h1 : inst.n * mulB (WOf inst) ≤ 700000 * P ^ 7 := by
      calc inst.n * _ ≤ P * (700000 * P ^ 6) := Nat.mul_le_mul hnP hmulBP
        _ = 700000 * P ^ 7 := by ring
    calc inst.n * _ ≤ P * (2000000 * P ^ 7) := Nat.mul_le_mul hnP (by omega)
      _ = 2000000 * P ^ 8 := by ring
  have hWeakO : KRows inst * (inst.n * (mulB (WOf inst) + dotB (dDim inst) (WOf inst) + subB (WOf inst) +
      (negB (WOf inst) + 7 * WOf inst) + mulB (WOf inst))) ≤ 40000000 * P ^ 10 := by
    calc KRows inst * _ ≤ (10 * P ^ 2) * (P * (4000000 * P ^ 7)) :=
          Nat.mul_le_mul hKP (Nat.mul_le_mul hnP (by omega))
      _ = 40000000 * P ^ 10 := by ring
  have hStrictO : inst.n * (negB (WOf inst) + 7 * WOf inst + mulB (WOf inst)) ≤ 1000000 * P ^ 7 := by
    calc inst.n * _ ≤ P * (1000000 * P ^ 6) := Nat.mul_le_mul hnP (by omega)
      _ = 1000000 * P ^ 7 := by ring
  -- Note: hAB ≤ 10^9 * P^8 and total ≤ 2 * 10^9 * P^10? Let's make sure the RHS is large enough:
  -- Wait: hAB is 10^9 * P^8, so total ≤ 2 * 10^9 * P^10!
  omega

/-- Main polynomial bit-size bound for `connToPLLETRPoly`. -/
theorem connToPLLETRPoly_size_bound :
    ∃ C d : ℕ, ∀ inst : NormalizedConnInstance,
      Sized.bitSize (connToPLLETRPoly inst) ≤ C * (normConnBitSize inst + 1) ^ d := by
  refine ⟨10 ^ 22, 24, fun inst => ?_⟩
  obtain ⟨hnP, hmP, _, hKP, _, _, _, _, _, _, _, _, hWP, hWitP⟩ := polyParams_le inst
  have hfullBP := fullCircuitBudget_le inst
  set P := normConnBitSize inst + 1
  have hP1 : 1 ≤ P := by omega
  have hP_pow : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := fun h => Nat.pow_le_pow_right hP1 h
  -- Now apply `rowSystemToPLLETR_bitSize_le` to `S := connToRowSystemPoly inst`!
  let S := connToRowSystemPoly inst
  have hBv : ∀ e : Fin S.m, intVec2BitLen (S.vecs e) ≤ 8 * P ∧ intBitLen ((S.vecs e).normSq : ℤ) ≤ 8 * P := fun e => by
    have h1 := allEdges_vec_bitLen_le inst e
    have h2 : (S.vecs e).normSq < 2 ^ (2 * normConnBitSize inst + 3) := by
      have hmem := List.get_mem inst.allEdges e
      have hmem2 : inst.allEdges.get e ∈ (List.finRange inst.n).flatMap (fun i => (inst.pieces i).edges) := hmem
      rw [List.mem_flatMap] at hmem2
      rcases hmem2 with ⟨i, _, hi⟩
      exact (edge_vec_lt inst i hi).2.2
    have h3 : intBitLen ((S.vecs e).normSq : ℤ) ≤ 2 * normConnBitSize inst + 5 := by
      unfold intBitLen; simp only [Int.natAbs_natCast]
      have := natBitLen_mono (le_of_lt h2)
      have := natBitLen_pow_two_le (2 * normConnBitSize inst + 3)
      omega
    exact ⟨by change intVec2BitLen (inst.edgeVec e) ≤ 8 * P; omega, by omega⟩
  have hL_weak : ∀ j : Fin S.k, (S.rowTerms j).length ≤ P := fun j => by
    change ((List.finRange inst.n).map _).length ≤ P
    simp only [List.length_map, List.length_finRange]; exact hnP
  have hL_strict : ∀ ts, S.strictRow = some ts → ts.length ≤ P := fun ts hts => by
    change some ((List.finRange inst.n).map _) = some ts at hts
    have h := (Option.some.inj hts).symm
    rw [h, List.length_map, List.length_finRange]; exact hnP
  have hmain := rowSystemToPLLETR_bitSize_le S hL_weak hL_strict hBv
  have hW_circ : S.circuit.numInputs + S.circuit.numGates ≤ 3 * 10 ^ 9 * P ^ 10 := by
    have hsz := (PolyWit.buildFullCircuit inst).size_le
    have h1 : S.circuit.numInputs = witnessLen inst := rfl
    have h2 : S.circuit.numGates = (PolyWit.buildFullCircuit inst).cb.gates.size := rfl
    have hp510 : P ^ 5 ≤ P ^ 10 := hP_pow (by omega)
    omega
  have hV_circ : rowSysNumVars S ≤ 6 * 10 ^ 9 * P ^ 11 := by
    unfold rowSysNumVars
    have hm' : S.m ≤ P := hmP
    have hmul : (S.circuit.numInputs + S.circuit.numGates) * S.m ≤ (3 * 10 ^ 9 * P ^ 10) * P :=
      Nat.mul_le_mul hW_circ hm'
    have hmul' : (3 * 10 ^ 9 * P ^ 10) * P = 3 * 10 ^ 9 * P ^ 11 := by ring
    have hp1011 : P ^ 10 ≤ P ^ 11 := hP_pow (by omega)
    omega
  have hM_le : S.coeffWidth + S.m + rowSysNumVars S + 6 ≤ 7 * 10 ^ 9 * P ^ 11 := by
    have hcw : S.coeffWidth ≤ 150 * P ^ 3 := hWP
    have hm' : S.m ≤ P := hmP
    have hp111 : P ≤ P ^ 11 := by simpa using hP_pow (a := 1) (b := 11) (by omega)
    have hp311 : P ^ 3 ≤ P ^ 11 := hP_pow (by omega)
    have hp011 : 1 ≤ P ^ 11 := by simpa using hP_pow (a := 0) (b := 11) (by omega)
    omega
  have hterm1 : S.m * (8 * P) ≤ 8 * P ^ 2 := by
    have hm' : S.m ≤ P := hmP
    calc S.m * (8 * P) ≤ P * (8 * P) := Nat.mul_le_mul_right _ hm'
      _ = 8 * P ^ 2 := by ring
  have hterm2 : (S.circuit.numInputs + S.circuit.numGates) * (2 * rowSysNumVars S + 20) ≤
      4 * 10 ^ 19 * P ^ 21 := by
    have hp011 : 1 ≤ P ^ 11 := by simpa using hP_pow (a := 0) (b := 11) (by omega)
    calc _ ≤ (3 * 10 ^ 9 * P ^ 10) * (13 * 10 ^ 9 * P ^ 11) := Nat.mul_le_mul hW_circ (by omega)
      _ = 39 * 10 ^ 18 * P ^ 21 := by ring
      _ ≤ 4 * 10 ^ 19 * P ^ 21 := by omega
  have hterm3 : (S.circuit.numInputs + S.circuit.numGates) * (5 * rowSysNumVars S + 40) ≤
      10 ^ 20 * P ^ 21 := by
    have hp011 : 1 ≤ P ^ 11 := by simpa using hP_pow (a := 0) (b := 11) (by omega)
    calc _ ≤ (3 * 10 ^ 9 * P ^ 10) * (31 * 10 ^ 9 * P ^ 11) := Nat.mul_le_mul hW_circ (by omega)
      _ = 93 * 10 ^ 18 * P ^ 21 := by ring
      _ ≤ 10 ^ 20 * P ^ 21 := by omega
  have hterm4 : (S.circuit.numInputs + S.circuit.numGates) * S.m * (4 * rowSysNumVars S + 2 * (8 * P) + 40) ≤
      10 ^ 20 * P ^ 22 := by
    have hm' : S.m ≤ P := hmP
    have hp111 : P ≤ P ^ 11 := by simpa using hP_pow (a := 1) (b := 11) (by omega)
    have hp011 : 1 ≤ P ^ 11 := by simpa using hP_pow (a := 0) (b := 11) (by omega)
    calc _ ≤ (3 * 10 ^ 9 * P ^ 10) * P * (25 * 10 ^ 9 * P ^ 11) :=
          Nat.mul_le_mul (Nat.mul_le_mul hW_circ hm') (by omega)
      _ = 75 * 10 ^ 18 * P ^ 22 := by ring
      _ ≤ 10 ^ 20 * P ^ 22 := by omega
  have hterm5 : (S.k + 1) * (5 + P * (S.coeffWidth + 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6)) ≤
      10 ^ 15 * P ^ 17 := by
    have hk' : S.k ≤ 10 * P ^ 2 := hKP
    have hcw : S.coeffWidth ≤ 150 * P ^ 3 := hWP
    have hp02 : 1 ≤ P ^ 2 := by simpa using hP_pow (a := 0) (b := 2) (by omega)
    have hp03 : 1 ≤ P ^ 3 := by simpa using hP_pow (a := 0) (b := 3) (by omega)
    have hp015 : 1 ≤ P ^ 15 := by simpa using hP_pow (a := 0) (b := 15) (by omega)
    have hinner : P * (S.coeffWidth + 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6) ≤ 2 * 10 ^ 12 * P ^ 15 := by
      calc P * (S.coeffWidth + 1) * (S.coeffWidth + S.m + rowSysNumVars S + 6)
          ≤ P * (151 * P ^ 3) * (7 * 10 ^ 9 * P ^ 11) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hM_le
        _ = 1057 * 10 ^ 9 * P ^ 15 := by ring
        _ ≤ 2 * 10 ^ 12 * P ^ 15 := by omega
    calc (S.k + 1) * _ ≤ (11 * P ^ 2) * (3 * 10 ^ 12 * P ^ 15) := Nat.mul_le_mul (by omega) (by omega)
      _ = 33 * 10 ^ 12 * P ^ 17 := by ring
      _ ≤ 10 ^ 15 * P ^ 17 := by omega
  have hp024 : 1 ≤ P ^ 24 := by simpa using hP_pow (a := 0) (b := 24) (by omega)
  have hp124 : P ≤ P ^ 24 := by simpa using hP_pow (a := 1) (b := 24) (by omega)
  have hp224 : P ^ 2 ≤ P ^ 24 := hP_pow (by omega)
  have hp1124 : P ^ 11 ≤ P ^ 24 := hP_pow (by omega)
  have hp1724 : P ^ 17 ≤ P ^ 24 := hP_pow (by omega)
  have hp2124 : P ^ 21 ≤ P ^ 24 := hP_pow (by omega)
  have hp2224 : P ^ 22 ≤ P ^ 24 := hP_pow (by omega)
  have hm' : S.m ≤ P := hmP
  change Sized.bitSize (rowSystemToPLLETR S) ≤ 10 ^ 22 * P ^ 24
  dsimp only at hmain
  omega

end SizeBound

end ConnLean
