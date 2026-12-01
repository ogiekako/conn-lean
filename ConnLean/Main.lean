import ConnLean.Spec
import ConnLean.Triangulate
import ConnLean.UpperPoly
import ConnLean.LowerSizeBounds
import ConnLean.LowerAssembly

/-!
# End-to-End Formalization of *The Complexity of Connecting Polygons*

This module integrates every section of the paper into a single, minimal-TCB theorem suite
stated directly against the elementary definitions:

- `CONN.Accepted` ([`ConnLean.Spec`]): a finite nonempty family of rational simple polygons
  (`RatSimplePolygon` wrapping `Schoenflies.ClosedPolygon`) admits proper planar rigid motions
  with pairwise disjoint open interiors and connected union interior.
- `PLLETR.Accepted` ([`ConnLean.Defs`]): a quantifier-free polynomial formula over `ℝ` has a
  solution in the finite signed-length domain `{ ±‖u_k‖ }` of listed integer pairs.
- `PolyManyOne` / `PolyManyOneEquiv` ([`ConnLean.PolyTime`]): computable many-one reduction
  with an explicit polynomial bit-size bound (`Sized.bitSize (map x) ≤ C * (Sized.bitSize x + 1)^d`).

## Main Result

- `conn_le_plletr : PolyManyOne CONN.Accepted PLLETR.Accepted`
  (Section 2: `Triangulate` + `UpperPoly`, computable & polynomial-size).
- `plletr_le_conn : PolyManyOne PLLETR.Accepted CONN.Accepted`
  (Sections 4–6: `NormalForm` + `PairedWord` + `LowerSizeBounds` + `LowerPolygons` + `LowerAssembly`).
- `theorem_1_5 : PolyManyOneEquiv CONN.Accepted PLLETR.Accepted`
  (**Theorem 1.5**: $\mathrm{CONN} \equiv_m \mathrm{PLL\text{-}ETR}$).
-/

namespace ConnLean

/-! ## Upper Bound: `CONN ⪯ₘ PLL-ETR` (Section 2) -/

private lemma list_map_add_one_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x => f x + 1).sum = (l.map f).sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private lemma normConnBitSize_le_sized (inst : NormalizedConnInstance) :
    normConnBitSize inst ≤ Sized.bitSize inst := by
  rw [normConnBitSize_eq]
  change 1 + inst.n + ∑ i : Fin inst.n, _ ≤
    1 + inst.n + ∑ i : Fin inst.n, normalizedPolygonBitLen (inst.pieces i)
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  unfold normalizedPolygonBitLen intEdgeBitLen intTriangleBitLen gaussianIntBitLen
  rw [list_map_add_one_sum, list_map_add_one_sum]
  omega

/-- Computable polynomial-size reduction `NormalizedConnInstance → PLLETRInstance`
(Section 2, Theorem 2.12). -/
def normConn_le_plletr : PolyManyOne ConnAccepted PLLETR.Accepted where
  map := connToPLLETRPoly
  correct inst := (connToPLLETRPoly_iff inst).symm
  sizeBound := by
    rcases connToPLLETRPoly_size_bound with ⟨C, d, h⟩
    refine ⟨C, d, fun inst => ?_⟩
    calc Sized.bitSize (connToPLLETRPoly inst)
        ≤ C * (normConnBitSize inst + 1) ^ d := h inst
      _ ≤ C * (Sized.bitSize inst + 1) ^ d :=
          Nat.mul_le_mul_left C
            (Nat.pow_le_pow_left (Nat.add_le_add_right (normConnBitSize_le_sized inst) 1) d)

/-- Computable polynomial-size normalization `ConnInstance → NormalizedConnInstance`
via common-denominator scaling and ear-clipping triangulation (Lemma 2.3 + §2.1). -/
def conn_le_normConn : PolyManyOne CONN.Accepted ConnAccepted where
  map := normalizeConn
  correct inst := (normalizeConn_accepted_iff inst).symm
  sizeBound := normalizeConn_size_bound

/-- **Theorem 2.12 (Upper Bound)**: `CONN ⪯ₘ PLL-ETR` on the elementary rational
simple-polygon specification `CONN.Accepted`. -/
def conn_le_plletr : PolyManyOne CONN.Accepted PLLETR.Accepted :=
  conn_le_normConn.trans normConn_le_plletr

/-! ## Lower Bound: `PLL-ETR ⪯ₘ CONN` (Sections 4–6) -/

/-- End-to-end compilation `PLLETRInstance → PairedReturnWord` (Theorem 4.2 + Lemma 4.8). -/
def plletrToPairedWord (X : PLLETRInstance) : PairedReturnWord :=
  compileWeakRowSystem (toWeakRowSystem X)

/-- End-to-end compilation `PLLETRInstance → ConnInstance` (computable,
Theorem 4.2 + Lemma 4.8 + Sections 5–6 geometric assembly). -/
def plletrToConn (X : PLLETRInstance) : ConnInstance :=
  pairedWordToConn (plletrToPairedWord X) (pairedWord_setting (toWeakRowSystem X))

/-- **Sections 4–6 (Lower Bound)**: `PLL-ETR ⪯ₘ CONN` on the elementary rational
simple-polygon specification `CONN.Accepted` (computable). -/
def plletr_le_conn : PolyManyOne PLLETR.Accepted CONN.Accepted where
  map := plletrToConn
  correct X := by
    have h1 : PLLETR.Accepted X ↔ (plletrToPairedWord X).Accepted (plletrToPairedWord X).height :=
      ((pairedWord_accepted_iff (toWeakRowSystem X)).trans (normalForm_accepted_iff X)).symm
    have h2 : CONN.Accepted (plletrToConn X) ↔
        (plletrToPairedWord X).Accepted (plletrToPairedWord X).height :=
      pairedWordToConn_iff (plletrToPairedWord X) (pairedWord_setting (toWeakRowSystem X))
    exact h1.trans h2.symm
  sizeBound := by
    rcases plletr_to_pairedWord_poly.sizeBound with ⟨C₁, d₁, h₁⟩
    rcases pairedWordToConn_size_bound with ⟨C₂, d₂, h₂⟩
    refine ⟨C₂ * (C₁ + 1) ^ d₂, d₁ * d₂, fun X => ?_⟩
    have hW : Sized.bitSize (plletrToPairedWord X) ≤ C₁ * (Sized.bitSize X + 1) ^ d₁ := h₁ X
    have hW1 : Sized.bitSize (plletrToPairedWord X) + 1 ≤ (C₁ + 1) * (Sized.bitSize X + 1) ^ d₁ := by
      have hpow : 1 ≤ (Sized.bitSize X + 1) ^ d₁ := Nat.one_le_pow d₁ _ (Nat.succ_pos _)
      nlinarith
    calc Sized.bitSize (plletrToConn X)
        ≤ C₂ * (Sized.bitSize (plletrToPairedWord X) + 1) ^ d₂ :=
            h₂ (plletrToPairedWord X) (pairedWord_setting (toWeakRowSystem X))
      _ ≤ C₂ * ((C₁ + 1) * (Sized.bitSize X + 1) ^ d₁) ^ d₂ :=
            Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hW1 d₂)
      _ = C₂ * (C₁ + 1) ^ d₂ * (Sized.bitSize X + 1) ^ (d₁ * d₂) := by
            rw [mul_pow, ← pow_mul]; ring

/-! ## Main Theorem 1.5 (`CONN ≡ₘ PLL-ETR`) -/

/-- **Theorem 1.5 (`CONN ≡ₘ PLL-ETR`)**:
`CONN` (connecting rational simple polygons by proper rigid motions) and `PLL-ETR`
(quantifier-free existential theory over listed planar vector lengths) are
computably polynomial-size many-one equivalent. -/
def theorem_1_5 : PolyManyOneEquiv CONN.Accepted PLLETR.Accepted :=
  ⟨conn_le_plletr, plletr_le_conn⟩

/-- **Theorem 3 ("Moreover" — Frame vertex count)**:
The frame piece (index `0`) output by `plletrToConn X` has `O(P²)` vertices,
where `P = (plletrToConn X).n - 1` is the number of non-frame polygons. -/
theorem plletrToConn_frame_vertex_count (X : PLLETRInstance) :
    ((plletrToConn X).pieces ⟨0, (plletrToConn X).hn⟩).m + 3 ≤
      65 * 10 ^ 23 * ((plletrToConn X).n - 1) ^ 2 := by
  have hn : (plletrToConn X).n - 1 = 2 * (plletrToPairedWord X).n + 2 := by
    simp [plletrToConn, pairedWordToConn]
  rw [hn]
  simpa [plletrToConn, pairedWordToConn] using
    framePoly_vertex_count_le (plletrToPairedWord X) (pairedWord_setting (toWeakRowSystem X))

/-- **Theorem 3 ("Moreover" — Non-frame vertex count)**:
Every non-frame polygon (`i ≠ 0`) output by `plletrToConn X` has at most `560` vertices
(in fact at most `104`). -/
theorem plletrToConn_nonframe_vertex_count (X : PLLETRInstance)
    (i : Fin (plletrToConn X).n) (hi : i.1 ≠ 0) :
    ((plletrToConn X).pieces i).m + 3 ≤ 560 := by
  simpa [plletrToConn, pairedWordToConn, hi] using
    cardPoly_vertex_count_le_560 (plletrToPairedWord X) (pairedWord_setting (toWeakRowSystem X))
      (pieceOfFin (plletrToPairedWord X) i) (pieceOfFin_ne_frame hi)

/-- **Theorem 3 ("Moreover" — Polynomial piece count)**:
The number `P = (plletrToConn X).n - 1` of non-frame polygons is polynomial in `Sized.bitSize X`. -/
theorem plletrToConn_piece_count_poly :
    ∃ C d : ℕ, ∀ X : PLLETRInstance,
      (plletrToConn X).n - 1 ≤ C * (Sized.bitSize X + 1) ^ d := by
  rcases plletr_le_conn.sizeBound with ⟨C, d, h⟩
  refine ⟨C, d, fun X => ?_⟩
  have h1 : (plletrToConn X).n - 1 ≤ Sized.bitSize (plletrToConn X) := by
    change (plletrToConn X).n - 1 ≤ (plletrToConn X).n + ∑ i : Fin (plletrToConn X).n, _
    omega
  exact le_trans h1 (h X)

/-- **Theorem 3 ("Moreover" — Combined vertex-count & piece-count statement)**:
`plletr_le_conn` outputs one frame with `O(P²)` vertices and `P` further polygons
of at most `560` vertices each, with `P` polynomial in the input size. -/
theorem theorem_3_moreover :
    ∃ C_frame C_P d_P : ℕ, ∀ X : PLLETRInstance,
      let inst := plletr_le_conn.map X
      let P := inst.n - 1
      P ≤ C_P * (Sized.bitSize X + 1) ^ d_P ∧
      (inst.pieces ⟨0, inst.hn⟩).m + 3 ≤ C_frame * P ^ 2 ∧
      ∀ i : Fin inst.n, i.1 ≠ 0 → (inst.pieces i).m + 3 ≤ 560 := by
  rcases plletrToConn_piece_count_poly with ⟨C_P, d_P, hP⟩
  exact ⟨65 * 10 ^ 23, C_P, d_P, fun X =>
    ⟨hP X, plletrToConn_frame_vertex_count X, plletrToConn_nonframe_vertex_count X⟩⟩

/-- **Corollary 7.1 + Theorem 1.5**: `PlanarSqrtSum ⪯ₘ CONN` (computable). -/
def planarSqrtSum_le_conn : PolyManyOne PlanarSqrtSum.Accepted CONN.Accepted :=
  planarSqrtSum_le_plletr_poly.trans plletr_le_conn

/-- **Corollary 7.3 + Theorem 1.5**: `SAT ⪯ₘ CONN` (NP-hardness of `CONN`, computable). -/
def sat_le_conn : PolyManyOne CNF.Satisfiable CONN.Accepted :=
  sat_le_plletr_poly.trans plletr_le_conn

end ConnLean
