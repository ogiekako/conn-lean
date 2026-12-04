# `conn-lean`: End-to-End Lean 4 Formalization of *The Complexity of Connecting Polygons*

Lean 4 (`v4.32.2`) + Mathlib (`v4.32.2`) + [`schoenflies-lean`](https://github.com/alonamaloh/schoenflies-lean) formalization of *The Complexity of Connecting Polygons*.

- **Verification status**: `lake build` succeeds with zero `sorry`, `admit`, `axiom`, or `native_decide`; all main theorems and Section 6 theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main Theorem & Minimal Trusted Code Base (Audit Scope)

The primary result of the repository is the unconditional polynomial-time many-one equivalence $\mathrm{CONN} \equiv_m \mathrm{PLL\text{-}ETR}$ (`ConnLean.theorem_1_5_tm`, together with its vertex-count and piece-count bounds `ConnLean.theorem_1_5_tm_moreover`).

To audit the statements of the main theorems, a third party only needs to read four files (no custom computation model is in the TCB; polynomial-time computability directly uses Mathlib's `Turing.TM2ComputableInPolyTime`):

1. [`ConnLean/Spec.lean`](ConnLean/Spec.lean): direct specification of `CONN`
   - `RatSimplePolygon`: simple closed polygon with rational vertex coordinates (`Schoenflies.ClosedPolygon m`)
   - `ConnInstance`: family of `n ≥ 1` instances of `RatSimplePolygon`
   - `CONN.Accepted`: existence of rigid motions `M : Fin inst.n → PlaneRigidMotion` whose placed open interiors are pairwise disjoint and whose union has connected interior `interior (⋃ i, (M i).apply '' (inst.pieces i).region)`
2. [`ConnLean/Defs.lean`](ConnLean/Defs.lean) & [`ConnLean/Encoding.lean`](ConnLean/Encoding.lean): `PLLETRInstance`, `PLLETR.Accepted`, standard prefix-free binary encodings `encodeConn` / `encodePLLETRStd` (with unary variable count `encUnary X.n`), and `PolyTimeTMReduction` / `PolyTimeTMEquiv` directly wrapping Mathlib's `Turing.TM2ComputableInPolyTime`
3. [`ConnLean/TM2Main.lean`](ConnLean/TM2Main.lean): **Polynomial-time Turing machine (`Turing.TM2ComputableInPolyTime`) main theorems**
   - `ConnLean.conn_le_plletr_tm : PolyTimeTMReduction encodeConn encodePLLETRStd CONN.Accepted PLLETR.Accepted` (upper bound)
   - `ConnLean.plletr_le_conn_tm : PolyTimeTMReduction encodePLLETRStd encodeConn PLLETR.Accepted CONN.Accepted` (lower bound)
   - `ConnLean.theorem_1_5_tm : PolyTimeTMEquiv encodeConn encodePLLETRStd CONN.Accepted PLLETR.Accepted` (main equivalence $\mathrm{CONN} \equiv_m \mathrm{PLL\text{-}ETR}$, unconditional over all instances)
   - `ConnLean.theorem_1_5_tm_moreover`: vertex-count & piece-count bounds of Theorem 3 (`plletr_le_conn_tm` outputs one frame with $O(P^2)$ vertices and $P$ non-frame polygons of at most `560` vertices each—in fact at most `104`—with $P$ polynomial in `(encodePLLETRStd X).length`)
4. [`ConnLean/Main.lean`](ConnLean/Main.lean): computable polynomial-size versions of the main theorem and consequences (zero `noncomputable`)
   - `ConnLean.conn_le_plletr : PolyManyOne CONN.Accepted PLLETR.Accepted`
   - `ConnLean.plletr_le_conn : PolyManyOne PLLETR.Accepted CONN.Accepted`
   - `ConnLean.theorem_1_5 : PolyManyOneEquiv CONN.Accepted PLLETR.Accepted`
   - `ConnLean.theorem_3_moreover` (`plletrToConn_frame_vertex_count`, `plletrToConn_nonframe_vertex_count`, `plletrToConn_piece_count_poly`)
   - `ConnLean.planarSqrtSum_le_conn : PolyManyOne PlanarSqrtSum.Accepted CONN.Accepted`
   - `ConnLean.sat_le_conn : PolyManyOne CNF.Satisfiable CONN.Accepted`

## Section 6 and Appendix E: Consequences, Variants, and Restricted Settings

Section 6 of the paper (arXiv v2) states Corollary 19 (planar square-root comparisons and `CH`), Theorem 20 (reflections and simple-polygon / hole-free unions), Theorem 21 (translations only) and Theorem 22 (convex pieces), and Appendix E adds Corollary 53 (few square classes) and Section E.3 (Lemmas 56–58 and the full proof of Theorem 20). Every statement that involves a complexity class is proved with each reduction and verifier computed by a Mathlib `Turing.TM2ComputableInPolyTime` machine, over the prefix-free encodings `encodeConn`, `encodePLLETRStd`, `encodePlanarSqrtSum`, `encodeCNF`, `encodeSLP`, `encodeThreePartitionUnary`, and is also bridged both ways (`inNPTM_iff_inNP`, `polyTimeTMReducible_iff`) to the community definitions in `LeanMillenniumPrizeProblems` ([`ConnLean/Millennium/`](ConnLean/Millennium/)).

**Identifiers.** In the v2 manuscript numbering, `theorem_1_5*` is Theorem 3 (the main theorem), `corollary_20_*` is Corollary 19, `ConnLean/Variants/*` is Theorem 20 and Appendix E.3 (Lemmas 56–58), `theorem_21_*` is Theorem 21 (translations only), `theorem_22_*` is Theorem 22 (convex pieces), and `corollary_52_*` is Appendix E Corollary 53 (few square classes).

### Corollary 19 ([`ConnLean/Section6TM.lean`](ConnLean/Section6TM.lean))

- `ConnLean.planarSqrtSum_le_conn_tm : PolyTimeTMReduction encodePlanarSqrtSum encodeConn PlanarSqrtSum.Accepted CONN.Accepted`
- `ConnLean.conn_in_np_planarSqrtSum_tm : InNPOracleTM encodeConn encodePlanarSqrtSum CONN.Accepted PlanarSqrtSum.Accepted`
- `ConnLean.conn_in_np_iff_tm : InNPTM encodeConn CONN.Accepted ↔ InNPTM encodePlanarSqrtSum PlanarSqrtSum.Accepted`
- `ConnLean.sat_le_conn_tm : PolyTimeTMReduction encodeCNF encodeConn CNF.Satisfiable CONN.Accepted` (`NP`-hardness)
- `ConnLean.in_np_planarSqrtSum_of_le_conn_tm`: any problem with a polynomial-time Turing-machine reduction to `CONN` belongs to `NP^{PlanarSqrtSum}`
- `ConnLean.planarSqrtSum_le_posSLP_tm : PolyTimeTMReduction encodePlanarSqrtSum encodeSLP PlanarSqrtSum.Accepted PosSLP.Accepted`
- `ConnLean.conn_in_np_posSLP_tm : InNPOracleTM encodeConn encodeSLP CONN.Accepted PosSLP.Accepted`
- `ConnLean.in_np_posSLP_of_le_conn_tm`: any problem with a polynomial-time Turing-machine reduction to `CONN` belongs to `NP^{PosSLP}`

### Theorem 20 and Appendix E.3: reflections and simple-polygon / hole-free unions ([`ConnLean/Variants/Spec.lean`](ConnLean/Variants/Spec.lean), [`ConnLean/Variants/Main.lean`](ConnLean/Variants/Main.lean))

- Problem specifications ([`ConnLean/Variants/Spec.lean`](ConnLean/Variants/Spec.lean)):
  - `ConnLean.PlaneIsometry`: planar rigid motions and reflections ($\mathrm{O}(2)$, orthogonal linear isometry + translation)
  - `ConnLean.CONNRefl.Accepted`: reflections allowed, connected union interior
  - `ConnLean.CONNSimple.Accepted` & `ConnLean.CONNSimpleRefl.Accepted`: union equal to `U.polyRegion` for some `U : Schoenflies.SimplePolygon` (without / with reflections)
  - `ConnLean.CONNHoleFree.Accepted` & `ConnLean.CONNHoleFreeRefl.Accepted`: connected union interior and connected complement `(⋃ i, M i '' P i)ᶜ` (without / with reflections)
- Topological characterization of Lemma 56 ([`ConnLean/Variants/ElemSegments.lean`](ConnLean/Variants/ElemSegments.lean)):
  - `ConnLean.connHoleFree_iff_connSimple : CONNHoleFree.Accepted inst ↔ CONNSimple.Accepted inst`
  - `ConnLean.connHoleFreeRefl_iff_connSimpleRefl : CONNHoleFreeRefl.Accepted inst ↔ CONNSimpleRefl.Accepted inst`
- Polynomial-time Turing-machine equivalences `PolyTimeTMEquiv` with `PLL-ETR` and `CONN` ([`ConnLean/Variants/Main.lean`](ConnLean/Variants/Main.lean)):
  - `ConnLean.connRefl_equiv_plletr_tm`, `ConnLean.connRefl_equiv_plletr_unmodified_tm` (using unmodified `plletrToConn`), `ConnLean.connSimple_equiv_plletr_tm`, `ConnLean.connSimpleRefl_equiv_plletr_tm`, `ConnLean.connHoleFree_equiv_plletr_tm`, `ConnLean.connHoleFreeRefl_equiv_plletr_tm`
  - `ConnLean.connRefl_equiv_conn_tm`, `ConnLean.connSimple_equiv_conn_tm`, `ConnLean.connSimpleRefl_equiv_conn_tm`, `ConnLean.connHoleFree_equiv_conn_tm`, `ConnLean.connHoleFreeRefl_equiv_conn_tm`
  - Computable polynomial-size equivalents `ConnLean.conn*_equiv_plletr` and `ConnLean.conn*_equiv_conn` (`PolyManyOneEquiv`), `NP^{PlanarSqrtSum}` / `NP^{PosSLP}` corollaries, and two-way `LeanMillenniumPrizeProblems` bridges `ConnLean.MillenniumBridge.*_millennium`
- Single v2 lower-bound reduction `plletrToConnV2` and sequential single-segment disk gluing ([`ConnLean/Variants/LowerMain.lean`](ConnLean/Variants/LowerMain.lean)):
  - `ConnLean.plletrToConnV2_diskGluing`: on every accepted `PLL-ETR` instance, the placed pieces can be ordered so that every prefix union is a `SimplePolygon` and each added piece meets the preceding union in a single positive-length boundary segment `segment ℝ a b` (`a ≠ b`)
  - `ConnLean.theorem_variants_tm_moreover` & `ConnLean.theorem_variants_moreover`: frame vertex count $O(P^2)$, non-frame vertex count $\le 560$, and polynomial piece count $P$

### Appendix E Corollary 53: few square classes ([`ConnLean/Section6Spec.lean`](ConnLean/Section6Spec.lean), [`ConnLean/Section6FewSquareClasses.lean`](ConnLean/Section6FewSquareClasses.lean))

- `ConnLean.edgeSquareClassSubgroup` & `ConnLean.edgeSquareClassRank`: the subgroup of `ℚˣ / (ℚˣ)²` generated by all squared boundary-edge lengths of `inst : ConnInstance` and its `𝔽₂`-rank (`hasFewSquareClasses_iff_subgroup_card`, `hasFewSquareClasses_iff_subgroup_rank`)
- `ConnLean.corollary_52_few_square_classes_in_np_tm (c : ℕ) : InNPTM encodeConn (fun inst => HasFewSquareClasses c inst ∧ CONN.Accepted inst)`
- `ConnLean.corollary_52_few_square_classes_rank_in_np_tm (c : ℕ)`: exact `edgeSquareClassRank inst ≤ c * log₂ |(encodeConn inst)|` form in `InNPTM`
- `ConnLean.corollary_52_rational_edges_in_np_tm : InNPTM encodeConn (fun inst => HasRationalEdgeLengths inst ∧ CONN.Accepted inst)` (rational edge lengths, `c = 0`)

### Theorem 21: translations only ([`ConnLean/TranslationNPTM.lean`](ConnLean/TranslationNPTM.lean), [`ConnLean/Section6Translations.lean`](ConnLean/Section6Translations.lean))

- `ConnLean.CONN.TranslationAccepted`: translations-only specification of `CONN` ([`ConnLean/Section6.lean`](ConnLean/Section6.lean))
- `ConnLean.translations_in_np_tm : InNPTM encodeConn CONN.TranslationAccepted`: membership in `NP` over polynomial-time Turing machines via a contact-tree and integer translation-polytope certificate bounded by Cramer's rule
- `ConnLean.threePartitionToConn : ThreePartitionInstance → ConnInstance`: constructs the 12-vertex frame `threePartitionFramePoly` (`Schoenflies.ClosedPolygon 9`) and `3k` rectangles `threePartitionRectPoly` (`Schoenflies.ClosedPolygon 1`) as `RatSimplePolygon` pieces
- `ConnLean.threePartitionToConn_accepted_iff : CONN.TranslationAccepted (threePartitionToConn inst) ↔ ThreePartition.Accepted inst`
- `ConnLean.threePartitionToConn_grid_bound`: every vertex of every piece of `threePartitionToConn inst` has denominator `1` (integer grid) and numerator bounded by `8B + 8k + 16` for the frame and `4kB` (or `≤ 8B + 8k + 16` under `a_i ≤ 2B`) for rectangles
- `ConnLean.threePartition_le_conn_translations_tm : PolyTimeTMReduction encodeThreePartitionUnary encodeConn ThreePartition.Accepted CONN.TranslationAccepted`: polynomial-time Turing-machine reduction from unary `3-Partition` to translations-only `CONN`

### Theorem 22: convex pieces ([`ConnLean/Section6Convex.lean`](ConnLean/Section6Convex.lean), [`ConnLean/Section6.lean`](ConnLean/Section6.lean))

- `ConnLean.theorem_22_convex_simple_polygons`: every finite nonempty family of convex `SimplePolygon`s (`Schoenflies.ClosedPolygon`) admits a permutation `σ`, proper rigid motions `M : Fin n → PlaneRigidMotion`, and a `SimplePolygon` `U` such that `U.polyRegion = ⋃ i, (M i).apply '' (P (σ i)).polyRegion`, placed interiors are pairwise disjoint, and each new piece meets the preceding union in a single positive-length boundary segment `segment ℝ a b` (`a ≠ b`)
- `ConnLean.theorem_22_convex_pieces`: general formulation for arbitrary positive-area `ConvexPolygon`s in `ℂ`

### `NP`, `NP^O`, and Equivalence with `LeanMillenniumPrizeProblems` ([`ConnLean/NPTM.lean`](ConnLean/NPTM.lean), [`ConnLean/Millennium/`](ConnLean/Millennium/))

- `InNPTM ea A` & `InNPOracleTM ea eb A O`: polynomial-time Turing-machine `NP` and positive-query `NP^O` over `Turing.TM2ComputableInPolyTime`
- `ConnLean.MillenniumBridge.inNPTM_iff_inNP` & `ConnLean.MillenniumBridge.polyTimeTMReducible_iff` ([`ConnLean/Millennium/Reverse.lean`](ConnLean/Millennium/Reverse.lean)): two-way equivalence between `InNPTM` / `PolyTimeTMReduction` and `Millennium.InNondeterministicPolynomialTime` / `Millennium.PolynomialTimeReducible` from `LeanMillenniumPrizeProblems`, applied to both the main theorem and Section 6 / Appendix E theorems in [`ConnLean/Millennium/Bridge.lean`](ConnLean/Millennium/Bridge.lean) and [`ConnLean/Millennium/Section6Bridge.lean`](ConnLean/Millennium/Section6Bridge.lean)

### External results cited from the literature

- The inclusion `PosSLP ∈ CH` (hence `NP^{PosSLP} ⊆ CH`) in Corollary 19 is the cited theorem of Allender, Bürgisser, Kjeldgaard-Pedersen and Miltersen.
- The strong `NP`-hardness of `3-Partition` itself in Theorem 21 is the cited theorem of Garey and Johnson (the polynomial-time Turing-machine reduction from unary `3-Partition` to `CONN.TranslationAccepted` and its polynomial integer-grid bounds are proved in `ConnLean/Section6Translations.lean`).

### Size-bounded forms ([`ConnLean/Section6.lean`](ConnLean/Section6.lean))

`ConnLean/Section6.lean` also states the complexity results of Section 6 with the classes `PolyManyOne` ([`ConnLean/PolyTime.lean`](ConnLean/PolyTime.lean)), `InNP` and `InNPOracle`. These classes bound only the *sizes* of reduction outputs, witnesses and oracle queries; the reduction or verifier is a computable Lean function (zero `noncomputable`) with no running-time constraint.

- `ConnLean.corollary_20_planarSqrtSum_le_conn : PolyManyOne PlanarSqrtSum.Accepted CONN.Accepted`
- `ConnLean.corollary_20_conn_in_np_planarSqrtSum : InNPOracle CONN.Accepted PlanarSqrtSum.Accepted`
- `ConnLean.corollary_20_conn_in_np_iff : InNP CONN.Accepted ↔ InNP PlanarSqrtSum.Accepted`
- `ConnLean.corollary_20_sat_le_conn : PolyManyOne CNF.Satisfiable CONN.Accepted` (`NP`-hardness)
- `ConnLean.corollary_20_planarSqrtSum_le_posSLP : PolyManyOne PlanarSqrtSum.Accepted PosSLP.Accepted`
- `ConnLean.corollary_20_conn_in_np_posSLP : InNPOracle CONN.Accepted PosSLP.Accepted`
- `ConnLean.corollary_20_not_etr_hard_unless`: any language `L` reducible to `CONN` belongs to `NP^{PosSLP}`
- `ConnLean.theorem_21_translations_in_np : InNP CONN.TranslationAccepted` (membership in `NP` via computable rational LP verification over a spanning contact tree)

## Build and Axiom Audit

```sh
lake build
```

Axiom audit:

```sh
lake env lean --stdin <<'EOF'
import ConnLean
-- Main theorem
#print axioms ConnLean.theorem_1_5_tm
#print axioms ConnLean.theorem_1_5_tm_moreover
#print axioms ConnLean.theorem_3_moreover
#print axioms ConnLean.conn_le_plletr_tm
#print axioms ConnLean.plletr_le_conn_tm
#print axioms ConnLean.theorem_1_5
#print axioms ConnLean.conn_le_plletr
#print axioms ConnLean.plletr_le_conn
#print axioms ConnLean.planarSqrtSum_le_conn
#print axioms ConnLean.sat_le_conn
-- Section 6 over polynomial-time Turing machines
#print axioms ConnLean.planarSqrtSum_le_conn_tm
#print axioms ConnLean.conn_in_np_planarSqrtSum_tm
#print axioms ConnLean.conn_in_np_iff_tm
#print axioms ConnLean.sat_le_conn_tm
#print axioms ConnLean.in_np_planarSqrtSum_of_le_conn_tm
#print axioms ConnLean.planarSqrtSum_le_posSLP_tm
#print axioms ConnLean.conn_in_np_posSLP_tm
#print axioms ConnLean.in_np_posSLP_of_le_conn_tm
#print axioms ConnLean.translations_in_np_tm
#print axioms ConnLean.threePartitionToConn_accepted_iff
#print axioms ConnLean.threePartitionToConn_grid_bound
#print axioms ConnLean.threePartition_le_conn_translations_tm
#print axioms ConnLean.theorem_22_convex_simple_polygons
#print axioms ConnLean.corollary_52_few_square_classes_in_np_tm
#print axioms ConnLean.corollary_52_few_square_classes_rank_in_np_tm
#print axioms ConnLean.corollary_52_rational_edges_in_np_tm
-- Theorem 20 & Appendix E.3: reflections and simple-polygon / hole-free unions
#print axioms ConnLean.connHoleFree_iff_connSimple
#print axioms ConnLean.connHoleFreeRefl_iff_connSimpleRefl
#print axioms ConnLean.connRefl_equiv_plletr_tm
#print axioms ConnLean.connRefl_equiv_plletr_unmodified_tm
#print axioms ConnLean.connSimple_equiv_plletr_tm
#print axioms ConnLean.connSimpleRefl_equiv_plletr_tm
#print axioms ConnLean.connHoleFree_equiv_plletr_tm
#print axioms ConnLean.connHoleFreeRefl_equiv_plletr_tm
#print axioms ConnLean.connRefl_equiv_conn_tm
#print axioms ConnLean.connSimple_equiv_conn_tm
#print axioms ConnLean.connSimpleRefl_equiv_conn_tm
#print axioms ConnLean.connHoleFree_equiv_conn_tm
#print axioms ConnLean.connHoleFreeRefl_equiv_conn_tm
#print axioms ConnLean.plletrToConnV2_diskGluing
#print axioms ConnLean.theorem_variants_tm_moreover
#print axioms ConnLean.theorem_variants_moreover
#print axioms ConnLean.connRefl_equiv_plletr
#print axioms ConnLean.connSimple_equiv_plletr
#print axioms ConnLean.connSimpleRefl_equiv_plletr
#print axioms ConnLean.connHoleFree_equiv_plletr
#print axioms ConnLean.connHoleFreeRefl_equiv_plletr
-- Equivalence & statements in LeanMillenniumPrizeProblems definitions
#print axioms ConnLean.MillenniumBridge.inNPTM_iff_inNP
#print axioms ConnLean.MillenniumBridge.polyTimeTMReducible_iff
#print axioms ConnLean.MillenniumBridge.conn_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_conn_millennium
#print axioms ConnLean.MillenniumBridge.planarSqrtSum_le_conn_millennium
#print axioms ConnLean.MillenniumBridge.sat_le_conn_millennium
#print axioms ConnLean.MillenniumBridge.planarSqrtSum_le_posSLP_millennium
#print axioms ConnLean.MillenniumBridge.translations_in_np_millennium
#print axioms ConnLean.MillenniumBridge.threePartition_le_conn_translations_millennium
#print axioms ConnLean.MillenniumBridge.few_square_classes_in_np_millennium
#print axioms ConnLean.MillenniumBridge.few_square_classes_rank_in_np_millennium
#print axioms ConnLean.MillenniumBridge.rational_edges_in_np_millennium
#print axioms ConnLean.MillenniumBridge.connRefl_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_connRefl_millennium
#print axioms ConnLean.MillenniumBridge.connSimple_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_connSimple_millennium
#print axioms ConnLean.MillenniumBridge.connSimpleRefl_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_connSimpleRefl_millennium
#print axioms ConnLean.MillenniumBridge.connHoleFree_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_connHoleFree_millennium
#print axioms ConnLean.MillenniumBridge.connHoleFreeRefl_le_plletr_millennium
#print axioms ConnLean.MillenniumBridge.plletr_le_connHoleFreeRefl_millennium
-- Section 6, size-bounded forms and geometric statements
#print axioms ConnLean.corollary_20_planarSqrtSum_le_conn
#print axioms ConnLean.corollary_20_conn_in_np_planarSqrtSum
#print axioms ConnLean.corollary_20_conn_in_np_iff
#print axioms ConnLean.corollary_20_sat_le_conn
#print axioms ConnLean.corollary_20_planarSqrtSum_le_posSLP
#print axioms ConnLean.corollary_20_conn_in_np_posSLP
#print axioms ConnLean.corollary_20_not_etr_hard_unless
#print axioms ConnLean.theorem_21_translations_in_np
#print axioms ConnLean.theorem_21_translations_three_partition
#print axioms ConnLean.threePartition_grid_bound
#print axioms ConnLean.theorem_22_convex_pieces
EOF
```

## Module Overview (82 files, 169,956 lines)

| Module | Lines | Role | Key definitions / theorems |
|---|---:|---|---|
| [`ConnLean/Spec.lean`](ConnLean/Spec.lean) | 367 | Minimal TCB (`CONN`) | `RatSimplePolygon`, `ConnInstance`, `CONN.Accepted`, `CONN.Accepted_iff_contactConnected`, `CONN.Accepted_scale` |
| [`ConnLean/Defs.lean`](ConnLean/Defs.lean) | 395 | Shared definitions | `GaussianRat`, `PlanarSqrtSum`, `PLLETR`, `BoolCircuit`, `WeakRowSystem`, `RatMotion`, `PairedReturnWord`, `PairedDataSetting` |
| [`ConnLean/PolyTime.lean`](ConnLean/PolyTime.lean) | 163 | Polynomial-size reduction framework | `Sized`, `PolyBound`, `PolyManyOne`, `PolyManyOneEquiv` |
| [`ConnLean/PolygonTopology.lean`](ConnLean/PolygonTopology.lean) | 2,104 | Contact graph, tree unions, gear frame geometry | `segment_contact_graph_iff`, tree unions, star-shaped exterior gear |
| [`ConnLean/Triangulate.lean`](ConnLean/Triangulate.lean) | 4,708 | Instance normalization and ear-clipping triangulation | `normalizeConn`, `normalizeConn_accepted_iff`, `normalizeConn_size_bound` |
| [`ConnLean/UpperBound.lean`](ConnLean/UpperBound.lean) | 4,731 | Upper-bound structural lemmas | `lemma_2_4_rotations`, `theorem_2_5_canonical_assembly`, `lemma_2_7_vertex_iff`, `corollary_2_8_sign_tests`, `ContactTree.lemma_2_9_lengths`, `lemma_2_11_rows_to_plletr` |
| [`ConnLean/UpperPoly.lean`](ConnLean/UpperPoly.lean) | 7,605 | Computable polynomial-size upper bound | Adjugate certificate $(X, \Delta)$ circuit, `connToPLLETRPoly`, `connToPLLETRPoly_iff`, `connToPLLETRPoly_size_bound` |
| [`ConnLean/ExactZero.lean`](ConnLean/ExactZero.lean) | 723 | Exact zero test without factorization | `sqrt_powerset_linearIndependent` (Besicovitch), `exactZeroTest_iff` |
| [`ConnLean/CircuitBuilder.lean`](ConnLean/CircuitBuilder.lean) | 1,283 | Verified `BoolCircuit` compiler | `mkAddVec`, `mkMulVec`, `mkSqrtVec`, `mkEqVec`, `mkLeVec` |
| [`ConnLean/NormalForm.lean`](ConnLean/NormalForm.lean) | 2,745 | Boolean-choice normal form | `toWeakRowSystem`, `normalForm_accepted_iff` |
| [`ConnLean/PairedWord.lean`](ConnLean/PairedWord.lean) | 5,997 | Compilation to Restricted Turning Walk | `pairedWord_drift_bounds`, `rational_angle_adjust_rat`, `rotation_code_circuit`, `compileWeakRowSystem`, `pairedWord_setting`, `pairedWord_accepted_iff` |
| [`ConnLean/LowerSizeBounds.lean`](ConnLean/LowerSizeBounds.lean) | 2,774 | Polynomial size bounds for lower-bound & consequences | `plletr_to_weakRow_poly`, `weakRow_to_pairedWord_poly`, `plletr_to_pairedWord_poly`, `planarSqrtSum_le_plletr_poly`, `sat_le_plletr_poly`, `signedSqrtSum_le_posSLP_poly`, `planarSqrtSum_le_posSLP_poly` |
| [`ConnLean/VPort.lean`](ConnLean/VPort.lean) | 2,581 | Local V-port prototype and sliding cone | 7-gon V-port prototype, rational support tuning, `inward_disk_property` |
| [`ConnLean/Toolkit.lean`](ConnLean/Toolkit.lean) | 913 | Tagged octagons, collars, confinement, clearances | Tagged octagons, slab certificates, component contract, radial confinement, canonical clearances |
| [`ConnLean/Forcing.lean`](ConnLean/Forcing.lean) | 2,021 | Chain, cut, terminal forcing, soundness/completeness | `Forcing.lemma_6_1_one_chain`, `lemma_6_2_cut_count`, `lemma_6_3_terminal_upright`, `lemma_6_4_soundness`, `lemma_6_4_completeness` |
| [`ConnLean/FramePoly.lean`](ConnLean/FramePoly.lean) | 4,701 | Toothed frame polygon ($O(P^2)$ vertices) | `framePoly`, `framePoly_bitSize`, `framePoly_vertex_count_le`, `frameOpenVoid_subset_outside` |
| [`ConnLean/LowerPolygons.lean`](ConnLean/LowerPolygons.lean) | 7,390 | Collar–spine–collar non-frame polygons ($\le 104 \le 560$ vertices) | `cardPoly`, `cardVertCount_le_104`, `cardPoly_vertex_count_le_560`, `pairedWordToConn`, `pairedWordToConn_size_bound` |
| [`ConnLean/LowerAssembly.lean`](ConnLean/LowerAssembly.lean) | 15,282 | Lower-bound completeness and soundness glue (incl. spine contact exclusion) | `pairedWordToConn_complete`, `pairedWordToConn_sound`, `pairedWordToConn_iff` |
| [`ConnLean/Consequences.lean`](ConnLean/Consequences.lean) | 4,600 | Complexity consequences and restricted settings | `cor_planarSqrtSum_le_PLLETR`, `lem_signed_posslp`, `thm_translations_three_partition`, `thm_convex_pieces` |
| [`ConnLean/Main.lean`](ConnLean/Main.lean) | 182 | Main theorem integration (polynomial-size + Theorem 3 bounds) | `conn_le_plletr`, `plletr_le_conn`, `theorem_1_5`, `theorem_3_moreover`, `planarSqrtSum_le_conn`, `sat_le_conn` |
| [`ConnLean/Encoding.lean`](ConnLean/Encoding.lean) | 226 | `TM2` encodings and TCB reduction types | `encodeConn`, `encodePLLETR`, `PolyTimeTMReduction`, `PolyTimeTMEquiv` |
| [`ConnLean/TM2Core.lean`](ConnLean/TM2Core.lean) | 3,520 | FP closure infrastructure on Mathlib `FinTM2` | `PolyTM`, `HasPolySplitter`, `PolyTM.comp`, `PolyTM.ite`, `PolyTM.iter` |
| [`ConnLean/TM2Std.lean`](ConnLean/TM2Std.lean) | 2,761 | `PolyTM` standard library | `Nat`/`Int`/`Rat`/`GaussianRat`/`List` operations, `natLoop_on`, `listFoldl_on` |
| [`ConnLean/TM2Triangulate.lean`](ConnLean/TM2Triangulate.lean) | 1,558 | Upper-bound `PolyTM`: normalization & triangulation | `normalizeConn_polyTM` |
| [`ConnLean/TM2RowToPLLETR.lean`](ConnLean/TM2RowToPLLETR.lean) | 1,674 | Upper-bound `PolyTM`: row system to `PLL-ETR` | `rowSystemToPLLETR_polyTM_of_bound` |
| [`ConnLean/TM2CircuitBuilder.lean`](ConnLean/TM2CircuitBuilder.lean) | 3,220 | Upper-bound `PolyTM`: verified circuit builder | `rcbAdd`, `rcbMul`, `rcbEq`, `rcbLe` in `PolyTM` |
| [`ConnLean/TM2UpperParams.lean`](ConnLean/TM2UpperParams.lean) | 1,231 | Upper-bound `PolyTM`: parameters and bounds | `buildRawParams_polyTM` |
| [`ConnLean/TM2UpperComb.lean`](ConnLean/TM2UpperComb.lean) | 849 | Upper-bound `PolyTM`: combinatorial helper circuits | `rawTriPairs_polyTM`, sign-test helpers |
| [`ConnLean/TM2UpperStages03.lean`](ConnLean/TM2UpperStages03.lean) | 2,513 | Upper-bound `PolyTM`: Stages 0–3 | `rawBuildBaseTables_polyTM`, `rawBuildTreeCheck_polyTM` |
| [`ConnLean/TM2UpperStage4A.lean`](ConnLean/TM2UpperStage4A.lean) | 1,522 | Upper-bound `PolyTM`: Stage 4A | Triangle-intersection and edge-length circuits in `PolyTM` |
| [`ConnLean/TM2UpperStage4B.lean`](ConnLean/TM2UpperStage4B.lean) | 1,746 | Upper-bound `PolyTM`: Stage 4B | `rawBuildAB_polyTM` (adjugate matrix & placement verification) |
| [`ConnLean/TM2UpperStage56.lean`](ConnLean/TM2UpperStage56.lean) | 1,713 | Upper-bound `PolyTM`: Stages 5–6 | `rawBuildInvCheck_polyTM`, `rawBuildOutputs_polyTM` |
| [`ConnLean/TM2Upper.lean`](ConnLean/TM2Upper.lean) | 531 | Upper-bound `PolyTM` integration | `connToRowSystemPoly_polyTM`, `connToPLLETRPoly_normalize_polyTM` |
| [`ConnLean/TM2NormalForm.lean`](ConnLean/TM2NormalForm.lean) | 11,162 | Lower-bound algebraic `PolyTM` | `compileWeakRowSystem_polyTM_of_bound`, RPN/polynomial/exact-zero circuits |
| [`ConnLean/TM2LowerAlg.lean`](ConnLean/TM2LowerAlg.lean) | 3,676 | Lower-bound algebraic `PolyTM` integration | `encodePLLETRStd`, `toWeakRowSystem_polyTM_std`, `plletrToPairedWord_polyTM_std` |
| [`ConnLean/TM2LowerGeom.lean`](ConnLean/TM2LowerGeom.lean) | 2,174 | Lower-bound geometric `PolyTM` (collar–spine) | `pairedWordToConn_polyTM`, `pairedWordToConnWithTermRX_polyTM` |
| [`ConnLean/TM2Main.lean`](ConnLean/TM2Main.lean) | 337 | Main theorem integration (`TM2ComputableInPolyTime` + Theorem 3 bounds) | `conn_le_plletr_tm`, `plletr_le_conn_tm`, `theorem_1_5_tm`, `theorem_1_5_tm_moreover` |
| [`ConnLean/Section6.lean`](ConnLean/Section6.lean) | 2,042 | Section 6 consequences and restricted regimes | `InNP`, `InNPOracle`, `corollary_20_*`, `CONN.TranslationAccepted`, `theorem_21_translations_in_np`, `theorem_21_translations_three_partition`, `threePartition_grid_bound`, `theorem_22_convex_pieces` |
| [`ConnLean/NPTM.lean`](ConnLean/NPTM.lean) | 157 | `NP` and positive-query `NP^O` over `TM2ComputableInPolyTime` | `InNPTM`, `InNPOracleTM`, `InNPTM.of_reduction`, `InNPOracleTM.of_reduction`, `InNPOracleTM.map_oracle` |
| [`ConnLean/NPTMClosure.lean`](ConnLean/NPTMClosure.lean) | 396 | `NP^O` with `O ∈ NP` is in `NP` | `InNPOracleTM.to_inNP` |
| [`ConnLean/Section6Encoding.lean`](ConnLean/Section6Encoding.lean) | 44 | Binary encodings for Section 6 | `encodePlanarSqrtSum`, `encodeCNF`, `encodeSLP` |
| [`ConnLean/TM2SqrtSumToPLLETR.lean`](ConnLean/TM2SqrtSumToPLLETR.lean) | 349 | `planarSqrtSumToPLLETR` in `PolyTM` | `planarSqrtSumToPLLETR_polyTM_bits` |
| [`ConnLean/TM2SatToPLLETR.lean`](ConnLean/TM2SatToPLLETR.lean) | 282 | `cnfToPLLETR` in `PolyTM` | `cnfToPLLETR_polyTM_bits` |
| [`ConnLean/TM2WeakRowNP.lean`](ConnLean/TM2WeakRowNP.lean) | 713 | Weak row systems in `NP^{PlanarSqrtSum}` by a Turing machine | `weakRowGen_polyTM`, `inNPOracleTM_of_weakRow` |
| [`ConnLean/TM2SqrtSumToPosSLP.lean`](ConnLean/TM2SqrtSumToPosSLP.lean) | 904 | `PlanarSqrtSum ⪯ₘ PosSLP` by a Turing machine | `planarSqrtSum_le_posSLP_tm` |
| [`ConnLean/Section6TM.lean`](ConnLean/Section6TM.lean) | 142 | Section 6 root-sign corollary over Turing machines | `planarSqrtSum_le_conn_tm`, `conn_in_np_planarSqrtSum_tm`, `conn_in_np_iff_tm`, `sat_le_conn_tm`, `conn_in_np_posSLP_tm` |
| [`ConnLean/TranslationCertDefs.lean`](ConnLean/TranslationCertDefs.lean) | 136 | Witness format and integer verifier for the translations-only problem | `transVerify`, `transCheckRaw`, `IntCond` |
| [`ConnLean/TM2TranslationCheck.lean`](ConnLean/TM2TranslationCheck.lean) | 453 | The verifier runs in polynomial time | `transVerify_polyTM` |
| [`ConnLean/TranslationCertSound.lean`](ConnLean/TranslationCertSound.lean) | 277 | Soundness of the verifier | `transCheckRaw_sound`, `intCond_accepted` |
| [`ConnLean/TranslationCertVertex.lean`](ConnLean/TranslationCertVertex.lean) | 314 | A polytope vertex as an integer certificate of polynomial bit-size | `transAccepted_intCert` |
| [`ConnLean/TranslationCertEncode.lean`](ConnLean/TranslationCertEncode.lean) | 409 | Bit-string witness of polynomial length | `intCert_witness` |
| [`ConnLean/TranslationNPTM.lean`](ConnLean/TranslationNPTM.lean) | 59 | Translations-only problem in `NP` over Turing machines | `translations_in_np_tm` |
| [`ConnLean/Section6Spec.lean`](ConnLean/Section6Spec.lean) | 525 | Unary `3-Partition` encoding & `ℚˣ / (ℚˣ)²` square-class subgroup rank | `encodeThreePartitionUnary`, `edgeSquareClassSubgroup`, `edgeSquareClassRank`, `hasFewSquareClasses_iff_subgroup_rank` |
| [`ConnLean/Section6Translations.lean`](ConnLean/Section6Translations.lean) | 1,877 | `3-Partition` polygon bridge, grid bounds & `TM2` reduction | `threePartitionToConn`, `threePartitionToConn_accepted_iff`, `threePartitionToConn_grid_bound`, `threePartition_le_conn_translations_tm` |
| [`ConnLean/Section6Convex.lean`](ConnLean/Section6Convex.lean) | 2,743 | Convex simple polygons connect into a simple polygon | `glue_simplePolygon_along_segment`, `SimplePolygon.toConvexPolygon`, `theorem_22_convex_simple_polygons` |
| [`ConnLean/Section6FewSquareClasses.lean`](ConnLean/Section6FewSquareClasses.lean) | 4,640 | Appendix E Corollary 52 (`Few square classes`) in `InNPTM` | `corollary_52_few_square_classes_in_np_tm`, `corollary_52_few_square_classes_rank_in_np_tm`, `corollary_52_rational_edges_in_np_tm` |
| [`ConnLean/Millennium/Defs.lean`](ConnLean/Millennium/Defs.lean) | 263 | `LeanMillenniumPrizeProblems` `NP` and reduction definitions | `FinEncoding`, `InNondeterministicPolynomialTime`, `PolynomialTimeReducible` |
| [`ConnLean/Millennium/PrefixFree.lean`](ConnLean/Millennium/PrefixFree.lean) | 265 | Prefix-freeness & injectivity of standard encodings | `PrefixFree`, `prefixFree_encodeConn`, `prefixFree_encodePLLETRStd`, `prefixFree_encodePlanarSqrtSum`, `prefixFree_encodeCNF` |
| [`ConnLean/Millennium/Expand.lean`](ConnLean/Millennium/Expand.lean) | 280 | Symbol-expansion simulation for `FinTM2` | `polyTM_precomp_expand` |
| [`ConnLean/Millennium/Bridge.lean`](ConnLean/Millennium/Bridge.lean) | 184 | Forward bridge (`InNPTM` / `PolyTimeTMReduction` ⟹ `Millennium`) | `inNP_of_inNPTM`, `polynomialTimeReducible_of_tm`, `conn_le_plletr_millennium`, `plletr_le_conn_millennium` |
| [`ConnLean/Millennium/Transduce.lean`](ConnLean/Millennium/Transduce.lean) | 352 | Finite-state transducer simulation for `FinTM2` | `polyTM_precomp_transduce` |
| [`ConnLean/Millennium/Reverse.lean`](ConnLean/Millennium/Reverse.lean) | 242 | Reverse bridge & two-way equivalence (`Millennium` ⟺ `InNPTM`) | `inNPTM_iff_inNP`, `polyTimeTMReducible_iff` |
| [`ConnLean/Millennium/Section6Bridge.lean`](ConnLean/Millennium/Section6Bridge.lean) | 159 | `Millennium` statements for Theorem 21 & Corollary 53 | `threePartition_le_conn_translations_millennium`, `planarSqrtSum_le_posSLP_millennium`, `few_square_classes_in_np_millennium` |
| [`ConnLean/Variants/Spec.lean`](ConnLean/Variants/Spec.lean) | 931 | TCB specifications of reflection & hole-free/simple variants | `PlaneIsometry`, `CONNRefl`, `CONNSimple`, `CONNSimpleRefl`, `CONNHoleFree`, `CONNHoleFreeRefl` |
| [`ConnLean/Variants/ElemSegments.lean`](ConnLean/Variants/ElemSegments.lean) | 2,476 | Elementary boundary segments & Jordan-curve hole-free characterization (Lemma 56) | `connHoleFree_iff_connSimple`, `connHoleFreeRefl_iff_connSimpleRefl` |
| [`ConnLean/Variants/VariantUpperCert.lean`](ConnLean/Variants/VariantUpperCert.lean) | 4,304 | Refined cell polytope $Q_{\mathrm{cell}}$, Cramer vertex & exposed-cycle certificate | `VariantCellCert`, `variantNormAccepted_iff_cert` |
| [`ConnLean/Variants/VariantUpperFormula.lean`](ConnLean/Variants/VariantUpperFormula.lean) | 11,648 | Direct `PLLETRInstance` upper-bound compiler (Lemma 57) | `variantNormToPLLETR`, `variantToPLLETR`, `variantToPLLETR_accepted_iff`, `variantToPLLETR_size_bound` |
| [`ConnLean/Variants/VariantUpperTM2Base.lean`](ConnLean/Variants/VariantUpperTM2Base.lean) | 2,606 | Raw parameters & polynomial-time `TM2` primitives for `variantNormToPLLETR` | `RawVFParams`, `buildRawVFParams_polyTM` |
| [`ConnLean/Variants/VariantUpperTM2FormA.lean`](ConnLean/Variants/VariantUpperTM2FormA.lean) | 1,074 | `PolyTM` builders for Boolean, reflection, tree, orientation & matrix rows | `rawReflFs_polyTM`, `rawTreeFs_polyTM`, `rawMatrixRowsFs_polyTM` |
| [`ConnLean/Variants/VariantUpperTM2FormB.lean`](ConnLean/Variants/VariantUpperTM2FormB.lean) | 1,613 | `PolyTM` builders for Cramer linear forms, inequalities & simple-cycle check | `rawCertLinearFs_polyTM`, `rawIneqFs_polyTM`, `rawCycleFs_polyTM` |
| [`ConnLean/Variants/VariantUpperTM2Align.lean`](ConnLean/Variants/VariantUpperTM2Align.lean) | 1,269 | Encoding alignment for raw parameters, slots, and polytope rows | `rawParamsOf`, `encodeNormalizedConn_eq_vfRaw` |
| [`ConnLean/Variants/VariantUpperTM2AlignA.lean`](ConnLean/Variants/VariantUpperTM2AlignA.lean) | 835 | Encoding alignment for formula families A and listed edge vectors | `enc_variantNormPairs_eq_raw`, `enc_matrixRowsFs_eq_raw` |
| [`ConnLean/Variants/VariantUpperTM2AlignB.lean`](ConnLean/Variants/VariantUpperTM2AlignB.lean) | 715 | Encoding alignment for formula families B and exposed-cycle check | `enc_certLinearFs_eq_raw`, `enc_ineqFs_eq_raw`, `enc_cycleFs_eq_raw` |
| [`ConnLean/Variants/VariantUpperTM2.lean`](ConnLean/Variants/VariantUpperTM2.lean) | 147 | End-to-end `PolyTM` upper bound for all variants | `variantNormToPLLETR_polyTM_std`, `variantToPLLETR_polyTM_std` |
| [`ConnLean/Variants/StrictPLLETR.lean`](ConnLean/Variants/StrictPLLETR.lean) | 2,704 | Exact-zero indicator row strictification $G_E(w)=(2t_E-1)E(w)+Z_E(w)$ | `strictifyPLLETR`, `strictifyPLLETR_polyTM_std`, `compileStrictPLLETR_strict_marks` |
| [`ConnLean/Variants/TerminalEta.lean`](ConnLean/Variants/TerminalEta.lean) | 443 | Denominator-cleared Gaussian bound $U$ and $\eta=1/(10^7 U)$ upright forcing | `wordGaussianBound`, `termEta`, `terminal_upright_of_eta` |
| [`ConnLean/Variants/LowerInstance.lean`](ConnLean/Variants/LowerInstance.lean) | 388 | $\eta$-inset geometric compiler `pairedWordToConnEta` and `PolyTM` machine | `pairedWordToConnEta`, `pairedWordToConnEta_polyTM` |
| [`ConnLean/Variants/ReflLower.lean`](ConnLean/Variants/ReflLower.lean) | 3,777 | Positive-tag & wide-spine reflection exclusion (Lemma 58) | `pairedWordToConn_refl_sound`, `pairedWordToConnEta_refl_sound` |
| [`ConnLean/Variants/HoleFreeLower.lean`](ConnLean/Variants/HoleFreeLower.lean) | 4,319 | Lower-facet joint slide & sequential single-segment disk gluing | `pairedWordToConnEta_diskGluing_complete`, `pairedWordToConnEta_simple_complete` |
| [`ConnLean/Variants/LowerMain.lean`](ConnLean/Variants/LowerMain.lean) | 293 | Lower-bound integration for all variants (`plletrToConn` & `plletrToConnV2`) | `plletr_le_conn*_tm`, `plletrToConnV2_diskGluing`, `theorem_variants_tm_moreover` |
| [`ConnLean/Variants/Main.lean`](ConnLean/Variants/Main.lean) | 516 | Theorem 20 integration (`PolyManyOneEquiv`, `PolyTimeTMEquiv`, `MillenniumBridge`) | `conn*_equiv_plletr_tm`, `conn*_equiv_conn_tm`, `conn*_in_np_posSLP_tm` |
| [`ConnLean.lean`](ConnLean.lean) | 13 | Root module | Imports `Main`, `TM2Main`, `Section6*`, `TranslationNPTM`, `Millennium/*`, and `Variants/Main` |
