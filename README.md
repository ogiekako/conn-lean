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

## Section 6: Consequences and Restricted Settings

Section 6 of the paper states Corollary 19 (planar square-root comparisons and `CH`), Theorem 20 (translations only) and Theorem 21 (convex pieces). Every statement there that involves a complexity class is proved with each reduction and verifier computed by a Mathlib `Turing.TM2ComputableInPolyTime` machine, over the binary encodings `encodeConn`, `encodePlanarSqrtSum`, `encodeCNF`, `encodeSLP`.

**Identifiers.** The numbers in the Lean names are not the paper's numbers: `theorem_1_5*` is Theorem 3 (the main theorem), `corollary_20_*` is Corollary 19, `theorem_21_*` is Theorem 20, and `theorem_22_*` is Theorem 21.

### Corollary 19 ([`ConnLean/Section6TM.lean`](ConnLean/Section6TM.lean))

- `ConnLean.planarSqrtSum_le_conn_tm : PolyTimeTMReduction encodePlanarSqrtSum encodeConn PlanarSqrtSum.Accepted CONN.Accepted`
- `ConnLean.conn_in_np_planarSqrtSum_tm : InNPOracleTM encodeConn encodePlanarSqrtSum CONN.Accepted PlanarSqrtSum.Accepted`
- `ConnLean.conn_in_np_iff_tm : InNPTM encodeConn CONN.Accepted ↔ InNPTM encodePlanarSqrtSum PlanarSqrtSum.Accepted`
- `ConnLean.sat_le_conn_tm : PolyTimeTMReduction encodeCNF encodeConn CNF.Satisfiable CONN.Accepted` (`NP`-hardness)
- `ConnLean.in_np_planarSqrtSum_of_le_conn_tm`: any problem with a polynomial-time Turing-machine reduction to `CONN` belongs to `NP^{PlanarSqrtSum}`
- `ConnLean.planarSqrtSum_le_posSLP_tm : PolyTimeTMReduction encodePlanarSqrtSum encodeSLP PlanarSqrtSum.Accepted PosSLP.Accepted`
- `ConnLean.conn_in_np_posSLP_tm : InNPOracleTM encodeConn encodeSLP CONN.Accepted PosSLP.Accepted`
- `ConnLean.in_np_posSLP_of_le_conn_tm`: any problem with a polynomial-time Turing-machine reduction to `CONN` belongs to `NP^{PosSLP}`

### Theorem 20: translations only

- `ConnLean.CONN.TranslationAccepted`: translations-only specification of `CONN` ([`ConnLean/Section6.lean`](ConnLean/Section6.lean))
- `ConnLean.translations_in_np_tm : InNPTM encodeConn CONN.TranslationAccepted` ([`ConnLean/TranslationNPTM.lean`](ConnLean/TranslationNPTM.lean)): the translations-only problem is in `NP`. The witness lists a spanning contact tree, a separating side for each pair of triangles, and a rational point of the translation polytope (integer numerators with a common denominator); the verifier `transVerify` checks the defining inequalities, multiplied by the denominator, in integer arithmetic. Completeness uses a vertex of the polytope, whose numerators and denominator are bounded by Cramer's rule.
- `ConnLean.theorem_21_translations_three_partition`: exact equivalence between `3-Partition` and translations-only connected assembly of the 12-vertex frame `P₀` and rectangles `P₁, ..., P_{3k}`
- `ConnLean.threePartition_grid_bound`: explicit integer grid bounds polynomial in `k + B` (and `≤ 8B + 8k + 16` under `a_i ≤ 2B`)

### Theorem 21: convex pieces

- `ConnLean.theorem_22_convex_pieces`: every finite nonempty family of positive-area convex polygons admits translations and proper rotations with pairwise disjoint interiors whose union has connected interior, with each new piece meeting the preceding union in a single positive-length boundary segment

### `NP` and `NP^O` over Turing machines ([`ConnLean/NPTM.lean`](ConnLean/NPTM.lean))

- `InNPTM ea A`: there is a verifier `verify : α × List Bool → Bool`, computed by a polynomial-time Turing machine on the encoded pair (instance, witness), that is sound for every bit-string witness and complete with witnesses of length polynomial in `|ea x|`.
- `InNPOracleTM ea eb A O` (positive-query `NP^O`): a polynomial-time Turing machine maps (instance, witness) to a rejection or to a list of oracle queries, and accepts iff all queries lie in `O`; soundness holds for every witness and completeness with polynomially short witnesses. Membership in this class implies membership in `NP^O` in the usual sense.

### What is not formalized

- The inclusion `NP^{PosSLP} ⊆ CH` of Corollary 19 is the cited result of Allender, Bürgisser, Kjeldgaard-Pedersen and Miltersen.
- For the hardness half of Theorem 20, Lean proves that the explicit instance built from a `3-Partition` instance is a yes-instance exactly when the `3-Partition` instance is, and that its integer coordinates are bounded by a polynomial in `k + B`. The strong `NP`-hardness of `3-Partition` is the cited result of Garey and Johnson, and the instance is not routed through a Turing machine.
- Theorem 21 is stated as: pairwise disjoint interiors, connected interior of the union, and each new piece meeting the preceding union in exactly one segment of positive length. The paper's wording that the union is a simple polygon is not a separate Lean statement.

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

## Module Overview (53 files, 118,151 lines)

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
| [`ConnLean/TM2LowerGeom.lean`](ConnLean/TM2LowerGeom.lean) | 1,965 | Lower-bound geometric `PolyTM` (collar–spine) | `pairedWordToConn_polyTM` |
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
| [`ConnLean.lean`](ConnLean.lean) | 5 | Root module | `import ConnLean.Main`, `import ConnLean.TM2Main`, `import ConnLean.Section6`, `import ConnLean.Section6TM`, `import ConnLean.TranslationNPTM` |
