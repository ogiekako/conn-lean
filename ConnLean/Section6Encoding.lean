import ConnLean.Encoding
import ConnLean.Consequences

/-!
# Binary encodings of the problems of Section 6

Prefix-free binary encodings (`→ List Bool`) of `PlanarSqrtSum`, CNF-`SAT` and `PosSLP`
instances, used by the Turing-machine statements of Section 6 (`ConnLean/Section6TM.lean`).
All integers are written in binary.
-/

namespace ConnLean

/-- One term `coeff · √(a² + b²)`: three binary integers. -/
def encPlanarSqrtSumTerm (t : PlanarSqrtSumTerm) : List Bool :=
  encInt t.coeff ++ (encInt t.a ++ encInt t.b)

/-- Standard binary encoding of a `PlanarSqrtSumInstance`. -/
def encodePlanarSqrtSum (inst : PlanarSqrtSumInstance) : List Bool :=
  encList encPlanarSqrtSumTerm inst.terms

/-- A literal: variable index in binary, then the polarity bit. -/
def encCNFLiteral {n : ℕ} (lit : CNFLiteral n) : List Bool :=
  encNat lit.var.1 ++ encBool lit.pos

/-- Standard binary encoding of a CNF formula (number of variables in unary, so that the
encoding length bounds the number of variables). -/
def encodeCNF (φ : CNF) : List Bool :=
  encUnary φ.numVars ++ encList (encList encCNFLiteral) φ.clauses

/-- One gate of a division-free straight-line program. -/
def encSLPGate {k : ℕ} : SLPGate k → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .add i j => true :: false :: false :: (encNat i.1 ++ encNat j.1)
  | .sub i j => true :: false :: true :: (encNat i.1 ++ encNat j.1)
  | .mul i j => true :: true :: (encNat i.1 ++ encNat j.1)

/-- Standard binary encoding of a straight-line program. -/
def encodeSLP (C : SLP) : List Bool :=
  encList (fun k : Fin C.numGates => encSLPGate (C.gates k)) (List.finRange C.numGates) ++
    encNat C.output.1

end ConnLean
