import Mathlib.Computability.TuringMachine.Computable
import ConnLean.Spec
import ConnLean.UpperBound

/-!
# Standard Prefix-Free Binary Encodings & Mathlib `TM2ComputableInPolyTime` Reductions

This file defines:
1. Canonical, self-delimiting (prefix-free) binary encodings `→ List Bool` for `ConnInstance`,
   `PLLETRInstance`, and intermediate data structures (`NormalizedConnInstance`, `WeakRowSystem`,
   `LengthProductRowSystem`, `PairedReturnWord`).
2. `PolyTimeTMReduction` and `PolyTimeTMEquiv` stated directly in terms of Mathlib's
   `Turing.TM2ComputableInPolyTime` — zero custom computation model in the trusted code base.
-/

namespace ConnLean

/-! ## Prefix-Free Binary Encoding Primitives -/

/-- Least-significant-bit-first binary digits of `n` (`[]` for `0`). -/
def natBitsLSB : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natBitsLSB ((n + 1) / 2)
termination_by n => n

/-- Prefix-free binary encoding of `ℕ`: each bit `b` is tagged `[true, b]`, terminated by `[false]`. -/
def encNat (n : ℕ) : List Bool :=
  (natBitsLSB n).flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free encoding of `Bool` (1 bit). -/
def encBool (b : Bool) : List Bool := [b]

/-- Prefix-free encoding of `ℤ`: sign bit (`true` iff `< 0`) followed by `encNat z.natAbs`. -/
def encInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encNat z.natAbs

/-- Prefix-free encoding of `ℚ`: `encInt q.num ++ encNat q.den`. -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Prefix-free encoding of `Option α`: `[false]` for `none`, `true :: encA a` for `some a`. -/
def encOption {α : Type*} (encA : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: encA a

/-- Prefix-free encoding of `List α`: each element prefixed by `true`, terminated by `[false]`. -/
def encList {α : Type*} (encA : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: t => true :: (encA a ++ encList encA t)

/-- Prefix-free encoding of `Fin n → α` as its length-`n` list. -/
def encFinFun {n : ℕ} {α : Type*} (encA : α → List Bool) (f : Fin n → α) : List Bool :=
  encList encA (List.ofFn f)

/-- Prefix-free encoding of `GaussianRat`. -/
def encGaussianRat (g : GaussianRat) : List Bool :=
  encRat g.re ++ encRat g.im

/-- Prefix-free encoding of `GaussianInt`. -/
def encGaussianInt (g : GaussianInt) : List Bool :=
  encInt g.re ++ encInt g.im

/-- Prefix-free encoding of `IntVec2`. -/
def encIntVec2 (u : IntVec2) : List Bool :=
  encInt u.a ++ encInt u.b

/-! ## Binary Encoding of `PLLETRInstance` -/

/-- Prefix-free unary encoding of `ℕ` (`k` copies of `true` followed by `false`). -/
def encUnary (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

def encSparseMonomial {n : ℕ} (mon : SparseMonomial n) : List Bool :=
  encInt mon.coeff ++ encFinFun encUnary mon.exps

def encSparsePoly {n : ℕ} (p : SparsePoly n) : List Bool :=
  encList encSparseMonomial p

def encQFAtom {n : ℕ} : QFAtom n → List Bool
  | .eqZero f => false :: encSparsePoly f
  | .geZero f => true :: encSparsePoly f

def encQFFormula {n : ℕ} : QFFormula n → List Bool
  | .atom a => false :: false :: encQFAtom a
  | .const b => false :: true :: [b]
  | .not ψ => true :: false :: false :: encQFFormula ψ
  | .and ψ₁ ψ₂ => true :: false :: true :: (encQFFormula ψ₁ ++ encQFFormula ψ₂)
  | .or ψ₁ ψ₂ => true :: true :: (encQFFormula ψ₁ ++ encQFFormula ψ₂)

/-- Standard prefix-free binary encoding of a `PLLETRInstance`. -/
def encodePLLETR (X : PLLETRInstance) : List Bool :=
  encNat X.m ++ encFinFun encIntVec2 X.pairs ++ encNat X.n ++ encQFFormula X.formula

/-! ## Binary Encoding of `ConnInstance` -/

/-- Standard prefix-free binary encoding of a `RatSimplePolygon`. -/
def encRatSimplePolygon (P : RatSimplePolygon) : List Bool :=
  encNat P.m ++
  encList (fun i : Fin (P.m + 3) =>
    let v := P.verts (i.1 : ZMod (P.m + 3))
    encRat v.1 ++ encRat v.2) (List.finRange (P.m + 3))

/-- Standard prefix-free binary encoding of a `ConnInstance`. -/
def encodeConn (inst : ConnInstance) : List Bool :=
  encNat inst.n ++ encFinFun encRatSimplePolygon inst.pieces

/-! ## Binary Encodings of Intermediate Problem Types -/

def encIntEdge (e : IntEdge) : List Bool :=
  encGaussianInt e.a ++ encGaussianInt e.b

def encIntTriangle (Δ : IntTriangle) : List Bool :=
  encGaussianInt (Δ.v 0) ++ encGaussianInt (Δ.v 1) ++ encGaussianInt (Δ.v 2)

def encNormalizedPolygon (P : NormalizedPolygon) : List Bool :=
  encList encIntEdge P.edges ++ encList encIntTriangle P.triangles

def encodeNormalizedConn (inst : NormalizedConnInstance) : List Bool :=
  encNat inst.n ++ encFinFun encNormalizedPolygon inst.pieces

def encGate {numInputs k : ℕ} : Gate numInputs k → List Bool
  | .const b => false :: [b]
  | .not src => true :: false :: encNat src.1
  | .and s₁ s₂ => true :: true :: (encNat s₁.1 ++ encNat s₂.1)

def encBoolCircuit (C : BoolCircuit) : List Bool :=
  encNat C.numInputs ++ encNat C.numGates ++
  encList (fun k : Fin C.numGates => encGate (C.gates k)) (List.finRange C.numGates)

def encRowTermSpec {numWires m W : ℕ} (t : RowTermSpec numWires m W) : List Bool :=
  encFinFun (fun i => encNat i.1) t.coeffWires ++
  encFinFun (fun i => encNat i.1) t.alphaWires

def encodeWeakRowSystem (S : WeakRowSystem) : List Bool :=
  encNat S.m ++ encFinFun encIntVec2 S.vecs ++ encBoolCircuit S.circuit ++
  encNat S.accWire.1 ++ encNat S.coeffWidth ++ encNat S.k ++
  encFinFun (encList encRowTermSpec) S.rowTerms

def encodeLengthProductRowSystem (S : LengthProductRowSystem) : List Bool :=
  encNat S.m ++ encFinFun encIntVec2 S.vecs ++ encBoolCircuit S.circuit ++
  encNat S.accWire.1 ++ encNat S.coeffWidth ++ encNat S.k ++
  encFinFun (encList encRowTermSpec) S.rowTerms ++
  encOption (encList encRowTermSpec) S.strictRow

def encRatMotion (m : RatMotion) : List Bool :=
  encGaussianRat m.v ++ encGaussianRat m.d

def encodePairedReturnWord (W : PairedReturnWord) : List Bool :=
  encNat W.n ++
  encFinFun (fun i => encRatMotion (W.fwd i false) ++ encRatMotion (W.fwd i true)) (fun i => i) ++
  encGaussianRat W.tau0 ++
  encFinFun encGaussianRat W.tau ++
  encFinFun (fun i => encBool (decide (i ∈ W.marked))) (fun i => i)

/-! ## Polynomial-Time Turing-Machine Many-One Reductions (Mathlib `TM2ComputableInPolyTime`) -/

/-- A polynomial-time many-one (Karp) reduction verified directly on Mathlib's
`Turing.TM2ComputableInPolyTime`. -/
structure PolyTimeTMReduction {α β : Type}
    (ea : α → List Bool) (eb : β → List Bool)
    (A : α → Prop) (B : β → Prop) where
  map : α → β
  correct : ∀ x, A x ↔ B (map x)
  polyTime : Turing.TM2ComputableInPolyTime ea eb map

/-- Polynomial-time Turing-machine many-one equivalence (`A ≡ₘ B`). -/
structure PolyTimeTMEquiv {α β : Type}
    (ea : α → List Bool) (eb : β → List Bool)
    (A : α → Prop) (B : β → Prop) where
  toFwd : PolyTimeTMReduction ea eb A B
  toBwd : PolyTimeTMReduction eb ea B A

/-! ## Length Bounds Relating `encNat` / `encodeConn` / `encodePLLETR` to `Sized.bitSize` -/

lemma natBitsLSB_length_le (n : ℕ) : (natBitsLSB n).length ≤ natBitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natBitsLSB, natBitLen]
    | succ m =>
      rw [natBitsLSB, List.length_cons]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hrec := ih ((m + 1) / 2) hdiv
      by_cases h1 : m + 1 = 1
      · rw [h1]; simp [natBitsLSB, natBitLen]
      · have h2 : 2 ≤ m + 1 := by omega
        have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
          have := Nat.log_div_base 2 (m + 1)
          have hpos : 1 ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
          omega
        unfold natBitLen at hrec ⊢
        omega

lemma encNat_length_le (n : ℕ) : (encNat n).length ≤ 2 * natBitLen n + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  have := natBitsLSB_length_le n
  omega

lemma encNat_length_ge_one (n : ℕ) : 1 ≤ (encNat n).length := by
  unfold encNat; simp

lemma natBitLen_le_encNat_length (n : ℕ) : natBitLen n ≤ (encNat n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natBitLen, encNat, natBitsLSB]
    | succ m =>
      unfold encNat
      rw [natBitsLSB, List.flatMap_cons, List.cons_append, List.singleton_append,
        List.cons_append, List.cons_append, List.length_cons, List.length_cons]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hrec := ih ((m + 1) / 2) hdiv
      unfold encNat at hrec
      by_cases h1 : m + 1 = 1
      · rw [h1]; simp [natBitLen, natBitsLSB]
      · have h2 : 2 ≤ m + 1 := by omega
        have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
          have := Nat.log_div_base 2 (m + 1)
          have hpos : 1 ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
          omega
        unfold natBitLen at hrec ⊢
        omega

end ConnLean
