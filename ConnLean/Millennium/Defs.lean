/-
Copyright (c) the LeanMillenniumPrizeProblems contributors.
Released under the Apache License, Version 2.0.

The definitions below are copied verbatim from
https://github.com/lean-dojo/LeanMillenniumPrizeProblems
file `Problems/PVersusNP/Millennium.lean`, commit 1fdee4bc9524f75507eadf5998934c960d35310d
(git blob 10e5b9c66abd149bf11ea7bcf1b1233269859c71): lines 60-197, 209-227 and 261-300.
The omitted lines 198-208 and 228-260 define `ManyOneReducible`, `ComputableCheckingRelation`,
`ComputablyEnumerable` and `ComputablyEnumerableComplete`, which are not used here.
Only this header, the imports, the omissions and the section `MathlibV431` below differ from the
source.

The source is built against Mathlib `v4.31.0` (rev fabf563a7c95a166b8d7b6efca11c8b4dc9d911f), in
which `Computability.FinEncoding` bundles its alphabet `Γ`.  Mathlib `v4.32.2`, used here, replaced
it by `Encoding α Γ` with an explicit alphabet.  The section `MathlibV431` therefore restores, in the
namespace `Millennium`, the three declarations of that Mathlib file that the source uses
(`Encoding`, `FinEncoding`, `finEncodingBoolBool`), copied verbatim from
`Mathlib/Computability/Encoding.lean` at rev fabf563 (Copyright (c) 2020 Pim Spelier,
Daan van Gent; Apache 2.0).  The machine model `Turing.FinTM2`, `Turing.TM2ComputableAux` and
`Turing.TM2ComputableInPolyTime` is textually identical in the two Mathlib versions.
-/
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding

namespace Millennium

/-! ### Section `MathlibV431`: the bundled encodings of Mathlib v4.31.0 -/

section MathlibV431

universe u v

structure Encoding (α : Type u) where
  /-- The alphabet of the encoding -/
  Γ : Type v
  /-- The encoding function -/
  encode : α → List Γ
  /-- The decoding function -/
  decode : List Γ → Option α
  /-- Decoding and encoding are inverses of each other. -/
  decode_encode : ∀ x, decode (encode x) = some x

attribute [simp] Encoding.decode_encode

structure FinEncoding (α : Type u) extends Encoding.{u, 0} α where
  /-- The alphabet of the encoding is finite -/
  ΓFin : Fintype Γ

instance Γ.fintype {α : Type u} (e : FinEncoding α) : Fintype e.toEncoding.Γ :=
  e.ΓFin

open Computability in
/-- A `FinEncoding` of `Bool` in `Bool`. -/
def finEncodingBoolBool : FinEncoding Bool where
  Γ := Bool
  encode := encodeBool
  decode x := some (decodeBool x)
  decode_encode x := congr_arg _ (decode_encodeBool x)
  ΓFin := Bool.fintype

end MathlibV431


open _root_.Turing
open Computability

/--
  A language (decision problem) is a predicate on strings.
  We treat this as a predicate on some input type `α`, together with a choice
  of finite encoding `ea : FinEncoding α` that plays the role of the input alphabet.

  In computational complexity theory, decision problems are typically
  formulated as languages - sets of strings that satisfy a certain property.

  Examples:
  - SAT: The set of all satisfiable Boolean formulas
  - PRIME: The set of all prime numbers (encoded as strings)
  - HAMPATH: The set of all graphs containing a Hamiltonian path
-/
def Language (α : Type) := α → Prop

/--
  The class P consists of languages decidable in polynomial time
  by a deterministic Turing machine.

  A language is in P if there exists a polynomial-time algorithm
  that can determine whether a given input belongs to the language.

  Examples in P:
  - Checking if a number is prime (AKS algorithm)
  - Finding shortest paths in a graph (Dijkstra's algorithm)
  - Linear programming
  - 2-SAT (2-variable per clause satisfiability)
-/
def InPolynomialTime {α : Type} (ea : FinEncoding α) (L : Language α) : Prop :=
  ∃ (f : α → Bool) (_comp : TM2ComputableInPolyTime ea.encode finEncodingBoolBool.encode f),
    ∀ a, L a ↔ f a = true

/-! ## Pair encodings with an explicit separator -/

/-- Alphabet for Cook-style pair strings: left symbols, one separator, and right symbols. -/
@[reducible] private def pair_symbol {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β) : Type :=
  Sum ea.Γ (Option eb.Γ)

/-- Parse the right side of a `w#y` encoding, accepting only right-tagged symbols. -/
private def parse_pair_right {α β : Type} {ea : FinEncoding α} {eb : FinEncoding β} :
    List (pair_symbol ea eb) → Option (List eb.Γ)
  | [] => some []
  | Sum.inr (some b) :: rest =>
      match parse_pair_right rest with
      | some bs => some (b :: bs)
      | none => none
  | _ => none

/-- Parse a full canonical pair string into its left and right symbol blocks. -/
private def parse_pair {α β : Type} {ea : FinEncoding α} {eb : FinEncoding β} :
    List (pair_symbol ea eb) → Option (List ea.Γ × List eb.Γ)
  | [] => none
  | Sum.inl a :: rest =>
      match parse_pair rest with
      | some (as, bs) => some (a :: as, bs)
      | none => none
  | Sum.inr none :: rest =>
      match parse_pair_right rest with
      | some bs => some ([], bs)
      | none => none
  | Sum.inr (some _) :: _ => none

/-- Parsing an encoded right block returns the original right-symbol list. -/
private theorem parse_pair_right_encode {α β : Type} {ea : FinEncoding α} {eb : FinEncoding β}
    (l : List eb.Γ) :
    parse_pair_right (ea := ea) (eb := eb) (l.map (fun b => Sum.inr (some b))) = some l := by
  induction l with
  | nil => simp [parse_pair_right]
  | cons b t ih => simp [parse_pair_right, ih]

/-- Parsing a canonical `left#right` symbol list returns both component symbol lists. -/
private theorem parse_pair_encode {α β : Type} {ea : FinEncoding α} {eb : FinEncoding β}
    (l : List ea.Γ) (r : List eb.Γ) :
    parse_pair (ea := ea) (eb := eb)
      (l.map Sum.inl ++ Sum.inr none :: r.map (fun b => Sum.inr (some b))) = some (l, r) := by
  induction l with
  | nil => simp [parse_pair, parse_pair_right_encode]
  | cons a t ih => simp [parse_pair, ih]

/--
  Create an encoding for pairs based on individual encodings.

  This allows us to encode pairs of objects (α × β) using
  the encodings for individual types α and β.

  The approach:
  1. Combine alphabets using a left alphabet, a distinguished separator, and a right alphabet
  2. Encode pairs in Cook's `w#y` form: left-coded input, separator, right-coded certificate
  3. Decode by parsing exactly a left block, one separator, and a right block, then using the
     original decoders

  This encoding is crucial for defining verification in NP problems
  where we need to handle both the input and its certificate.
-/
def pair_encoding {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β) : FinEncoding (α × β) :=
  { Γ := pair_symbol ea eb,

    encode := λ p =>
      (ea.encode p.1).map Sum.inl ++
        Sum.inr none :: (eb.encode p.2).map (fun b => Sum.inr (some b)),

    decode := λ l =>
      match parse_pair l with
      | some (a_list, b_list) =>
        match ea.decode a_list, eb.decode b_list with
        | some a, some b => some (a, b)
        | _, _ => none
      | none => none

    decode_encode := by
      rintro ⟨a, b⟩
      simp [parse_pair_encode, ea.decode_encode, eb.decode_encode]
    ΓFin := inferInstance
  }

/-- Canonical pair encodings have the Cook form `w#y`. -/
theorem pair_encoding.encode_eq {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (p : α × β) :
    (pair_encoding ea eb).encode p =
      (ea.encode p.1).map Sum.inl ++
        Sum.inr none :: (eb.encode p.2).map (fun b => Sum.inr (some b)) :=
  rfl

/-- Length of the canonical `w#y` encoding. -/
theorem pair_encoding.length_eq {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (p : α × β) :
    ((pair_encoding ea eb).encode p).length =
      (ea.encode p.1).length + 1 + (eb.encode p.2).length := by
  change (((ea.encode p.1).map (Sum.inl : ea.Γ → pair_symbol ea eb)) ++
      (Sum.inr none :: (eb.encode p.2).map (fun b => Sum.inr (some b)))).length =
    (ea.encode p.1).length + 1 + (eb.encode p.2).length
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

/--
Trivial “string” encoding for `List alphabet` when `alphabet` is finite.

This is the identity encoding (`encode = id`, `decode = some`).  It is used both for the input
strings `Σ*` of the Clay statement and for the certificate strings `Γ₁*` in the definitions of
`NP` and of computably enumerable languages: certificates are *all* finite strings over a finite
alphabet, exactly as in Cook's write-up, and not elements of an arbitrary encoded type.
-/
def fin_encoding_string (alphabet : Type) [Fintype alphabet] : FinEncoding (List alphabet) :=
  { Γ := alphabet
    encode := id
    decode := fun l => some l
    decode_encode := by intro l; rfl
    ΓFin := inferInstance }

@[simp] theorem fin_encoding_string_encode (alphabet : Type) [Fintype alphabet]
    (w : List alphabet) : (fin_encoding_string alphabet).encode w = w :=
  rfl

/--
A checking relation `R` is *polynomial-time* if the associated language
`L_R = { w#y | R(w, y) }` is in `P` (Cook's Clay problem description).

We model the separator `#` using `pair_encoding`: canonical strings are represented by the
left-tagged encoding of `w`, followed by a distinguished separator symbol, followed by the
right-tagged encoding of `y`.
-/
def PolynomialTimeCheckingRelation {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (R : α → β → Prop) : Prop :=
  InPolynomialTime (pair_encoding ea eb) (fun p => R p.1 p.2)

/--
`NP` (Cook): A language `L` is in `NP` if there exist a finite certificate alphabet `Γ₁`, an
exponent `k ∈ ℕ`, and a polynomial-time checking relation `R ⊆ α × Γ₁*` such that for all inputs
`w`,

`w ∈ L ↔ ∃ y ∈ Γ₁* (|y| ≤ |w|^k ∧ R(w, y))`.

Here `|w|` is the length of `ea.encode w` and `|y|` is the length of the certificate string `y`.
Certificates are all finite strings over `Γ₁` with the identity encoding `fin_encoding_string Γ₁`,
so `L_R = { w#y | R(w, y) } ∈ P` is required over *all* certificate strings, as in Cook's
definition.  (An earlier version quantified over an arbitrary encoded certificate type `β`; that
let the type `β` itself encode membership in `L` and put every language into `NP`.)
-/
def InNondeterministicPolynomialTime {α : Type} (ea : FinEncoding α) (L : Language α) : Prop :=
  ∃ (Γ₁ : Type) (_ : Fintype Γ₁) (R : α → List Γ₁ → Prop) (k : ℕ),
    PolynomialTimeCheckingRelation ea (fin_encoding_string Γ₁) R ∧
      ∀ a, L a ↔ ∃ y : List Γ₁, y.length ≤ (ea.encode a).length ^ k ∧ R a y

/--
Polynomial-time many-one reducibility (Cook, Definition 3).

`L₁ ≤ₚ L₂` if there is a polynomial-time computable function `f` such that
`x ∈ L₁ ↔ f x ∈ L₂`.
-/
def PolynomialTimeReducible {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (L₁ : Language α) (L₂ : Language β) : Prop :=
  ∃ (f : α → β) (_comp : TM2ComputableInPolyTime ea.encode eb.encode f),
    ∀ a, L₁ a ↔ L₂ (f a)

end Millennium
