import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ConnLean

/-!
# Core Definitions for *The Complexity of Connecting Polygons*

Faithful Lean 4 definitions of:
- `PlanarSqrtSum` (Definition 1.2)
- `PLLETR` (Definition 1.4)
- `BoolCircuit` and `LengthProductRowSystem` (Definition 2.10)
- `PairedReturnWord` and `PairedDataSetting` (Definition 4.3, Setting 4.4)
-/

/-- A Gaussian rational `a + i b ∈ ℚ[i]`. -/
@[ext]
structure GaussianRat where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

namespace GaussianRat

def zero : GaussianRat := ⟨0, 0⟩
def one : GaussianRat := ⟨1, 0⟩
def I : GaussianRat := ⟨0, 1⟩

def add (x y : GaussianRat) : GaussianRat := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GaussianRat) : GaussianRat := ⟨-x.re, -x.im⟩
def sub (x y : GaussianRat) : GaussianRat := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GaussianRat) : GaussianRat :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussianRat) : GaussianRat := ⟨x.re, -x.im⟩
def normSq (x : GaussianRat) : ℚ := x.re ^ 2 + x.im ^ 2

instance : Zero GaussianRat := ⟨zero⟩
instance : One GaussianRat := ⟨one⟩
instance : Add GaussianRat := ⟨add⟩
instance : Neg GaussianRat := ⟨neg⟩
instance : Sub GaussianRat := ⟨sub⟩
instance : Mul GaussianRat := ⟨mul⟩

@[simp] lemma zero_re : (0 : GaussianRat).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussianRat).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussianRat).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussianRat).im = 0 := rfl
@[simp] lemma add_re (x y : GaussianRat) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : GaussianRat) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : GaussianRat) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : GaussianRat) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : GaussianRat) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : GaussianRat) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : GaussianRat) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : GaussianRat) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma conj_re (x : GaussianRat) : x.conj.re = x.re := rfl
@[simp] lemma conj_im (x : GaussianRat) : x.conj.im = -x.im := rfl

lemma normSq_zero : (0 : GaussianRat).normSq = 0 := by
  simp [normSq]

lemma normSq_conj (x : GaussianRat) : x.conj.normSq = x.normSq := by
  simp [normSq]

lemma normSq_mul (x y : GaussianRat) : (x * y).normSq = x.normSq * y.normSq := by
  simp only [normSq, mul_re, mul_im]; ring

lemma normSq_eq_zero_iff (x : GaussianRat) : x.normSq = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext
    · simp only [normSq] at h; simp only [zero_re]; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
    · simp only [normSq] at h; simp only [zero_im]; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  · rintro rfl; exact normSq_zero

/-- Embed `ℚ[i]` into `ℂ`. -/
noncomputable def toComplex (x : GaussianRat) : ℂ := ⟨(x.re : ℝ), (x.im : ℝ)⟩

/-- Embed `ℤ × ℤ` (Gaussian integer) into `ℚ[i]`. -/
def ofIntPair (p : ℤ × ℤ) : GaussianRat := ⟨p.1, p.2⟩

/-- Rational unit rotation `p(s) = (1 - s^2 + 2 i s) / (1 + s^2)` (Eq. (8)). -/
def cayley (s : ℚ) : GaussianRat :=
  ⟨(1 - s ^ 2) / (1 + s ^ 2), (2 * s) / (1 + s ^ 2)⟩

theorem toComplex_zero : (0 : GaussianRat).toComplex = 0 := by
  apply Complex.ext <;> simp [toComplex]

theorem toComplex_one : (1 : GaussianRat).toComplex = 1 := by
  apply Complex.ext <;> simp [toComplex]

theorem toComplex_I : I.toComplex = Complex.I := by
  apply Complex.ext <;> simp [toComplex, I]

theorem toComplex_add (x y : GaussianRat) :
    (x + y).toComplex = x.toComplex + y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

theorem toComplex_neg (x : GaussianRat) :
    (-x).toComplex = -x.toComplex := by
  apply Complex.ext <;> simp [toComplex]

theorem toComplex_mul (x y : GaussianRat) :
    (x * y).toComplex = x.toComplex * y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

theorem toComplex_conj (x : GaussianRat) :
    x.conj.toComplex = starRingEnd ℂ x.toComplex := by
  apply Complex.ext <;> simp [toComplex]

theorem normSq_cayley (s : ℚ) : (cayley s).normSq = 1 := by
  have hden : (1 : ℚ) + s ^ 2 ≠ 0 := by positivity
  simp only [cayley, normSq]
  field_simp [hden]
  ring

theorem norm_toComplex_cayley (s : ℚ) : ‖(cayley s).toComplex‖ = 1 := by
  have h := normSq_cayley s
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hcast : ((cayley s).re : ℝ) ^ 2 + ((cayley s).im : ℝ) ^ 2 = 1 := by
    exact_mod_cast h
  simp only [toComplex]
  rw [hcast, Real.sqrt_one]

end GaussianRat

/-! ## Definition 1.2: Planar Square-Root Sum -/

structure PlanarSqrtSumTerm where
  coeff : ℤ
  a : ℤ
  b : ℤ
  nonzero : a ≠ 0 ∨ b ≠ 0

structure PlanarSqrtSumInstance where
  terms : List PlanarSqrtSumTerm

def PlanarSqrtSum.Accepted (inst : PlanarSqrtSumInstance) : Prop :=
  0 ≤ (inst.terms.map fun t =>
    (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum

/-! ## Definition 1.4: Planar-Length-List ETR (PLL-ETR) -/

/-- A sparse monomial `c * ∏_i x_i^{ν_i}` over `n` variables, with unary exponents. -/
structure SparseMonomial (n : ℕ) where
  coeff : ℤ
  exps : Fin n → ℕ

/-- An explicit sparse polynomial `f ∈ ℤ[x_1, ..., x_n]`. -/
abbrev SparsePoly (n : ℕ) := List (SparseMonomial n)

noncomputable def SparseMonomial.eval {n : ℕ} (m : SparseMonomial n) (x : Fin n → ℝ) : ℝ :=
  (m.coeff : ℝ) * ∏ i : Fin n, (x i) ^ (m.exps i)

noncomputable def SparsePoly.eval {n : ℕ} (f : SparsePoly n) (x : Fin n → ℝ) : ℝ :=
  (f.map fun m => m.eval x).sum

/-- Quantifier-free Boolean formula with atoms `f = 0` and `f ≥ 0`. -/
inductive QFAtom (n : ℕ) where
  | eqZero (f : SparsePoly n)
  | geZero (f : SparsePoly n)

inductive QFFormula (n : ℕ) where
  | atom (a : QFAtom n)
  | const (b : Bool)
  | not (φ : QFFormula n)
  | and (φ ψ : QFFormula n)
  | or (φ ψ : QFFormula n)

noncomputable def QFAtom.eval {n : ℕ} (a : QFAtom n) (x : Fin n → ℝ) : Prop :=
  match a with
  | .eqZero f => f.eval x = 0
  | .geZero f => 0 ≤ f.eval x

noncomputable def QFFormula.eval {n : ℕ} (φ : QFFormula n) (x : Fin n → ℝ) : Prop :=
  match φ with
  | .atom a => a.eval x
  | .const b => b = true
  | .not ψ => ¬ ψ.eval x
  | .and ψ₁ ψ₂ => ψ₁.eval x ∧ ψ₂.eval x
  | .or ψ₁ ψ₂ => ψ₁.eval x ∨ ψ₂.eval x

/-- A listed nonzero integer pair `(a_e, b_e) ≠ (0, 0)`. -/
structure IntVec2 where
  a : ℤ
  b : ℤ
  nonzero : a ≠ 0 ∨ b ≠ 0

noncomputable def IntVec2.len (u : IntVec2) : ℝ :=
  Real.sqrt ((u.a : ℝ) ^ 2 + (u.b : ℝ) ^ 2)

def IntVec2.normSq (u : IntVec2) : ℕ :=
  u.a.natAbs ^ 2 + u.b.natAbs ^ 2

theorem IntVec2.normSq_pos (u : IntVec2) : 0 < u.normSq := by
  unfold normSq
  rcases u.nonzero with ha | hb
  · have : 0 < u.a.natAbs := Int.natAbs_pos.mpr ha
    positivity
  · have : 0 < u.b.natAbs := Int.natAbs_pos.mpr hb
    positivity

theorem IntVec2.len_eq_sqrt_normSq (u : IntVec2) :
    u.len = Real.sqrt (u.normSq : ℝ) := by
  unfold len normSq
  congr 1
  push_cast
  simp [sq_abs]

/-- Definition 1.4: An instance of PLL-ETR. -/
structure PLLETRInstance where
  m : ℕ
  pairs : Fin m → IntVec2
  n : ℕ
  formula : QFFormula n

/-- Common finite domain `L = {±√(a_e^2 + b_e^2) : 1 ≤ e ≤ m}`. -/
def PLLETRInstance.inDomain (X : PLLETRInstance) (r : ℝ) : Prop :=
  ∃ (e : Fin X.m) (s : Bool), r = (if s then (1 : ℝ) else -1) * (X.pairs e).len

def PLLETR.Accepted (X : PLLETRInstance) : Prop :=
  ∃ x : Fin X.n → ℝ, (∀ i, X.inDomain (x i)) ∧ X.formula.eval x

/-! ## Definition 2.10: Boolean Circuits and Length-Product Row Systems -/

/-- A gate in a DAG Boolean circuit over constants, NOT, and two-input AND. -/
inductive Gate (numInputs : ℕ) : ℕ → Type where
  | const {k : ℕ} (b : Bool) : Gate numInputs k
  | not {k : ℕ} (src : Fin (numInputs + k)) : Gate numInputs k
  | and {k : ℕ} (src₁ src₂ : Fin (numInputs + k)) : Gate numInputs k

/-- A Boolean circuit with `numInputs` witness bits and `numGates` gates. -/
structure BoolCircuit where
  numInputs : ℕ
  numGates : ℕ
  gates : (k : Fin numGates) → Gate numInputs k.1

/-- Evaluate wire `idx` of a Boolean circuit on input `w`. -/
def BoolCircuit.evalWire (C : BoolCircuit) (w : Fin C.numInputs → Bool) :
    (idx : ℕ) → idx < C.numInputs + C.numGates → Bool
  | idx, h =>
    if hlt : idx < C.numInputs then
      w ⟨idx, hlt⟩
    else
      let k : Fin C.numGates := ⟨idx - C.numInputs, by omega⟩
      match C.gates k with
      | .const b => b
      | .not src => !(C.evalWire w src.1 (by omega))
      | .and s₁ s₂ => (C.evalWire w s₁.1 (by omega)) && (C.evalWire w s₂.1 (by omega))
termination_by idx => idx

/-- Two's-complement signed integer value of a bit vector (MSB last). -/
def twosComplement {W : ℕ} (bits : Fin W → Bool) : ℤ :=
  if hW : W = 0 then 0
  else
    (∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0) -
    (if bits ⟨W - 1, by omega⟩ then (2 : ℤ) ^ (W - 1) else 0)

/-- A term wire specification in a length-product row system. -/
structure RowTermSpec (numWires m coeffWidth : ℕ) where
  coeffWires : Fin coeffWidth → Fin numWires
  alphaWires : Fin m → Fin numWires

/-- Definition 2.10: Length-product row system (without a strict row). -/
structure WeakRowSystem where
  m : ℕ
  hm : 1 ≤ m
  vecs : Fin m → IntVec2
  circuit : BoolCircuit
  accWire : Fin (circuit.numInputs + circuit.numGates)
  coeffWidth : ℕ
  k : ℕ
  hk : 1 ≤ k
  rowTerms : Fin k → List (RowTermSpec (circuit.numInputs + circuit.numGates) m coeffWidth)
  rowNonempty : ∀ j, (rowTerms j).length ≥ 1

noncomputable def WeakRowSystem.evalRow (S : WeakRowSystem)
    (w : Fin S.circuit.numInputs → Bool) (j : Fin S.k) : ℝ :=
  let wireVal (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool :=
    S.circuit.evalWire w idx.1 idx.2
  ((S.rowTerms j).map fun term =>
    let h : ℤ := twosComplement (fun b => wireVal (term.coeffWires b))
    let prod : ℝ := ∏ e : Fin S.m,
      if wireVal (term.alphaWires e) then (S.vecs e).len else 1
    (h : ℝ) * prod).sum

def WeakRowSystem.Accepted (S : WeakRowSystem) : Prop :=
  ∃ w : Fin S.circuit.numInputs → Bool,
    S.circuit.evalWire w S.accWire.1 S.accWire.2 = true ∧
    ∀ j : Fin S.k, 0 ≤ S.evalRow w j

/-! ## Definition 4.3 & Setting 4.4: Paired Return Words -/

/-- A rational motion `(v, d)` with `v ∈ ℚ[i] \ {0}` and `d ∈ ℚ[i]`. -/
structure RatMotion where
  v : GaussianRat
  v_ne_zero : v ≠ 0
  d : GaussianRat

/-- Action of a rational motion at height `H > 0` on moving state `(z, r) ∈ ℂ × ℂ` (Eq. (4)). -/
noncomputable def RatMotion.act (H : ℝ) (m : RatMotion) (st : ℂ × ℂ) : ℂ × ℂ :=
  let (z, r) := st
  let vc := m.v.toComplex
  (z + r * (Complex.I * H + m.d.toComplex), r * (vc / ‖vc‖))

/-- Definition 4.3: A paired return word over `n ≥ 1` levels. -/
structure PairedReturnWord where
  n : ℕ
  hn : 1 ≤ n
  fwd : Fin n → Bool → RatMotion
  tau0 : GaussianRat
  tau0_unit : tau0.normSq = 1
  tau : Fin n → GaussianRat
  tau_unit : ∀ i, (tau i).normSq = 1
  marked : Finset (Fin n)

/-- Turn motion `T = (τ_0, 0)` (Eq. (5)). -/
def PairedReturnWord.turnMotion (W : PairedReturnWord) : RatMotion where
  v := W.tau0
  v_ne_zero := by
    intro h
    have h1 := W.tau0_unit
    rw [h, GaussianRat.normSq_zero] at h1
    norm_num at h1
  d := 0

/-- Return motion `B_{i, 1 - a} = (conj(v_{i, a}) * τ_i^a, 0)` (Eq. (5)). -/
def PairedReturnWord.retMotion (W : PairedReturnWord) (i : Fin W.n) (a : Bool) : RatMotion where
  v :=
    let orig := (W.fwd i (!a)).v.conj
    if !a then orig * W.tau i else orig
  v_ne_zero := by
    have hv : (W.fwd i (!a)).v.normSq ≠ 0 := by
      intro h0; exact (W.fwd i (!a)).v_ne_zero ((GaussianRat.normSq_eq_zero_iff _).mp h0)
    have ht := W.tau_unit i
    intro h
    have hns : (if !a then (W.fwd i (!a)).v.conj * W.tau i else (W.fwd i (!a)).v.conj).normSq = 0 :=
      (GaussianRat.normSq_eq_zero_iff _).mpr h
    cases a
    · simp only [Bool.not_false, ↓reduceIte, GaussianRat.normSq_mul, GaussianRat.normSq_conj, ht, mul_one] at hns
      exact hv hns
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, GaussianRat.normSq_conj] at hns
      exact hv hns
  d := 0

/-- Execute a list of motions starting from `st` at height `H`. -/
noncomputable def execMotions (H : ℝ) (ms : List RatMotion) (st : ℂ × ℂ) : ℂ × ℂ :=
  ms.foldl (fun s m => m.act H s) st

/-- Forward prefix state right before level `i` (0-indexed). -/
noncomputable def PairedReturnWord.fwdState (W : PairedReturnWord) (H : ℝ)
    (b : Fin W.n → Bool) (k : ℕ) (_hk : k ≤ W.n) : ℂ × ℂ :=
  let ms := (List.finRange W.n).take k |>.map fun i => W.fwd i (b i)
  execMotions H ms (0, 1)

/-- Full motion sequence `F_{1,b_1} ... F_{n,b_n} T B_{n,1-b_n} ... B_{1,1-b_1}` (Eq. (6)). -/
def PairedReturnWord.fullSeq (W : PairedReturnWord) (b : Fin W.n → Bool) : List RatMotion :=
  let fwds := (List.finRange W.n).map fun i => W.fwd i (b i)
  let rets := (List.finRange W.n).reverse.map fun i => W.retMotion i (!(b i))
  fwds ++ [W.turnMotion] ++ rets

/-- Terminal state after `B_{1, 1-b_1}`. -/
noncomputable def PairedReturnWord.terminalState (W : PairedReturnWord) (H : ℝ)
    (b : Fin W.n → Bool) : ℂ × ℂ :=
  execMotions H (W.fullSeq b) (0, 1)

/-- Acceptance of a choice `b` at height `H` (Definition 4.3). -/
def PairedReturnWord.AcceptsChoice (W : PairedReturnWord) (H : ℝ) (b : Fin W.n → Bool) : Prop :=
  (∀ i ∈ W.marked, (W.fwdState H b i.1 (Nat.le_of_lt i.2)).1.re ≤ 0) ∧
  (W.fwdState H b W.n le_rfl).1.re ≤ 0 ∧
  (W.terminalState H b).2 = 1

def PairedReturnWord.Accepted (W : PairedReturnWord) (H : ℝ) : Prop :=
  ∃ b : Fin W.n → Bool, W.AcceptsChoice H b

/-! ## Setting 4.4: Paired Data -/

noncomputable def PairedReturnWord.pieceCount (W : PairedReturnWord) : ℕ := 2 * W.n + 2
noncomputable def PairedReturnWord.Lambda (W : PairedReturnWord) : ℝ := (10 ^ 7 : ℝ) * (W.pieceCount : ℝ)
noncomputable def PairedReturnWord.eps (W : PairedReturnWord) : ℝ := (W.Lambda)⁻¹
noncomputable def PairedReturnWord.height (W : PairedReturnWord) : ℝ := (10 ^ 8 : ℝ) * W.Lambda

/-- Setting 4.4 conditions on a paired return word. -/
structure PairedDataSetting (W : PairedReturnWord) : Prop where
  fwd_angle : ∀ i a, |Complex.arg (W.fwd i a).v.toComplex| ≤ 4 * W.eps ^ 4
  turn_angle : |Complex.arg W.turnMotion.v.toComplex| ≤ 4 * W.eps ^ 4
  ret_angle : ∀ i a, |Complex.arg (W.retMotion i a).v.toComplex| ≤ 4 * W.eps ^ 4
  offset_sum : (∑ i : Fin W.n, max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖) < W.eps
  marked_upright : ∀ b : Fin W.n → Bool,
    (W.terminalState W.height b).2 = 1 →
      (∀ i ∈ W.marked, b i = false ∧ (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).2 = 1) ∧
      (W.fwdState W.height b W.n le_rfl).2 = 1

end ConnLean
