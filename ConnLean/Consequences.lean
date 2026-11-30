import ConnLean.Defs
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment

namespace ConnLean

/-!
# Section 7: Consequences and Convex Pieces

Formalization of Section 7 of *The Complexity of Connecting Polygons*:
1. Corollary 7.1: `PlanarSqrtSum ≤_m PLLETR` (and `SAT ≤_m PLLETR` from Corollary 7.3)
2. Lemma 7.2: Signed square-root comparison `≤_m PosSLP` (and `PlanarSqrtSum ≤_m PosSLP`)
3. Theorem 7.5: Strong NP-hardness of translations-only `CONN` via `3-Partition`
4. Theorem 7.6: Every finite nonempty family of positive-area convex polygons can always be
   connected one piece at a time along positive-length boundary segments.
-/

/-! ## Section 7.1: Corollary 7.1 (`PlanarSqrtSum ≤_m PLLETR`) and `SAT ≤_m PLLETR` -/

section CorRootSign

/-- Conjunction of a list of quantifier-free formulas. -/
def QFFormula.bigAnd {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .const true
  | φ :: rest => .and φ (bigAnd rest)

/-- Disjunction of a list of quantifier-free formulas. -/
def QFFormula.bigOr {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .const false
  | φ :: rest => .or φ (bigOr rest)

lemma QFFormula.eval_bigAnd {n : ℕ} (fs : List (QFFormula n)) (x : Fin n → ℝ) :
    (QFFormula.bigAnd fs).eval x ↔ ∀ φ ∈ fs, φ.eval x := by
  induction fs with
  | nil => simp [bigAnd, QFFormula.eval]
  | cons φ rest ih => simp [bigAnd, QFFormula.eval, ih]

lemma QFFormula.eval_bigOr {n : ℕ} (fs : List (QFFormula n)) (x : Fin n → ℝ) :
    (QFFormula.bigOr fs).eval x ↔ ∃ φ ∈ fs, φ.eval x := by
  induction fs with
  | nil => simp [bigOr, QFFormula.eval]
  | cons φ rest ih => simp [bigOr, QFFormula.eval, ih]

/-- Sparse monomial `c * x_i^d`. -/
def singleVarMonomial {n : ℕ} (c : ℤ) (i : Fin n) (d : ℕ) : SparseMonomial n where
  coeff := c
  exps := fun j => if j = i then d else 0

/-- Constant sparse monomial `c`. -/
def constMonomial {n : ℕ} (c : ℤ) : SparseMonomial n where
  coeff := c
  exps := fun _ => 0

lemma eval_singleVarMonomial {n : ℕ} (c : ℤ) (i : Fin n) (d : ℕ) (x : Fin n → ℝ) :
    (singleVarMonomial c i d).eval x = (c : ℝ) * (x i) ^ d := by
  unfold SparseMonomial.eval singleVarMonomial
  simp

lemma eval_constMonomial {n : ℕ} (c : ℤ) (x : Fin n → ℝ) :
    (constMonomial c).eval x = (c : ℝ) := by
  unfold SparseMonomial.eval constMonomial
  simp

/-- Polynomial `x_i`. -/
def varPoly {n : ℕ} (i : Fin n) : SparsePoly n :=
  [singleVarMonomial 1 i 1]

/-- Polynomial `x_i^2 - c`. -/
def varSqSubConst {n : ℕ} (i : Fin n) (c : ℤ) : SparsePoly n :=
  [singleVarMonomial 1 i 2, constMonomial (-c)]

/-- Linear combination `∑_i cs_i * x_i`. -/
def linearCombPoly {n : ℕ} (cs : Fin n → ℤ) : SparsePoly n :=
  (List.finRange n).map fun i => singleVarMonomial (cs i) i 1

lemma eval_varPoly {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (varPoly i).eval x = x i := by
  simp [SparsePoly.eval, varPoly, eval_singleVarMonomial]

lemma eval_varSqSubConst {n : ℕ} (i : Fin n) (c : ℤ) (x : Fin n → ℝ) :
    (varSqSubConst i c).eval x = (x i) ^ 2 - (c : ℝ) := by
  simp [SparsePoly.eval, varSqSubConst, eval_singleVarMonomial, eval_constMonomial, sub_eq_add_neg]

lemma eval_linearCombPoly {n : ℕ} (cs : Fin n → ℤ) (x : Fin n → ℝ) :
    (linearCombPoly cs).eval x = ∑ i : Fin n, (cs i : ℝ) * x i := by
  unfold SparsePoly.eval linearCombPoly
  rw [List.map_map]
  have hfn : (fun i : Fin n => (singleVarMonomial (cs i) i 1).eval x) =
      (fun i : Fin n => (cs i : ℝ) * x i) := by
    ext i; simp [eval_singleVarMonomial]
  change ((List.finRange n).map (fun i => (singleVarMonomial (cs i) i 1).eval x)).sum = _
  rw [hfn]
  rw [← Fin.sum_univ_def]

/-- Reduction from `PlanarSqrtSum` to `PLLETR` (Corollary 7.1). -/
def planarSqrtSumToPLLETR (inst : PlanarSqrtSumInstance) : PLLETRInstance where
  m := inst.terms.length
  pairs := fun i =>
    let t := inst.terms.get i
    ⟨t.a, t.b, t.nonzero⟩
  n := inst.terms.length
  formula :=
    let termConstraints : List (QFFormula inst.terms.length) :=
      (List.finRange inst.terms.length).map fun i =>
        let t := inst.terms.get i
        QFFormula.and
          (.atom (.geZero (varPoly i)))
          (.atom (.eqZero (varSqSubConst i (t.a ^ 2 + t.b ^ 2))))
    let sumConstraint : QFFormula inst.terms.length :=
      .atom (.geZero (linearCombPoly fun i => (inst.terms.get i).coeff))
    .and (QFFormula.bigAnd termConstraints) sumConstraint

/-- Corollary 7.1: `PlanarSqrtSum ≤_m PLLETR`. -/
theorem cor_planarSqrtSum_le_PLLETR (inst : PlanarSqrtSumInstance) :
    PLLETR.Accepted (planarSqrtSumToPLLETR inst) ↔ PlanarSqrtSum.Accepted inst := by
  unfold PLLETR.Accepted PlanarSqrtSum.Accepted
  have hsum_eq :
      (inst.terms.map fun t => (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum =
      ∑ i : Fin inst.terms.length,
        ((inst.terms.get i).coeff : ℝ) *
          Real.sqrt (((inst.terms.get i).a : ℝ) ^ 2 + ((inst.terms.get i).b : ℝ) ^ 2) := by
    rw [Fin.sum_univ_def]
    conv_lhs => rw [← List.map_get_finRange inst.terms]
    rw [List.map_map]
    rfl
  constructor
  · rintro ⟨x, _, hform⟩
    simp only [planarSqrtSumToPLLETR, QFFormula.eval, QFFormula.eval_bigAnd,
      QFAtom.eval, eval_linearCombPoly] at hform
    rcases hform with ⟨hconstr, hlin⟩
    have hx : ∀ i : Fin inst.terms.length,
        x i = Real.sqrt (((inst.terms.get i).a : ℝ) ^ 2 + ((inst.terms.get i).b : ℝ) ^ 2) := by
      intro i
      have hi := hconstr _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simp only [QFFormula.eval, QFAtom.eval, eval_varPoly, eval_varSqSubConst] at hi
      rcases hi with ⟨hnonneg, hsq⟩
      have hsq' : (x i) ^ 2 = ((inst.terms.get i).a : ℝ) ^ 2 + ((inst.terms.get i).b : ℝ) ^ 2 := by
        push_cast at hsq
        linarith
      rw [← hsq', Real.sqrt_sq hnonneg]
    rw [hsum_eq]
    convert hlin using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i]
  · intro hacc
    let x : Fin inst.terms.length → ℝ := fun i =>
      Real.sqrt (((inst.terms.get i).a : ℝ) ^ 2 + ((inst.terms.get i).b : ℝ) ^ 2)
    refine ⟨x, ?_, ?_⟩
    · intro i
      refine ⟨i, true, ?_⟩
      simp [planarSqrtSumToPLLETR, IntVec2.len, x]
    · simp only [planarSqrtSumToPLLETR, QFFormula.eval, QFFormula.eval_bigAnd,
        QFAtom.eval, eval_linearCombPoly]
      refine ⟨?_, ?_⟩
      · intro φ hφ
        rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
        simp only [QFFormula.eval, QFAtom.eval, eval_varPoly, eval_varSqSubConst]
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        have hnn : (0 : ℝ) ≤ ((inst.terms.get i).a : ℝ) ^ 2 + ((inst.terms.get i).b : ℝ) ^ 2 := by
          positivity
        rw [Real.sq_sqrt hnn]
        push_cast
        ring
      · rw [← hsum_eq]
        exact hacc

/-! ### `SAT ≤_m PLLETR` (Corollary 7.3, NP-hardness part) -/

/-- A literal over `n` Boolean variables: `(var, positive)`. -/
structure CNFLiteral (n : ℕ) where
  var : Fin n
  pos : Bool

/-- A CNF formula over `n` variables. -/
structure CNF where
  numVars : ℕ
  clauses : List (List (CNFLiteral numVars))

def CNF.evalLit {n : ℕ} (a : Fin n → Bool) (lit : CNFLiteral n) : Bool :=
  if lit.pos then a lit.var else !(a lit.var)

def CNF.Satisfiable (φ : CNF) : Prop :=
  ∃ a : Fin φ.numVars → Bool, ∀ c ∈ φ.clauses, ∃ lit ∈ c, CNF.evalLit a lit = true

/-- Polynomial `x_i - 1` (zero iff `x_i = 1`) or `x_i + 1` (zero iff `x_i = -1`). -/
def litPoly {n : ℕ} (lit : CNFLiteral n) : SparsePoly n :=
  [singleVarMonomial 1 lit.var 1, constMonomial (if lit.pos then -1 else 1)]

lemma eval_litPoly {n : ℕ} (lit : CNFLiteral n) (x : Fin n → ℝ) :
    (litPoly lit).eval x = x lit.var + (if lit.pos then (-1 : ℝ) else 1) := by
  unfold SparsePoly.eval litPoly
  cases lit.pos <;> simp [eval_singleVarMonomial, eval_constMonomial]

/-- Reduction from CNF-SAT to `PLLETR` using the single pair `(1, 0)` (domain `{-1, 1}`). -/
def cnfToPLLETR (φ : CNF) : PLLETRInstance where
  m := 1
  pairs := fun _ => ⟨1, 0, Or.inl one_ne_zero⟩
  n := φ.numVars
  formula :=
    QFFormula.bigAnd (φ.clauses.map fun c =>
      QFFormula.bigOr (c.map fun lit => .atom (.eqZero (litPoly lit))))

/-- Corollary 7.3 (NP-hardness): `SAT ≤_m PLLETR`. -/
theorem cor_sat_le_PLLETR (φ : CNF) :
    PLLETR.Accepted (cnfToPLLETR φ) ↔ φ.Satisfiable := by
  unfold PLLETR.Accepted CNF.Satisfiable
  constructor
  · rintro ⟨x, _, hform⟩
    refine ⟨fun i => decide (x i = 1), ?_⟩
    simp only [cnfToPLLETR, QFFormula.eval_bigAnd] at hform
    intro c hc
    have hc' := hform _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [QFFormula.eval_bigOr] at hc'
    rcases hc' with ⟨ψ, hψ, hψeval⟩
    rcases List.mem_map.mp hψ with ⟨lit, hlit, rfl⟩
    refine ⟨lit, hlit, ?_⟩
    simp only [QFFormula.eval, QFAtom.eval, eval_litPoly] at hψeval
    unfold CNF.evalLit
    cases hpos : lit.pos
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hψeval ⊢
      have hneg : x lit.var = -1 := by linarith
      simp [hneg]
      norm_num
    · simp only [hpos, ↓reduceIte] at hψeval ⊢
      have hone : x lit.var = 1 := by linarith
      simp [hone]
  · rintro ⟨a, ha⟩
    refine ⟨fun i => if a i then (1 : ℝ) else -1, ?_, ?_⟩
    · intro i
      refine ⟨⟨0, Nat.zero_lt_one⟩, a i, ?_⟩
      cases h : a i <;> simp [cnfToPLLETR, IntVec2.len, h]
    · simp only [cnfToPLLETR, QFFormula.eval_bigAnd]
      intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨c, hc, rfl⟩
      rw [QFFormula.eval_bigOr]
      rcases ha c hc with ⟨lit, hlit, heval⟩
      refine ⟨.atom (.eqZero (litPoly lit)), List.mem_map.mpr ⟨lit, hlit, rfl⟩, ?_⟩
      simp only [QFFormula.eval, QFAtom.eval, eval_litPoly]
      unfold CNF.evalLit at heval
      cases hpos : lit.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      · cases ha_v : a lit.var <;> simp [ha_v] at heval ⊢
      · cases ha_v : a lit.var <;> simp [ha_v] at heval ⊢

end CorRootSign

/-! ## Section 7.2: Lemma 7.2 (`SignedSqrtSum ≤_m PosSLP`) and `PlanarSqrtSum ≤_m PosSLP` -/

section SignedPosSLP

/-- An instance of signed square-root comparison `∑ ε_i √D_i ≥ 0` with `D_i > 0`. -/
structure SignedSqrtSumInstance where
  n : ℕ
  D : Fin n → ℕ
  D_pos : ∀ i, 0 < D i
  sign : Fin n → Bool

noncomputable def SignedSqrtSum.eval (inst : SignedSqrtSumInstance) : ℝ :=
  ∑ i : Fin inst.n, (if inst.sign i then (1 : ℝ) else -1) * Real.sqrt (inst.D i : ℝ)

def SignedSqrtSum.Accepted (inst : SignedSqrtSumInstance) : Prop :=
  0 ≤ SignedSqrtSum.eval inst

/-- Division-free arithmetic circuit (straight-line program) gate over `0, 1, +, -, *`. -/
inductive SLPGate (k : ℕ) where
  | zero
  | one
  | add (i j : Fin k)
  | sub (i j : Fin k)
  | mul (i j : Fin k)

/-- A division-free arithmetic circuit (SLP) with `numGates` gates and designated output gate. -/
structure SLP where
  numGates : ℕ
  hpos : 0 < numGates
  gates : (k : Fin numGates) → SLPGate k.1
  output : Fin numGates

/-- Evaluate wire `idx` of an SLP. -/
def SLP.evalWire (C : SLP) : (idx : ℕ) → idx < C.numGates → ℤ
  | idx, h =>
    match C.gates ⟨idx, h⟩ with
    | .zero => 0
    | .one => 1
    | .add i j => C.evalWire i.1 (lt_trans i.2 h) + C.evalWire j.1 (lt_trans j.2 h)
    | .sub i j => C.evalWire i.1 (lt_trans i.2 h) - C.evalWire j.1 (lt_trans j.2 h)
    | .mul i j => C.evalWire i.1 (lt_trans i.2 h) * C.evalWire j.1 (lt_trans j.2 h)
termination_by idx => idx

/-- Output value of an SLP. -/
def SLP.eval (C : SLP) : ℤ :=
  C.evalWire C.output.1 C.output.2

/-- PosSLP: whether the integer computed by the SLP is strictly positive. -/
def PosSLP.Accepted (C : SLP) : Prop :=
  0 < C.eval

/-! ### Step 1: Algebraic integer separation bound (Eq. `eq:signed-radical-gap`) -/

/-- Even part in `√D` of `f(X + √D)`. -/
private noncomputable def evalEven (f : Polynomial ℤ) (D : ℕ) : Polynomial ℤ :=
  f.sum fun k c =>
    ∑ j ∈ Finset.range (k + 1),
      if j % 2 = 0 then
        Polynomial.C (c * (Nat.choose k j : ℤ) * (D : ℤ) ^ (j / 2)) * Polynomial.X ^ (k - j)
      else 0

/-- Odd part in `√D` of `f(X + √D)`. -/
private noncomputable def evalOdd (f : Polynomial ℤ) (D : ℕ) : Polynomial ℤ :=
  f.sum fun k c =>
    ∑ j ∈ Finset.range (k + 1),
      if j % 2 = 1 then
        Polynomial.C (c * (Nat.choose k j : ℤ) * (D : ℤ) ^ (j / 2)) * Polynomial.X ^ (k - j)
      else 0

private lemma evalEvenOdd_spec (f : Polynomial ℤ) (D : ℕ) :
    (f.map (Int.castRingHom ℝ)).comp (Polynomial.X + Polynomial.C (Real.sqrt (D : ℝ))) =
      (evalEven f D).map (Int.castRingHom ℝ) +
        Polynomial.C (Real.sqrt (D : ℝ)) * (evalOdd f D).map (Int.castRingHom ℝ) ∧
    (f.map (Int.castRingHom ℝ)).comp (Polynomial.X - Polynomial.C (Real.sqrt (D : ℝ))) =
      (evalEven f D).map (Int.castRingHom ℝ) -
        Polynomial.C (Real.sqrt (D : ℝ)) * (evalOdd f D).map (Int.castRingHom ℝ) := by
  set ι := Int.castRingHom ℝ
  set s : ℝ := Real.sqrt (D : ℝ)
  have hs2 : s ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hpow : ∀ (e : ℤ) (k : ℕ),
      (Polynomial.X + Polynomial.C ((e : ℝ) * s)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℝ) * ((e : ℝ) * s) ^ j) * Polynomial.X ^ (k - j) := by
    intro e k
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
    ring
  have hterm : ∀ (k : ℕ) (c e : ℤ), e = 1 ∨ e = -1 →
      Polynomial.C (c : ℝ) * (Polynomial.X + Polynomial.C ((e : ℝ) * s)) ^ k =
      (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 0 then
          Polynomial.C ((c * (Nat.choose k j : ℤ) * (D : ℤ) ^ (j / 2) : ℤ) : ℝ) * Polynomial.X ^ (k - j)
        else 0) +
      Polynomial.C ((e : ℝ) * s) *
      (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then
          Polynomial.C ((c * (Nat.choose k j : ℤ) * (D : ℤ) ^ (j / 2) : ℤ) : ℝ) * Polynomial.X ^ (k - j)
        else 0) := by
    intro k c e he
    rw [hpow e k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have he2 : ((e : ℝ) * s) ^ 2 = (D : ℝ) := by
      rcases he with rfl | rfl <;> simp [hs2]
    by_cases hpar : j % 2 = 0
    · simp only [hpar, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
      have hpow_even : ((e : ℝ) * s) ^ j = (D : ℝ) ^ (j / 2) := by
        have hj : j = 2 * (j / 2) := by omega
        conv_lhs => rw [hj, pow_mul, he2]
      rw [hpow_even]
      push_cast
      simp only [Polynomial.C_mul]
      ring
    · have hodd : j % 2 = 1 := by omega
      simp only [hodd, one_ne_zero, ↓reduceIte, zero_add]
      have hpow_odd : ((e : ℝ) * s) ^ j = (e : ℝ) * s * (D : ℝ) ^ (j / 2) := by
        have hj : j = 2 * (j / 2) + 1 := by omega
        conv_lhs => rw [hj, pow_succ, pow_mul, he2]
        ring
      rw [hpow_odd]
      push_cast
      simp only [Polynomial.C_mul]
      ring
  have hmain : ∀ (e : ℤ), e = 1 ∨ e = -1 →
      (f.map ι).comp (Polynomial.X + Polynomial.C ((e : ℝ) * s)) =
      (evalEven f D).map ι + Polynomial.C ((e : ℝ) * s) * (evalOdd f D).map ι := by
    intro e he
    have hf : f.map ι = ∑ k ∈ f.support, Polynomial.C (f.coeff k : ℝ) * Polynomial.X ^ k := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
      simp [Polynomial.map_sum, ι]
    rw [hf, Polynomial.sum_comp]
    unfold evalEven evalOdd
    simp only [Polynomial.sum_def, Polynomial.map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hterm k (f.coeff k) e he, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    · split_ifs <;> simp [ι]
    · congr 1; split_ifs <;> simp [ι]
  constructor
  · have h := hmain 1 (Or.inl rfl)
    simpa using h
  · have h := hmain (-1) (Or.inr rfl)
    simpa [sub_eq_add_neg] using h

/-- Integer polynomial whose image in `ℝ[X]` is `∏_{σ : Fin n → Bool} (X - ∑_i (-1)^{σ i} √(D i))`. -/
private noncomputable def radicalMinPoly : (n : ℕ) → (Fin n → ℕ) → Polynomial ℤ
  | 0, _ => Polynomial.X
  | n + 1, D =>
    let P := radicalMinPoly n (fun i => D i.castSucc)
    evalEven P (D (Fin.last n)) ^ 2 -
      Polynomial.C (D (Fin.last n) : ℤ) * evalOdd P (D (Fin.last n)) ^ 2

private lemma radicalMinPoly_map (n : ℕ) (D : Fin n → ℕ) :
    (radicalMinPoly n D).map (Int.castRingHom ℝ) =
    ∏ σ : Fin n → Bool,
      (Polynomial.X - Polynomial.C
        (∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * Real.sqrt (D i : ℝ))) := by
  induction n with
  | zero =>
    simp [radicalMinPoly]
  | succ n ih =>
    set ι := Int.castRingHom ℝ
    set P := radicalMinPoly n (fun i => D i.castSucc)
    set d := D (Fin.last n)
    set s : ℝ := Real.sqrt (d : ℝ)
    have hAB := evalEvenOdd_spec P d
    have hstep : (radicalMinPoly (n + 1) D).map ι =
        (P.map ι).comp (Polynomial.X + Polynomial.C s) *
        (P.map ι).comp (Polynomial.X - Polynomial.C s) := by
      simp only [radicalMinPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_C]
      rw [hAB.1, hAB.2]
      have hs2 : Polynomial.C s ^ 2 = Polynomial.C (d : ℝ) := by
        rw [← Polynomial.C_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      change (evalEven P d).map ι ^ 2 - Polynomial.C (d : ℝ) * (evalOdd P d).map ι ^ 2 =
        ((evalEven P d).map ι + Polynomial.C s * (evalOdd P d).map ι) *
        ((evalEven P d).map ι - Polynomial.C s * (evalOdd P d).map ι)
      rw [← hs2]
      ring
    rw [hstep, ih]
    rw [Polynomial.prod_comp, Polynomial.prod_comp]
    let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun σ => (fun i => σ i.castSucc, σ (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun σ => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨τ, b⟩ => by ext <;> simp }
    rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro τ _
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, e]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc, s, d, sub_eq_add_neg, add_assoc, add_comm]
    · apply Finset.prod_congr rfl
      intro τ _
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, e]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc, s, d, sub_eq_add_neg, add_assoc, add_comm]

/-- Strip the factor `X^m` from a nonzero integer polynomial `Q` to obtain `R` with `R.coeff 0 ≠ 0`. -/
private lemma exists_X_pow_mul_nz (Q : Polynomial ℤ) (hQ : Q ≠ 0) :
    ∃ (m : ℕ) (R : Polynomial ℤ), Q = Polynomial.X ^ m * R ∧ R.coeff 0 ≠ 0 := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases h0 : Q.coeff 0 = 0
    · have hX : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr h0
      rcases hX with ⟨Q', hQ'⟩
      have hQ'_ne : Q' ≠ 0 := by
        intro h; rw [h, mul_zero] at hQ'; exact hQ hQ'
      have hdeg : Q'.natDegree < d := by
        rw [← hn, hQ', Polynomial.natDegree_X_mul hQ'_ne]
        omega
      rcases ih Q'.natDegree hdeg Q' hQ'_ne rfl with ⟨m, R, hR, hR0⟩
      refine ⟨m + 1, R, ?_, hR0⟩
      rw [hQ', hR, pow_succ]
      ring
    · exact ⟨0, Q, by simp, h0⟩

/-- Separation bound (Eq. `eq:signed-radical-gap`): if `S ≠ 0`, then `|S| ≥ 2^{-K*(2^n - 1)}`. -/
theorem signed_radical_gap (inst : SignedSqrtSumInstance) (K : ℕ)
    (hK : ∀ σ : Fin inst.n → Bool,
      |∑ i : Fin inst.n, (if σ i then (1 : ℝ) else -1) * Real.sqrt (inst.D i : ℝ)| ≤ (2 : ℝ) ^ K)
    (hne : SignedSqrtSum.eval inst ≠ 0) :
    ((2 : ℝ) ^ (K * (2 ^ inst.n - 1)))⁻¹ ≤ |SignedSqrtSum.eval inst| := by
  set ι := Int.castRingHom ℝ
  set r : (Fin inst.n → Bool) → ℝ :=
    fun σ => ∑ i : Fin inst.n, (if σ i then (1 : ℝ) else -1) * Real.sqrt (inst.D i : ℝ)
  set Q := radicalMinPoly inst.n inst.D
  have hQmap : Q.map ι = ∏ σ : Fin inst.n → Bool, (Polynomial.X - Polynomial.C (r σ)) :=
    radicalMinPoly_map inst.n inst.D
  have hQne : Q ≠ 0 := by
    intro h0
    have hmap0 : Q.map ι = 0 := by simp [h0]
    rw [hQmap] at hmap0
    have hne' : (∏ σ : Fin inst.n → Bool, (Polynomial.X - Polynomial.C (r σ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun σ _ => Polynomial.X_sub_C_ne_zero (r σ)
    exact hne' hmap0
  rcases exists_X_pow_mul_nz Q hQne with ⟨m, R, hQR, hR0⟩
  let Z : Finset (Fin inst.n → Bool) := Finset.univ.filter (fun σ => r σ = 0)
  let NZ : Finset (Fin inst.n → Bool) := Finset.univ.filter (fun σ => r σ ≠ 0)
  have hprod_split :
      (∏ σ : Fin inst.n → Bool, (Polynomial.X - Polynomial.C (r σ))) =
      Polynomial.X ^ Z.card * ∏ σ ∈ NZ, (Polynomial.X - Polynomial.C (r σ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ => r σ = 0)]
    congr 1
    calc ∏ σ ∈ Z, (Polynomial.X - Polynomial.C (r σ))
        = ∏ _σ ∈ Z, Polynomial.X := by
          apply Finset.prod_congr rfl
          intro σ hσ
          have hr : r σ = 0 := (Finset.mem_filter.mp hσ).2
          simp [hr]
      _ = Polynomial.X ^ Z.card := by simp
  set Pnz : Polynomial ℝ := ∏ σ ∈ NZ, (Polynomial.X - Polynomial.C (r σ))
  have hRmap_eq : Polynomial.X ^ m * R.map ι = Polynomial.X ^ Z.card * Pnz := by
    have h1 : Q.map ι = Polynomial.X ^ m * R.map ι := by
      rw [hQR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [← h1, hQmap, hprod_split]
  have hRmap0 : (R.map ι).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    exact Int.cast_ne_zero.mpr hR0
  have hPnz0 : Pnz.eval 0 ≠ 0 := by
    simp only [Pnz, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    exact Finset.prod_ne_zero_iff.mpr fun σ hσ => neg_ne_zero.mpr (Finset.mem_filter.mp hσ).2
  have hm_eq : m = Z.card := by
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have hmul : Polynomial.X ^ m * R.map ι =
          Polynomial.X ^ m * (Polynomial.X ^ (Z.card - m) * Pnz) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hRmap_eq]
      have hcancel := mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) hmul
      have hev := congr_arg (Polynomial.eval 0) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega : Z.card - m ≠ 0), zero_mul] at hev
      exact hRmap0 hev
    · have hmul : Polynomial.X ^ Z.card * (Polynomial.X ^ (m - Z.card) * R.map ι) =
          Polynomial.X ^ Z.card * Pnz := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hRmap_eq]
      have hcancel := mul_left_cancel₀ (pow_ne_zero Z.card Polynomial.X_ne_zero) hmul
      have hev := congr_arg (Polynomial.eval 0) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega : m - Z.card ≠ 0), zero_mul] at hev
      exact hPnz0 hev.symm
  rw [hm_eq] at hRmap_eq
  have hRP : R.map ι = Pnz := mul_left_cancel₀ (pow_ne_zero Z.card Polynomial.X_ne_zero) hRmap_eq
  have hev0 : ((R.coeff 0 : ℤ) : ℝ) = ∏ σ ∈ NZ, (-r σ) := by
    have h := congr_arg (Polynomial.eval 0) hRP
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
    simpa [Pnz, Polynomial.eval_prod, ι] using h
  have habs_ge_one : (1 : ℝ) ≤ ∏ σ ∈ NZ, |r σ| := by
    have h1 : (1 : ℝ) ≤ |((R.coeff 0 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |R.coeff 0| := Int.one_le_abs hR0
      exact_mod_cast this
    rw [hev0, Finset.abs_prod] at h1
    simpa [abs_neg] using h1
  have hmem : inst.sign ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hsplit_S : ∏ σ ∈ NZ, |r σ| = |SignedSqrtSum.eval inst| * ∏ σ ∈ NZ.erase inst.sign, |r σ| := by
    rw [← Finset.mul_prod_erase NZ (fun σ => |r σ|) hmem]
    rfl
  have hcard : (NZ.erase inst.sign).card ≤ 2 ^ inst.n - 1 := by
    have hle : NZ.card ≤ Fintype.card (Fin inst.n → Bool) := Finset.card_le_univ NZ
    have hft : Fintype.card (Fin inst.n → Bool) = 2 ^ inst.n := by simp
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hprod_le : ∏ σ ∈ NZ.erase inst.sign, |r σ| ≤ (2 : ℝ) ^ (K * (2 ^ inst.n - 1)) := by
    calc ∏ σ ∈ NZ.erase inst.sign, |r σ|
        ≤ ∏ _σ ∈ NZ.erase inst.sign, (2 : ℝ) ^ K := by
          apply Finset.prod_le_prod
          · intro σ _; exact abs_nonneg _
          · intro σ _; exact hK σ
      _ = ((2 : ℝ) ^ K) ^ (NZ.erase inst.sign).card := by simp
      _ ≤ ((2 : ℝ) ^ K) ^ (2 ^ inst.n - 1) := by
          gcongr
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      _ = (2 : ℝ) ^ (K * (2 ^ inst.n - 1)) := by rw [← pow_mul]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (K * (2 ^ inst.n - 1)) := by positivity
  rw [inv_le_iff_one_le_mul₀' hpos2]
  calc (1 : ℝ) ≤ |SignedSqrtSum.eval inst| * ∏ σ ∈ NZ.erase inst.sign, |r σ| := by
        rw [← hsplit_S]; exact habs_ge_one
    _ ≤ |SignedSqrtSum.eval inst| * (2 : ℝ) ^ (K * (2 ^ inst.n - 1)) := by
        gcongr
    _ = (2 : ℝ) ^ (K * (2 ^ inst.n - 1)) * |SignedSqrtSum.eval inst| := mul_comm _ _

/-! ### Step 2: Newton iteration for `√D` -/

/-- Rational Newton iterate for `√D` starting from `2^b`. -/
noncomputable def newtonIter (D b : ℕ) : ℕ → ℝ
  | 0 => (2 : ℝ) ^ b
  | k + 1 => (newtonIter D b k + (D : ℝ) / newtonIter D b k) / 2

private lemma newtonIter_ge_sqrt (D b : ℕ) (hD : 0 < D) (hDb : D ≤ 2 ^ b) :
    ∀ k, Real.sqrt (D : ℝ) ≤ newtonIter D b k := by
  intro k
  induction k with
  | zero =>
    simp only [newtonIter]
    have h1 : (D : ℝ) ≤ ((2 : ℝ) ^ b) ^ 2 := by
      have hDb' : (D : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hDb
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  | succ k ih =>
    simp only [newtonIter]
    have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    have hy_pos : 0 < newtonIter D b k := lt_of_lt_of_le hsqrt_pos ih
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hsq_D : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
    have hmul : (newtonIter D b k + (D : ℝ) / newtonIter D b k) * newtonIter D b k =
        newtonIter D b k ^ 2 + (D : ℝ) := by
      field_simp [ne_of_gt hy_pos]
    nlinarith [sq_nonneg (newtonIter D b k - Real.sqrt (D : ℝ))]

private lemma newtonIter_err_step (D b : ℕ) (hD : 0 < D) (hDb : D ≤ 2 ^ b) (k : ℕ) :
    newtonIter D b (k + 1) - Real.sqrt (D : ℝ) =
      (newtonIter D b k - Real.sqrt (D : ℝ)) ^ 2 / (2 * newtonIter D b k) := by
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hy_pos : 0 < newtonIter D b k := lt_of_lt_of_le hsqrt_pos (newtonIter_ge_sqrt D b hD hDb k)
  have hsq_D : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  simp only [newtonIter]
  field_simp [ne_of_gt hy_pos]
  nlinarith

private lemma newtonIter_err_linear (D b : ℕ) (hD : 0 < D) (hDb : D ≤ 2 ^ b) :
    ∀ k, newtonIter D b k - Real.sqrt (D : ℝ) ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [newtonIter, pow_zero, div_one, sub_le_self_iff]
    exact Real.sqrt_nonneg _
  | succ k ih =>
    rw [newtonIter_err_step D b hD hDb k]
    have hge := newtonIter_ge_sqrt D b hD hDb k
    have hsqrt_nn : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
    have hy_pos : 0 < newtonIter D b k :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hD)) hge
    have he_le_y : newtonIter D b k - Real.sqrt (D : ℝ) ≤ newtonIter D b k := by linarith
    have he_nn : 0 ≤ newtonIter D b k - Real.sqrt (D : ℝ) := by linarith
    calc (newtonIter D b k - Real.sqrt (D : ℝ)) ^ 2 / (2 * newtonIter D b k)
        ≤ (newtonIter D b k - Real.sqrt (D : ℝ)) * newtonIter D b k / (2 * newtonIter D b k) := by
          gcongr
          rw [sq]
          exact mul_le_mul_of_nonneg_left he_le_y he_nn
      _ = (newtonIter D b k - Real.sqrt (D : ℝ)) / 2 := by
          field_simp [ne_of_gt hy_pos]
      _ ≤ ((2 : ℝ) ^ b / (2 : ℝ) ^ k) / 2 := by gcongr
      _ = (2 : ℝ) ^ b / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]

private lemma newtonIter_err_quad (D b : ℕ) (hD : 0 < D) (hDb : D ≤ 2 ^ b) :
    ∀ j, newtonIter D b (b + j) - Real.sqrt (D : ℝ) ≤ ((2 : ℝ) ^ (2 ^ j - 1))⁻¹ := by
  intro j
  induction j with
  | zero =>
    simp only [add_zero, pow_zero, Nat.sub_self, inv_one]
    have h := newtonIter_err_linear D b hD hDb b
    rwa [div_self (by positivity : (2 : ℝ) ^ b ≠ 0)] at h
  | succ j ih =>
    rw [show b + (j + 1) = (b + j) + 1 by omega]
    rw [newtonIter_err_step D b hD hDb (b + j)]
    have hge1 : (1 : ℝ) ≤ newtonIter D b (b + j) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hD)
        _ ≤ newtonIter D b (b + j) := newtonIter_ge_sqrt D b hD hDb (b + j)
    have he_nn : 0 ≤ newtonIter D b (b + j) - Real.sqrt (D : ℝ) :=
      sub_nonneg.mpr (newtonIter_ge_sqrt D b hD hDb (b + j))
    calc (newtonIter D b (b + j) - Real.sqrt (D : ℝ)) ^ 2 / (2 * newtonIter D b (b + j))
        ≤ (newtonIter D b (b + j) - Real.sqrt (D : ℝ)) ^ 2 / 2 := by
          gcongr
          linarith
      _ ≤ (((2 : ℝ) ^ (2 ^ j - 1))⁻¹) ^ 2 / 2 := by gcongr
      _ = ((2 : ℝ) ^ (2 ^ (j + 1) - 1))⁻¹ := by
          rw [inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_succ]
          congr 2
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          rw [pow_succ]
          omega

/-! ### Step 3: Computable SLP builder (without dependent casts) -/

/-- Untyped SLP gate used during circuit construction. -/
inductive RawSLPGate where
  | zero
  | one
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)

def RawSLPGate.valid (k : ℕ) : RawSLPGate → Prop
  | .zero => True
  | .one => True
  | .add i j => i < k ∧ j < k
  | .sub i j => i < k ∧ j < k
  | .mul i j => i < k ∧ j < k

/-- Valid array of SLP gates under construction. -/
structure SLPBuilder where
  gates : Array RawSLPGate
  hvalid : ∀ (k : ℕ) (h : k < gates.size), (gates[k]'h).valid k

namespace SLPBuilder

def empty : SLPBuilder := ⟨#[], fun _ h => by simp at h⟩

def push (b : SLPBuilder) (g : RawSLPGate) (hg : g.valid b.gates.size) : SLPBuilder × ℕ :=
  let b' : SLPBuilder :=
    { gates := b.gates.push g
      hvalid := fun k hk => by
        by_cases hlt : k < b.gates.size
        · simp only [Array.getElem_push, hlt, ↓reduceDIte]
          exact b.hvalid k hlt
        · have heq : k = b.gates.size := by
            simp only [Array.size_push] at hk; omega
          subst heq
          simp only [Array.getElem_push, lt_irrefl, ↓reduceDIte]
          exact hg }
  (b', b.gates.size)

def evalWire (b : SLPBuilder) : (idx : ℕ) → idx < b.gates.size → ℤ
  | idx, h =>
    match b.gates[idx]'h with
    | .zero => 0
    | .one => 1
    | .add i j =>
      if hi : i < idx then
        if hj : j < idx then b.evalWire i (lt_trans hi h) + b.evalWire j (lt_trans hj h) else 0
      else 0
    | .sub i j =>
      if hi : i < idx then
        if hj : j < idx then b.evalWire i (lt_trans hi h) - b.evalWire j (lt_trans hj h) else 0
      else 0
    | .mul i j =>
      if hi : i < idx then
        if hj : j < idx then b.evalWire i (lt_trans hi h) * b.evalWire j (lt_trans hj h) else 0
      else 0
termination_by idx => idx

def toGate (k : ℕ) : (g : RawSLPGate) → g.valid k → SLPGate k
  | .zero, _ => .zero
  | .one, _ => .one
  | .add i j, hv => .add ⟨i, hv.1⟩ ⟨j, hv.2⟩
  | .sub i j, hv => .sub ⟨i, hv.1⟩ ⟨j, hv.2⟩
  | .mul i j, hv => .mul ⟨i, hv.1⟩ ⟨j, hv.2⟩

def toSLP (b : SLPBuilder) (out : ℕ) (hout : out < b.gates.size) : SLP where
  numGates := b.gates.size
  hpos := lt_of_le_of_lt (Nat.zero_le out) hout
  gates := fun k => toGate k.1 (b.gates[k.1]'k.2) (b.hvalid k.1 k.2)
  output := ⟨out, hout⟩

lemma toSLP_eval (b : SLPBuilder) (out : ℕ) (hout : out < b.gates.size) :
    (b.toSLP out hout).eval = b.evalWire out hout := by
  unfold SLP.eval
  suffices ∀ (idx : ℕ) (h : idx < b.gates.size),
      (b.toSLP out hout).evalWire idx h = b.evalWire idx h from this out hout
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro h
    rw [SLP.evalWire, evalWire]
    have hgates : (b.toSLP out hout).gates ⟨idx, h⟩ = toGate idx (b.gates[idx]'h) (b.hvalid idx h) := rfl
    rw [hgates]
    let rhs (g : RawSLPGate) : ℤ :=
      match g with
      | .zero => 0
      | .one => 1
      | .add i j => if hi : i < idx then if hj : j < idx then b.evalWire i (lt_trans hi h) + b.evalWire j (lt_trans hj h) else 0 else 0
      | .sub i j => if hi : i < idx then if hj : j < idx then b.evalWire i (lt_trans hi h) - b.evalWire j (lt_trans hj h) else 0 else 0
      | .mul i j => if hi : i < idx then if hj : j < idx then b.evalWire i (lt_trans hi h) * b.evalWire j (lt_trans hj h) else 0 else 0
    have hgen : ∀ (g : RawSLPGate) (hv : g.valid idx),
        (match toGate idx g hv with
        | .zero => (0 : ℤ)
        | .one => 1
        | .add i j => (b.toSLP out hout).evalWire i.1 (lt_trans i.2 h) + (b.toSLP out hout).evalWire j.1 (lt_trans j.2 h)
        | .sub i j => (b.toSLP out hout).evalWire i.1 (lt_trans i.2 h) - (b.toSLP out hout).evalWire j.1 (lt_trans j.2 h)
        | .mul i j => (b.toSLP out hout).evalWire i.1 (lt_trans i.2 h) * (b.toSLP out hout).evalWire j.1 (lt_trans j.2 h)) =
        rhs g := by
      intro g hv
      cases g with
      | zero => rfl
      | one => rfl
      | add i j =>
        dsimp only [toGate, rhs]
        simp only [hv.1, hv.2, ↓reduceDIte]
        exact congrArg₂ (· + ·) (ih i hv.1 _) (ih j hv.2 _)
      | sub i j =>
        dsimp only [toGate, rhs]
        simp only [hv.1, hv.2, ↓reduceDIte]
        exact congrArg₂ (· - ·) (ih i hv.1 _) (ih j hv.2 _)
      | mul i j =>
        dsimp only [toGate, rhs]
        simp only [hv.1, hv.2, ↓reduceDIte]
        exact congrArg₂ (· * ·) (ih i hv.1 _) (ih j hv.2 _)
    have h1 := hgen (b.gates[idx]'h) (b.hvalid idx h)
    refine Eq.trans ?_ (Eq.trans h1 ?_)
    · cases toGate idx (b.gates[idx]'h) (b.hvalid idx h) <;> rfl
    · cases b.gates[idx]'h <;> rfl

lemma push_size (b : SLPBuilder) (g : RawSLPGate) (hg : g.valid b.gates.size) :
    (b.push g hg).1.gates.size = b.gates.size + 1 := by
  simp [push]

lemma evalWire_push_old (b : SLPBuilder) (g : RawSLPGate) (hg : g.valid b.gates.size)
    (idx : ℕ) (h : idx < b.gates.size) :
    (b.push g hg).1.evalWire idx (by rw [push_size]; omega) = b.evalWire idx h := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    rw [evalWire, evalWire]
    have hget : (b.push g hg).1.gates[idx]'(by rw [push_size]; omega) = b.gates[idx]'h := by
      simp [push, Array.getElem_push, h]
    rw [hget]
    cases b.gates[idx]'h with
    | zero => rfl
    | one => rfl
    | add i j =>
      dsimp only
      split_ifs with hi hj
      · exact congrArg₂ (· + ·) (ih i hi _) (ih j hj _)
      · rfl
      · rfl
    | sub i j =>
      dsimp only
      split_ifs with hi hj
      · exact congrArg₂ (· - ·) (ih i hi _) (ih j hj _)
      · rfl
      · rfl
    | mul i j =>
      dsimp only
      split_ifs with hi hj
      · exact congrArg₂ (· * ·) (ih i hi _) (ih j hj _)
      · rfl
      · rfl

lemma evalWire_push_new (b : SLPBuilder) (g : RawSLPGate) (hg : g.valid b.gates.size) :
    (b.push g hg).1.evalWire b.gates.size (by rw [push_size]; omega) =
      match g, hg with
      | .zero, _ => 0
      | .one, _ => 1
      | .add i j, hij => b.evalWire i hij.1 + b.evalWire j hij.2
      | .sub i j, hij => b.evalWire i hij.1 - b.evalWire j hij.2
      | .mul i j, hij => b.evalWire i hij.1 * b.evalWire j hij.2 := by
  rw [evalWire]
  have hget : (b.push g hg).1.gates[b.gates.size]'(by rw [push_size]; omega) = g := by
    simp [push, Array.getElem_push]
  rw [hget]
  cases g with
  | zero => rfl
  | one => rfl
  | add i j =>
    simp only [hg.1, hg.2, ↓reduceDIte]
    exact congrArg₂ (· + ·) (evalWire_push_old b _ hg i hg.1) (evalWire_push_old b _ hg j hg.2)
  | sub i j =>
    simp only [hg.1, hg.2, ↓reduceDIte]
    exact congrArg₂ (· - ·) (evalWire_push_old b _ hg i hg.1) (evalWire_push_old b _ hg j hg.2)
  | mul i j =>
    simp only [hg.1, hg.2, ↓reduceDIte]
    exact congrArg₂ (· * ·) (evalWire_push_old b _ hg i hg.1) (evalWire_push_old b _ hg j hg.2)

/-- `b2` extends `b1` if it has at least as many gates and preserves all wire values of `b1`. -/
def Extends (b1 b2 : SLPBuilder) : Prop :=
  ∃ hle : b1.gates.size ≤ b2.gates.size,
    ∀ (idx : ℕ) (h : idx < b1.gates.size),
      b2.evalWire idx (lt_of_lt_of_le h hle) = b1.evalWire idx h

lemma extends_refl (b : SLPBuilder) : b.Extends b :=
  ⟨le_rfl, fun _ _ => rfl⟩

lemma extends_trans {b1 b2 b3 : SLPBuilder} (h12 : b1.Extends b2) (h23 : b2.Extends b3) :
    b1.Extends b3 :=
  ⟨le_trans h12.1 h23.1, fun idx h => by
    rw [h23.2 idx (lt_of_lt_of_le h h12.1), h12.2 idx h]⟩

lemma extends_push (b : SLPBuilder) (g : RawSLPGate) (hg : g.valid b.gates.size) :
    b.Extends (b.push g hg).1 :=
  ⟨by rw [push_size]; omega, fun idx h => evalWire_push_old b g hg idx h⟩

/-- Result of pushing a single wire (computable, without dependent value index). -/
structure WireRes (b : SLPBuilder) where
  builder : SLPBuilder
  wire : ℕ
  hw : wire < builder.gates.size
  ext : b.Extends builder

def WireRes.val {b : SLPBuilder} (r : WireRes b) : ℤ :=
  r.builder.evalWire r.wire r.hw

def pushZero (b : SLPBuilder) : WireRes b :=
  let p := b.push .zero trivial
  ⟨p.1, b.gates.size, by rw [push_size]; omega, extends_push b .zero trivial⟩

def pushOne (b : SLPBuilder) : WireRes b :=
  let p := b.push .one trivial
  ⟨p.1, b.gates.size, by rw [push_size]; omega, extends_push b .one trivial⟩

def pushAdd (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) : WireRes b :=
  let p := b.push (.add i j) ⟨hi, hj⟩
  ⟨p.1, b.gates.size, by rw [push_size]; omega, extends_push b (.add i j) ⟨hi, hj⟩⟩

def pushSub (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) : WireRes b :=
  let p := b.push (.sub i j) ⟨hi, hj⟩
  ⟨p.1, b.gates.size, by rw [push_size]; omega, extends_push b (.sub i j) ⟨hi, hj⟩⟩

def pushMul (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) : WireRes b :=
  let p := b.push (.mul i j) ⟨hi, hj⟩
  ⟨p.1, b.gates.size, by rw [push_size]; omega, extends_push b (.mul i j) ⟨hi, hj⟩⟩

lemma pushZero_val (b : SLPBuilder) : (pushZero b).val = 0 := evalWire_push_new b .zero trivial
lemma pushOne_val (b : SLPBuilder) : (pushOne b).val = 1 := evalWire_push_new b .one trivial
lemma pushAdd_val (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) :
    (pushAdd b i j hi hj).val = b.evalWire i hi + b.evalWire j hj :=
  evalWire_push_new b (.add i j) ⟨hi, hj⟩
lemma pushSub_val (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) :
    (pushSub b i j hi hj).val = b.evalWire i hi - b.evalWire j hj :=
  evalWire_push_new b (.sub i j) ⟨hi, hj⟩
lemma pushMul_val (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) :
    (pushMul b i j hi hj).val = b.evalWire i hi * b.evalWire j hj :=
  evalWire_push_new b (.mul i j) ⟨hi, hj⟩

/-- Build constant `m : ℕ` in binary using `O(log m)` gates. -/
def buildNat (b : SLPBuilder) : ℕ → WireRes b
  | 0 => pushZero b
  | 1 => pushOne b
  | m + 2 =>
    let rH := buildNat b ((m + 2) / 2)
    let rD := pushAdd rH.builder rH.wire rH.wire rH.hw rH.hw
    if (m + 2) % 2 = 0 then
      ⟨rD.builder, rD.wire, rD.hw, extends_trans rH.ext rD.ext⟩
    else
      let r1 := pushOne rD.builder
      let rA := pushAdd r1.builder rD.wire r1.wire (lt_of_lt_of_le rD.hw r1.ext.1) r1.hw
      ⟨rA.builder, rA.wire, rA.hw,
        extends_trans rH.ext (extends_trans rD.ext (extends_trans r1.ext rA.ext))⟩
termination_by m => m

lemma buildNat_val (b : SLPBuilder) : ∀ m : ℕ, (buildNat b m).val = (m : ℤ)
  | 0 => by simpa [buildNat] using pushZero_val b
  | 1 => by simpa [buildNat] using pushOne_val b
  | m + 2 => by
    have ih := buildNat_val b ((m + 2) / 2)
    by_cases hpar : (m + 2) % 2 = 0
    · simp only [buildNat, hpar, ↓reduceIte, WireRes.val]
      set rH := buildNat b ((m + 2) / 2)
      change (pushAdd rH.builder rH.wire rH.wire rH.hw rH.hw).val = _
      rw [pushAdd_val]
      dsimp only [WireRes.val] at ih
      rw [ih]
      omega
    · simp only [buildNat, hpar, ↓reduceIte, WireRes.val]
      set rH := buildNat b ((m + 2) / 2)
      set rD := pushAdd rH.builder rH.wire rH.wire rH.hw rH.hw
      set r1 := pushOne rD.builder
      change (pushAdd r1.builder rD.wire r1.wire (lt_of_lt_of_le rD.hw r1.ext.1) r1.hw).val = _
      rw [pushAdd_val, r1.ext.2 rD.wire rD.hw]
      change rD.val + r1.val = _
      rw [pushOne_val, pushAdd_val]
      dsimp only [WireRes.val] at ih
      rw [ih]
      omega
termination_by m => m

/-- Build `2^k` by `k` doublings. -/
def buildPow2 (b : SLPBuilder) : ℕ → WireRes b
  | 0 => pushOne b
  | k + 1 =>
    let rP := buildPow2 b k
    let rD := pushAdd rP.builder rP.wire rP.wire rP.hw rP.hw
    ⟨rD.builder, rD.wire, rD.hw, extends_trans rP.ext rD.ext⟩

lemma buildPow2_val (b : SLPBuilder) (k : ℕ) : (buildPow2 b k).val = (2 : ℤ) ^ k := by
  induction k with
  | zero => exact pushOne_val b
  | succ k ih =>
    unfold buildPow2 WireRes.val
    dsimp only
    set rP := buildPow2 b k
    change (pushAdd rP.builder rP.wire rP.wire rP.hw rP.hw).val = _
    rw [pushAdd_val]
    dsimp only [WireRes.val] at ih
    rw [ih, pow_succ]
    ring

/-- Build `x^(2^n)` by `n` repeated squarings. -/
def buildIterSq (b : SLPBuilder) (w : ℕ) (hw : w < b.gates.size) : ℕ → WireRes b
  | 0 => ⟨b, w, hw, extends_refl b⟩
  | n + 1 =>
    let rP := buildIterSq b w hw n
    let rS := pushMul rP.builder rP.wire rP.wire rP.hw rP.hw
    ⟨rS.builder, rS.wire, rS.hw, extends_trans rP.ext rS.ext⟩

lemma buildIterSq_val (b : SLPBuilder) (w : ℕ) (hw : w < b.gates.size) (n : ℕ) :
    (buildIterSq b w hw n).val = (b.evalWire w hw) ^ (2 ^ n) := by
  induction n with
  | zero => simp [buildIterSq, WireRes.val]
  | succ n ih =>
    unfold buildIterSq WireRes.val
    dsimp only
    set rP := buildIterSq b w hw n
    change (pushMul rP.builder rP.wire rP.wire rP.hw rP.hw).val = _
    rw [pushMul_val]
    dsimp only [WireRes.val] at ih
    rw [ih, pow_succ, mul_two, pow_add]

/-- Result of building an integer pair `(N, Q)`. -/
structure PairRes (b : SLPBuilder) where
  builder : SLPBuilder
  wN : ℕ
  wQ : ℕ
  hwN : wN < builder.gates.size
  hwQ : wQ < builder.gates.size
  ext : b.Extends builder

def PairRes.valN {b : SLPBuilder} (r : PairRes b) : ℤ := r.builder.evalWire r.wN r.hwN
def PairRes.valQ {b : SLPBuilder} (r : PairRes b) : ℤ := r.builder.evalWire r.wQ r.hwQ

/-- One integer Newton step `(N, Q) ↦ (N^2 + D * Q^2, 2 * N * Q)`. -/
def newtonStep (b : SLPBuilder) (wD wN wQ : ℕ)
    (hD : wD < b.gates.size) (hN : wN < b.gates.size) (hQ : wQ < b.gates.size) : PairRes b :=
  let rN2 := pushMul b wN wN hN hN
  let rQ2 := pushMul rN2.builder wQ wQ (lt_of_lt_of_le hQ rN2.ext.1) (lt_of_lt_of_le hQ rN2.ext.1)
  let h12 : b.Extends rQ2.builder := extends_trans rN2.ext rQ2.ext
  let rDQ2 := pushMul rQ2.builder wD rQ2.wire (lt_of_lt_of_le hD h12.1) rQ2.hw
  let h13 : b.Extends rDQ2.builder := extends_trans h12 rDQ2.ext
  let rNum := pushAdd rDQ2.builder rN2.wire rDQ2.wire
    (lt_of_lt_of_le rN2.hw (extends_trans rQ2.ext rDQ2.ext).1) rDQ2.hw
  let h14 : b.Extends rNum.builder := extends_trans h13 rNum.ext
  let rNQ := pushMul rNum.builder wN wQ (lt_of_lt_of_le hN h14.1) (lt_of_lt_of_le hQ h14.1)
  let rDen := pushAdd rNQ.builder rNQ.wire rNQ.wire rNQ.hw rNQ.hw
  let h46 : rNum.builder.Extends rDen.builder := extends_trans rNQ.ext rDen.ext
  ⟨rDen.builder, rNum.wire, rDen.wire, lt_of_lt_of_le rNum.hw h46.1, rDen.hw,
    extends_trans h14 h46⟩

lemma newtonStep_vals (b : SLPBuilder) (wD wN wQ : ℕ)
    (hD : wD < b.gates.size) (hN : wN < b.gates.size) (hQ : wQ < b.gates.size) :
    (newtonStep b wD wN wQ hD hN hQ).valN =
      b.evalWire wN hN * b.evalWire wN hN +
      b.evalWire wD hD * (b.evalWire wQ hQ * b.evalWire wQ hQ) ∧
    (newtonStep b wD wN wQ hD hN hQ).valQ =
      2 * (b.evalWire wN hN * b.evalWire wQ hQ) := by
  unfold newtonStep PairRes.valN PairRes.valQ
  dsimp only
  set rN2 := pushMul b wN wN hN hN
  set rQ2 := pushMul rN2.builder wQ wQ (lt_of_lt_of_le hQ rN2.ext.1) (lt_of_lt_of_le hQ rN2.ext.1)
  set h12 : b.Extends rQ2.builder := extends_trans rN2.ext rQ2.ext
  set rDQ2 := pushMul rQ2.builder wD rQ2.wire (lt_of_lt_of_le hD h12.1) rQ2.hw
  set h13 : b.Extends rDQ2.builder := extends_trans h12 rDQ2.ext
  set rNum := pushAdd rDQ2.builder rN2.wire rDQ2.wire
    (lt_of_lt_of_le rN2.hw (extends_trans rQ2.ext rDQ2.ext).1) rDQ2.hw
  set h14 : b.Extends rNum.builder := extends_trans h13 rNum.ext
  set rNQ := pushMul rNum.builder wN wQ (lt_of_lt_of_le hN h14.1) (lt_of_lt_of_le hQ h14.1)
  set rDen := pushAdd rNQ.builder rNQ.wire rNQ.wire rNQ.hw rNQ.hw
  set h46 : rNum.builder.Extends rDen.builder := extends_trans rNQ.ext rDen.ext
  constructor
  · rw [h46.2 rNum.wire rNum.hw]
    change rNum.val = _
    rw [pushAdd_val]
    have hN2 : rDQ2.builder.evalWire rN2.wire
        (lt_of_lt_of_le rN2.hw (extends_trans rQ2.ext rDQ2.ext).1) =
        b.evalWire wN hN * b.evalWire wN hN := by
      rw [(extends_trans rQ2.ext rDQ2.ext).2 rN2.wire rN2.hw]
      exact pushMul_val b wN wN hN hN
    have hDQ2 : rDQ2.builder.evalWire rDQ2.wire rDQ2.hw =
        b.evalWire wD hD * (b.evalWire wQ hQ * b.evalWire wQ hQ) := by
      change rDQ2.val = _
      rw [pushMul_val, h12.2 wD hD]
      have hQ2 : rQ2.builder.evalWire rQ2.wire rQ2.hw = b.evalWire wQ hQ * b.evalWire wQ hQ := by
        change rQ2.val = _
        rw [pushMul_val, rN2.ext.2 wQ hQ]
      rw [hQ2]
    rw [hN2, hDQ2]
  · change rDen.val = _
    rw [pushAdd_val]
    have hNQ : rNQ.builder.evalWire rNQ.wire rNQ.hw = b.evalWire wN hN * b.evalWire wQ hQ := by
      change rNQ.val = _
      rw [pushMul_val, h14.2 wN hN, h14.2 wQ hQ]
    rw [hNQ]
    ring

/-- Build integer pair `(N, Q)` for `newtonIter D bExp steps`. -/
def buildNewton (b : SLPBuilder) (D bExp : ℕ) : ℕ → PairRes b
  | 0 =>
    let rN := buildPow2 b bExp
    let rQ := pushOne rN.builder
    ⟨rQ.builder, rN.wire, rQ.wire, lt_of_lt_of_le rN.hw rQ.ext.1, rQ.hw,
      extends_trans rN.ext rQ.ext⟩
  | steps + 1 =>
    let rPrev := buildNewton b D bExp steps
    let rD := buildNat rPrev.builder D
    let rNext := newtonStep rD.builder rD.wire rPrev.wN rPrev.wQ rD.hw
      (lt_of_lt_of_le rPrev.hwN rD.ext.1) (lt_of_lt_of_le rPrev.hwQ rD.ext.1)
    ⟨rNext.builder, rNext.wN, rNext.wQ, rNext.hwN, rNext.hwQ,
      extends_trans rPrev.ext (extends_trans rD.ext rNext.ext)⟩

lemma buildNewton_spec (b : SLPBuilder) (D bExp : ℕ) (hD : 0 < D) (hDb : D ≤ 2 ^ bExp) :
    ∀ steps,
      0 < (buildNewton b D bExp steps).valQ ∧
      ((buildNewton b D bExp steps).valN : ℝ) / ((buildNewton b D bExp steps).valQ : ℝ) =
        newtonIter D bExp steps
  | 0 => by
    unfold buildNewton PairRes.valN PairRes.valQ
    dsimp only
    set rN := buildPow2 b bExp
    set rQ := pushOne rN.builder
    have hQ : rQ.builder.evalWire rQ.wire rQ.hw = 1 := pushOne_val rN.builder
    have hN : rQ.builder.evalWire rN.wire (lt_of_lt_of_le rN.hw rQ.ext.1) = (2 : ℤ) ^ bExp := by
      rw [rQ.ext.2 rN.wire rN.hw]; exact buildPow2_val b bExp
    rw [hN, hQ]
    exact ⟨by norm_num, by simp [newtonIter]⟩
  | steps + 1 => by
    have ⟨hQ_prev, hrat_prev⟩ := buildNewton_spec b D bExp hD hDb steps
    unfold buildNewton PairRes.valN PairRes.valQ
    dsimp only
    set rPrev := buildNewton b D bExp steps
    set rD := buildNat rPrev.builder D
    have hvals := newtonStep_vals rD.builder rD.wire rPrev.wN rPrev.wQ rD.hw
      (lt_of_lt_of_le rPrev.hwN rD.ext.1) (lt_of_lt_of_le rPrev.hwQ rD.ext.1)
    dsimp only [PairRes.valN, PairRes.valQ] at hvals hQ_prev hrat_prev
    have hDval : rD.builder.evalWire rD.wire rD.hw = (D : ℤ) := buildNat_val rPrev.builder D
    have hNprev_eq : rD.builder.evalWire rPrev.wN (lt_of_lt_of_le rPrev.hwN rD.ext.1) =
        rPrev.builder.evalWire rPrev.wN rPrev.hwN := rD.ext.2 rPrev.wN rPrev.hwN
    have hQprev_eq : rD.builder.evalWire rPrev.wQ (lt_of_lt_of_le rPrev.hwQ rD.ext.1) =
        rPrev.builder.evalWire rPrev.wQ rPrev.hwQ := rD.ext.2 rPrev.wQ rPrev.hwQ
    rw [hDval, hNprev_eq, hQprev_eq] at hvals
    have hy_pos : 0 < newtonIter D bExp steps :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hD))
        (newtonIter_ge_sqrt D bExp hD hDb steps)
    have hQ_posR : (0 : ℝ) < (rPrev.builder.evalWire rPrev.wQ rPrev.hwQ : ℝ) := by exact_mod_cast hQ_prev
    have hN_posR : (0 : ℝ) < (rPrev.builder.evalWire rPrev.wN rPrev.hwN : ℝ) :=
      (div_pos_iff_of_pos_right hQ_posR).mp (hrat_prev.symm ▸ hy_pos)
    have hN_pos : 0 < rPrev.builder.evalWire rPrev.wN rPrev.hwN := by exact_mod_cast hN_posR
    rw [hvals.1, hvals.2]
    refine ⟨by nlinarith, ?_⟩
    simp only [newtonIter]
    rw [← hrat_prev]
    push_cast
    field_simp [ne_of_gt hQ_posR, ne_of_gt hN_posR]

/-- Combine `(N₁, Q₁)` and `(N₂, Q₂)` into `(N₁ Q₂ ± N₂ Q₁, Q₁ Q₂)`. -/
def combineRat (b : SLPBuilder) (wN₁ wQ₁ wN₂ wQ₂ : ℕ)
    (hN₁ : wN₁ < b.gates.size) (hQ₁ : wQ₁ < b.gates.size)
    (hN₂ : wN₂ < b.gates.size) (hQ₂ : wQ₂ < b.gates.size) (sgn : Bool) : PairRes b :=
  let rA := pushMul b wN₁ wQ₂ hN₁ hQ₂
  let rB := pushMul rA.builder wN₂ wQ₁
    (lt_of_lt_of_le hN₂ rA.ext.1) (lt_of_lt_of_le hQ₁ rA.ext.1)
  let h12 : b.Extends rB.builder := extends_trans rA.ext rB.ext
  let rNum := if sgn then
      pushAdd rB.builder rA.wire rB.wire (lt_of_lt_of_le rA.hw rB.ext.1) rB.hw
    else
      pushSub rB.builder rA.wire rB.wire (lt_of_lt_of_le rA.hw rB.ext.1) rB.hw
  let h13 : b.Extends rNum.builder := extends_trans h12 rNum.ext
  let rDen := pushMul rNum.builder wQ₁ wQ₂
    (lt_of_lt_of_le hQ₁ h13.1) (lt_of_lt_of_le hQ₂ h13.1)
  ⟨rDen.builder, rNum.wire, rDen.wire, lt_of_lt_of_le rNum.hw rDen.ext.1, rDen.hw,
    extends_trans h13 rDen.ext⟩

lemma combineRat_vals (b : SLPBuilder) (wN₁ wQ₁ wN₂ wQ₂ : ℕ)
    (hN₁ : wN₁ < b.gates.size) (hQ₁ : wQ₁ < b.gates.size)
    (hN₂ : wN₂ < b.gates.size) (hQ₂ : wQ₂ < b.gates.size) (sgn : Bool) :
    (combineRat b wN₁ wQ₁ wN₂ wQ₂ hN₁ hQ₁ hN₂ hQ₂ sgn).valN =
      (if sgn then
        b.evalWire wN₁ hN₁ * b.evalWire wQ₂ hQ₂ + b.evalWire wN₂ hN₂ * b.evalWire wQ₁ hQ₁
      else
        b.evalWire wN₁ hN₁ * b.evalWire wQ₂ hQ₂ - b.evalWire wN₂ hN₂ * b.evalWire wQ₁ hQ₁) ∧
    (combineRat b wN₁ wQ₁ wN₂ wQ₂ hN₁ hQ₁ hN₂ hQ₂ sgn).valQ =
      b.evalWire wQ₁ hQ₁ * b.evalWire wQ₂ hQ₂ := by
  unfold combineRat PairRes.valN PairRes.valQ
  dsimp only
  set rA := pushMul b wN₁ wQ₂ hN₁ hQ₂
  set rB := pushMul rA.builder wN₂ wQ₁
    (lt_of_lt_of_le hN₂ rA.ext.1) (lt_of_lt_of_le hQ₁ rA.ext.1)
  set h12 : b.Extends rB.builder := extends_trans rA.ext rB.ext
  set rNum := if sgn then
      pushAdd rB.builder rA.wire rB.wire (lt_of_lt_of_le rA.hw rB.ext.1) rB.hw
    else
      pushSub rB.builder rA.wire rB.wire (lt_of_lt_of_le rA.hw rB.ext.1) rB.hw
  set h13 : b.Extends rNum.builder := extends_trans h12 rNum.ext
  set rDen := pushMul rNum.builder wQ₁ wQ₂
    (lt_of_lt_of_le hQ₁ h13.1) (lt_of_lt_of_le hQ₂ h13.1)
  have hAval : rB.builder.evalWire rA.wire (lt_of_lt_of_le rA.hw rB.ext.1) =
      b.evalWire wN₁ hN₁ * b.evalWire wQ₂ hQ₂ := by
    rw [rB.ext.2 rA.wire rA.hw]; exact pushMul_val b wN₁ wQ₂ hN₁ hQ₂
  have hBval : rB.builder.evalWire rB.wire rB.hw = b.evalWire wN₂ hN₂ * b.evalWire wQ₁ hQ₁ := by
    change rB.val = _; rw [pushMul_val, rA.ext.2 wN₂ hN₂, rA.ext.2 wQ₁ hQ₁]
  constructor
  · rw [rDen.ext.2 rNum.wire rNum.hw]
    cases sgn
    · simp only [rNum, Bool.false_eq_true, ↓reduceIte]
      change (pushSub _ _ _ _ _).val = _
      rw [pushSub_val, hAval, hBval]
    · simp only [rNum, ↓reduceIte]
      change (pushAdd _ _ _ _ _).val = _
      rw [pushAdd_val, hAval, hBval]
  · change rDen.val = _
    rw [pushMul_val, h13.2 wQ₁ hQ₁, h13.2 wQ₂ hQ₂]

/-- Accumulate `∑_{i < k} ε_i * y_i` into an integer fraction `(N_A, Q_A)`. -/
def buildNewtonSum (b : SLPBuilder) (inst : SignedSqrtSumInstance)
    (bExp steps : ℕ) : (k : ℕ) → k ≤ inst.n → PairRes b
  | 0, _ =>
    let r0 := pushZero b
    let r1 := pushOne r0.builder
    ⟨r1.builder, r0.wire, r1.wire, lt_of_lt_of_le r0.hw r1.ext.1, r1.hw,
      extends_trans r0.ext r1.ext⟩
  | k + 1, hk =>
    let rPrev := buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)
    let idx : Fin inst.n := ⟨k, hk⟩
    let rTerm := buildNewton rPrev.builder (inst.D idx) bExp steps
    let rComb := combineRat rTerm.builder rPrev.wN rPrev.wQ rTerm.wN rTerm.wQ
      (lt_of_lt_of_le rPrev.hwN rTerm.ext.1) (lt_of_lt_of_le rPrev.hwQ rTerm.ext.1)
      rTerm.hwN rTerm.hwQ (inst.sign idx)
    ⟨rComb.builder, rComb.wN, rComb.wQ, rComb.hwN, rComb.hwQ,
      extends_trans rPrev.ext (extends_trans rTerm.ext rComb.ext)⟩

lemma buildNewtonSum_spec (b : SLPBuilder) (inst : SignedSqrtSumInstance)
    (bExp steps : ℕ) (hDb : ∀ i, inst.D i ≤ 2 ^ bExp) :
    ∀ (k : ℕ) (hk : k ≤ inst.n),
      0 < (buildNewtonSum b inst bExp steps k hk).valQ ∧
      ((buildNewtonSum b inst bExp steps k hk).valN : ℝ) /
        ((buildNewtonSum b inst bExp steps k hk).valQ : ℝ) =
        ∑ i : Fin k, (if inst.sign ⟨i.1, lt_of_lt_of_le i.2 hk⟩ then (1 : ℝ) else -1) *
          newtonIter (inst.D ⟨i.1, lt_of_lt_of_le i.2 hk⟩) bExp steps
  | 0, _ => by
    unfold buildNewtonSum PairRes.valN PairRes.valQ
    dsimp only
    set r0 := pushZero b
    set r1 := pushOne r0.builder
    have h0 : r1.builder.evalWire r0.wire (lt_of_lt_of_le r0.hw r1.ext.1) = 0 := by
      rw [r1.ext.2 r0.wire r0.hw]; exact pushZero_val b
    have h1 : r1.builder.evalWire r1.wire r1.hw = 1 := pushOne_val r0.builder
    rw [h0, h1]
    exact ⟨by norm_num, by simp⟩
  | k + 1, hk => by
    have ⟨hQ_prev, hrat_prev⟩ := buildNewtonSum_spec b inst bExp steps hDb k (Nat.le_of_succ_le hk)
    unfold buildNewtonSum PairRes.valN PairRes.valQ
    dsimp only
    set rPrev := buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)
    set idx : Fin inst.n := ⟨k, hk⟩
    set rTerm := buildNewton rPrev.builder (inst.D idx) bExp steps
    have ⟨hQ_term, hrat_term⟩ :=
      buildNewton_spec rPrev.builder (inst.D idx) bExp (inst.D_pos idx) (hDb idx) steps
    have hvals := combineRat_vals rTerm.builder rPrev.wN rPrev.wQ rTerm.wN rTerm.wQ
      (lt_of_lt_of_le rPrev.hwN rTerm.ext.1) (lt_of_lt_of_le rPrev.hwQ rTerm.ext.1)
      rTerm.hwN rTerm.hwQ (inst.sign idx)
    dsimp only [PairRes.valN, PairRes.valQ] at hvals hQ_prev hrat_prev hQ_term hrat_term
    rw [rTerm.ext.2 rPrev.wN rPrev.hwN, rTerm.ext.2 rPrev.wQ rPrev.hwQ] at hvals
    rw [hvals.1, hvals.2]
    refine ⟨mul_pos hQ_prev hQ_term, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hQ1ne : (rPrev.builder.evalWire rPrev.wQ rPrev.hwQ : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt hQ_prev
    have hQ2ne : (rTerm.builder.evalWire rTerm.wQ rTerm.hwQ : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt hQ_term
    have hsum : (∑ x : Fin k,
        (if inst.sign ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩ then (1 : ℝ) else -1) *
          newtonIter (inst.D ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩) bExp steps) =
        ∑ x : Fin k,
          (if inst.sign ⟨x.castSucc.1, lt_of_lt_of_le x.castSucc.2 hk⟩ then (1 : ℝ) else -1) *
            newtonIter (inst.D ⟨x.castSucc.1, lt_of_lt_of_le x.castSucc.2 hk⟩) bExp steps := rfl
    rw [← hsum, ← hrat_prev]
    have hlast : (⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩ : Fin inst.n) = idx := rfl
    rw [hlast, ← hrat_term]
    cases inst.sign idx <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;>
      field_simp [hQ1ne, hQ2ne] <;> ring

end SLPBuilder

/-! ### Step 4: Parameters and Computable Reduction `SignedSqrtSum ≤_m PosSLP` -/

/-- Upper bound exponent `b ≥ 1` with `D_i ≤ 2^b` for all `i`. -/
def bitBound (inst : SignedSqrtSumInstance) : ℕ :=
  max 1 ((List.finRange inst.n).foldl (fun acc i => max acc (Nat.clog 2 (inst.D i))) 0)

private lemma le_bitBound_foldl (inst : SignedSqrtSumInstance)
    (l : List (Fin inst.n)) (acc : ℕ) :
    acc ≤ l.foldl (fun a j => max a (Nat.clog 2 (inst.D j))) acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left _ _) (ih (max acc (Nat.clog 2 (inst.D x))))

private lemma mem_le_bitBound_foldl (inst : SignedSqrtSumInstance)
    (l : List (Fin inst.n)) (acc : ℕ) (i : Fin inst.n) (hi : i ∈ l) :
    Nat.clog 2 (inst.D i) ≤ l.foldl (fun a j => max a (Nat.clog 2 (inst.D j))) acc := by
  induction l generalizing acc with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hmem
    · exact le_trans (le_max_right _ _) (le_bitBound_foldl inst xs (max acc (Nat.clog 2 (inst.D i))))
    · exact ih (max acc (Nat.clog 2 (inst.D x))) hmem

private lemma D_le_two_pow_bitBound (inst : SignedSqrtSumInstance) (i : Fin inst.n) :
    inst.D i ≤ 2 ^ bitBound inst := by
  have h1 : Nat.clog 2 (inst.D i) ≤ bitBound inst :=
    le_trans (mem_le_bitBound_foldl inst (List.finRange inst.n) 0 i (List.mem_finRange i)) (le_max_right _ _)
  calc inst.D i ≤ 2 ^ Nat.clog 2 (inst.D i) := Nat.le_pow_clog (by norm_num) (inst.D i)
    _ ≤ 2 ^ bitBound inst := Nat.pow_le_pow_right (by norm_num) h1

/-- Reduction from `SignedSqrtSum` to `PosSLP` (Lemma 7.2). -/
def signedSqrtSumToPosSLP (inst : SignedSqrtSumInstance) : SLP :=
  if inst.n = 0 then
    let r := SLPBuilder.pushOne SLPBuilder.empty
    r.builder.toSLP r.wire r.hw
  else
    let bExp := bitBound inst
    let K := bExp + Nat.clog 2 (inst.n + 1) + 2
    let rSteps := inst.n + Nat.clog 2 (K + 1) + 3
    let rSum := SLPBuilder.buildNewtonSum SLPBuilder.empty inst bExp (bExp + rSteps) inst.n le_rfl
    let r2K := SLPBuilder.buildPow2 rSum.builder K
    let rR := SLPBuilder.buildIterSq r2K.builder r2K.wire r2K.hw inst.n
    let hSumR : rSum.builder.Extends rR.builder := SLPBuilder.extends_trans r2K.ext rR.ext
    let r2R := SLPBuilder.pushAdd rR.builder rR.wire rR.wire rR.hw rR.hw
    let hSum2R : rSum.builder.Extends r2R.builder := SLPBuilder.extends_trans hSumR r2R.ext
    let rProd := SLPBuilder.pushMul r2R.builder r2R.wire rSum.wN r2R.hw
      (lt_of_lt_of_le rSum.hwN hSum2R.1)
    let hSumProd : rSum.builder.Extends rProd.builder := SLPBuilder.extends_trans hSum2R rProd.ext
    let rOut := SLPBuilder.pushAdd rProd.builder rProd.wire rSum.wQ rProd.hw
      (lt_of_lt_of_le rSum.hwQ hSumProd.1)
    rOut.builder.toSLP rOut.wire rOut.hw

/-- Lemma 7.2: `SignedSqrtSum ≤_m PosSLP`. -/
theorem lem_signed_posslp (inst : SignedSqrtSumInstance) :
    PosSLP.Accepted (signedSqrtSumToPosSLP inst) ↔ SignedSqrtSum.Accepted inst := by
  unfold PosSLP.Accepted SignedSqrtSum.Accepted signedSqrtSumToPosSLP
  by_cases hn : inst.n = 0
  · simp only [hn, ↓reduceIte]
    rw [SLPBuilder.toSLP_eval]
    change 0 < (SLPBuilder.pushOne SLPBuilder.empty).val ↔ _
    rw [SLPBuilder.pushOne_val]
    have hS : SignedSqrtSum.eval inst = 0 := by
      unfold SignedSqrtSum.eval
      have : IsEmpty (Fin inst.n) := by rw [hn]; infer_instance
      simp
    rw [hS]
    norm_num
  · simp only [hn, ↓reduceIte]
    set bExp := bitBound inst
    set K := bExp + Nat.clog 2 (inst.n + 1) + 2
    set p := K * 2 ^ inst.n
    set rSteps := inst.n + Nat.clog 2 (K + 1) + 3
    set rSum := SLPBuilder.buildNewtonSum SLPBuilder.empty inst bExp (bExp + rSteps) inst.n le_rfl
    set r2K := SLPBuilder.buildPow2 rSum.builder K
    set rR := SLPBuilder.buildIterSq r2K.builder r2K.wire r2K.hw inst.n
    set hSumR : rSum.builder.Extends rR.builder := SLPBuilder.extends_trans r2K.ext rR.ext
    set r2R := SLPBuilder.pushAdd rR.builder rR.wire rR.wire rR.hw rR.hw
    set hSum2R : rSum.builder.Extends r2R.builder := SLPBuilder.extends_trans hSumR r2R.ext
    set rProd := SLPBuilder.pushMul r2R.builder r2R.wire rSum.wN r2R.hw
      (lt_of_lt_of_le rSum.hwN hSum2R.1)
    set hSumProd : rSum.builder.Extends rProd.builder := SLPBuilder.extends_trans hSum2R rProd.ext
    set rOut := SLPBuilder.pushAdd rProd.builder rProd.wire rSum.wQ rProd.hw
      (lt_of_lt_of_le rSum.hwQ hSumProd.1)
    rw [SLPBuilder.toSLP_eval]
    set NA : ℤ := rSum.valN
    set QA : ℤ := rSum.valQ
    have ⟨hQA_pos, hA_eq⟩ := SLPBuilder.buildNewtonSum_spec SLPBuilder.empty inst bExp (bExp + rSteps)
      (D_le_two_pow_bitBound inst) inst.n le_rfl
    have hOutVal : rOut.builder.evalWire rOut.wire rOut.hw = 2 * (2 : ℤ) ^ p * NA + QA := by
      change rOut.val = _
      rw [SLPBuilder.pushAdd_val, hSumProd.2 rSum.wQ rSum.hwQ]
      have hProdVal : rProd.builder.evalWire rProd.wire rProd.hw = 2 * (2 : ℤ) ^ p * NA := by
        change rProd.val = _
        rw [SLPBuilder.pushMul_val, hSum2R.2 rSum.wN rSum.hwN]
        have h2Rval : r2R.builder.evalWire r2R.wire r2R.hw = 2 * (2 : ℤ) ^ p := by
          change r2R.val = _
          rw [SLPBuilder.pushAdd_val]
          have hRval : rR.builder.evalWire rR.wire rR.hw = (2 : ℤ) ^ p := by
            change rR.val = _
            rw [SLPBuilder.buildIterSq_val]
            have h2Kval : r2K.builder.evalWire r2K.wire r2K.hw = (2 : ℤ) ^ K :=
              SLPBuilder.buildPow2_val rSum.builder K
            rw [h2Kval, ← pow_mul]
          rw [hRval]; ring
        rw [h2Rval]
        rfl
      rw [hProdVal]
      rfl
    rw [hOutVal]
    set A : ℝ := ∑ i : Fin inst.n,
      (if inst.sign i then (1 : ℝ) else -1) * newtonIter (inst.D i) bExp (bExp + rSteps)
    have hQA_posR : (0 : ℝ) < (QA : ℝ) := by exact_mod_cast hQA_pos
    have hiff_A : (0 : ℤ) < 2 * (2 : ℤ) ^ p * NA + QA ↔ -((2 : ℝ) ^ (p + 1))⁻¹ < A := by
      have h1 : (0 : ℤ) < 2 * (2 : ℤ) ^ p * NA + QA ↔
          (0 : ℝ) < 2 * (2 : ℝ) ^ p * (NA : ℝ) + (QA : ℝ) := by
        constructor <;> intro h <;> exact_mod_cast h
      rw [h1, ← hA_eq]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
      rw [neg_lt_iff_pos_add, inv_eq_one_div, add_comm]
      have hcomb : (NA : ℝ) / (QA : ℝ) + 1 / (2 : ℝ) ^ (p + 1) =
          (2 * (2 : ℝ) ^ p * (NA : ℝ) + (QA : ℝ)) / ((QA : ℝ) * (2 : ℝ) ^ (p + 1)) := by
        rw [pow_succ']
        field_simp [ne_of_gt hQA_posR, ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)]
      rw [hcomb, div_pos_iff_of_pos_right (mul_pos hQA_posR h2p)]
      constructor <;> intro h <;> linarith
    rw [hiff_A]
    set S : ℝ := SignedSqrtSum.eval inst
    have hK_bound : ∀ σ : Fin inst.n → Bool,
        |∑ i : Fin inst.n, (if σ i then (1 : ℝ) else -1) * Real.sqrt (inst.D i : ℝ)| ≤ (2 : ℝ) ^ K := by
      intro σ
      calc |∑ i : Fin inst.n, (if σ i then (1 : ℝ) else -1) * Real.sqrt (inst.D i : ℝ)|
          ≤ ∑ i : Fin inst.n, |(if σ i then (1 : ℝ) else -1) * Real.sqrt (inst.D i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin inst.n, (2 : ℝ) ^ bExp := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsgn : |(if σ i then (1 : ℝ) else -1)| = 1 := by cases σ i <;> norm_num
            rw [hsgn, one_mul]
            have hDle : (inst.D i : ℝ) ≤ ((2 : ℝ) ^ bExp) ^ 2 := by
              have h1 : (inst.D i : ℝ) ≤ (2 : ℝ) ^ bExp := by exact_mod_cast D_le_two_pow_bitBound inst i
              have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ bExp := one_le_pow₀ (by norm_num)
              nlinarith
            exact Real.sqrt_le_iff.mpr ⟨by positivity, hDle⟩
        _ = (inst.n : ℝ) * (2 : ℝ) ^ bExp := by simp
        _ ≤ (2 : ℝ) ^ (Nat.clog 2 (inst.n + 1)) * (2 : ℝ) ^ bExp := by
            gcongr
            have h1 : inst.n ≤ 2 ^ Nat.clog 2 (inst.n + 1) :=
              le_trans (Nat.le_succ inst.n) (Nat.le_pow_clog (by norm_num) (inst.n + 1))
            exact_mod_cast h1
        _ = (2 : ℝ) ^ (Nat.clog 2 (inst.n + 1) + bExp) := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ K := by
            gcongr
            · norm_num
            · omega
    have hAS : |A - S| < ((2 : ℝ) ^ (p + 2))⁻¹ := by
      have hdiff : A - S = ∑ i : Fin inst.n,
          (if inst.sign i then (1 : ℝ) else -1) *
            (newtonIter (inst.D i) bExp (bExp + rSteps) - Real.sqrt (inst.D i : ℝ)) := by
        simp only [A, S, SignedSqrtSum.eval, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hdiff]
      have hle1 : |∑ i : Fin inst.n, (if inst.sign i then (1 : ℝ) else -1) *
            (newtonIter (inst.D i) bExp (bExp + rSteps) - Real.sqrt (inst.D i : ℝ))| ≤
          (inst.n : ℝ) * ((2 : ℝ) ^ (2 ^ rSteps - 1))⁻¹ := by
        calc |∑ i : Fin inst.n, (if inst.sign i then (1 : ℝ) else -1) *
              (newtonIter (inst.D i) bExp (bExp + rSteps) - Real.sqrt (inst.D i : ℝ))|
            ≤ ∑ i : Fin inst.n, |(if inst.sign i then (1 : ℝ) else -1) *
                (newtonIter (inst.D i) bExp (bExp + rSteps) - Real.sqrt (inst.D i : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin inst.n, ((2 : ℝ) ^ (2 ^ rSteps - 1))⁻¹ := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              have hsgn : |(if inst.sign i then (1 : ℝ) else -1)| = 1 := by cases inst.sign i <;> norm_num
              rw [hsgn, one_mul, abs_of_nonneg (sub_nonneg.mpr
                (newtonIter_ge_sqrt (inst.D i) bExp (inst.D_pos i) (D_le_two_pow_bitBound inst i) _))]
              exact newtonIter_err_quad (inst.D i) bExp (inst.D_pos i) (D_le_two_pow_bitBound inst i) rSteps
          _ = (inst.n : ℝ) * ((2 : ℝ) ^ (2 ^ rSteps - 1))⁻¹ := by simp
      have h2r : 8 * p ≤ 2 ^ rSteps := by
        have hK1 : K ≤ 2 ^ Nat.clog 2 (K + 1) :=
          le_trans (Nat.le_succ K) (Nat.le_pow_clog (by norm_num) (K + 1))
        calc 8 * p = 8 * (K * 2 ^ inst.n) := rfl
          _ ≤ 8 * (2 ^ Nat.clog 2 (K + 1) * 2 ^ inst.n) := by gcongr
          _ = 2 ^ (inst.n + Nat.clog 2 (K + 1) + 3) := by
              rw [pow_add, pow_add]; ring
          _ = 2 ^ rSteps := rfl
      have hp_ge : 3 ≤ p := by
        have hb1 : 1 ≤ bExp := le_max_left _ _
        have hK3 : 3 ≤ K := by omega
        have h2n1 : 1 ≤ 2 ^ inst.n := Nat.one_le_two_pow
        exact le_trans hK3 (Nat.le_mul_of_pos_right K h2n1)
      have hn_lt : (inst.n : ℝ) < (2 : ℝ) ^ p := by
        have h1 : inst.n < 2 ^ inst.n := Nat.lt_two_pow_self
        have hK1 : 1 ≤ K := by omega
        have h2 : inst.n ≤ p := le_trans (le_of_lt h1) (Nat.le_mul_of_pos_left (2 ^ inst.n) hK1)
        exact_mod_cast lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
      have hexp : p + (p + 2) ≤ 2 ^ rSteps - 1 := by omega
      calc |∑ i : Fin inst.n, (if inst.sign i then (1 : ℝ) else -1) *
            (newtonIter (inst.D i) bExp (bExp + rSteps) - Real.sqrt (inst.D i : ℝ))|
          ≤ (inst.n : ℝ) * ((2 : ℝ) ^ (2 ^ rSteps - 1))⁻¹ := hle1
        _ < (2 : ℝ) ^ p * ((2 : ℝ) ^ (2 ^ rSteps - 1))⁻¹ := by gcongr
        _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + (p + 2)))⁻¹ := by
            gcongr
            norm_num
        _ = ((2 : ℝ) ^ (p + 2))⁻¹ := by
            rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hpow_step : ((2 : ℝ) ^ (p + 2))⁻¹ < ((2 : ℝ) ^ (p + 1))⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    constructor
    · intro hA
      by_contra hS_neg
      push Not at hS_neg
      have hgap := signed_radical_gap inst K hK_bound (ne_of_lt hS_neg)
      have hgap_p : ((2 : ℝ) ^ p)⁻¹ ≤ -S := by
        have habs : |S| = -S := abs_of_neg hS_neg
        rw [← habs]
        refine le_trans ?_ hgap
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        gcongr
        · norm_num
        · exact Nat.mul_le_mul_left K (Nat.sub_le _ _)
      have hA_le : A < -((2 : ℝ) ^ (p + 1))⁻¹ := by
        have h1 : A - S < ((2 : ℝ) ^ (p + 2))⁻¹ := lt_of_le_of_lt (le_abs_self _) hAS
        have h2 : ((2 : ℝ) ^ (p + 1))⁻¹ + ((2 : ℝ) ^ (p + 2))⁻¹ < ((2 : ℝ) ^ p)⁻¹ := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          rw [pow_add, pow_add, mul_inv, mul_inv]
          norm_num
          linarith [inv_pos.mpr hpos]
        linarith
      linarith
    · intro hS_nn
      have h1 : -(A - S) < ((2 : ℝ) ^ (p + 2))⁻¹ := lt_of_le_of_lt (neg_le_abs _) hAS
      linarith

/-! ### Corollary 7.3 (`PlanarSqrtSum ≤_m PosSLP`) -/

/-- Convert a `PlanarSqrtSumInstance` into a `SignedSqrtSumInstance` by dropping `coeff = 0`
terms and absorbing `coeff^2` into the radicand `a^2 + b^2`. -/
def planarSqrtSumToSignedSqrtSum (inst : PlanarSqrtSumInstance) : SignedSqrtSumInstance :=
  let nonzeroTerms := inst.terms.filter (fun t => t.coeff ≠ 0)
  { n := nonzeroTerms.length
    D := fun i =>
      let t := nonzeroTerms.get i
      t.coeff.natAbs ^ 2 * (t.a.natAbs ^ 2 + t.b.natAbs ^ 2)
    D_pos := fun i => by
      have hmem : nonzeroTerms.get i ∈ nonzeroTerms := List.get_mem _ _
      have hc : (nonzeroTerms.get i).coeff ≠ 0 := by
        simpa [nonzeroTerms] using (List.mem_filter.mp hmem).2
      have hcpos : 0 < (nonzeroTerms.get i).coeff.natAbs := Int.natAbs_pos.mpr hc
      have hab : 0 < (nonzeroTerms.get i).a.natAbs ^ 2 + (nonzeroTerms.get i).b.natAbs ^ 2 := by
        rcases (nonzeroTerms.get i).nonzero with ha | hb
        · have := Int.natAbs_pos.mpr ha; positivity
        · have := Int.natAbs_pos.mpr hb; positivity
      positivity
    sign := fun i => decide (0 < (nonzeroTerms.get i).coeff) }

theorem planarSqrtSumToSignedSqrtSum_eval (inst : PlanarSqrtSumInstance) :
    SignedSqrtSum.eval (planarSqrtSumToSignedSqrtSum inst) =
    (inst.terms.map fun t =>
      (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum := by
  unfold SignedSqrtSum.eval planarSqrtSumToSignedSqrtSum
  set nz := inst.terms.filter (fun t => t.coeff ≠ 0)
  have h1 : ∑ i : Fin nz.length,
      (if decide (0 < (nz.get i).coeff) then (1 : ℝ) else -1) *
        Real.sqrt ((((nz.get i).coeff.natAbs ^ 2 *
          ((nz.get i).a.natAbs ^ 2 + (nz.get i).b.natAbs ^ 2)) : ℕ) : ℝ) =
      (nz.map fun t => (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum := by
    rw [Fin.sum_univ_def]
    conv_rhs => rw [← List.map_get_finRange nz]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    have hmem : nz.get i ∈ nz := List.get_mem _ _
    have hcne : (nz.get i).coeff ≠ 0 := by
      simpa [nz] using (List.mem_filter.mp hmem).2
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hab : ((nz.get i).a.natAbs : ℝ) ^ 2 + ((nz.get i).b.natAbs : ℝ) ^ 2 =
        ((nz.get i).a : ℝ) ^ 2 + ((nz.get i).b : ℝ) ^ 2 := by
      have ha : ((nz.get i).a.natAbs : ℝ) ^ 2 = ((nz.get i).a : ℝ) ^ 2 := by
        have h := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq (nz.get i).a)
        simp only [Int.cast_pow, Int.cast_natCast] at h
        exact h
      have hb : ((nz.get i).b.natAbs : ℝ) ^ 2 = ((nz.get i).b : ℝ) ^ 2 := by
        have h := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq (nz.get i).b)
        simp only [Int.cast_pow, Int.cast_natCast] at h
        exact h
      rw [ha, hb]
    rw [hab, ← mul_assoc]
    congr 1
    by_cases hpos : 0 < (nz.get i).coeff
    · simp only [hpos, decide_true, ↓reduceIte, one_mul]
      have hnat : ((nz.get i).coeff.natAbs : ℤ) = (nz.get i).coeff :=
        Int.natAbs_of_nonneg (le_of_lt hpos)
      simpa using congrArg (Int.cast (R := ℝ)) hnat
    · have hneg : (nz.get i).coeff < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcne
      simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnat : ((nz.get i).coeff.natAbs : ℤ) = -(nz.get i).coeff :=
        Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      have hnatR : ((nz.get i).coeff.natAbs : ℝ) = -((nz.get i).coeff : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) hnat
      rw [hnatR]
      ring
  rw [h1]
  have hfilter : ∀ (l : List PlanarSqrtSumTerm),
      ((l.filter (fun t => decide (t.coeff ≠ 0))).map fun t =>
        (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum =
      (l.map fun t =>
        (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih =>
      by_cases hc : t.coeff = 0
      · simp only [List.filter_cons, hc, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Int.cast_zero,
          zero_mul, zero_add]
        exact ih
      · simp only [List.filter_cons, ne_eq, hc, not_false_eq_true, decide_true,
          ↓reduceIte, List.map_cons, List.sum_cons]
        rw [ih]
  exact hfilter inst.terms

/-- Corollary 7.3: `PlanarSqrtSum ≤_m PosSLP`. -/
theorem cor_planarSqrtSum_le_PosSLP (inst : PlanarSqrtSumInstance) :
    PosSLP.Accepted (signedSqrtSumToPosSLP (planarSqrtSumToSignedSqrtSum inst)) ↔
    PlanarSqrtSum.Accepted inst := by
  rw [lem_signed_posslp]
  unfold SignedSqrtSum.Accepted PlanarSqrtSum.Accepted
  rw [planarSqrtSumToSignedSqrtSum_eval]

end SignedPosSLP

/-! ## Section 7.3: Theorem 7.5 (Translations-only CONN via 3-Partition) -/

section TranslationsOnly

/-- An instance of 3-Partition: positive integers `a_1, ..., a_{3k}` summing to `k * B` with `k ≥ 1`, `B ≥ 3`. -/
structure ThreePartitionInstance where
  k : ℕ
  hk : 1 ≤ k
  B : ℕ
  hB : 3 ≤ B
  a : Fin (3 * k) → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  hsum : ∑ i : Fin (3 * k), a i = k * B

/-- Acceptance of a 3-Partition instance: partition `{0, ..., 3k-1}` into `k` groups each summing to `B`. -/
def ThreePartition.Accepted (inst : ThreePartitionInstance) : Prop :=
  ∃ part : Fin (3 * inst.k) → Fin inst.k,
    ∀ r : Fin inst.k, ∑ i ∈ Finset.univ.filter (fun i => part i = r), inst.a i = inst.B

/-- Closed axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]`. -/
def rectBox (x₀ x₁ y₀ y₁ : ℝ) : Set (ℝ × ℝ) :=
  {p | x₀ ≤ p.1 ∧ p.1 ≤ x₁ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₁}

/-- Open axis-aligned rectangle `(x₀, x₁) × (y₀, y₁)`. -/
def openRectBox (x₀ x₁ y₀ y₁ : ℝ) : Set (ℝ × ℝ) :=
  {p | x₀ < p.1 ∧ p.1 < x₁ ∧ y₀ < p.2 ∧ p.2 < y₁}

/-- Translate a planar set by `t : ℝ × ℝ`. -/
def translateSet (t : ℝ × ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1 + t.1, p.2 + t.2)) '' S

/-- Feasibility of a translation-only assembly of pieces `P₀, P₁, ..., P_m`:
pairwise disjoint interiors and connected interior of the union. -/
def TranslationAssembly {m : ℕ} (P₀ : Set (ℝ × ℝ)) (P : Fin m → Set (ℝ × ℝ))
    (t₀ : ℝ × ℝ) (t : Fin m → ℝ × ℝ) : Prop :=
  let Q₀ := translateSet t₀ P₀
  let Q := fun i => translateSet (t i) (P i)
  (∀ i, Disjoint (interior Q₀) (interior (Q i))) ∧
  (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
  IsConnected (interior (Q₀ ∪ ⋃ i, Q i))

/-- Parameters `W = 4B`, `H = 4k`, `L = W + H + 8` of the 3-Partition reduction. -/
def threePartitionW (inst : ThreePartitionInstance) : ℝ := 4 * (inst.B : ℝ)
def threePartitionH (inst : ThreePartitionInstance) : ℝ := 4 * (inst.k : ℝ)
def threePartitionL (inst : ThreePartitionInstance) : ℝ :=
  threePartitionW inst + threePartitionH inst + 8

/-- Cavity `C = [0, W] × [0, H]`. -/
def threePartitionC (inst : ThreePartitionInstance) : Set (ℝ × ℝ) :=
  rectBox 0 (threePartitionW inst) 0 (threePartitionH inst)

/-- Outer diamond `Δ = {(x, y) : |x| + |y| ≤ 2L}`. -/
def threePartitionDelta (inst : ThreePartitionInstance) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| + |p.2| ≤ 2 * threePartitionL inst}

/-- Open diamond `{(x, y) : |x| + |y| < 2L}`. -/
def threePartitionOpenDelta (inst : ThreePartitionInstance) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| + |p.2| < 2 * threePartitionL inst}

/-- Diagonal slit `S = {(x, y) ∈ Δ : y ≥ H ∧ 2 ≤ x - (y - H) ≤ 4}`. -/
def threePartitionSlit (inst : ThreePartitionInstance) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ threePartitionDelta inst ∧ threePartitionH inst ≤ p.2 ∧
    2 ≤ p.1 - (p.2 - threePartitionH inst) ∧ p.1 - (p.2 - threePartitionH inst) ≤ 4}

/-- Open slit `{(x, y) ∈ openDelta : y > H ∧ 2 < x - (y - H) < 4}`. -/
def threePartitionOpenSlit (inst : ThreePartitionInstance) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ threePartitionOpenDelta inst ∧ threePartitionH inst < p.2 ∧
    2 < p.1 - (p.2 - threePartitionH inst) ∧ p.1 - (p.2 - threePartitionH inst) < 4}

/-- Frame polygon `P₀ = cl(Δ \ (C ∪ S))`. -/
def threePartitionFrame (inst : ThreePartitionInstance) : Set (ℝ × ℝ) :=
  closure (threePartitionDelta inst \ (threePartitionC inst ∪ threePartitionSlit inst))

/-- Piece `P_i = [0, 4 a_i] × [0, 4]`. -/
def threePartitionRect (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) : Set (ℝ × ℝ) :=
  rectBox 0 (4 * (inst.a i : ℝ)) 0 4

/-! ### Elementary topological helpers for `ℝ × ℝ` -/

private lemma isClosed_rectBox (x₀ x₁ y₀ y₁ : ℝ) : IsClosed (rectBox x₀ x₁ y₀ y₁) := by
  have heq : rectBox x₀ x₁ y₀ y₁ = Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := by
    ext ⟨x, y⟩; simp only [rectBox, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc]; tauto
  rw [heq]
  exact isClosed_Icc.prod isClosed_Icc

private lemma isOpen_openRectBox (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (openRectBox x₀ x₁ y₀ y₁) := by
  have heq : openRectBox x₀ x₁ y₀ y₁ = Set.Ioo x₀ x₁ ×ˢ Set.Ioo y₀ y₁ := by
    ext ⟨x, y⟩; simp only [openRectBox, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]; tauto
  rw [heq]
  exact isOpen_Ioo.prod isOpen_Ioo

private lemma interior_rectBox (x₀ x₁ y₀ y₁ : ℝ) :
    interior (rectBox x₀ x₁ y₀ y₁) = openRectBox x₀ x₁ y₀ y₁ := by
  have heq : rectBox x₀ x₁ y₀ y₁ = Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := by
    ext ⟨x, y⟩; simp only [rectBox, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc]; tauto
  have heq' : openRectBox x₀ x₁ y₀ y₁ = Set.Ioo x₀ x₁ ×ˢ Set.Ioo y₀ y₁ := by
    ext ⟨x, y⟩; simp only [openRectBox, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]; tauto
  rw [heq, heq', interior_prod_eq, interior_Icc, interior_Icc]

private lemma translateSet_rectBox (t : ℝ × ℝ) (x₀ x₁ y₀ y₁ : ℝ) :
    translateSet t (rectBox x₀ x₁ y₀ y₁) = rectBox (x₀ + t.1) (x₁ + t.1) (y₀ + t.2) (y₁ + t.2) := by
  ext ⟨x, y⟩
  simp only [translateSet, rectBox, Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(x - t.1, y - t.2), ⟨by linarith, by linarith, by linarith, by linarith⟩, by ring, by ring⟩

private lemma translateSet_zero (S : Set (ℝ × ℝ)) : translateSet (0, 0) S = S := by
  ext ⟨x, y⟩
  simp [translateSet]

private def translateHomeo (t : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := fun p => (p.1 + t.1, p.2 + t.2)
  invFun := fun p => (p.1 - t.1, p.2 - t.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> ring
  right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> ring
  continuous_toFun := (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)

private lemma translationAssembly_shift {m : ℕ} (P₀ : Set (ℝ × ℝ)) (P : Fin m → Set (ℝ × ℝ))
    (t₀ : ℝ × ℝ) (t : Fin m → ℝ × ℝ)
    (h : TranslationAssembly P₀ P t₀ t) :
    TranslationAssembly P₀ P (0, 0) (fun i => ((t i).1 - t₀.1, (t i).2 - t₀.2)) := by
  let e := translateHomeo (-t₀.1, -t₀.2)
  have he_apply : ∀ p : ℝ × ℝ, e p = (p.1 + -t₀.1, p.2 + -t₀.2) := fun _ => rfl
  have himg : ∀ (s : ℝ × ℝ) (S : Set (ℝ × ℝ)),
      e '' translateSet s S = translateSet (s.1 - t₀.1, s.2 - t₀.2) S := by
    intro s S
    ext ⟨x, y⟩
    simp only [translateSet, Set.mem_image, he_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨a, b⟩, hab, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨(a, b), hab, by ring, by ring⟩
    · rintro ⟨⟨a, b⟩, hab, hx, hy⟩
      exact ⟨(a + s.1, b + s.2), ⟨(a, b), hab, rfl⟩, by linarith, by linarith⟩
  have hQ0 : e '' translateSet t₀ P₀ = translateSet (0, 0) P₀ := by
    rw [himg]; simp
  rcases h with ⟨h0, hij, hconn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hd : Disjoint (e '' interior (translateSet t₀ P₀))
        (e '' interior (translateSet (t i) (P i))) :=
      Set.disjoint_image_of_injective e.injective (h0 i)
    rw [e.image_interior, e.image_interior, hQ0, himg] at hd
    exact hd
  · intro i j hne
    have hd : Disjoint (e '' interior (translateSet (t i) (P i)))
        (e '' interior (translateSet (t j) (P j))) :=
      Set.disjoint_image_of_injective e.injective (hij i j hne)
    rw [e.image_interior, e.image_interior, himg, himg] at hd
    exact hd
  · have hc : IsConnected (e '' interior (translateSet t₀ P₀ ∪ ⋃ i, translateSet (t i) (P i))) :=
      hconn.image e e.continuous.continuousOn
    rw [e.image_interior, Set.image_union, Set.image_iUnion, hQ0] at hc
    simpa only [himg] using hc

/-- Punctured open square `(-r, r)^2 \ {(0, 0)}` in `ℝ × ℝ` is path-connected. -/
private lemma isConnected_punctured_box (p : ℝ × ℝ) (r : ℝ) (hr : 0 < r) :
    IsConnected ({q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p}) := by
  let S := {q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p}
  -- Connect any point `q ∈ S` to `p + (r/2, 0)` along axis-aligned segments avoiding `p`.
  have hbase : (p.1 + r / 2, p.2) ∈ S := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [abs_of_pos (by linarith : 0 < r / 2)]; linarith
    · simp [hr]
    · intro h; have := congrArg Prod.fst h; dsimp at this; linarith
  have hseg : ∀ a b : ℝ × ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) ∈ S) → JoinedIn S a b := by
    intro a b hab
    let γ : Path a b :=
      { toFun := fun t => ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1,
                           (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2)
        continuous_toFun := by
          have hc : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
          exact (((continuous_const.sub hc).mul continuous_const).add
            (hc.mul continuous_const)).prodMk
            (((continuous_const.sub hc).mul continuous_const).add
            (hc.mul continuous_const))
        source' := by simp
        target' := by simp }
    exact ⟨γ, fun t => hab t t.2⟩
  have hbox_seg : ∀ a b : ℝ × ℝ,
      |a.1 - p.1| < r → |a.2 - p.2| < r →
      |b.1 - p.1| < r → |b.2 - p.2| < r →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) ≠ p) →
      JoinedIn S a b := by
    intro a b ha1 ha2 hb1 hb2 hne
    apply hseg a b
    intro t ht
    refine ⟨⟨?_, ?_⟩, hne t ht⟩
    · have h1 : (1 - t) * a.1 + t * b.1 - p.1 = (1 - t) * (a.1 - p.1) + t * (b.1 - p.1) := by ring
      rw [h1]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc |(1 - t) * (a.1 - p.1) + t * (b.1 - p.1)|
          ≤ |(1 - t) * (a.1 - p.1)| + |t * (b.1 - p.1)| := abs_add_le _ _
        _ = (1 - t) * |a.1 - p.1| + t * |b.1 - p.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ < (1 - t) * r + t * r := by
            rcases eq_or_lt_of_le ht0 with rfl | htp
            · simp [ha1]
            · rcases eq_or_lt_of_le ht1 with h10 | h1p
              · have : t = 1 := by linarith
                subst this; simp [hb1]
              · exact add_lt_add (mul_lt_mul_of_pos_left ha1 h1p) (mul_lt_mul_of_pos_left hb1 htp)
        _ = r := by ring
    · have h2 : (1 - t) * a.2 + t * b.2 - p.2 = (1 - t) * (a.2 - p.2) + t * (b.2 - p.2) := by ring
      rw [h2]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc |(1 - t) * (a.2 - p.2) + t * (b.2 - p.2)|
          ≤ |(1 - t) * (a.2 - p.2)| + |t * (b.2 - p.2)| := abs_add_le _ _
        _ = (1 - t) * |a.2 - p.2| + t * |b.2 - p.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ < (1 - t) * r + t * r := by
            rcases eq_or_lt_of_le ht0 with rfl | htp
            · simp [ha2]
            · rcases eq_or_lt_of_le ht1 with h10 | h1p
              · have : t = 1 := by linarith
                subst this; simp [hb2]
              · exact add_lt_add (mul_lt_mul_of_pos_left ha2 h1p) (mul_lt_mul_of_pos_left hb2 htp)
        _ = r := by ring
  have hpc : IsPathConnected S := by
    refine ⟨(p.1 + r / 2, p.2), hbase, fun q hq => ?_⟩
    rcases hq with ⟨⟨hq1, hq2⟩, hqne⟩
    have hr2 : |r / 2| < r := by rw [abs_of_pos (by linarith)]; linarith
    have hq_to_top : ∀ y' : ℝ, |y' - p.2| < r → y' ≠ p.2 →
        JoinedIn S (p.1 + r / 2, p.2) (p.1 + r / 2, y') := by
      intro y' hy' _
      apply hbox_seg (p.1 + r / 2, p.2) (p.1 + r / 2, y')
      · simpa using hr2
      · simp [hr]
      · simpa using hr2
      · exact hy'
      · intro t _ h; have := congrArg Prod.fst h; dsimp at this; linarith
    by_cases hqy : q.2 ≠ p.2
    · -- Go (p.1 + r/2, p.2) -> (p.1 + r/2, q.2) -> (q.1, q.2)
      refine (hq_to_top q.2 hq2 hqy).trans ?_
      apply hbox_seg (p.1 + r / 2, q.2) q
      · simpa using hr2
      · exact hq2
      · exact hq1
      · exact hq2
      · intro t _ h; have := congrArg Prod.snd h; dsimp at this; apply hqy; linarith
    · push Not at hqy
      have hqx : q.1 ≠ p.1 := fun hx => hqne (Prod.ext hx hqy)
      -- Go (p.1 + r/2, p.2) -> (p.1 + r/2, p.2 + r/2) -> (q.1, p.2 + r/2) -> (q.1, q.2)
      have h1 : JoinedIn S (p.1 + r / 2, p.2) (p.1 + r / 2, p.2 + r / 2) :=
        hq_to_top (p.2 + r / 2) (by simpa using hr2) (by linarith)
      have h2 : JoinedIn S (p.1 + r / 2, p.2 + r / 2) (q.1, p.2 + r / 2) := by
        apply hbox_seg (p.1 + r / 2, p.2 + r / 2) (q.1, p.2 + r / 2) (by simpa using hr2) (by simpa using hr2) hq1 (by simpa using hr2)
        intro t _ h; have := congrArg Prod.snd h; dsimp at this; linarith
      have h3 : JoinedIn S (q.1, p.2 + r / 2) q := by
        apply hbox_seg (q.1, p.2 + r / 2) q hq1 (by simpa using hr2) hq1 hq2
        intro t _ h; have := congrArg Prod.fst h; dsimp at this; apply hqx; linarith
      exact (h1.trans h2).trans h3
  exact hpc.isConnected

/-- Removing a finite set from a connected open set in `ℝ × ℝ` preserves connectedness. -/
private lemma isConnected_diff_finite {V F : Set (ℝ × ℝ)}
    (hVopen : IsOpen V) (hVconn : IsConnected V) (hFfin : F.Finite) :
    IsConnected (V \ F) := by
  have hne : (V \ F).Nonempty := by
    rcases hVconn.nonempty with ⟨p, hp⟩
    -- V is open and nonempty, hence infinite, so V \ F is nonempty
    have hVnhds : V ∈ nhds p := hVopen.mem_nhds hp
    rw [Metric.mem_nhds_iff] at hVnhds
    rcases hVnhds with ⟨ε, hε, hball⟩
    -- Pick a point `(p.1 + ε / (n + 2), p.2)` not in finite `F`
    have hinf : ({q : ℝ × ℝ | q ∈ Metric.ball p ε}).Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => (p.1 + ε / ((n : ℝ) + 2), p.2)) ?_ ?_
      · intro m n hmn
        have h1 : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) := by
          have := congrArg Prod.fst hmn; dsimp at this; linarith
        have h2 : ((m : ℝ) + 2) = ((n : ℝ) + 2) := by
          have hm : (m : ℝ) + 2 ≠ 0 := by positivity
          have hn : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hm, hn] at h1
          nlinarith
        exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
      · intro n
        simp only [Set.mem_setOf_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_self,
          abs_zero, add_sub_cancel_left]
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_of_pos (by positivity)]
        exact max_lt (div_lt_self hε hn2) hε
    rcases (hinf.sdiff hFfin).nonempty with ⟨q, hqB, hqF⟩
    exact ⟨q, hball hqB, hqF⟩
  refine ⟨hne, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hAclosed hBclosed hsub hdisj
  have hnotBoth : ∀ x ∈ V \ F, ¬ (x ∈ A ∧ x ∈ B) := by
    intro x hx hAB
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hx, hAB⟩
  let U_A := (V \ F) \ B
  let U_B := (V \ F) \ A
  have hUA_open : IsOpen U_A := (hVopen.sdiff hFfin.isClosed).sdiff hBclosed
  have hUB_open : IsOpen U_B := (hVopen.sdiff hFfin.isClosed).sdiff hAclosed
  have hUA_sub : U_A ⊆ A := fun x hx => by
    rcases hsub hx.1 with hA | hB
    · exact hA
    · exact absurd hB hx.2
  have hUB_sub : U_B ⊆ B := fun x hx => by
    rcases hsub hx.1 with hA | hB
    · exact absurd hA hx.2
    · exact hB
  have hU_disj : Disjoint U_A U_B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hxB.2 (hUA_sub hxA)
  have hpunct : ∀ p ∈ F ∩ V, ∃ r > 0,
      {q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} ⊆ V ∧
      ({q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ⊆ U_A ∨
       {q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ⊆ U_B) := by
    intro p ⟨_, hpV⟩
    have hopen : IsOpen (V \ (F \ {p})) := hVopen.sdiff (hFfin.subset Set.sdiff_subset).isClosed
    have hmem : p ∈ V \ (F \ {p}) := ⟨hpV, fun h => h.2 rfl⟩
    have hnhds := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
    rcases hnhds with ⟨r, hr, hball⟩
    refine ⟨r, hr, ?_, ?_⟩
    · intro q hq
      have hqb : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hq.1 hq.2
      exact (hball hqb).1
    · have hbox_sub : {q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ⊆ U_A ∪ U_B := by
        intro q ⟨hq, hqp⟩
        have hqb : q ∈ Metric.ball p r := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt hq.1 hq.2
        have hqVF : q ∈ V \ F := ⟨(hball hqb).1, fun hqF => (hball hqb).2 ⟨hqF, hqp⟩⟩
        rcases hsub hqVF with hA | hB
        · left; exact ⟨hqVF, fun hB => hnotBoth q hqVF ⟨hA, hB⟩⟩
        · right; exact ⟨hqVF, fun hA => hnotBoth q hqVF ⟨hA, hB⟩⟩
      have hconn_p := isConnected_punctured_box p r hr
      have hdisj_p : ({q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ∩ (U_A ∩ U_B)).Nonempty → False := by
        rintro ⟨x, _, hxA, hxB⟩
        exact Set.disjoint_left.mp hU_disj hxA hxB
      have hsplit := hconn_p.isPreconnected U_A U_B hUA_open hUB_open hbox_sub
      by_cases h1 : ({q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ∩ U_A).Nonempty
      · by_cases h2 : ({q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ∩ U_B).Nonempty
        · exact False.elim (hdisj_p (hsplit h1 h2))
        · left
          intro q hq
          rcases hbox_sub hq with hA | hB
          · exact hA
          · exact False.elim (h2 ⟨q, hq, hB⟩)
      · right
        intro q hq
        rcases hbox_sub hq with hA | hB
        · exact False.elim (h1 ⟨q, hq, hA⟩)
        · exact hB
  let FA := {p ∈ F ∩ V | ∃ r > 0, {q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ⊆ U_A}
  let FB := {p ∈ F ∩ V | ∃ r > 0, {q : ℝ × ℝ | |q.1 - p.1| < r ∧ |q.2 - p.2| < r} \ {p} ⊆ U_B}
  let WA := U_A ∪ FA
  let WB := U_B ∪ FB
  have hWA_open : IsOpen WA := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxU | ⟨⟨hxF, hxV⟩, r, hr, hsubA⟩
    · exact ⟨U_A, Set.subset_union_left, hUA_open, hxU⟩
    · have hopen_box : IsOpen {q : ℝ × ℝ | |q.1 - x.1| < r ∧ |q.2 - x.2| < r} := by
        have heq : {q : ℝ × ℝ | |q.1 - x.1| < r ∧ |q.2 - x.2| < r} =
            Set.Ioo (x.1 - r) (x.1 + r) ×ˢ Set.Ioo (x.2 - r) (x.2 + r) := by
          ext ⟨u, v⟩
          simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo, abs_lt]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [heq]; exact isOpen_Ioo.prod isOpen_Ioo
      refine ⟨{q | |q.1 - x.1| < r ∧ |q.2 - x.2| < r}, ?_, hopen_box, by simp [hr]⟩
      intro q hq
      by_cases hqx : q = x
      · right; subst hqx; exact ⟨⟨hxF, hxV⟩, r, hr, hsubA⟩
      · left; exact hsubA ⟨hq, hqx⟩
  have hWB_open : IsOpen WB := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxU | ⟨⟨hxF, hxV⟩, r, hr, hsubB⟩
    · exact ⟨U_B, Set.subset_union_left, hUB_open, hxU⟩
    · have hopen_box : IsOpen {q : ℝ × ℝ | |q.1 - x.1| < r ∧ |q.2 - x.2| < r} := by
        have heq : {q : ℝ × ℝ | |q.1 - x.1| < r ∧ |q.2 - x.2| < r} =
            Set.Ioo (x.1 - r) (x.1 + r) ×ˢ Set.Ioo (x.2 - r) (x.2 + r) := by
          ext ⟨u, v⟩
          simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo, abs_lt]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [heq]; exact isOpen_Ioo.prod isOpen_Ioo
      refine ⟨{q | |q.1 - x.1| < r ∧ |q.2 - x.2| < r}, ?_, hopen_box, by simp [hr]⟩
      intro q hq
      by_cases hqx : q = x
      · right; subst hqx; exact ⟨⟨hxF, hxV⟩, r, hr, hsubB⟩
      · left; exact hsubB ⟨hq, hqx⟩
  have hW_disj : Disjoint WA WB := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    rcases hxA with hxUA | ⟨⟨hxF, _⟩, r₁, hr₁, hsubA⟩
    · rcases hxB with hxUB | ⟨⟨hxF, _⟩, _⟩
      · exact Set.disjoint_left.mp hU_disj hxUA hxUB
      · exact hxUA.1.2 hxF
    · rcases hxB with hxUB | ⟨_, r₂, hr₂, hsubB⟩
      · exact hxUB.1.2 hxF
      · let r := min r₁ r₂
        have hr : 0 < r := lt_min hr₁ hr₂
        have hq : (x.1 + r / 2, x.2) ∈ {q : ℝ × ℝ | |q.1 - x.1| < r ∧ |q.2 - x.2| < r} \ {x} := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp [abs_of_pos (by linarith : 0 < r / 2)]; linarith
          · simp [hr]
          · intro h; have := congrArg Prod.fst h; dsimp at this; linarith
        have hqA : (x.1 + r / 2, x.2) ∈ U_A :=
          hsubA ⟨⟨lt_of_lt_of_le hq.1.1 (min_le_left _ _), lt_of_lt_of_le hq.1.2 (min_le_left _ _)⟩, hq.2⟩
        have hqB : (x.1 + r / 2, x.2) ∈ U_B :=
          hsubB ⟨⟨lt_of_lt_of_le hq.1.1 (min_le_right _ _), lt_of_lt_of_le hq.1.2 (min_le_right _ _)⟩, hq.2⟩
        exact Set.disjoint_left.mp hU_disj hqA hqB
  have hV_sub : V ⊆ WA ∪ WB := by
    intro x hxV
    by_cases hxF : x ∈ F
    · rcases hpunct x ⟨hxF, hxV⟩ with ⟨r, hr, _, hA | hB⟩
      · left; right; exact ⟨⟨hxF, hxV⟩, r, hr, hA⟩
      · right; right; exact ⟨⟨hxF, hxV⟩, r, hr, hB⟩
    · rcases hsub ⟨hxV, hxF⟩ with hA | hB
      · left; left; exact ⟨⟨hxV, hxF⟩, fun hB => hnotBoth x ⟨hxV, hxF⟩ ⟨hA, hB⟩⟩
      · right; left; exact ⟨⟨hxV, hxF⟩, fun hA => hnotBoth x ⟨hxV, hxF⟩ ⟨hA, hB⟩⟩
  by_cases h1 : (V ∩ WA).Nonempty
  · by_cases h2 : (V ∩ WB).Nonempty
    · rcases hVconn.isPreconnected WA WB hWA_open hWB_open hV_sub h1 h2 with ⟨x, _, hxA, hxB⟩
      exact False.elim (Set.disjoint_left.mp hW_disj hxA hxB)
    · left
      intro x hxVF
      have hxWA : x ∈ WA := by
        rcases hV_sub hxVF.1 with hA | hB
        · exact hA
        · exact False.elim (h2 ⟨x, hxVF.1, hB⟩)
      rcases hxWA with hxUA | ⟨⟨hxF, _⟩, _⟩
      · exact hUA_sub hxUA
      · exact False.elim (hxVF.2 hxF)
  · right
    intro x hxVF
    have hxWB : x ∈ WB := by
      rcases hV_sub hxVF.1 with hA | hB
      · exact False.elim (h1 ⟨x, hxVF.1, hA⟩)
      · exact hB
    rcases hxWB with hxUB | ⟨⟨hxF, _⟩, _⟩
    · exact hUB_sub hxUB
    · exact False.elim (hxVF.2 hxF)

/-! ### Geometry of the 3-Partition frame and slit -/

private lemma isOpen_threePartitionOpenDelta (inst : ThreePartitionInstance) :
    IsOpen (threePartitionOpenDelta inst) := by
  unfold threePartitionOpenDelta
  exact isOpen_lt ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
    continuous_const

private lemma isClosed_threePartitionDelta (inst : ThreePartitionInstance) :
    IsClosed (threePartitionDelta inst) := by
  unfold threePartitionDelta
  exact isClosed_le ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
    continuous_const

private lemma isClosed_threePartitionSlit (inst : ThreePartitionInstance) :
    IsClosed (threePartitionSlit inst) := by
  unfold threePartitionSlit
  have h1 := isClosed_threePartitionDelta inst
  have h2 : IsClosed {p : ℝ × ℝ | threePartitionH inst ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | 2 ≤ p.1 - (p.2 - threePartitionH inst)} :=
    isClosed_le continuous_const (continuous_fst.sub (continuous_snd.sub continuous_const))
  have h4 : IsClosed {p : ℝ × ℝ | p.1 - (p.2 - threePartitionH inst) ≤ 4} :=
    isClosed_le (continuous_fst.sub (continuous_snd.sub continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isOpen_threePartitionOpenSlit (inst : ThreePartitionInstance) :
    IsOpen (threePartitionOpenSlit inst) := by
  unfold threePartitionOpenSlit
  have h1 := isOpen_threePartitionOpenDelta inst
  have h2 : IsOpen {p : ℝ × ℝ | threePartitionH inst < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | 2 < p.1 - (p.2 - threePartitionH inst)} :=
    isOpen_lt continuous_const (continuous_fst.sub (continuous_snd.sub continuous_const))
  have h4 : IsOpen {p : ℝ × ℝ | p.1 - (p.2 - threePartitionH inst) < 4} :=
    isOpen_lt (continuous_fst.sub (continuous_snd.sub continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma threePartition_params (inst : ThreePartitionInstance) :
    12 ≤ threePartitionW inst ∧ 4 ≤ threePartitionH inst ∧
    threePartitionL inst = threePartitionW inst + threePartitionH inst + 8 := by
  unfold threePartitionW threePartitionH threePartitionL
  have hB : (3 : ℝ) ≤ (inst.B : ℝ) := by exact_mod_cast inst.hB
  have hk : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast inst.hk
  exact ⟨by linarith, by linarith, rfl⟩

private lemma openDelta_sub_delta (inst : ThreePartitionInstance) {p : ℝ × ℝ}
    (hp : p ∈ threePartitionOpenDelta inst) : p ∈ threePartitionDelta inst := by
  change |p.1| + |p.2| ≤ 2 * threePartitionL inst
  exact le_of_lt hp

private lemma openDelta_diff_sub_interior_frame (inst : ThreePartitionInstance) :
    threePartitionOpenDelta inst \ (threePartitionC inst ∪ threePartitionSlit inst) ⊆
      interior (threePartitionFrame inst) := by
  have hopen : IsOpen (threePartitionOpenDelta inst \ (threePartitionC inst ∪ threePartitionSlit inst)) :=
    (isOpen_threePartitionOpenDelta inst).sdiff
      ((isClosed_rectBox _ _ _ _).union (isClosed_threePartitionSlit inst))
  refine interior_maximal ?_ hopen
  intro p ⟨hpD, hpCS⟩
  exact subset_closure ⟨openDelta_sub_delta inst hpD, hpCS⟩

private lemma threePartitionFrame_sub_delta (inst : ThreePartitionInstance) :
    threePartitionFrame inst ⊆ threePartitionDelta inst :=
  closure_minimal Set.sdiff_subset (isClosed_threePartitionDelta inst)

private lemma disjoint_frame_openSlit (inst : ThreePartitionInstance) :
    Disjoint (threePartitionFrame inst) (threePartitionOpenSlit inst) := by
  rw [Set.disjoint_left]
  intro p hpF hpS
  have hmem := mem_closure_iff.mp hpF (threePartitionOpenSlit inst)
    (isOpen_threePartitionOpenSlit inst) hpS
  rcases hmem with ⟨q, hqS, hqDiff⟩
  exact hqDiff.2 (Or.inr ⟨openDelta_sub_delta inst hqS.1, le_of_lt hqS.2.1, le_of_lt hqS.2.2.1, le_of_lt hqS.2.2.2⟩)

private lemma disjoint_frame_interior_C (inst : ThreePartitionInstance) :
    Disjoint (threePartitionFrame inst) (interior (threePartitionC inst)) := by
  rw [Set.disjoint_left]
  intro p hpF hpC
  have hmem := mem_closure_iff.mp hpF (interior (threePartitionC inst)) isOpen_interior hpC
  rcases hmem with ⟨q, hqC, hqDiff⟩
  exact hqDiff.2 (Or.inl (interior_subset hqC))

private lemma slit_sub_closure_openSlit (inst : ThreePartitionInstance) :
    threePartitionSlit inst ⊆ closure (threePartitionOpenSlit inst) := by
  have ⟨hW, hH, hL⟩ := threePartition_params inst
  set H := threePartitionH inst
  set L := threePartitionL inst
  let p₀ : ℝ × ℝ := (4, H + 1)
  have hp₀ : p₀ ∈ threePartitionOpenSlit inst := by
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    change |(4 : ℝ)| + |H + 1| < 2 * L
    rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]
    linarith
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := dist p p₀ + 1
  have hd : 0 < d := by positivity
  let t := min (1 / 2) (ε / (2 * d))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q : ℝ × ℝ := ((1 - t) * p.1 + t * p₀.1, (1 - t) * p.2 + t * p₀.2)
  refine ⟨q, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change |(1 - t) * p.1 + t * p₀.1| + |(1 - t) * p.2 + t * p₀.2| < 2 * L
      have h1 : |(1 - t) * p.1 + t * p₀.1| ≤ (1 - t) * |p.1| + t * |p₀.1| := by
        calc |(1 - t) * p.1 + t * p₀.1| ≤ |(1 - t) * p.1| + |t * p₀.1| := abs_add_le _ _
          _ = (1 - t) * |p.1| + t * |p₀.1| := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos ht0]
      have h2 : |(1 - t) * p.2 + t * p₀.2| ≤ (1 - t) * |p.2| + t * |p₀.2| := by
        calc |(1 - t) * p.2 + t * p₀.2| ≤ |(1 - t) * p.2| + |t * p₀.2| := abs_add_le _ _
          _ = (1 - t) * |p.2| + t * |p₀.2| := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos ht0]
      have hpD : |p.1| + |p.2| ≤ 2 * L := hp.1
      have hp₀D : |p₀.1| + |p₀.2| < 2 * L := hp₀.1
      nlinarith
    · change H < (1 - t) * p.2 + t * (H + 1)
      have := hp.2.1; nlinarith
    · change 2 < ((1 - t) * p.1 + t * 4) - (((1 - t) * p.2 + t * (H + 1)) - H)
      have := hp.2.2.1; nlinarith
    · change ((1 - t) * p.1 + t * 4) - (((1 - t) * p.2 + t * (H + 1)) - H) < 4
      have := hp.2.2.2; nlinarith
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hdx : |p.1 - q.1| = t * |p.1 - p₀.1| := by
      have : p.1 - q.1 = t * (p.1 - p₀.1) := by dsimp [q]; ring
      rw [this, abs_mul, abs_of_pos ht0]
    have hdy : |p.2 - q.2| = t * |p.2 - p₀.2| := by
      have : p.2 - q.2 = t * (p.2 - p₀.2) := by dsimp [q]; ring
      rw [this, abs_mul, abs_of_pos ht0]
    have hle1 : |p.1 - p₀.1| ≤ dist p p₀ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hle2 : |p.2 - p₀.2| ≤ dist p p₀ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have htd : t * d ≤ ε / 2 := by
      have h1 : t ≤ ε / (2 * d) := min_le_right _ _
      have h2 : t * d ≤ (ε / (2 * d)) * d := mul_le_mul_of_nonneg_right h1 (le_of_lt hd)
      rwa [show (ε / (2 * d)) * d = ε / 2 by field_simp [ne_of_gt hd]] at h2
    rw [hdx, hdy]
    exact max_lt (by nlinarith) (by nlinarith)

private lemma interior_frame_union_C (inst : ThreePartitionInstance) :
    interior (threePartitionFrame inst ∪ threePartitionC inst) =
      threePartitionOpenDelta inst \ threePartitionSlit inst := by
  ext p
  constructor
  · intro hp
    have hsubD : threePartitionFrame inst ∪ threePartitionC inst ⊆ threePartitionDelta inst := by
      refine Set.union_subset (threePartitionFrame_sub_delta inst) ?_
      intro q hq
      have ⟨hW, hH, hL⟩ := threePartition_params inst
      change |q.1| + |q.2| ≤ 2 * threePartitionL inst
      rw [abs_of_nonneg hq.1, abs_of_nonneg hq.2.2.1]
      linarith [hq.2.1, hq.2.2.2]
    have hpD : p ∈ threePartitionOpenDelta inst := by
      have hpIntD : p ∈ interior (threePartitionDelta inst) := interior_mono hsubD hp
      have hnhds := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hpIntD)
      rcases hnhds with ⟨r, hr, hball⟩
      have h1 : (p.1 + if 0 ≤ p.1 then r / 2 else -r / 2, p.2) ∈ threePartitionDelta inst := by
        apply interior_subset (hball ?_)
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp only
        rw [sub_self, abs_zero]
        apply max_lt _ hr
        split_ifs
        · rw [show p.1 + r / 2 - p.1 = r / 2 by ring, abs_of_pos (by linarith)]; linarith
        · rw [show p.1 + -r / 2 - p.1 = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
      change |p.1| + |p.2| < 2 * threePartitionL inst
      change |p.1 + if 0 ≤ p.1 then r / 2 else -r / 2| + |p.2| ≤ 2 * threePartitionL inst at h1
      split_ifs at h1 with h0
      · rw [abs_of_nonneg (by linarith)] at h1; rw [abs_of_nonneg h0]; linarith
      · push Not at h0
        rw [abs_of_neg (by linarith)] at h1; rw [abs_of_neg h0]; linarith
    refine ⟨hpD, fun hpS => ?_⟩
    have hcl := slit_sub_closure_openSlit inst hpS
    rcases mem_closure_iff.mp hcl _ isOpen_interior hp with ⟨q, hqInt, hqS⟩
    rcases interior_subset hqInt with hqF | hqC
    · exact Set.disjoint_left.mp (disjoint_frame_openSlit inst) hqF hqS
    · have h1 : threePartitionH inst < q.2 := hqS.2.1
      have h2 : q.2 ≤ threePartitionH inst := hqC.2.2.2
      linarith
  · intro ⟨hpD, hpNotS⟩
    have hopen : IsOpen (threePartitionOpenDelta inst \ threePartitionSlit inst) :=
      (isOpen_threePartitionOpenDelta inst).sdiff (isClosed_threePartitionSlit inst)
    refine interior_maximal ?_ hopen ⟨hpD, hpNotS⟩
    intro q ⟨hqD, hqNotS⟩
    by_cases hqC : q ∈ threePartitionC inst
    · exact Or.inr hqC
    · exact Or.inl (subset_closure ⟨openDelta_sub_delta inst hqD, fun h => h.elim hqC hqNotS⟩)

/-- `openDelta \ S` is path-connected, hence connected (Completeness of Theorem 7.5). -/
private lemma isConnected_openDelta_diff_slit (inst : ThreePartitionInstance) :
    IsConnected (threePartitionOpenDelta inst \ threePartitionSlit inst) := by
  have ⟨hW, hH, hL⟩ := threePartition_params inst
  set H := threePartitionH inst
  set L := threePartitionL inst
  set Ω := threePartitionOpenDelta inst \ threePartitionSlit inst
  have hmem_uv : ∀ x y : ℝ,
      (x, y) ∈ Ω ↔
        |x - y| < 2 * L ∧ |x + y| < 2 * L ∧
        ¬ (2 - H ≤ x - y ∧ x - y ≤ 4 - H ∧ (x - y) + 2 * H ≤ x + y) := by
    intro x y
    have habs : |x| + |y| = max |x - y| |x + y| := by
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
        rcases le_total (x - y) 0 with hxy | hxy <;> rcases le_total (x + y) 0 with hxy' | hxy' <;>
        simp only [abs_of_nonpos, abs_of_nonneg, hx, hy, hxy, hxy', max_def] <;>
        try split_ifs <;> linarith
    constructor
    · rintro ⟨hD, hNotS⟩
      have hD' : max |x - y| |x + y| < 2 * L := by rwa [← habs]
      refine ⟨(max_lt_iff.mp hD').1, (max_lt_iff.mp hD').2, ?_⟩
      rintro ⟨h1, h2, h3⟩
      apply hNotS
      exact ⟨openDelta_sub_delta inst hD, by linarith, by linarith, by linarith⟩
    · rintro ⟨hu, hv, hns⟩
      have hD : |x| + |y| < 2 * L := by rw [habs]; exact max_lt hu hv
      refine ⟨hD, fun hS => hns ?_⟩
      exact ⟨by linarith [hS.2.2.1], by linarith [hS.2.2.2], by linarith [hS.2.1]⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Ω := by
    rw [hmem_uv]
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    rintro ⟨h1, _, h3⟩; linarith
  have hseg : ∀ a b : ℝ × ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) ∈ Ω) → JoinedIn Ω a b := by
    intro a b hab
    let γ : Path a b :=
      { toFun := fun t => ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1,
                           (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2)
        continuous_toFun := by
          have hc : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
          exact (((continuous_const.sub hc).mul continuous_const).add
            (hc.mul continuous_const)).prodMk
            (((continuous_const.sub hc).mul continuous_const).add
            (hc.mul continuous_const))
        source' := by simp
        target' := by simp }
    exact ⟨γ, fun t => hab t t.2⟩
  have hpc : IsPathConnected Ω := by
    refine ⟨(0, 0), h0, fun ⟨x, y⟩ hxy => ?_⟩
    have ⟨hu, hv, hns⟩ := (hmem_uv x y).mp hxy
    let u := x - y
    let v := x + y
    let mid : ℝ × ℝ := (u / 2, -u / 2)
    -- Step 1: `(0, 0)` to `mid = (u/2, -u/2)` (in `(u, v)`-coords: `(0, 0)` to `(u, 0)`)
    have h1 : JoinedIn Ω (0, 0) mid := by
      apply hseg (0, 0) mid
      intro t ht
      rw [hmem_uv]
      have hdiff : ((1 - t) * 0 + t * (u / 2)) - ((1 - t) * 0 + t * (-u / 2)) = t * u := by ring
      have hsum : ((1 - t) * 0 + t * (u / 2)) + ((1 - t) * 0 + t * (-u / 2)) = 0 := by ring
      rw [hdiff, hsum]
      refine ⟨?_, by simp; linarith, ?_⟩
      · rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
          _ = |u| := one_mul _
          _ < 2 * L := hu
      · rintro ⟨ha, _, hc⟩; linarith
    -- Step 2: `mid = (u/2, -u/2)` to `(x, y)` (in `(u, v)`-coords: `(u, 0)` to `(u, v)`)
    have h2 : JoinedIn Ω mid (x, y) := by
      apply hseg mid (x, y)
      intro t ht
      rw [hmem_uv]
      have hdiff : ((1 - t) * (u / 2) + t * x) - ((1 - t) * (-u / 2) + t * y) = u := by
        dsimp [u]; ring
      have hsum : ((1 - t) * (u / 2) + t * x) + ((1 - t) * (-u / 2) + t * y) = t * v := by
        dsimp [u, v]; ring
      rw [hdiff, hsum]
      refine ⟨hu, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
          _ = |v| := one_mul _
          _ < 2 * L := hv
      · rintro ⟨ha, hb, hc⟩
        have hvlt : v < u + 2 * H := by
          by_contra hge; push Not at hge; exact hns ⟨ha, hb, hge⟩
        have hpos : 0 < u + 2 * H := by linarith
        by_cases hv0 : 0 ≤ v <;> nlinarith [ht.1, ht.2]
    exact h1.trans h2
  exact hpc.isConnected

/-! ### Soundness helpers for Theorem 7.5 -/

/-- If a translated rectangle `Q_i` meets `C` and is interior-disjoint from `P₀`, then `Q_i ⊆ C`. -/
private lemma rect_sub_C_of_inter_C (inst : ThreePartitionInstance)
    (i : Fin (3 * inst.k)) (ti : ℝ × ℝ)
    (hdisj : Disjoint (interior (threePartitionFrame inst))
      (interior (translateSet ti (threePartitionRect inst i))))
    (hinter : (translateSet ti (threePartitionRect inst i) ∩ threePartitionC inst).Nonempty) :
    translateSet ti (threePartitionRect inst i) ⊆ threePartitionC inst := by
  have ⟨hW, hH, hL⟩ := threePartition_params inst
  set W := threePartitionW inst
  set H := threePartitionH inst
  set L := threePartitionL inst
  set x₀ := ti.1
  set y₀ := ti.2
  set w := 4 * (inst.a i : ℝ)
  have hw4 : 4 ≤ w := by
    have : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
    linarith
  have hQeq : translateSet ti (threePartitionRect inst i) = rectBox x₀ (x₀ + w) y₀ (y₀ + 4) := by
    unfold threePartitionRect
    rw [translateSet_rectBox]; simp [x₀, y₀, w, add_comm]
  rw [hQeq] at hdisj hinter ⊢
  -- Any point in `rectBox` cannot lie in `interior (threePartitionFrame inst)`
  have hno_int : ∀ p ∈ rectBox x₀ (x₀ + w) y₀ (y₀ + 4), p ∉ interior (threePartitionFrame inst) := by
    intro p hp hpF
    have hcl : p ∈ closure (openRectBox x₀ (x₀ + w) y₀ (y₀ + 4)) := by
      have heq : openRectBox x₀ (x₀ + w) y₀ (y₀ + 4) = Set.Ioo x₀ (x₀ + w) ×ˢ Set.Ioo y₀ (y₀ + 4) := by
        ext ⟨u, v⟩; simp [openRectBox, and_assoc]
      rw [heq, closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
    rcases mem_closure_iff.mp hcl _ isOpen_interior hpF with ⟨q, hqF, hqO⟩
    rw [← interior_rectBox] at hqO
    exact Set.disjoint_left.mp hdisj hqF hqO
  have h4nbhd : ∀ x y : ℝ, -4 ≤ x → x ≤ W + 4 → -4 ≤ y → y ≤ H + 4 →
      (x, y) ∈ threePartitionOpenDelta inst := by
    intro x y hx1 hx2 hy1 hy2
    change |x| + |y| < 2 * L
    have hx : |x| ≤ W + 4 := abs_le.mpr ⟨by linarith, hx2⟩
    have hy : |y| ≤ H + 4 := abs_le.mpr ⟨by linarith, hy2⟩
    linarith
  rcases hinter with ⟨⟨xm, ym⟩, ⟨hxm1, hxm2, hym1, hym2⟩, ⟨hxmC1, hxmC2, hymC1, hymC2⟩⟩
  -- 1. `0 ≤ y₀`
  have hy0_nn : 0 ≤ y₀ := by
    by_contra hlt; push Not at hlt
    let ys := max y₀ (-2) / 2
    have hys_neg : ys < 0 := by dsimp [ys]; have := max_lt hlt (by norm_num : (-2 : ℝ) < 0); linarith
    have hys_ge : -1 ≤ ys := by dsimp [ys]; linarith [le_max_right y₀ (-2)]
    have hys_in : y₀ ≤ ys ∧ ys ≤ y₀ + 4 := ⟨by dsimp [ys]; linarith [le_max_left y₀ (-2)], by linarith⟩
    have hmemQ : (xm, ys) ∈ rectBox x₀ (x₀ + w) y₀ (y₀ + 4) := ⟨hxm1, hxm2, hys_in.1, hys_in.2⟩
    have hmemF : (xm, ys) ∈ interior (threePartitionFrame inst) := by
      apply openDelta_diff_sub_interior_frame
      refine ⟨h4nbhd xm ys (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      rintro (hC | hS)
      · linarith [hC.2.2.1]
      · linarith [hS.2.1]
    exact hno_int (xm, ys) hmemQ hmemF
  -- 2. `y₀ + 4 ≤ H`
  have hy1_le : y₀ + 4 ≤ H := by
    by_contra hgt; push Not at hgt
    let ys := H + min (y₀ + 4 - H) 2 / 2
    have hys_gt : H < ys := by dsimp [ys]; have := lt_min (by linarith : 0 < y₀ + 4 - H) (by norm_num : (0 : ℝ) < 2); linarith
    have hys_le : ys ≤ H + 1 := by dsimp [ys]; linarith [min_le_right (y₀ + 4 - H) 2]
    have hys_in : y₀ ≤ ys ∧ ys ≤ y₀ + 4 := ⟨by linarith, by dsimp [ys]; linarith [min_le_left (y₀ + 4 - H) 2]⟩
    -- `[x₀, x₀ + w]` has length ≥ 4 and meets `[0, W]`, so it contains a length-4 subinterval in `[-4, W + 4]`
    let xa := max x₀ (-4)
    have hxa_sub : xa ∈ Set.Icc x₀ (x₀ + w) ∧ xa + 4 ∈ Set.Icc x₀ (x₀ + w) ∨
        ∃ xb, xb ∈ Set.Icc (-4) W ∧ xb ∈ Set.Icc x₀ (x₀ + w) ∧ xb + 4 ∈ Set.Icc x₀ (x₀ + w) := by
      by_cases h1 : x₀ + 4 ≤ W + 4
      · by_cases h2 : -4 ≤ x₀
        · right; exact ⟨x₀, ⟨h2, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · right; exact ⟨-4, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · right; exact ⟨W, ⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hex_xb : ∃ xb, -4 ≤ xb ∧ xb + 4 ≤ W + 4 ∧ x₀ ≤ xb ∧ xb + 4 ≤ x₀ + w := by
      rcases hxa_sub with ⟨_, _⟩ | ⟨xb, ⟨hb1, hb2⟩, ⟨hb3, _⟩, ⟨_, hb4⟩⟩
      · by_cases h2 : -4 ≤ x₀
        · by_cases h1 : x₀ ≤ W
          · exact ⟨x₀, h2, by linarith, le_rfl, by linarith⟩
          · exact ⟨W, by linarith, by linarith, by linarith, by linarith⟩
        · exact ⟨-4, le_rfl, by linarith, by linarith, by linarith⟩
      · exact ⟨xb, hb1, by linarith, hb3, hb4⟩
    rcases hex_xb with ⟨xb, hxb1, hxb2, hxb3, hxb4⟩
    -- The slit at height `ys` has x-interval `[ys - H + 2, ys - H + 4]` of length 2;
    -- either `xb` or `xb + 4` lies strictly outside it!
    have hpick : ∃ xs, xb ≤ xs ∧ xs ≤ xb + 4 ∧ ¬ (2 ≤ xs - (ys - H) ∧ xs - (ys - H) ≤ 4) := by
      by_cases hleft : xb < ys - H + 2
      · exact ⟨xb, le_rfl, by linarith, fun h => by linarith⟩
      · exact ⟨xb + 4, by linarith, le_rfl, fun h => by linarith⟩
    rcases hpick with ⟨xs, hxs1, hxs2, hxs_out⟩
    have hmemQ : (xs, ys) ∈ rectBox x₀ (x₀ + w) y₀ (y₀ + 4) :=
      ⟨by linarith, by linarith, hys_in.1, hys_in.2⟩
    have hmemF : (xs, ys) ∈ interior (threePartitionFrame inst) := by
      apply openDelta_diff_sub_interior_frame
      refine ⟨h4nbhd xs ys (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      rintro (hC | hS)
      · linarith [hC.2.2.2]
      · exact hxs_out ⟨hS.2.2.1, hS.2.2.2⟩
    exact hno_int (xs, ys) hmemQ hmemF
  -- 3. `0 ≤ x₀`
  have hx0_nn : 0 ≤ x₀ := by
    by_contra hlt; push Not at hlt
    let xs := max x₀ (-2) / 2
    have hxs_neg : xs < 0 := by dsimp [xs]; have := max_lt hlt (by norm_num : (-2 : ℝ) < 0); linarith
    have hxs_ge : -1 ≤ xs := by dsimp [xs]; linarith [le_max_right x₀ (-2)]
    have hxs_in : x₀ ≤ xs ∧ xs ≤ x₀ + w := ⟨by dsimp [xs]; linarith [le_max_left x₀ (-2)], by linarith⟩
    have hmemQ : (xs, y₀ + 2) ∈ rectBox x₀ (x₀ + w) y₀ (y₀ + 4) :=
      ⟨hxs_in.1, hxs_in.2, by linarith, by linarith⟩
    have hmemF : (xs, y₀ + 2) ∈ interior (threePartitionFrame inst) := by
      apply openDelta_diff_sub_interior_frame
      refine ⟨h4nbhd xs (y₀ + 2) (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      rintro (hC | hS)
      · linarith [hC.1]
      · linarith [hS.2.1]
    exact hno_int (xs, y₀ + 2) hmemQ hmemF
  -- 4. `x₀ + w ≤ W`
  have hx1_le : x₀ + w ≤ W := by
    by_contra hgt; push Not at hgt
    let xs := W + min (x₀ + w - W) 2 / 2
    have hxs_gt : W < xs := by dsimp [xs]; have := lt_min (by linarith : 0 < x₀ + w - W) (by norm_num : (0 : ℝ) < 2); linarith
    have hxs_le : xs ≤ W + 1 := by dsimp [xs]; linarith [min_le_right (x₀ + w - W) 2]
    have hxs_in : x₀ ≤ xs ∧ xs ≤ x₀ + w := ⟨by linarith, by dsimp [xs]; linarith [min_le_left (x₀ + w - W) 2]⟩
    have hmemQ : (xs, y₀ + 2) ∈ rectBox x₀ (x₀ + w) y₀ (y₀ + 4) :=
      ⟨hxs_in.1, hxs_in.2, by linarith, by linarith⟩
    have hmemF : (xs, y₀ + 2) ∈ interior (threePartitionFrame inst) := by
      apply openDelta_diff_sub_interior_frame
      refine ⟨h4nbhd xs (y₀ + 2) (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      rintro (hC | hS)
      · linarith [hC.2.1]
      · linarith [hS.2.1]
    exact hno_int (xs, y₀ + 2) hmemQ hmemF
  intro p hp
  exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- If `Q_i` is disjoint from `C` and interior-disjoint from `P₀`, then `Q_i ∩ P₀` is finite. -/
private lemma finite_inter_frame_of_disjoint_C (inst : ThreePartitionInstance)
    (i : Fin (3 * inst.k)) (ti : ℝ × ℝ)
    (hdisj : Disjoint (interior (threePartitionFrame inst))
      (interior (translateSet ti (threePartitionRect inst i))))
    (hdisjC : Disjoint (translateSet ti (threePartitionRect inst i)) (threePartitionC inst)) :
    (translateSet ti (threePartitionRect inst i) ∩ threePartitionFrame inst).Finite := by
  set x₀ := ti.1
  set y₀ := ti.2
  set w := 4 * (inst.a i : ℝ)
  set H := threePartitionH inst
  set L := threePartitionL inst
  have hQeq : translateSet ti (threePartitionRect inst i) = rectBox x₀ (x₀ + w) y₀ (y₀ + 4) := by
    unfold threePartitionRect; rw [translateSet_rectBox]; simp [x₀, y₀, w, add_comm]
  rw [hQeq] at hdisj hdisjC ⊢
  -- First, `openRectBox` is disjoint from `threePartitionFrame inst`
  have hopen_disj : ∀ p ∈ openRectBox x₀ (x₀ + w) y₀ (y₀ + 4), p ∉ threePartitionFrame inst := by
    intro p hpO hpF
    have hopen : IsOpen (openRectBox x₀ (x₀ + w) y₀ (y₀ + 4)) := isOpen_openRectBox _ _ _ _
    rcases mem_closure_iff.mp hpF _ hopen hpO with ⟨q, hqO, hqD, hqNotCS⟩
    -- Scale `q` slightly toward `0` to enter `openDelta \ (C ∪ S)` while staying in `openRectBox`
    have hopen2 : IsOpen (openRectBox x₀ (x₀ + w) y₀ (y₀ + 4) \
        (threePartitionC inst ∪ threePartitionSlit inst)) :=
      hopen.sdiff ((isClosed_rectBox _ _ _ _).union (isClosed_threePartitionSlit inst))
    have hq_mem : q ∈ openRectBox x₀ (x₀ + w) y₀ (y₀ + 4) \
        (threePartitionC inst ∪ threePartitionSlit inst) := ⟨hqO, hqNotCS⟩
    rcases Metric.mem_nhds_iff.mp (hopen2.mem_nhds hq_mem) with ⟨r, hr, hball⟩
    let s := min (1 / 2) (r / (2 * (|q.1| + |q.2| + 1)))
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let q' : ℝ × ℝ := ((1 - s) * q.1, (1 - s) * q.2)
    have hq'_ball : q' ∈ Metric.ball q r := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |q'.1 - q.1| = s * |q.1| := by
        have : q'.1 - q.1 = -(s * q.1) := by dsimp [q']; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hs0]
      have h2 : |q'.2 - q.2| = s * |q.2| := by
        have : q'.2 - q.2 = -(s * q.2) := by dsimp [q']; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hs0]
      have hden : 0 < |q.1| + |q.2| + 1 := by positivity
      have hsb : s * (|q.1| + |q.2| + 1) ≤ r / 2 := by
        have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / (2 * (|q.1| + |q.2| + 1))))
          (le_of_lt hden)
        rwa [show r / (2 * (|q.1| + |q.2| + 1)) * (|q.1| + |q.2| + 1) = r / 2 by
          field_simp [ne_of_gt hden]] at hle
      rw [h1, h2]
      exact max_lt (by nlinarith [abs_nonneg q.1, abs_nonneg q.2])
        (by nlinarith [abs_nonneg q.1, abs_nonneg q.2])
    have hq'_mem := hball hq'_ball
    have hq'_openD : q' ∈ threePartitionOpenDelta inst := by
      change |(1 - s) * q.1| + |(1 - s) * q.2| < 2 * L
      rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
      have hqD' : |q.1| + |q.2| ≤ 2 * L := hqD
      have hLpos : 0 < L := by have ⟨hW, hH, hLeq⟩ := threePartition_params inst; linarith
      nlinarith
    have hq'_intF : q' ∈ interior (threePartitionFrame inst) :=
      openDelta_diff_sub_interior_frame inst ⟨hq'_openD, hq'_mem.2⟩
    have hq'_intQ : q' ∈ interior (rectBox x₀ (x₀ + w) y₀ (y₀ + 4)) := by
      rw [interior_rectBox]; exact hq'_mem.1
    exact Set.disjoint_left.mp hdisj hq'_intF hq'_intQ
  -- Every `p ∈ Q ∩ P₀` lies on one of the 4 boundary lines of `Q` AND one of the 6 diagonal lines of `Δ` or `S`
  let axLines : Set (ℝ × ℝ) :=
    {p | p.1 = x₀} ∪ {p | p.1 = x₀ + w} ∪ {p | p.2 = y₀} ∪ {p | p.2 = y₀ + 4}
  let diagLines : Set (ℝ × ℝ) :=
    {p | p.1 + p.2 = 2 * L} ∪ {p | p.1 + p.2 = -(2 * L)} ∪
    {p | p.1 - p.2 = 2 * L} ∪ {p | p.1 - p.2 = -(2 * L)} ∪
    {p | p.1 - p.2 = 2 - H} ∪ {p | p.1 - p.2 = 4 - H}
  have hsub : rectBox x₀ (x₀ + w) y₀ (y₀ + 4) ∩ threePartitionFrame inst ⊆ axLines ∩ diagLines := by
    intro p ⟨hpQ, hpF⟩
    refine ⟨?_, ?_⟩
    · by_contra hnot
      simp only [axLines, Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
      have hpO : p ∈ openRectBox x₀ (x₀ + w) y₀ (y₀ + 4) :=
        ⟨lt_of_le_of_ne hpQ.1 (Ne.symm hnot.1.1.1),
         lt_of_le_of_ne hpQ.2.1 hnot.1.1.2,
         lt_of_le_of_ne hpQ.2.2.1 (Ne.symm hnot.1.2),
         lt_of_le_of_ne hpQ.2.2.2 hnot.2⟩
      exact hopen_disj p hpO hpF
    · have hpD : p ∈ threePartitionDelta inst := threePartitionFrame_sub_delta inst hpF
      have hpNotC : p ∉ threePartitionC inst := Set.disjoint_left.mp hdisjC hpQ
      have hpNotIntF : p ∉ interior (threePartitionFrame inst) := by
        intro hpIntF
        have hcl : p ∈ closure (openRectBox x₀ (x₀ + w) y₀ (y₀ + 4)) := by
          have hwpos : 0 < w := by
            have : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
            dsimp [w]; linarith
          have heq : openRectBox x₀ (x₀ + w) y₀ (y₀ + 4) =
              Set.Ioo x₀ (x₀ + w) ×ˢ Set.Ioo y₀ (y₀ + 4) := by
            ext ⟨u, v⟩; simp only [openRectBox, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]; tauto
          rw [heq, closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
          exact ⟨⟨hpQ.1, hpQ.2.1⟩, ⟨hpQ.2.2.1, hpQ.2.2.2⟩⟩
        rcases mem_closure_iff.mp hcl _ isOpen_interior hpIntF with ⟨q, hqF, hqO⟩
        rw [← interior_rectBox] at hqO
        exact Set.disjoint_left.mp hdisj hqF hqO
      by_cases hbdD : |p.1| + |p.2| = 2 * L
      · simp only [diagLines, Set.mem_union, Set.mem_setOf_eq]
        rcases le_total p.1 0 with hx | hx <;> rcases le_total p.2 0 with hy | hy <;>
          simp [abs_of_nonpos, abs_of_nonneg, hx, hy] at hbdD
        · left; left; left; left; right; linarith
        · left; left; right; linarith
        · left; left; left; right; linarith
        · left; left; left; left; left; linarith
      · have hpOpenD : p ∈ threePartitionOpenDelta inst := lt_of_le_of_ne hpD hbdD
        have hpS : p ∈ threePartitionSlit inst := by
          by_contra hnotS
          exact hpNotIntF (openDelta_diff_sub_interior_frame inst ⟨hpOpenD, fun h => h.elim hpNotC hnotS⟩)
        have hpNotOpenS : p ∉ threePartitionOpenSlit inst :=
          Set.disjoint_left.mp (disjoint_frame_openSlit inst) hpF
        have hbdS : p.2 = H ∨ p.1 - (p.2 - H) = 2 ∨ p.1 - (p.2 - H) = 4 := by
          by_contra hall
          push Not at hall
          exact hpNotOpenS ⟨hpOpenD,
            lt_of_le_of_ne hpS.2.1 (Ne.symm hall.1),
            lt_of_le_of_ne hpS.2.2.1 (Ne.symm hall.2.1),
            lt_of_le_of_ne hpS.2.2.2 hall.2.2⟩
        rcases hbdS with hyH | hl | hr
        · -- If `p.2 = H` and `p ∈ S`, then `2 ≤ p.1 ≤ 4 ≤ W`, so `p ∈ C`, contradicting `hpNotC`!
          exfalso
          have ⟨hW, hH, _⟩ := threePartition_params inst
          exact hpNotC ⟨by linarith [hpS.2.2.1], by linarith [hpS.2.2.2], by linarith, by linarith⟩
        · simp only [diagLines, Set.mem_union, Set.mem_setOf_eq]
          left; right; linarith
        · simp only [diagLines, Set.mem_union, Set.mem_setOf_eq]
          right; linarith
  -- Any intersection of an axis-aligned line with a diagonal line is a singleton, hence finite
  have hfin_ax_diag : ∀ (A B : Set (ℝ × ℝ)),
      (A = {p | p.1 = x₀} ∨ A = {p | p.1 = x₀ + w} ∨ A = {p | p.2 = y₀} ∨ A = {p | p.2 = y₀ + 4}) →
      (B = {p | p.1 + p.2 = 2 * L} ∨ B = {p | p.1 + p.2 = -(2 * L)} ∨
       B = {p | p.1 - p.2 = 2 * L} ∨ B = {p | p.1 - p.2 = -(2 * L)} ∨
       B = {p | p.1 - p.2 = 2 - H} ∨ B = {p | p.1 - p.2 = 4 - H}) →
      (A ∩ B).Finite := by
    intro A B hA hB
    have hsub1 : ∀ (c d : ℝ), ({p : ℝ × ℝ | p.1 = c} ∩ {p | p.1 + p.2 = d}).Finite := fun c d =>
      (Set.finite_singleton (c, d - c)).subset (fun p ⟨h1, h2⟩ => by
        ext <;> dsimp at h1 h2 ⊢ <;> linarith)
    have hsub2 : ∀ (c d : ℝ), ({p : ℝ × ℝ | p.1 = c} ∩ {p | p.1 - p.2 = d}).Finite := fun c d =>
      (Set.finite_singleton (c, c - d)).subset (fun p ⟨h1, h2⟩ => by
        ext <;> dsimp at h1 h2 ⊢ <;> linarith)
    have hsub3 : ∀ (c d : ℝ), ({p : ℝ × ℝ | p.2 = c} ∩ {p | p.1 + p.2 = d}).Finite := fun c d =>
      (Set.finite_singleton (d - c, c)).subset (fun p ⟨h1, h2⟩ => by
        ext <;> dsimp at h1 h2 ⊢ <;> linarith)
    have hsub4 : ∀ (c d : ℝ), ({p : ℝ × ℝ | p.2 = c} ∩ {p | p.1 - p.2 = d}).Finite := fun c d =>
      (Set.finite_singleton (c + d, c)).subset (fun p ⟨h1, h2⟩ => by
        ext <;> dsimp at h1 h2 ⊢ <;> linarith)
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hsub1 _ _ | exact hsub2 _ _ | exact hsub3 _ _ | exact hsub4 _ _
  have hfin_all : (axLines ∩ diagLines).Finite := by
    have hfin_one : ∀ A : Set (ℝ × ℝ),
        (A = {p | p.1 = x₀} ∨ A = {p | p.1 = x₀ + w} ∨ A = {p | p.2 = y₀} ∨ A = {p | p.2 = y₀ + 4}) →
        (A ∩ diagLines).Finite := by
      intro A hA
      simp only [diagLines, Set.inter_union_distrib_left]
      repeat apply Set.Finite.union
      all_goals apply hfin_ax_diag A _ hA; simp
    simp only [axLines, Set.union_inter_distrib_right]
    repeat apply Set.Finite.union
    all_goals apply hfin_one; simp
  exact hfin_all.subset hsub

/-- Elementary interval packing lemma: if `m` pairwise interior-disjoint intervals `[y_i, y_i + 4]`
lie in `[0, 4k]`, then `m ≤ k`, and if `m = k` then their left endpoints are `0, 4, ..., 4(k-1)`. -/
private lemma interval_packing_4 (k : ℕ) (ys : List ℝ)
    (hbounds : ∀ y ∈ ys, 0 ≤ y ∧ y + 4 ≤ 4 * (k : ℝ))
    (hdisj : ys.Pairwise (fun y₁ y₂ => y₁ + 4 ≤ y₂ ∨ y₂ + 4 ≤ y₁)) :
    ys.length ≤ k ∧ (ys.length = k → ∀ y ∈ ys, ∃ r : Fin k, y = 4 * (r : ℝ)) := by
  -- Sort `ys` in nondecreasing order using `List.mergeSort`
  let s := ys.mergeSort (· ≤ ·)
  have hperm : s.Perm ys := List.mergeSort_perm ys (· ≤ ·)
  have hlen : s.length = ys.length := hperm.length_eq
  have hsorted : s.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) ys
  have hs_bounds : ∀ y ∈ s, 0 ≤ y ∧ y + 4 ≤ 4 * (k : ℝ) := fun y hy => hbounds y (hperm.subset hy)
  have hs_disj : s.Pairwise (fun y₁ y₂ => y₁ + 4 ≤ y₂ ∨ y₂ + 4 ≤ y₁) :=
    hperm.pairwise_iff (fun h => h.symm) |>.mpr hdisj
  have hstep : s.Pairwise (fun y₁ y₂ => y₁ + 4 ≤ y₂) := by
    have hzip := List.Pairwise.and hsorted hs_disj
    exact hzip.imp (fun ⟨hle, hor⟩ => hor.elim id (fun h => by linarith))
  -- Prove by induction on `i < s.length` that `4 * i ≤ s[i]` and `s[i] + 4 * (s.length - i) ≤ 4 * k`
  have hlow : ∀ (i : ℕ) (hi : i < s.length), 4 * (i : ℝ) ≤ s[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 := (hs_bounds s[0] (List.getElem_mem hi)).1
      simpa using h0
    | succ i ih =>
      intro hi
      have hi' : i < s.length := Nat.lt_of_succ_lt hi
      have hprev := ih hi'
      have hgap : s[i] + 4 ≤ s[i + 1] := List.pairwise_iff_getElem.mp hstep i (i + 1) hi' hi (by omega)
      push_cast
      linarith
  have hhigh : ∀ (i : ℕ) (hi : i < s.length), s[i] + 4 * ((s.length - i : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
    intro i hi
    -- Prove by reverse induction on `d = s.length - 1 - i`
    suffices ∀ (d : ℕ) (i : ℕ) (hi : i < s.length), s.length - 1 - i = d →
        s[i] + 4 * ((s.length - i : ℕ) : ℝ) ≤ 4 * (k : ℝ) from this (s.length - 1 - i) i hi rfl
    intro d
    induction d with
    | zero =>
      intro i hi hd
      have hi_eq : s.length - i = 1 := by omega
      rw [hi_eq]
      have hb := (hs_bounds s[i] (List.getElem_mem hi)).2
      simpa using hb
    | succ d ih =>
      intro i hi hd
      have hi1 : i + 1 < s.length := by omega
      have hnext := ih (i + 1) hi1 (by omega)
      have hgap : s[i] + 4 ≤ s[i + 1] := List.pairwise_iff_getElem.mp hstep i (i + 1) hi hi1 (by omega)
      have hsub : (s.length - i : ℕ) = (s.length - (i + 1)) + 1 := by omega
      rw [hsub]
      push_cast
      linarith
  have hle_k : ys.length ≤ k := by
    rw [← hlen]
    by_cases h0 : s.length = 0
    · omega
    · have hpos : 0 < s.length := Nat.pos_of_ne_zero h0
      have h1 := hlow (s.length - 1) (by omega)
      have h2 := (hs_bounds s[s.length - 1] (List.getElem_mem (by omega))).2
      have h3 : 4 * ((s.length - 1 : ℕ) : ℝ) + 4 ≤ 4 * (k : ℝ) := by linarith
      have h4 : (s.length : ℝ) ≤ (k : ℝ) := by
        have : ((s.length - 1 : ℕ) : ℝ) + 1 = (s.length : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos
        linarith
      exact_mod_cast h4
  refine ⟨hle_k, fun hlen_eq y hy => ?_⟩
  have hys : y ∈ s := hperm.symm.subset hy
  rcases List.getElem_of_mem hys with ⟨i, hi, rfl⟩
  have hi_k : i < k := by omega
  have hl := hlow i hi
  have hh := hhigh i hi
  have hsub : ((s.length - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by
    have : s.length - i + i = k := by omega
    have hR : ((s.length - i : ℕ) : ℝ) + (i : ℝ) = (k : ℝ) := by exact_mod_cast this
    linarith
  rw [hsub] at hh
  exact ⟨⟨i, hi_k⟩, by linarith⟩

/-- Theorem 7.5: Exact equivalence between 3-Partition and translations-only connected assembly
of the frame `P₀` and rectangles `P₁, ..., P_{3k}`. -/
theorem thm_translations_three_partition (inst : ThreePartitionInstance) :
    (∃ (t₀ : ℝ × ℝ) (t : Fin (3 * inst.k) → ℝ × ℝ),
      TranslationAssembly (threePartitionFrame inst) (threePartitionRect inst) t₀ t) ↔
    ThreePartition.Accepted inst := by
  classical
  have ⟨hW, hH, hL⟩ := threePartition_params inst
  set W := threePartitionW inst
  set H := threePartitionH inst
  set L := threePartitionL inst
  constructor
  · -- Soundness
    rintro ⟨t₀, t', hA'⟩
    have hA := translationAssembly_shift _ _ t₀ t' hA'
    set t : Fin (3 * inst.k) → ℝ × ℝ := fun i => ((t' i).1 - t₀.1, (t' i).2 - t₀.2)
    rcases hA with ⟨hdisj0, hdisj_ij, hconn⟩
    simp only [translateSet_zero] at hdisj0 hconn
    -- Partition indices into `I_in` (meeting `C`) and `I_out` (disjoint from `C`)
    let Q : Fin (3 * inst.k) → Set (ℝ × ℝ) := fun i => translateSet (t i) (threePartitionRect inst i)
    have hQ_in_C : ∀ i, (Q i ∩ threePartitionC inst).Nonempty → Q i ⊆ threePartitionC inst :=
      fun i hi => rect_sub_C_of_inter_C inst i (t i) (hdisj0 i) hi
    -- Show every `Q i` meets `C` (i.e. `I_out = ∅`)
    have hall_in_C : ∀ i, Q i ⊆ threePartitionC inst := by
      by_contra hnot
      push Not at hnot
      let I_out : Finset (Fin (3 * inst.k)) := Finset.univ.filter (fun i => ¬ (Q i ∩ threePartitionC inst).Nonempty)
      let I_in : Finset (Fin (3 * inst.k)) := Finset.univ.filter (fun i => (Q i ∩ threePartitionC inst).Nonempty)
      have hIout_ne : I_out.Nonempty := by
        rcases hnot with ⟨i₀, hi₀⟩
        refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi₀ (hQ_in_C i₀ h)⟩⟩
      let U_in : Set (ℝ × ℝ) := threePartitionFrame inst ∪ ⋃ j ∈ I_in, Q j
      let U_out : Set (ℝ × ℝ) := ⋃ i ∈ I_out, Q i
      have hunion : threePartitionFrame inst ∪ ⋃ i, Q i = U_in ∪ U_out := by
        ext p
        simp only [U_in, U_out, I_in, I_out, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hF | ⟨i, hi⟩)
          · exact Or.inl (Or.inl hF)
          · by_cases h : (Q i ∩ threePartitionC inst).Nonempty
            · exact Or.inl (Or.inr ⟨i, h, hi⟩)
            · exact Or.inr ⟨i, h, hi⟩
        · rintro ((hF | ⟨i, _, hi⟩) | ⟨i, _, hi⟩)
          · exact Or.inl hF
          · exact Or.inr ⟨i, hi⟩
          · exact Or.inr ⟨i, hi⟩
      have hUin_closed : IsClosed U_in := by
        apply isClosed_closure.union
        apply I_in.finite_toSet.isClosed_biUnion
        intro j _
        dsimp [Q, threePartitionRect]
        rw [translateSet_rectBox]
        exact isClosed_rectBox _ _ _ _
      have hUout_closed : IsClosed U_out := by
        apply I_out.finite_toSet.isClosed_biUnion
        intro i _
        dsimp [Q, threePartitionRect]
        rw [translateSet_rectBox]
        exact isClosed_rectBox _ _ _ _
      have hF_fin : (U_in ∩ U_out).Finite := by
        have hsub : U_in ∩ U_out ⊆ ⋃ i ∈ I_out, (Q i ∩ threePartitionFrame inst) := by
          intro p ⟨hpIn, hpOut⟩
          simp only [U_out, Set.mem_iUnion] at hpOut
          rcases hpOut with ⟨i, hiOut, hpi⟩
          have hiDisjC : Disjoint (Q i) (threePartitionC inst) :=
            Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hiOut).2 |> Set.disjoint_iff_inter_eq_empty.mpr
          simp only [Set.mem_iUnion]
          refine ⟨i, hiOut, hpi, ?_⟩
          rcases hpIn with hpF | hpQ
          · exact hpF
          · simp only [Set.mem_iUnion] at hpQ
            rcases hpQ with ⟨j, hjIn, hpj⟩
            have hjC := hQ_in_C j (Finset.mem_filter.mp hjIn).2 hpj
            exact False.elim (Set.disjoint_left.mp hiDisjC hpi hjC)
        refine (Set.Finite.biUnion I_out.finite_toSet ?_).subset hsub
        intro i hiOut
        have hiDisjC : Disjoint (Q i) (threePartitionC inst) :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hiOut).2)
        exact finite_inter_frame_of_disjoint_C inst i (t i) (hdisj0 i) hiDisjC
      set V := interior (U_in ∪ U_out)
      have hVconn : IsConnected V := by simpa only [V, ← hunion] using hconn
      have hVdiff_conn : IsConnected (V \ (U_in ∩ U_out)) :=
        isConnected_diff_finite isOpen_interior hVconn hF_fin
      -- Separation of `V \ (U_in ∩ U_out)` by the two open sets `V \ U_out` and `V \ U_in`
      have hopen1 : IsOpen (V \ U_out) := isOpen_interior.sdiff hUout_closed
      have hopen2 : IsOpen (V \ U_in) := isOpen_interior.sdiff hUin_closed
      have hcover : V \ (U_in ∩ U_out) ⊆ (V \ U_out) ∪ (V \ U_in) := by
        intro p ⟨hpV, hpNot⟩
        rcases interior_subset hpV with hpIn | hpOut
        · exact Or.inl ⟨hpV, fun hpO => hpNot ⟨hpIn, hpO⟩⟩
        · exact Or.inr ⟨hpV, fun hpI => hpNot ⟨hpI, hpOut⟩⟩
      have hne1 : ((V \ (U_in ∩ U_out)) ∩ (V \ U_out)).Nonempty := by
        -- Point `(0, -2)` lies in `interior P₀ ⊆ V \ U_out`
        have hp_intF : ((0 : ℝ), (-2 : ℝ)) ∈ interior (threePartitionFrame inst) := by
          apply openDelta_diff_sub_interior_frame
          refine ⟨?_, ?_⟩
          · change |(0 : ℝ)| + |(-2 : ℝ)| < 2 * L; norm_num; linarith
          · rintro (hC | hS)
            · linarith [hC.2.2.1]
            · linarith [hS.2.1]
        have hpV : ((0 : ℝ), (-2 : ℝ)) ∈ V :=
          interior_mono (Set.subset_union_of_subset_left Set.subset_union_left _) hp_intF
        have hpNotOut : ((0 : ℝ), (-2 : ℝ)) ∉ U_out := by
          simp only [U_out, Set.mem_iUnion, not_exists]
          intro i _ hmem
          have hQeq : Q i = rectBox (t i).1 ((t i).1 + 4 * (inst.a i : ℝ)) (t i).2 ((t i).2 + 4) := by
            dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
          rw [hQeq] at hmem
          have hcl : ((0 : ℝ), (-2 : ℝ)) ∈ closure (interior (Q i)) := by
            rw [hQeq, interior_rectBox]
            have hw : 0 < 4 * (inst.a i : ℝ) := by
              have : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
              linarith
            have heq : openRectBox (t i).1 ((t i).1 + 4 * (inst.a i : ℝ)) (t i).2 ((t i).2 + 4) =
                Set.Ioo (t i).1 ((t i).1 + 4 * (inst.a i : ℝ)) ×ˢ Set.Ioo (t i).2 ((t i).2 + 4) := by
              ext ⟨u, v⟩; simp only [openRectBox, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]; tauto
            rw [heq, closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
            exact ⟨⟨hmem.1, hmem.2.1⟩, ⟨hmem.2.2.1, hmem.2.2.2⟩⟩
          rcases mem_closure_iff.mp hcl _ isOpen_interior hp_intF with ⟨q, hqF, hqQ⟩
          exact Set.disjoint_left.mp (hdisj0 i) hqF hqQ
        exact ⟨(0, -2), ⟨hpV, fun h => hpNotOut h.2⟩, hpV, hpNotOut⟩
      have hne2 : ((V \ (U_in ∩ U_out)) ∩ (V \ U_in)).Nonempty := by
        rcases hIout_ne with ⟨i₀, hi₀⟩
        let mid : ℝ × ℝ := ((t i₀).1 + 2 * (inst.a i₀ : ℝ), (t i₀).2 + 2)
        have ha : (1 : ℝ) ≤ (inst.a i₀ : ℝ) := by exact_mod_cast inst.ha_pos i₀
        have hmid_intQ : mid ∈ interior (Q i₀) := by
          have hQeq : Q i₀ = rectBox (t i₀).1 ((t i₀).1 + 4 * (inst.a i₀ : ℝ)) (t i₀).2 ((t i₀).2 + 4) := by
            dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
          rw [hQeq, interior_rectBox]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hmidV : mid ∈ V :=
          interior_mono (Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem hi₀) _) hmid_intQ
        have hmidNotIn : mid ∉ U_in := by
          rintro (hF | hQ)
          · rcases mem_closure_iff.mp hF _ isOpen_interior hmid_intQ with ⟨q, hqQ, hqD, hqNotCS⟩
            have hopen2 : IsOpen (interior (Q i₀) \ (threePartitionC inst ∪ threePartitionSlit inst)) :=
              isOpen_interior.sdiff ((isClosed_rectBox _ _ _ _).union (isClosed_threePartitionSlit inst))
            rcases Metric.mem_nhds_iff.mp (hopen2.mem_nhds ⟨hqQ, hqNotCS⟩) with ⟨r, hr, hball⟩
            let s := min (1 / 2) (r / (2 * (|q.1| + |q.2| + 1)))
            have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
            let q' : ℝ × ℝ := ((1 - s) * q.1, (1 - s) * q.2)
            have hq'_ball : q' ∈ Metric.ball q r := by
              rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              have h1 : |q'.1 - q.1| = s * |q.1| := by
                have : q'.1 - q.1 = -(s * q.1) := by dsimp [q']; ring
                rw [this, abs_neg, abs_mul, abs_of_pos hs0]
              have h2 : |q'.2 - q.2| = s * |q.2| := by
                have : q'.2 - q.2 = -(s * q.2) := by dsimp [q']; ring
                rw [this, abs_neg, abs_mul, abs_of_pos hs0]
              have hden : 0 < |q.1| + |q.2| + 1 := by positivity
              have hsb : s * (|q.1| + |q.2| + 1) ≤ r / 2 := by
                have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / (2 * (|q.1| + |q.2| + 1))))
                  (le_of_lt hden)
                rwa [show r / (2 * (|q.1| + |q.2| + 1)) * (|q.1| + |q.2| + 1) = r / 2 by
                  field_simp [ne_of_gt hden]] at hle
              rw [h1, h2]
              exact max_lt (by nlinarith [abs_nonneg q.1, abs_nonneg q.2])
                (by nlinarith [abs_nonneg q.1, abs_nonneg q.2])
            have hq'_mem := hball hq'_ball
            have hq'_openD : q' ∈ threePartitionOpenDelta inst := by
              change |(1 - s) * q.1| + |(1 - s) * q.2| < 2 * L
              rw [abs_mul, abs_mul, abs_of_pos (by linarith [min_le_left (1 / 2) (r / (2 * (|q.1| + |q.2| + 1)))])]
              have hqD' : |q.1| + |q.2| ≤ 2 * L := hqD
              nlinarith [min_le_left (1 / 2) (r / (2 * (|q.1| + |q.2| + 1)))]
            exact Set.disjoint_left.mp (hdisj0 i₀)
              (openDelta_diff_sub_interior_frame inst ⟨hq'_openD, hq'_mem.2⟩) hq'_mem.1
          · simp only [Set.mem_iUnion] at hQ
            rcases hQ with ⟨j, hjIn, hmidj⟩
            have hmidC := hQ_in_C j (Finset.mem_filter.mp hjIn).2 hmidj
            have hdisjC : Disjoint (Q i₀) (threePartitionC inst) :=
              Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi₀).2)
            exact Set.disjoint_left.mp hdisjC (interior_subset hmid_intQ) hmidC
        exact ⟨mid, ⟨hmidV, fun h => hmidNotIn h.1⟩, hmidV, hmidNotIn⟩
      rcases hVdiff_conn.isPreconnected (V \ U_out) (V \ U_in) hopen1 hopen2 hcover hne1 hne2 with
        ⟨p, ⟨hpV, _⟩, ⟨_, hpNotOut⟩, ⟨_, hpNotIn⟩⟩
      exact (interior_subset hpV).elim hpNotIn hpNotOut
    -- Now every `Q i ⊆ C`! Use the elementary strip-counting argument.
    have hbounds_i : ∀ i : Fin (3 * inst.k),
        0 ≤ (t i).1 ∧ (t i).1 + 4 * (inst.a i : ℝ) ≤ W ∧ 0 ≤ (t i).2 ∧ (t i).2 + 4 ≤ H := by
      intro i
      have hsub := hall_in_C i
      have hQeq : Q i = rectBox (t i).1 ((t i).1 + 4 * (inst.a i : ℝ)) (t i).2 ((t i).2 + 4) := by
        dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
      rw [hQeq] at hsub
      have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
      have hbl := hsub (a := ((t i).1, (t i).2)) ⟨le_rfl, by linarith, le_rfl, by linarith⟩
      have htr := hsub (a := ((t i).1 + 4 * (inst.a i : ℝ), (t i).2 + 4)) ⟨by linarith, le_rfl, by linarith, le_rfl⟩
      exact ⟨hbl.1, htr.2.1, hbl.2.2.1, htr.2.2.2⟩
    -- Collect all x-endpoints `{0, W} ∪ {x_i, x_i + 4 a_i}` and sort into a strictly increasing list
    let xsFin : Finset ℝ :=
      {0, W} ∪ (Finset.univ.image fun i : Fin (3 * inst.k) => (t i).1) ∪
        (Finset.univ.image fun i : Fin (3 * inst.k) => (t i).1 + 4 * (inst.a i : ℝ))
    let xs : List ℝ := xsFin.sort (· ≤ ·)
    have hxs_nodup : xs.Nodup := Finset.sort_nodup _ _
    have hxs_sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hxs_lt : xs.Pairwise (· < ·) :=
      (List.Pairwise.and hxs_sorted hxs_nodup).imp
        (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
    have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ xsFin := fun x => Finset.mem_sort _
    have hxs_bounds : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ W := by
      intro x hx
      rw [hxs_mem] at hx
      simp only [xsFin, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
      · have hb := hbounds_i i
        have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
        exact ⟨hb.1, by linarith⟩
      · have hb := hbounds_i i
        have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
        exact ⟨by linarith, hb.2.1⟩
    have h0_mem : (0 : ℝ) ∈ xs := (hxs_mem 0).mpr (by simp [xsFin])
    have hW_mem : W ∈ xs := (hxs_mem W).mpr (by simp [xsFin])
    have hxs_len : 2 ≤ xs.length := by
      have hne : (0 : ℝ) ≠ W := by linarith
      have hcard : 2 ≤ xsFin.card := by
        have hsub : ({0, W} : Finset ℝ) ⊆ xsFin := by
          intro x hx
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        calc 2 = ({0, W} : Finset ℝ).card := by rw [Finset.card_pair hne]
          _ ≤ xsFin.card := Finset.card_le_card hsub
      simpa [xs] using hcard
    have hxs_first : xs[0]'(by omega) = 0 := by
      apply le_antisymm
      · rcases List.getElem_of_mem h0_mem with ⟨idx, hidx, hval⟩
        by_cases h0 : idx = 0
        · subst h0; exact le_of_eq hval
        · exact le_of_lt (hval ▸ List.pairwise_iff_getElem.mp hxs_lt 0 idx (by omega) hidx (by omega))
      · exact (hxs_bounds _ (List.getElem_mem _)).1
    have hxs_last : xs[xs.length - 1]'(by omega) = W := by
      apply le_antisymm
      · exact (hxs_bounds _ (List.getElem_mem _)).2
      · rcases List.getElem_of_mem hW_mem with ⟨idx, hidx, hval⟩
        by_cases hlast : idx = xs.length - 1
        · subst hlast; exact le_of_eq hval.symm
        · exact le_of_lt (hval ▸ List.pairwise_iff_getElem.mp hxs_lt idx (xs.length - 1) hidx (by omega) (by omega))
    -- Active rectangles on strip `s : Fin m` where `m = xs.length - 1`
    let m := xs.length - 1
    -- Telescope sum over `Fin m` filtered by `a ≤ s.1 ∧ s.1 < b`
    have htelescope : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < xs.length),
        (∑ s : Fin m, if a ≤ s.1 ∧ s.1 < b then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0) =
          xs[b]'hb - xs[a]'(by omega) := by
      intro a b ha hb
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this
        have hzero : ∀ s : Fin m, ¬ (0 ≤ s.1 ∧ s.1 < 0) := fun _ h => by omega
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero, sub_self]
      | succ b ih =>
        by_cases hab : a = b + 1
        · subst hab
          have hzero : ∀ s : Fin m, ¬ (b + 1 ≤ s.1 ∧ s.1 < b + 1) := fun _ ⟨h1, h2⟩ => by omega
          simp only [hzero, ↓reduceIte, Finset.sum_const_zero, sub_self]
        · have hb_lt : b < m := by omega
          let sb : Fin m := ⟨b, hb_lt⟩
          have hsplit :
              (∑ s : Fin m, if a ≤ s.1 ∧ s.1 < b + 1 then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0) =
              (∑ s : Fin m, if a ≤ s.1 ∧ s.1 < b then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0) +
              (xs[b + 1]'hb - xs[b]'(by omega)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sb)]
            have hsb : (if a ≤ sb.1 ∧ sb.1 < b + 1 then xs[sb.1 + 1]'(by omega) - xs[sb.1]'(by omega) else 0) =
                xs[b + 1]'hb - xs[b]'(by omega) := by
              have hcond : a ≤ sb.1 ∧ sb.1 < b + 1 := ⟨by dsimp [sb]; omega, by dsimp [sb]; omega⟩
              rw [if_pos hcond]
            rw [hsb, add_comm]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sb)]
            have hsb0 : (if a ≤ sb.1 ∧ sb.1 < b then xs[sb.1 + 1]'(by omega) - xs[sb.1]'(by omega) else 0) = 0 := by
              have hcond : ¬ (a ≤ sb.1 ∧ sb.1 < b) := by dsimp [sb]; omega
              simp only [hcond, ↓reduceIte]
            rw [hsb0, zero_add]
            apply Finset.sum_congr rfl
            intro s hs
            have hne : s.1 ≠ b := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
            have hiff : (a ≤ s.1 ∧ s.1 < b + 1) ↔ (a ≤ s.1 ∧ s.1 < b) := by omega
            simp only [hiff]
          rw [hsplit, ih (by omega) (by omega)]
          ring
    let active (s : Fin m) : Finset (Fin (3 * inst.k)) :=
      Finset.univ.filter (fun i => (t i).1 ≤ xs[s.1]'(by omega) ∧ xs[s.1 + 1]'(by omega) ≤ (t i).1 + 4 * (inst.a i : ℝ))
    -- On each strip `s`, active rectangles have pairwise disjoint y-intervals
    have hactive_pack : ∀ s : Fin m,
        (active s).card ≤ inst.k ∧
        ((active s).card = inst.k → ∀ i ∈ active s, ∃ r : Fin inst.k, (t i).2 = 4 * (r : ℝ)) := by
      intro s
      let L_i := (active s).toList
      have hL_nodup : L_i.Nodup := Finset.nodup_toList _
      have hpack := interval_packing_4 inst.k (L_i.map fun i => (t i).2) ?_ ?_
      · refine ⟨by simpa [L_i] using hpack.1, fun hcard i hi => ?_⟩
        have hlen_eq : (L_i.map fun j => (t j).2).length = inst.k := by simpa [L_i] using hcard
        exact hpack.2 hlen_eq ((t i).2) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
      · intro y hy
        rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
        exact ⟨(hbounds_i i).2.2.1, (hbounds_i i).2.2.2⟩
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hL_nodup
        intro i j hi hj hne
        have hi_act := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        have hj_act := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        have hstrip : xs[s.1]'(by omega) < xs[s.1 + 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hxs_lt s.1 (s.1 + 1) (by omega) (by omega) (by omega)
        let xmid := (xs[s.1]'(by omega) + xs[s.1 + 1]'(by omega)) / 2
        by_contra hnot
        push Not at hnot
        let ymid := (max (t i).2 (t j).2 + min ((t i).2 + 4) ((t j).2 + 4)) / 2
        have hlt_y : max (t i).2 (t j).2 < min ((t i).2 + 4) ((t j).2 + 4) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          exact ⟨⟨by linarith, hnot.2⟩, ⟨hnot.1, by linarith⟩⟩
        have hpi : (xmid, ymid) ∈ interior (Q i) := by
          have hQeq : Q i = rectBox (t i).1 ((t i).1 + 4 * (inst.a i : ℝ)) (t i).2 ((t i).2 + 4) := by
            dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
          rw [hQeq, interior_rectBox]
          exact ⟨by dsimp [xmid]; linarith, by dsimp [xmid]; linarith,
                 by dsimp [ymid]; linarith [le_max_left (t i).2 (t j).2],
                 by dsimp [ymid]; linarith [min_le_left ((t i).2 + 4) ((t j).2 + 4)]⟩
        have hpj : (xmid, ymid) ∈ interior (Q j) := by
          have hQeq : Q j = rectBox (t j).1 ((t j).1 + 4 * (inst.a j : ℝ)) (t j).2 ((t j).2 + 4) := by
            dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
          rw [hQeq, interior_rectBox]
          exact ⟨by dsimp [xmid]; linarith, by dsimp [xmid]; linarith,
                 by dsimp [ymid]; linarith [le_max_right (t i).2 (t j).2],
                 by dsimp [ymid]; linarith [min_le_right ((t i).2 + 4) ((t j).2 + 4)]⟩
        exact Set.disjoint_left.mp (hdisj_ij i j hne) hpi hpj
    -- For each `i`, the strips where `i ∈ active s` form an exact contiguous range summing to `4 * a_i`
    have hrect_strips : ∀ i : Fin (3 * inst.k),
        (∑ s : Fin m, if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0) =
          4 * (inst.a i : ℝ) := by
      intro i
      have hleft_mem : (t i).1 ∈ xs := (hxs_mem _).mpr (by
        simp only [xsFin, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; right; exact ⟨i, rfl⟩)
      have hright_mem : (t i).1 + 4 * (inst.a i : ℝ) ∈ xs := (hxs_mem _).mpr (by
        simp only [xsFin, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        right; exact ⟨i, rfl⟩)
      rcases List.getElem_of_mem hleft_mem with ⟨aIdx, haIdx, haVal⟩
      rcases List.getElem_of_mem hright_mem with ⟨bIdx, hbIdx, hbVal⟩
      have hab : aIdx < bIdx := by
        by_contra hge; push Not at hge
        have hle : xs[bIdx]'hbIdx ≤ xs[aIdx]'haIdx := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp hxs_lt bIdx aIdx hbIdx haIdx hlt)
        have ha1 : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
        linarith
      have hiff : ∀ s : Fin m, i ∈ active s ↔ aIdx ≤ s.1 ∧ s.1 < bIdx := by
        intro s
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hbVal, ← haVal]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · by_contra hlt; push Not at hlt
            have := List.pairwise_iff_getElem.mp hxs_lt s.1 aIdx (by omega) haIdx hlt
            linarith
          · by_contra hge; push Not at hge
            have := List.pairwise_iff_getElem.mp hxs_lt bIdx (s.1 + 1) hbIdx (by omega) (by omega)
            linarith
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hxs_lt aIdx s.1 haIdx (by omega) hlt)
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with heq | hlt
            · exact le_of_eq (by subst heq; rfl)
            · exact le_of_lt (List.pairwise_iff_getElem.mp hxs_lt (s.1 + 1) bIdx (by omega) hbIdx hlt)
      calc (∑ s : Fin m, if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0)
          = ∑ s : Fin m, if aIdx ≤ s.1 ∧ s.1 < bIdx then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0 := by
            apply Finset.sum_congr rfl; intro s _; simp only [hiff s]
        _ = xs[bIdx]'hbIdx - xs[aIdx]'haIdx := htelescope aIdx bIdx (le_of_lt hab) hbIdx
        _ = 4 * (inst.a i : ℝ) := by rw [haVal, hbVal]; ring
    -- Double-count the total area: `∑_s (xs[s+1] - xs[s]) * |active s| = k * W`
    have htotal_strip : ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) = W := by
      have h1 : ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) =
          ∑ s : Fin m, if 0 ≤ s.1 ∧ s.1 < m then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        have : 0 ≤ s.1 ∧ s.1 < m := ⟨Nat.zero_le _, s.2⟩
        simp [this]
      rw [h1, htelescope 0 m (Nat.zero_le _) (by omega), hxs_first, hxs_last, sub_zero]
    have hdouble :
        ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) * ((active s).card : ℝ) =
        (inst.k : ℝ) * W := by
      calc ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) * ((active s).card : ℝ)
          = ∑ s : Fin m, ∑ i : Fin (3 * inst.k),
              if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0 := by
            apply Finset.sum_congr rfl
            intro s _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hfilt : Finset.univ.filter (fun i => i ∈ active s) = active s := by ext i; simp
            rw [hfilt]
        _ = ∑ i : Fin (3 * inst.k), ∑ s : Fin m,
              if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0 := Finset.sum_comm
        _ = ∑ i : Fin (3 * inst.k), 4 * (inst.a i : ℝ) := by
            apply Finset.sum_congr rfl; intro i _; exact hrect_strips i
        _ = 4 * ∑ i : Fin (3 * inst.k), (inst.a i : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = (inst.k : ℝ) * W := by
            have hsumR : ∑ i : Fin (3 * inst.k), (inst.a i : ℝ) = (inst.k : ℝ) * (inst.B : ℝ) := by
              exact_mod_cast inst.hsum
            rw [hsumR]; dsimp [W, threePartitionW]; ring
    -- Therefore `(active s).card = inst.k` for EVERY strip `s`!
    have hcard_eq : ∀ s : Fin m, (active s).card = inst.k := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨s₀, hs₀⟩
      have hlt₀ : ((active s₀).card : ℝ) < (inst.k : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (hactive_pack s₀).1 hs₀
      have hdx₀ : 0 < xs[s₀.1 + 1]'(by omega) - xs[s₀.1]'(by omega) :=
        sub_pos.mpr (List.pairwise_iff_getElem.mp hxs_lt s₀.1 (s₀.1 + 1) (by omega) (by omega) (by omega))
      have hstrict :
          ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) * ((active s).card : ℝ) <
          ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) * (inst.k : ℝ) := by
        apply Finset.sum_lt_sum
        · intro s _
          have hdx : 0 ≤ xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) :=
            le_of_lt (sub_pos.mpr (List.pairwise_iff_getElem.mp hxs_lt s.1 (s.1 + 1) (by omega) (by omega) (by omega)))
          have hle : ((active s).card : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast (hactive_pack s).1
          exact mul_le_mul_of_nonneg_left hle hdx
        · exact ⟨s₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt₀ hdx₀⟩
      rw [← Finset.sum_mul, htotal_strip] at hstrict
      linarith
    -- Hence every rectangle `i` has `(t i).2 = 4 * r` for some `r : Fin inst.k`
    have hy_grid : ∀ i : Fin (3 * inst.k), ∃ r : Fin inst.k, (t i).2 = 4 * (r : ℝ) := by
      intro i
      -- `i` belongs to at least one strip `s` (since `hrect_strips i = 4 * a_i > 0`)
      have hne : ∃ s : Fin m, i ∈ active s := by
        by_contra hnone
        push Not at hnone
        have h0 := hrect_strips i
        have hsum0 : (∑ s : Fin m, if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ => by simp [hnone s]
        have ha : (1 : ℝ) ≤ (inst.a i : ℝ) := by exact_mod_cast inst.ha_pos i
        linarith
      rcases hne with ⟨s, hs⟩
      exact (hactive_pack s).2 (hcard_eq s) i hs
    choose part hpart using hy_grid
    refine ⟨part, fun r => ?_⟩
    -- For each strip `s`, there is a UNIQUE `i ∈ active s` with `part i = r`!
    have huniq_strip : ∀ s : Fin m, ((active s).filter (fun i => part i = r)).card = 1 := by
      intro s
      have hinj : Set.InjOn part (active s : Set (Fin (3 * inst.k))) := by
        intro i hi j hj heq
        by_contra hne
        have hy_eq : (t i).2 = (t j).2 := by rw [hpart i, hpart j, heq]
        have hi_act := (Finset.mem_filter.mp hi).2
        have hj_act := (Finset.mem_filter.mp hj).2
        have hstrip : xs[s.1]'(by omega) < xs[s.1 + 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hxs_lt s.1 (s.1 + 1) (by omega) (by omega) (by omega)
        let xmid := (xs[s.1]'(by omega) + xs[s.1 + 1]'(by omega)) / 2
        let ymid := (t i).2 + 2
        have hpi : (xmid, ymid) ∈ interior (Q i) := by
          have hQeq : Q i = rectBox (t i).1 ((t i).1 + 4 * (inst.a i : ℝ)) (t i).2 ((t i).2 + 4) := by
            dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
          rw [hQeq, interior_rectBox]
          exact ⟨by dsimp [xmid]; linarith, by dsimp [xmid]; linarith,
                 by dsimp [ymid]; linarith, by dsimp [ymid]; linarith⟩
        have hpj : (xmid, ymid) ∈ interior (Q j) := by
          have hQeq : Q j = rectBox (t j).1 ((t j).1 + 4 * (inst.a j : ℝ)) (t j).2 ((t j).2 + 4) := by
            dsimp [Q, threePartitionRect]; rw [translateSet_rectBox]; simp [add_comm]
          rw [hQeq, interior_rectBox]
          exact ⟨by dsimp [xmid]; linarith, by dsimp [xmid]; linarith,
                 by dsimp [ymid]; linarith, by dsimp [ymid]; linarith⟩
        exact Set.disjoint_left.mp (hdisj_ij i j hne) hpi hpj
      have hsurj : (active s).image part = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj, hcard_eq s, Fintype.card_fin]
      have hmem : r ∈ (active s).image part := by rw [hsurj]; exact Finset.mem_univ r
      rcases Finset.mem_image.mp hmem with ⟨i₀, hi₀, hpi₀⟩
      rw [Finset.card_eq_one]
      refine ⟨i₀, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hpj⟩; exact hinj hj hi₀ (hpj.trans hpi₀.symm)
      · rintro rfl; exact ⟨hi₀, hpi₀⟩
    -- Sum `4 * a_i` over `part i = r` by double-counting over strips `s`
    have hsumR : ∑ i ∈ Finset.univ.filter (fun i => part i = r), 4 * (inst.a i : ℝ) = W := by
      calc ∑ i ∈ Finset.univ.filter (fun i => part i = r), 4 * (inst.a i : ℝ)
          = ∑ i ∈ Finset.univ.filter (fun i => part i = r),
              ∑ s : Fin m, if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0 := by
            apply Finset.sum_congr rfl; intro i _; exact (hrect_strips i).symm
        _ = ∑ s : Fin m, ∑ i ∈ Finset.univ.filter (fun i => part i = r),
              if i ∈ active s then xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega) else 0 := Finset.sum_comm
        _ = ∑ s : Fin m, (xs[s.1 + 1]'(by omega) - xs[s.1]'(by omega)) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : (Finset.univ.filter (fun i => part i = r)).filter (fun i => i ∈ active s) =
                (active s).filter (fun i => part i = r) := by
              ext i; simp [and_comm]
            rw [hfilt, huniq_strip s]
            simp
        _ = W := htotal_strip
    have hsumR' : (∑ i ∈ Finset.univ.filter (fun i => part i = r), (inst.a i : ℝ)) = (inst.B : ℝ) := by
      rw [← Finset.mul_sum] at hsumR
      dsimp [W, threePartitionW] at hsumR
      linarith
    exact_mod_cast hsumR'
  · -- Completeness
    rintro ⟨part, hpart⟩
    -- Place `Q₀ = P₀` and tile each strip `[0, 4B] × [4r, 4r+4]` left-to-right by `T_r`
    let xOff : Fin (3 * inst.k) → ℝ := fun i =>
      ∑ j ∈ Finset.univ.filter (fun j => part j = part i ∧ j < i), 4 * (inst.a j : ℝ)
    let t : Fin (3 * inst.k) → ℝ × ℝ := fun i => (xOff i, 4 * (part i : ℝ))
    refine ⟨(0, 0), t, ?_, ?_, ?_⟩
    · -- `Disjoint (interior P₀) (interior Q_i)`
      intro i
      rw [translateSet_zero]
      have hQsubC : translateSet (t i) (threePartitionRect inst i) ⊆ threePartitionC inst := by
        unfold threePartitionRect threePartitionC
        rw [translateSet_rectBox]
        intro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2⟩
        have hxOff_nn : 0 ≤ xOff i := Finset.sum_nonneg fun j _ => by positivity
        have hxOff_le : xOff i + 4 * (inst.a i : ℝ) ≤ W := by
          have hsub : insert i (Finset.univ.filter (fun j => part j = part i ∧ j < i)) ⊆
              Finset.univ.filter (fun j => part j = part i) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with rfl | ⟨hp, _⟩
            · rfl
            · exact hp
          have hnotmem : i ∉ Finset.univ.filter (fun j => part j = part i ∧ j < i) := by simp
          calc xOff i + 4 * (inst.a i : ℝ)
              = ∑ j ∈ insert i (Finset.univ.filter (fun j => part j = part i ∧ j < i)), 4 * (inst.a j : ℝ) := by
                rw [Finset.sum_insert hnotmem, add_comm]
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j => part j = part i), 4 * (inst.a j : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = W := by
                rw [← Finset.mul_sum]
                have hR : (∑ j ∈ Finset.univ.filter (fun j => part j = part i), (inst.a j : ℝ)) = (inst.B : ℝ) := by
                  exact_mod_cast hpart (part i)
                rw [hR]; rfl
        have hr_le : (part i : ℝ) + 1 ≤ (inst.k : ℝ) := by exact_mod_cast (part i).2
        have hr_nn : (0 : ℝ) ≤ (part i : ℝ) := Nat.cast_nonneg _
        exact ⟨by linarith, by linarith, by dsimp [t] at hy1; linarith, by dsimp [H, threePartitionH]; linarith⟩
      exact Disjoint.mono interior_subset (interior_mono hQsubC) (disjoint_frame_interior_C inst)
    · -- Pairwise disjoint interiors of `Q_i` and `Q_j`
      intro i j hne
      dsimp only
      unfold threePartitionRect
      rw [translateSet_rectBox, translateSet_rectBox, interior_rectBox, interior_rectBox]
      rw [Set.disjoint_left]
      intro ⟨x, y⟩ ⟨hix1, hix2, hiy1, hiy2⟩ ⟨hjx1, hjx2, hjy1, hjy2⟩
      by_cases hp : part i = part j
      · -- Same strip: WLOG `i < j`, then `xOff i + 4 a_i ≤ xOff j`
        have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
        have hle_off : ∀ u v : Fin (3 * inst.k), part u = part v → u < v →
            xOff u + 4 * (inst.a u : ℝ) ≤ xOff v := by
          intro u v hpuv huv
          have hsub : insert u (Finset.univ.filter (fun w => part w = part u ∧ w < u)) ⊆
              Finset.univ.filter (fun w => part w = part v ∧ w < v) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            rcases hw with rfl | ⟨hpu, hwu⟩
            · exact ⟨hpuv, huv⟩
            · exact ⟨hpu.trans hpuv, lt_trans hwu huv⟩
          have hnotmem : u ∉ Finset.univ.filter (fun w => part w = part u ∧ w < u) := by simp
          calc xOff u + 4 * (inst.a u : ℝ)
              = ∑ w ∈ insert u (Finset.univ.filter (fun w => part w = part u ∧ w < u)), 4 * (inst.a w : ℝ) := by
                rw [Finset.sum_insert hnotmem, add_comm]
            _ ≤ xOff v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        rcases hlt_or with hij | hji
        · have := hle_off i j hp hij; dsimp [t] at hix2 hjx1; linarith
        · have := hle_off j i hp.symm hji; dsimp [t] at hjx2 hix1; linarith
      · -- Different strips: `4 * part i` and `4 * part j` differ by at least 4
        have hne_nat : (part i : ℕ) ≠ (part j : ℕ) := fun h => hp (Fin.ext h)
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have hle : (part i : ℝ) + 1 ≤ (part j : ℝ) := by exact_mod_cast hlt
          dsimp [t] at hiy2 hjy1; linarith
        · have hle : (part j : ℝ) + 1 ≤ (part i : ℝ) := by exact_mod_cast hgt
          dsimp [t] at hjy2 hiy1; linarith
    · -- Connected interior of union: `⋃ i, Q_i = C`, so `interior (P₀ ∪ ⋃ i, Q_i) = openDelta \ S`
      rw [translateSet_zero]
      have hunionC : (⋃ i, translateSet (t i) (threePartitionRect inst i)) = threePartitionC inst := by
        ext ⟨x, y⟩
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          unfold threePartitionRect at hi
          rw [translateSet_rectBox] at hi
          have hxOff_nn : 0 ≤ xOff i := Finset.sum_nonneg fun j _ => by positivity
          have hxOff_le : xOff i + 4 * (inst.a i : ℝ) ≤ W := by
            have hsub : insert i (Finset.univ.filter (fun j => part j = part i ∧ j < i)) ⊆
                Finset.univ.filter (fun j => part j = part i) := by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rcases hj with rfl | ⟨hp, _⟩
              · rfl
              · exact hp
            have hnotmem : i ∉ Finset.univ.filter (fun j => part j = part i ∧ j < i) := by simp
            calc xOff i + 4 * (inst.a i : ℝ)
                = ∑ j ∈ insert i (Finset.univ.filter (fun j => part j = part i ∧ j < i)), 4 * (inst.a j : ℝ) := by
                  rw [Finset.sum_insert hnotmem, add_comm]
              _ ≤ ∑ j ∈ Finset.univ.filter (fun j => part j = part i), 4 * (inst.a j : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ = W := by
                  rw [← Finset.mul_sum]
                  have hR : (∑ j ∈ Finset.univ.filter (fun j => part j = part i), (inst.a j : ℝ)) = (inst.B : ℝ) := by
                    exact_mod_cast hpart (part i)
                  rw [hR]; rfl
          have hr_le : (part i : ℝ) + 1 ≤ (inst.k : ℝ) := by exact_mod_cast (part i).2
          exact ⟨by linarith [hi.1], by linarith [hi.2.1], by linarith [hi.2.2.1],
            by dsimp [H, threePartitionH]; linarith [hi.2.2.2]⟩
        · rintro ⟨hx1, hx2, hy1, hy2⟩
          -- Pick strip `r : Fin inst.k` with `4r ≤ y ≤ 4r + 4`
          let rNat := min (inst.k - 1) ⌊y / 4⌋₊
          have hr_lt : rNat < inst.k :=
            lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by have := inst.hk; omega) Nat.one_pos)
          let r : Fin inst.k := ⟨rNat, hr_lt⟩
          have hy_r : 4 * (r : ℝ) ≤ y ∧ y ≤ 4 * (r : ℝ) + 4 := by
            constructor
            · have hle : (rNat : ℝ) ≤ y / 4 := by
                calc (rNat : ℝ) ≤ (⌊y / 4⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
                  _ ≤ y / 4 := Nat.floor_le (by linarith)
              linarith
            · by_cases hmin : ⌊y / 4⌋₊ ≤ inst.k - 1
              · have hr_eq : rNat = ⌊y / 4⌋₊ := min_eq_right hmin
                have hlt : y / 4 < (⌊y / 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (y / 4)
                change y ≤ 4 * (rNat : ℝ) + 4
                rw [hr_eq]; linarith
              · push Not at hmin
                have hr_eq : rNat = inst.k - 1 := min_eq_left (le_of_lt hmin)
                change y ≤ 4 * (rNat : ℝ) + 4
                have hk1 : ((inst.k - 1 : ℕ) : ℝ) + 1 = (inst.k : ℝ) := by
                  exact_mod_cast Nat.sub_add_cancel inst.hk
                rw [hr_eq]; dsimp [H, threePartitionH] at hy2; linarith
          -- Pick the largest `i ∈ T_r` with `xOff i ≤ x`
          let Tr := Finset.univ.filter (fun i => part i = r)
          have hTr_ne : Tr.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have h0 := hpart r
            rw [show Finset.univ.filter (fun i => part i = r) = Tr from rfl, hemp, Finset.sum_empty] at h0
            have := inst.hB; omega
          let cand := Tr.filter (fun i => xOff i ≤ x)
          have hcand_ne : cand.Nonempty := by
            let iMin := Tr.min' hTr_ne
            have hiMin_mem : iMin ∈ Tr := Finset.min'_mem Tr hTr_ne
            have hxMin : xOff iMin = 0 := by
              have hemp : Finset.univ.filter (fun j => part j = part iMin ∧ j < iMin) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro j hj
                have hj' := (Finset.mem_filter.mp hj).2
                have hjTr : j ∈ Tr := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hj'.1.trans (Finset.mem_filter.mp hiMin_mem).2⟩
                exact not_lt.mpr (Finset.min'_le Tr j hjTr) hj'.2
              simp [xOff, hemp]
            exact ⟨iMin, Finset.mem_filter.mpr ⟨hiMin_mem, by linarith⟩⟩
          let iMax := cand.max' hcand_ne
          have hiMax_mem := Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)
          have hiMax_part : part iMax = r := (Finset.mem_filter.mp hiMax_mem.1).2
          have hiMax_x1 : xOff iMax ≤ x := hiMax_mem.2
          have hiMax_x2 : x ≤ xOff iMax + 4 * (inst.a iMax : ℝ) := by
            let above := Tr.filter (fun j => iMax < j)
            by_cases habove : above.Nonempty
            · let jNext := above.min' habove
              have hjNext_mem := Finset.mem_filter.mp (Finset.min'_mem above habove)
              have hjNext_not : x < xOff jNext := by
                by_contra hle; push Not at hle
                have hj_cand : jNext ∈ cand := Finset.mem_filter.mpr ⟨hjNext_mem.1, hle⟩
                exact not_lt.mpr (Finset.le_max' cand jNext hj_cand) hjNext_mem.2
              have hfilter_eq :
                  Finset.univ.filter (fun j => part j = part jNext ∧ j < jNext) =
                  insert iMax (Finset.univ.filter (fun j => part j = part iMax ∧ j < iMax)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                have hpNext : part jNext = r := (Finset.mem_filter.mp hjNext_mem.1).2
                constructor
                · rintro ⟨hpj, hltj⟩
                  rcases lt_trichotomy j iMax with hlt | rfl | hgt
                  · exact Or.inr ⟨hpj.trans (hpNext.trans hiMax_part.symm), hlt⟩
                  · exact Or.inl rfl
                  · exfalso
                    have hjAbove : j ∈ above := Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj.trans hpNext⟩, hgt⟩
                    exact not_lt.mpr (Finset.min'_le above j hjAbove) hltj
                · rintro (rfl | ⟨hpj, hltj⟩)
                  · exact ⟨hiMax_part.trans hpNext.symm, hjNext_mem.2⟩
                  · exact ⟨hpj.trans (hiMax_part.trans hpNext.symm), lt_trans hltj hjNext_mem.2⟩
              have hnotmem : iMax ∉ Finset.univ.filter (fun j => part j = part iMax ∧ j < iMax) := by simp
              have hxj : xOff jNext = xOff iMax + 4 * (inst.a iMax : ℝ) := by
                dsimp [xOff]
                rw [hfilter_eq, Finset.sum_insert hnotmem, add_comm]
              linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at habove
              have hfilter_eq :
                  Tr = insert iMax (Finset.univ.filter (fun j => part j = part iMax ∧ j < iMax)) := by
                ext j
                simp only [Tr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hpj
                  rcases lt_trichotomy j iMax with hlt | rfl | hgt
                  · exact Or.inr ⟨hpj.trans hiMax_part.symm, hlt⟩
                  · exact Or.inl rfl
                  · exfalso
                    have hjAbove : j ∈ above := Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩, hgt⟩
                    rw [habove] at hjAbove; simp at hjAbove
                · rintro (rfl | ⟨hpj, _⟩)
                  · exact hiMax_part
                  · exact hpj.trans hiMax_part
              have hnotmem : iMax ∉ Finset.univ.filter (fun j => part j = part iMax ∧ j < iMax) := by simp
              have hsum_eq : xOff iMax + 4 * (inst.a iMax : ℝ) = W := by
                calc xOff iMax + 4 * (inst.a iMax : ℝ)
                    = ∑ j ∈ insert iMax (Finset.univ.filter (fun j => part j = part iMax ∧ j < iMax)),
                        4 * (inst.a j : ℝ) := by rw [Finset.sum_insert hnotmem, add_comm]
                  _ = ∑ j ∈ Tr, 4 * (inst.a j : ℝ) := by rw [← hfilter_eq]
                  _ = W := by
                      rw [← Finset.mul_sum]
                      have hR : (∑ j ∈ Tr, (inst.a j : ℝ)) = (inst.B : ℝ) := by
                        exact_mod_cast hpart r
                      rw [hR]; rfl
              linarith
          refine ⟨iMax, ?_⟩
          unfold threePartitionRect
          rw [translateSet_rectBox]
          exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith,
            by dsimp [t]; rw [hiMax_part]; linarith [hy_r.1],
            by dsimp [t]; rw [hiMax_part]; linarith [hy_r.2]⟩
      rw [hunionC, interior_frame_union_C]
      exact isConnected_openDelta_diff_slit inst

end TranslationsOnly

/-! ## Section 7.4: Theorem 7.6 (Convex pieces always connect) -/

section ConvexPieces

/-- Proper rigid motion in the plane `ℂ`: `z ↦ rot * z + trans` with `‖rot‖ = 1`. -/
structure RigidMotion where
  rot : ℂ
  rot_unit : ‖rot‖ = 1
  trans : ℂ

def RigidMotion.apply (M : RigidMotion) (z : ℂ) : ℂ :=
  M.rot * z + M.trans

def RigidMotion.id : RigidMotion := ⟨1, by simp, 0⟩

def RigidMotion.comp (M₂ M₁ : RigidMotion) : RigidMotion where
  rot := M₂.rot * M₁.rot
  rot_unit := by rw [norm_mul, M₂.rot_unit, M₁.rot_unit, mul_one]
  trans := M₂.rot * M₁.trans + M₂.trans

lemma RigidMotion.apply_id (z : ℂ) : RigidMotion.id.apply z = z := by
  simp [RigidMotion.id, RigidMotion.apply]

lemma RigidMotion.apply_comp (M₂ M₁ : RigidMotion) (z : ℂ) :
    (M₂.comp M₁).apply z = M₂.apply (M₁.apply z) := by
  simp only [RigidMotion.comp, RigidMotion.apply]; ring

private def RigidMotion.toHomeo (M : RigidMotion) : ℂ ≃ₜ ℂ where
  toFun := M.apply
  invFun := fun z => star M.rot * (z - M.trans)
  left_inv := fun z => by
    have hmul : star M.rot * M.rot = 1 := by
      have h1 : M.rot * star M.rot = ((‖M.rot‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_comm, h1, M.rot_unit]; norm_num
    simp only [RigidMotion.apply, add_sub_cancel_right, ← mul_assoc, hmul, one_mul]
  right_inv := fun z => by
    have hmul : M.rot * star M.rot = 1 := by
      have h1 : M.rot * star M.rot = ((‖M.rot‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, M.rot_unit]; norm_num
    simp only [RigidMotion.apply, ← mul_assoc, hmul, one_mul, sub_add_cancel]
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const)

private lemma RigidMotion.apply_injective (M : RigidMotion) : Function.Injective M.apply :=
  M.toHomeo.injective

private lemma RigidMotion.dist_apply (M : RigidMotion) (z w : ℂ) :
    dist (M.apply z) (M.apply w) = dist z w := by
  simp only [RigidMotion.apply, dist_eq_norm]
  rw [show M.rot * z + M.trans - (M.rot * w + M.trans) = M.rot * (z - w) by ring,
    norm_mul, M.rot_unit, one_mul]

private lemma RigidMotion.image_ball (M : RigidMotion) (v : ℂ) (r : ℝ) :
    M.apply '' Metric.ball v r = Metric.ball (M.apply v) r := by
  ext z
  simp only [Set.mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [M.dist_apply]
  · intro hz
    refine ⟨M.toHomeo.symm z, ?_, M.toHomeo.apply_symm_apply z⟩
    have h1 := M.dist_apply (M.toHomeo.symm z) v
    have h2 : M.apply (M.toHomeo.symm z) = z := M.toHomeo.apply_symm_apply z
    rw [h2] at h1
    rwa [← h1]

/-- Closed interior sector cone of angle `α ∈ (0, π)` at vertex `v` with outgoing unit direction `u`:
in `u`-coordinates `z' = (z - v) * conj u`, `z'.im ≥ 0` and `z'.re * sin α - z'.im * cos α ≥ 0`. -/
def sectorCone (v u : ℂ) (α : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ ((z - v) * star u).im ∧
    0 ≤ ((z - v) * star u).re * Real.sin α - ((z - v) * star u).im * Real.cos α}

/-- Linear projection `z ↦ Re(z * conj d)` along direction `d : ℂ`. -/
def linProj (d z : ℂ) : ℝ := (z * star d).re

/-- `v` is the unique minimizer of `linProj d` on `S`. -/
def IsUniqueMin (S : Set ℂ) (d v : ℂ) : Prop :=
  d ≠ 0 ∧ v ∈ S ∧ ∀ z ∈ S, z ≠ v → linProj d v < linProj d z

/-- A positive-area convex polygon in `ℂ` with its finite vertex set and smallest interior angle. -/
structure ConvexPolygon where
  pts : Set ℂ
  isCompact : IsCompact pts
  isConvex : Convex ℝ pts
  interior_nonempty : (interior pts).Nonempty
  regularClosed : pts = closure (interior pts)
  verts : Finset ℂ
  verts_sub : (verts : Set ℂ) ⊆ pts
  sub_hull : pts ⊆ convexHull ℝ (verts : Set ℂ)
  minAngle : ℝ
  minAngle_pos : 0 < minAngle
  minAngle_lt_pi : minAngle < Real.pi
  minAngle_witness : ∃ (v₀ u₀ : ℂ) (r₀ : ℝ),
    v₀ ∈ verts ∧ ‖u₀‖ = 1 ∧ 0 < r₀ ∧
    pts ⊆ sectorCone v₀ u₀ minAngle ∧
    pts ∩ Metric.ball v₀ r₀ = sectorCone v₀ u₀ minAngle ∩ Metric.ball v₀ r₀
  extreme_cone : ∀ (d v : ℂ), IsUniqueMin pts d v →
    ∃ (u : ℂ) (α r : ℝ), ‖u‖ = 1 ∧ minAngle ≤ α ∧ α < Real.pi ∧ 0 < r ∧
      pts ∩ Metric.ball v r = sectorCone v u α ∩ Metric.ball v r

/-! ### Sector cone lemmas -/

private lemma mul_star_unit {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  have h1 : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, hu]; norm_num

private lemma star_mul_unit {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm, mul_star_unit hu]

private lemma RigidMotion.image_sectorCone (M : RigidMotion) (v u : ℂ) (α : ℝ) :
    M.apply '' sectorCone v u α = sectorCone (M.apply v) (M.rot * u) α := by
  have hmul : M.rot * star M.rot = 1 := mul_star_unit M.rot_unit
  have hEq : ∀ w : ℂ, (M.apply w - M.apply v) * star (M.rot * u) = (w - v) * star u := by
    intro w
    simp only [RigidMotion.apply, star_mul]
    calc (M.rot * w + M.trans - (M.rot * v + M.trans)) * (star u * star M.rot)
        = (M.rot * star M.rot) * ((w - v) * star u) := by ring
      _ = (w - v) * star u := by rw [hmul, one_mul]
  ext z
  simp only [Set.mem_image, sectorCone, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [hEq w]
  · intro hz
    let w := M.toHomeo.symm z
    have hmw : M.apply w = z := M.toHomeo.apply_symm_apply z
    refine ⟨w, ?_, hmw⟩
    have h := hEq w
    rw [hmw] at h
    rwa [← h]

private lemma sectorCone_mono {v u : ℂ} {β α : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hα : α < Real.pi) :
    sectorCone v u β ⊆ sectorCone v u α := by
  intro z ⟨him, hside⟩
  refine ⟨him, ?_⟩
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hβ hβα) hα
  have hsin_β : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (lt_of_le_of_lt hβα hα)
  have hsin_sub : 0 ≤ Real.sin (α - β) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hβα) (by linarith)
  have hid : Real.sin β * (((z - v) * star u).re * Real.sin α - ((z - v) * star u).im * Real.cos α) =
      Real.sin α * (((z - v) * star u).re * Real.sin β - ((z - v) * star u).im * Real.cos β) +
      Real.sin (α - β) * ((z - v) * star u).im := by
    rw [Real.sin_sub]; ring
  nlinarith

private lemma sectorCone_scale {v u : ℂ} {α t : ℝ} (ht : 0 < t) (z : ℂ) :
    v + (t : ℂ) * (z - v) ∈ sectorCone v u α ↔ z ∈ sectorCone v u α := by
  simp only [sectorCone, Set.mem_setOf_eq, add_sub_cancel_left]
  have heq : (t : ℂ) * (z - v) * star u = (t : ℂ) * ((z - v) * star u) := mul_assoc _ _ _
  rw [heq, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨nonneg_of_mul_nonneg_right h1 ht, ?_⟩
    have h2' : 0 ≤ t * (((z - v) * star u).re * Real.sin α - ((z - v) * star u).im * Real.cos α) := by
      linarith
    exact nonneg_of_mul_nonneg_right h2' ht
  · rintro ⟨h1, h2⟩
    exact ⟨mul_nonneg (le_of_lt ht) h1, by nlinarith⟩

private lemma sectorCone_neg_iff {v u : ℂ} {α : ℝ} (z : ℂ) :
    z ∈ sectorCone v (-u) α ↔ 2 * v - z ∈ sectorCone v u α := by
  have heq : (z - v) * star (-u) = (2 * v - z - v) * star u := by
    rw [star_neg]; ring
  simp only [sectorCone, Set.mem_setOf_eq, heq]

private lemma sectorCone_ray {v u : ℂ} {α t : ℝ} (hu : ‖u‖ = 1)
    (hα0 : 0 < α) (hαpi : α < Real.pi) (ht : 0 ≤ t) :
    v + (t : ℂ) * u ∈ sectorCone v u α := by
  simp only [sectorCone, Set.mem_setOf_eq, add_sub_cancel_left]
  rw [mul_assoc, mul_star_unit hu, mul_one, Complex.ofReal_im, Complex.ofReal_re]
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  exact ⟨le_rfl, by nlinarith⟩

private lemma sectorCone_inter_slide {v u : ℂ} {β α ε : ℝ}
    (hu : ‖u‖ = 1) (hβ : 0 < β) (hβα : β ≤ α) (hα : α < Real.pi) (hε : 0 < ε) :
    sectorCone v u α ∩ ((fun z => z + (ε : ℂ) * u) '' sectorCone v (-u) β) =
      segment ℝ v (v + (ε : ℂ) * u) := by
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hβ hβα) hα
  ext z
  constructor
  · rintro ⟨hz1, ⟨w, hw, rfl⟩⟩
    have hwα : w ∈ sectorCone v (-u) α := sectorCone_mono hβ hβα hα hw
    set z' := (w + (ε : ℂ) * u - v) * star u
    have h1 : 0 ≤ z'.im ∧ 0 ≤ z'.re * Real.sin α - z'.im * Real.cos α := hz1
    have h2eq : (w - v) * star (-u) = (ε : ℂ) - z' := by
      rw [star_neg]
      dsimp [z']
      have hmul : (ε : ℂ) * u * star u = (ε : ℂ) := by rw [mul_assoc, mul_star_unit hu, mul_one]
      calc (w - v) * -star u = (ε : ℂ) * u * star u - (w + (ε : ℂ) * u - v) * star u := by ring
        _ = (ε : ℂ) - (w + (ε : ℂ) * u - v) * star u := by rw [hmul]
    have h2 : 0 ≤ ((ε : ℂ) - z').im ∧
        0 ≤ ((ε : ℂ) - z').re * Real.sin α - ((ε : ℂ) - z').im * Real.cos α := by
      rwa [← h2eq]
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.sub_re, Complex.ofReal_re] at h2
    have him0 : z'.im = 0 := by linarith [h1.1, h2.1]
    have hre0 : 0 ≤ z'.re := by
      rw [him0] at h1; nlinarith [h1.2]
    have hreε : z'.re ≤ ε := by
      rw [him0] at h2; nlinarith [h2.2]
    have hz'_eq : z' = (z'.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hw_eq : w + (ε : ℂ) * u = v + (z'.re : ℂ) * u := by
      have hmul : z' * u = w + (ε : ℂ) * u - v := by
        dsimp [z']; rw [mul_assoc, ← Complex.star_def, star_mul_unit hu, mul_one]
      rw [← hz'_eq, hmul]; ring
    dsimp only
    rw [hw_eq, segment_eq_image]
    refine ⟨z'.re / ε, ⟨div_nonneg hre0 (le_of_lt hε), (div_le_one hε).mpr hreε⟩, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    field_simp [hεne]
    ring
  · intro hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hpt : (1 - t) • v + t • (v + (ε : ℂ) * u) = v + ((t * ε : ℝ) : ℂ) * u := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    dsimp only
    rw [hpt]
    refine ⟨sectorCone_ray hu (lt_of_lt_of_le hβ hβα) hα (mul_nonneg ht0 (le_of_lt hε)), ?_⟩
    refine ⟨v + (((1 - t) * ε : ℝ) : ℂ) * (-u),
      sectorCone_ray (by simpa using hu) hβ (lt_of_le_of_lt hβα hα)
        (mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hε)), ?_⟩
    push_cast
    ring

private lemma interior_segment_eq_empty (v u : ℂ) (hu : ‖u‖ = 1) (ε : ℝ) :
    interior (segment ℝ v (v + (ε : ℂ) * u)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz) with ⟨r, hr, hball⟩
  let z' := z + ((r / 2 : ℝ) : ℂ) * (u * Complex.I)
  have hz'_mem : z' ∈ segment ℝ v (v + (ε : ℂ) * u) := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z' - z = ((r / 2 : ℝ) : ℂ) * (u * Complex.I) := by dsimp [z']; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      hu, Complex.norm_I, mul_one, mul_one]
    linarith
  have him_zero : ∀ w ∈ segment ℝ v (v + (ε : ℂ) * u), ((w - v) * star u).im = 0 := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨t, _, rfl⟩
    have hpt : (1 - t) • v + t • (v + (ε : ℂ) * u) - v = ((t * ε : ℝ) : ℂ) * u := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    rw [hpt, mul_assoc, mul_star_unit hu, mul_one, Complex.ofReal_im]
  have h1 := him_zero z (interior_subset hz)
  have h2 := him_zero z' hz'_mem
  have h3 : ((z' - v) * star u).im = ((z - v) * star u).im + r / 2 := by
    have hcalc : (z' - v) * star u = (z - v) * star u + ((r / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [z']
      calc (z + ((r / 2 : ℝ) : ℂ) * (u * Complex.I) - v) * star u
          = (z - v) * star u + ((r / 2 : ℝ) : ℂ) * (u * star u) * Complex.I := by ring
        _ = (z - v) * star u + ((r / 2 : ℝ) : ℂ) * Complex.I := by rw [mul_star_unit hu, mul_one]
    rw [hcalc, Complex.add_im]
    simp
  linarith

/-- For any finite set `V ⊆ ℂ`, there exists a nonzero direction `d : ℂ` on which `linProj d` is injective. -/
private lemma exists_generic_direction (V : Finset ℂ) :
    ∃ d : ℂ, d ≠ 0 ∧ Set.InjOn (linProj d) (V : Set ℂ) := by
  let bad : Finset ℝ :=
    (V ×ˢ V).image fun p =>
      if p.1.im = p.2.im then 0 else (p.1.re - p.2.re) / (p.1.im - p.2.im)
  have hinf : (Set.univ \ (bad : Set ℝ)).Infinite := Set.infinite_univ.sdiff bad.finite_toSet
  rcases hinf.nonempty with ⟨t, _, ht_not_bad⟩
  let d : ℂ := ⟨1, -t⟩
  have hd_ne : d ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [d] at this
  refine ⟨d, hd_ne, fun v₁ hv₁ v₂ hv₂ heq => ?_⟩
  have hproj : ∀ z : ℂ, linProj d z = z.re - t * z.im := by
    intro z; simp [linProj, d]; ring
  rw [hproj, hproj] at heq
  by_cases him : v₁.im = v₂.im
  · rw [him] at heq; exact Complex.ext (by linarith) him
  · exfalso
    have ht_eq : (v₁.re - v₂.re) / (v₁.im - v₂.im) = t := by
      rw [div_eq_iff (sub_ne_zero.mpr him)]; linarith
    apply ht_not_bad
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, ?_⟩
    simp [him, ht_eq]

private lemma linProj_add (d z w : ℂ) : linProj d (z + w) = linProj d z + linProj d w := by
  simp [linProj, add_mul]

private lemma linProj_sub (d z w : ℂ) : linProj d (z - w) = linProj d z - linProj d w := by
  simp [linProj, sub_mul]

private lemma linProj_smul (d : ℂ) (c : ℝ) (z : ℂ) : linProj d (c • z) = c * linProj d z := by
  simp [linProj, Complex.real_smul, mul_assoc]

private lemma linProj_sum {ι : Type*} (s : Finset ι) (d : ℂ) (f : ι → ℂ) :
    linProj d (∑ i ∈ s, f i) = ∑ i ∈ s, linProj d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linProj]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, linProj_add, ih]

/-- Any set `U ⊆ convexHull ℝ V` with `V ⊆ U` nonempty has a unique linear minimizer `v ∈ V`. -/
private lemma exists_unique_min_of_sub_hull {U : Set ℂ} {V : Finset ℂ}
    (hVne : V.Nonempty) (hVsub : (V : Set ℂ) ⊆ U) (hUsub : U ⊆ convexHull ℝ (V : Set ℂ)) :
    ∃ (d v : ℂ), IsUniqueMin U d v := by
  rcases exists_generic_direction V with ⟨d, hd_ne, hinj⟩
  rcases V.exists_min_image (linProj d) hVne with ⟨v, hvV, hmin⟩
  refine ⟨d, v, hd_ne, hVsub hvV, fun z hzU hzv => ?_⟩
  have hzH : z ∈ convexHull ℝ (V : Set ℂ) := hUsub hzU
  rw [Finset.convexHull_eq] at hzH
  rcases hzH with ⟨w, hw_nn, hw_sum, rfl⟩
  have hcm : V.centerMass w id = ∑ x ∈ V, w x • x := by
    simp [Finset.centerMass, hw_sum]
  rw [hcm] at hzv ⊢
  rw [linProj_sum]
  -- Since `∑ x ∈ V, w x • x ≠ v`, some `x₀ ∈ V` with `x₀ ≠ v` must have `w x₀ > 0`
  have hex : ∃ x₀ ∈ V, x₀ ≠ v ∧ 0 < w x₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ V, x ≠ v → w x = 0 := fun x hx hne =>
      le_antisymm (hall x hx hne) (hw_nn x hx)
    have hwv : w v = 1 := by
      have h1 := hw_sum
      rw [← Finset.add_sum_erase V w hvV] at h1
      have h2 : ∑ x ∈ V.erase v, w x = 0 :=
        Finset.sum_eq_zero fun x hx => hzero x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
      linarith
    have hsum_eq : ∑ x ∈ V, w x • x = v := by
      rw [← Finset.add_sum_erase V (fun x => w x • x) hvV]
      have h2 : ∑ x ∈ V.erase v, w x • x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [hzero x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx), zero_smul]
      rw [h2, add_zero, hwv, one_smul]
    exact hzv hsum_eq
  rcases hex with ⟨x₀, hx₀V, hx₀ne, hwx₀⟩
  have hlt_x₀ : linProj d v < linProj d x₀ :=
    lt_of_le_of_ne (hmin x₀ hx₀V) (fun heq => hx₀ne (hinj hx₀V hvV heq.symm))
  calc linProj d v = (∑ x ∈ V, w x) * linProj d v := by rw [hw_sum, one_mul]
    _ = ∑ x ∈ V, w x * linProj d v := Finset.sum_mul _ _ _
    _ < ∑ x ∈ V, w x * linProj d x := by
        apply Finset.sum_lt_sum
        · intro x hx
          exact mul_le_mul_of_nonneg_left (hmin x hx) (hw_nn x hx)
        · exact ⟨x₀, hx₀V, mul_lt_mul_of_pos_left hlt_x₀ hwx₀⟩
    _ = ∑ x ∈ V, linProj d (w x • x) := by
        apply Finset.sum_congr rfl; intro x _; exact (linProj_smul d (w x) x).symm

/-- Every function `f : Fin n → ℝ` admits a permutation `σ` sorting it in nonincreasing order. -/
private lemma exists_perm_antitone : ∀ (n : ℕ) (f : Fin n → ℝ),
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → f (σ j) ≤ f (σ i)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | n + 1, f => by
    -- Pick a maximizer `iMax : Fin (n + 1)` of `f`, swap it to `0`, and recurse on `Fin n`
    rcases Finset.univ.exists_max_image f Finset.univ_nonempty with ⟨iMax, _, hiMax⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (0 : Fin (n + 1)) iMax
    let f' : Fin n → ℝ := fun i => f (τ i.succ)
    rcases exists_perm_antitone n f' with ⟨σ', hσ'⟩
    -- Lift `σ'` to `Fin (n + 1)` fixing `0`
    let σLift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun i => Fin.cases 0 (fun j => (σ' j).succ) i
        invFun := fun i => Fin.cases 0 (fun j => (σ'.symm j).succ) i
        left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    refine ⟨σLift.trans τ, fun i j => ?_⟩
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      simp only [Equiv.trans_apply, σLift, Equiv.coe_fn_mk, Fin.cases_zero, τ, Equiv.swap_apply_left]
      exact hiMax _ (Finset.mem_univ _)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact False.elim (not_le_of_gt (Fin.succ_pos i') hij)
      · intro hij
        simp only [Equiv.trans_apply, σLift, Equiv.coe_fn_mk, Fin.cases_succ]
        exact hσ' i' j' (Fin.le_iff_val_le_val.mpr (Nat.le_of_succ_le_succ hij))

/-- Inductive state of the partially assembled union of convex polygons. -/
private structure PartialAssembly where
  pts : Set ℂ
  isCompact : IsCompact pts
  interior_connected : IsConnected (interior pts)
  regularClosed : pts = closure (interior pts)
  verts : Finset ℂ
  verts_ne : verts.Nonempty
  verts_sub : (verts : Set ℂ) ⊆ pts
  sub_hull : pts ⊆ convexHull ℝ (verts : Set ℂ)
  angleBound : ℝ
  angleBound_pos : 0 < angleBound
  extreme_cone : ∀ (d v : ℂ), IsUniqueMin pts d v →
    ∃ (u : ℂ) (α r : ℝ), ‖u‖ = 1 ∧ angleBound ≤ α ∧ α < Real.pi ∧ 0 < r ∧
      pts ∩ Metric.ball v r = sectorCone v u α ∩ Metric.ball v r

/-- Single convex polygon forms a valid `PartialAssembly`. -/
private def ConvexPolygon.toPartialAssembly (P : ConvexPolygon) : PartialAssembly where
  pts := P.pts
  isCompact := P.isCompact
  interior_connected := P.isConvex.interior.isConnected P.interior_nonempty
  regularClosed := P.regularClosed
  verts := P.verts
  verts_ne := by
    rcases P.minAngle_witness with ⟨v₀, _, _, hv₀, _⟩
    exact ⟨v₀, hv₀⟩
  verts_sub := P.verts_sub
  sub_hull := P.sub_hull
  angleBound := P.minAngle
  angleBound_pos := P.minAngle_pos
  extreme_cone := P.extreme_cone

set_option maxHeartbeats 400000 in
/-- Step 1 & Step 2 of Theorem 7.6: attach a convex polygon `P` with `P.minAngle ≤ U.angleBound`
to `U` via a proper rigid motion `M`, so that `U ∩ Q` is a positive-length closed segment,
`interior U` and `interior Q` are disjoint, and `U ∪ Q` preserves `PartialAssembly` with
angle bound `P.minAngle`. -/
private lemma attach_convex_step (U : PartialAssembly) (P : ConvexPolygon)
    (hβ : P.minAngle ≤ U.angleBound) :
    ∃ (M : RigidMotion) (v u : ℂ) (ε : ℝ) (U' : PartialAssembly),
      ‖u‖ = 1 ∧ 0 < ε ∧
      U'.pts = U.pts ∪ (M.apply '' P.pts) ∧
      U'.angleBound = P.minAngle ∧
      Disjoint (interior U.pts) (interior (M.apply '' P.pts)) ∧
      U.pts ∩ (M.apply '' P.pts) = segment ℝ v (v + (ε : ℂ) * u) := by
  classical
  -- Step 1: Pick exposed supporting vertex `v` of `U` with supporting direction `d`
  rcases exists_unique_min_of_sub_hull U.verts_ne U.verts_sub U.sub_hull with ⟨d, v, hmin_U⟩
  rcases U.extreme_cone d v hmin_U with ⟨u, α, r_U, hu, hα_ge, hα_lt, hr_U, hU_cone⟩
  have hβ_pos : 0 < P.minAngle := P.minAngle_pos
  have hβα : P.minAngle ≤ α := le_trans hβ hα_ge
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  -- Pick angle-`β` witness of `P`
  rcases P.minAngle_witness with ⟨v₀, u₀, r_P, hv₀, hu₀, hr_P, hP_sub, hP_cone⟩
  -- Rigid motion `M₀` placing `v₀ ↦ v` and rotating `u₀ ↦ -u`
  let rot₀ : ℂ := -u * star u₀
  have hrot₀ : ‖rot₀‖ = 1 := by
    simp [rot₀, hu, hu₀]
  let M₀ : RigidMotion := ⟨rot₀, hrot₀, v - rot₀ * v₀⟩
  have hM₀_v₀ : M₀.apply v₀ = v := by simp [M₀, RigidMotion.apply]
  have hM₀_u₀ : M₀.rot * u₀ = -u := by
    dsimp [M₀, rot₀]
    rw [mul_assoc, ← Complex.star_def, star_mul_unit hu₀, mul_one]
  let Q₀ : Set ℂ := M₀.apply '' P.pts
  have hQ₀_sub_cone : Q₀ ⊆ sectorCone v (-u) P.minAngle := by
    have h1 : Q₀ ⊆ M₀.apply '' sectorCone v₀ u₀ P.minAngle := Set.image_mono hP_sub
    rwa [M₀.image_sectorCone, hM₀_v₀, hM₀_u₀] at h1
  have hQ₀_cone : Q₀ ∩ Metric.ball v r_P = sectorCone v (-u) P.minAngle ∩ Metric.ball v r_P := by
    have h1 : M₀.apply '' (P.pts ∩ Metric.ball v₀ r_P) =
        M₀.apply '' (sectorCone v₀ u₀ P.minAngle ∩ Metric.ball v₀ r_P) := congrArg _ hP_cone
    rw [Set.image_inter M₀.apply_injective, Set.image_inter M₀.apply_injective,
      M₀.image_ball, M₀.image_sectorCone, hM₀_v₀, hM₀_u₀] at h1
    exact h1
  -- Show `linProj d z > linProj d v` for every `z ∈ sectorCone v u α \ {v}`
  have hcone_pos : ∀ z ∈ sectorCone v u α, z ≠ v → linProj d v < linProj d z := by
    intro z hz hzv
    have hnorm : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzv)
    let t := r_U / (2 * ‖z - v‖)
    have ht : 0 < t := by positivity
    let z' := v + (t : ℂ) * (z - v)
    have hz'_cone : z' ∈ sectorCone v u α := (sectorCone_scale ht z).mpr hz
    have hz'_ball : z' ∈ Metric.ball v r_U := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - v = (t : ℂ) * (z - v) := by dsimp [z']; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      have : t * ‖z - v‖ = r_U / 2 := by dsimp [t]; field_simp [ne_of_gt hnorm]
      linarith
    have hz'_U : z' ∈ U.pts := by
      have : z' ∈ U.pts ∩ Metric.ball v r_U := by rw [hU_cone]; exact ⟨hz'_cone, hz'_ball⟩
      exact this.1
    have hz'_ne : z' ≠ v := by
      intro heq
      have : (t : ℂ) * (z - v) = 0 := by
        have := congrArg (· - v) heq; dsimp [z'] at this; simpa using this
      rcases mul_eq_zero.mp this with ht0 | hzv0
      · exact ne_of_gt ht (Complex.ofReal_eq_zero.mp ht0)
      · exact hzv (sub_eq_zero.mp hzv0)
    have hlt := hmin_U.2.2 z' hz'_U hz'_ne
    have hlin : linProj d z' - linProj d v = t * (linProj d z - linProj d v) := by
      have h1 : z' - v = t • (z - v) := by dsimp [z']; simp
      rw [← linProj_sub, h1, linProj_smul, linProj_sub]
    have hpos : 0 < t * (linProj d z - linProj d v) := by linarith
    have := pos_of_mul_pos_right hpos (le_of_lt ht)
    linarith
  -- Hence `U.pts ∩ Q₀ = {v}` across the supporting line!
  have hinter_Q₀ : ∀ z ∈ U.pts, z ∈ Q₀ → z = v := by
    intro z hzU hzQ
    by_contra hzv
    have h1 : linProj d v < linProj d z := hmin_U.2.2 z hzU hzv
    have hz_neg : z ∈ sectorCone v (-u) α := sectorCone_mono hβ_pos hβα hα_lt (hQ₀_sub_cone hzQ)
    have hrefl : 2 * v - z ∈ sectorCone v u α := (sectorCone_neg_iff z).mp hz_neg
    have hrefl_ne : 2 * v - z ≠ v := by
      intro heq; apply hzv; linear_combination -heq
    have h2 : linProj d v < linProj d (2 * v - z) := hcone_pos (2 * v - z) hrefl hrefl_ne
    have h2' : linProj d (2 * v - z) = 2 * linProj d v - linProj d z := by
      have : (2 : ℂ) * v - z = (2 : ℝ) • v - z := by simp [Complex.real_smul]
      rw [this, linProj_sub, linProj_smul]
    linarith
  -- Step 2: Compactness separation between `K = U.pts \ Metric.ball v (r_U / 2)` and `Q₀`
  let K : Set ℂ := U.pts \ Metric.ball v (r_U / 2)
  have hK_compact : IsCompact K := U.isCompact.diff Metric.isOpen_ball
  have hQ₀_compact : IsCompact Q₀ := P.isCompact.image M₀.toHomeo.continuous
  have hKQ₀_disj : Disjoint K Q₀ := by
    rw [Set.disjoint_left]
    intro z hzK hzQ
    have hzv : z = v := hinter_Q₀ z hzK.1 hzQ
    subst hzv
    exact hzK.2 (Metric.mem_ball_self (by linarith))
  have hex_δ : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ Q₀, δ ≤ dist x y := by
    by_cases hKne : K.Nonempty
    · have hQ₀ne : Q₀.Nonempty := ⟨v, ⟨v₀, P.verts_sub hv₀, hM₀_v₀⟩⟩
      have hprod : IsCompact (K ×ˢ Q₀) := hK_compact.prod hQ₀_compact
      have hcont : ContinuousOn (fun p : ℂ × ℂ => dist p.1 p.2) (K ×ˢ Q₀) :=
        continuous_dist.continuousOn
      rcases hprod.exists_isMinOn (hKne.prod hQ₀ne) hcont with ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin_d⟩
      have hne : x₀ ≠ y₀ := fun heq => Set.disjoint_left.mp hKQ₀_disj hx₀ (heq ▸ hy₀)
      refine ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => hmin_d (Set.mk_mem_prod hx hy)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, one_pos, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩
  rcases hex_δ with ⟨δ, hδ, hsep⟩
  -- Choose `ε > 0` small enough for all bounds
  let ε : ℝ := min (δ / 2) (min (r_U / 4) (r_P / 4))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_rU : ε ≤ r_U / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_rP : ε ≤ r_P / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Slide `M₀` by `+ ε * u`
  let M_slide : RigidMotion := ⟨1, by simp, (ε : ℂ) * u⟩
  let M : RigidMotion := M_slide.comp M₀
  let Q : Set ℂ := M.apply '' P.pts
  have hQ_eq : Q = (fun z => z + (ε : ℂ) * u) '' Q₀ := by
    ext z
    simp only [Q, Q₀, M, M_slide, RigidMotion.apply, Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩; refine ⟨M₀.apply w, ⟨w, hw, rfl⟩, ?_⟩; simp [RigidMotion.comp, RigidMotion.apply]; ring
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨w, hw, ?_⟩; simp [RigidMotion.comp]; ring
  -- Show `U.pts ∩ Q = segment ℝ v (v + ε * u)`
  have hinter_Q : U.pts ∩ Q = segment ℝ v (v + (ε : ℂ) * u) := by
    ext z
    constructor
    · rintro ⟨hzU, hzQ⟩
      rw [hQ_eq] at hzQ
      rcases hzQ with ⟨y, hyQ₀, rfl⟩
      -- `y + ε u` cannot lie in `K = U.pts \ B(v, r_U/2)` since `dist (y + ε u) y = ε < δ`
      have hball : y + (ε : ℂ) * u ∈ Metric.ball v (r_U / 2) := by
        by_contra hnot
        have hKmem : y + (ε : ℂ) * u ∈ K := ⟨hzU, hnot⟩
        have hd := hsep (y + (ε : ℂ) * u) hKmem y hyQ₀
        have hd_eq : dist (y + (ε : ℂ) * u) y = ε := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hε_pos, hu, mul_one]
        linarith
      have hz_ball_rU : y + (ε : ℂ) * u ∈ Metric.ball v r_U :=
        Metric.ball_subset_ball (by linarith) hball
      have hz_coneU : y + (ε : ℂ) * u ∈ sectorCone v u α := by
        have : y + (ε : ℂ) * u ∈ U.pts ∩ Metric.ball v r_U := ⟨hzU, hz_ball_rU⟩
        rw [hU_cone] at this
        exact this.1
      have hz_coneQ : y + (ε : ℂ) * u ∈ (fun w => w + (ε : ℂ) * u) '' sectorCone v (-u) P.minAngle :=
        ⟨y, hQ₀_sub_cone hyQ₀, rfl⟩
      rw [← sectorCone_inter_slide hu hβ_pos hβα hα_lt hε_pos]
      exact ⟨hz_coneU, hz_coneQ⟩
    · intro hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hpt : (1 - t) • v + t • (v + (ε : ℂ) * u) = v + ((t * ε : ℝ) : ℂ) * u := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
        ring
      dsimp only
      rw [hpt]
      constructor
      · have hcone : v + ((t * ε : ℝ) : ℂ) * u ∈ sectorCone v u α :=
          sectorCone_ray hu hα_pos hα_lt (mul_nonneg ht0 (le_of_lt hε_pos))
        have hball : v + ((t * ε : ℝ) : ℂ) * u ∈ Metric.ball v r_U := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (le_of_lt hε_pos)), hu, mul_one]
          nlinarith
        have hmem : v + ((t * ε : ℝ) : ℂ) * u ∈ U.pts ∩ Metric.ball v r_U := by
          rw [hU_cone]; exact ⟨hcone, hball⟩
        exact hmem.1
      · rw [hQ_eq]
        let y := v + (((1 - t) * ε : ℝ) : ℂ) * (-u)
        have hy_cone : y ∈ sectorCone v (-u) P.minAngle :=
          sectorCone_ray (by simpa using hu) hβ_pos P.minAngle_lt_pi
            (mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hε_pos))
        have hy_ball : y ∈ Metric.ball v r_P := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - v = (((1 - t) * ε : ℝ) : ℂ) * (-u) := by dsimp [y]; ring
          rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hε_pos)), hu, mul_one]
          nlinarith
        have hyQ₀ : y ∈ Q₀ := by
          have : y ∈ Q₀ ∩ Metric.ball v r_P := by rw [hQ₀_cone]; exact ⟨hy_cone, hy_ball⟩
          exact this.1
        refine ⟨y, hyQ₀, ?_⟩
        dsimp [y]; push_cast; ring
  -- Disjoint interiors
  have hdisj_int : Disjoint (interior U.pts) (interior Q) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, hinter_Q]
    exact interior_segment_eq_empty v u hu ε
  -- Midpoint open ball `B(m, ρ) ⊆ U.pts ∪ Q` connecting `interior U.pts` and `interior Q`
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsin_β : 0 < Real.sin P.minAngle := Real.sin_pos_of_pos_of_lt_pi hβ_pos P.minAngle_lt_pi
  let m : ℂ := v + ((ε / 2 : ℝ) : ℂ) * u
  let ρ : ℝ := min (ε / 4) ((ε / 4) * min (Real.sin α) (Real.sin P.minAngle))
  have hρ_pos : 0 < ρ := lt_min (by linarith) (mul_pos (by linarith) (lt_min hsin_α hsin_β))
  have hρ_ε : ρ ≤ ε / 4 := min_le_left _ _
  have hρ_sinα : 2 * ρ ≤ (ε / 2) * Real.sin α := by
    have h1 : ρ ≤ (ε / 4) * min (Real.sin α) (Real.sin P.minAngle) := min_le_right _ _
    have h2 : min (Real.sin α) (Real.sin P.minAngle) ≤ Real.sin α := min_le_left _ _
    nlinarith
  have hρ_sinβ : 2 * ρ ≤ (ε / 2) * Real.sin P.minAngle := by
    have h1 : ρ ≤ (ε / 4) * min (Real.sin α) (Real.sin P.minAngle) := min_le_right _ _
    have h2 : min (Real.sin α) (Real.sin P.minAngle) ≤ Real.sin P.minAngle := min_le_right _ _
    nlinarith
  have hball_sub : Metric.ball m ρ ⊆ U.pts ∪ Q := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let w := (z - m) * star u
    have hw_norm : ‖w‖ < ρ := by
      dsimp [w]; rw [norm_mul, Complex.norm_conj, hu, mul_one]; exact hz
    have hwx : |w.re| < ρ := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw_norm
    have hwy : |w.im| < ρ := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw_norm
    have hzv_eq : (z - v) * star u = ((ε / 2 : ℝ) : ℂ) + w := by
      dsimp [w, m]
      have hu1 : u * star u = 1 := mul_star_unit hu
      calc (z - v) * star u
          = ((z - (v + ((ε / 2 : ℝ) : ℂ) * u)) + ((ε / 2 : ℝ) : ℂ) * u) * star u := by ring
        _ = (z - (v + ((ε / 2 : ℝ) : ℂ) * u)) * star u + ((ε / 2 : ℝ) : ℂ) * (u * star u) := by ring
        _ = ((ε / 2 : ℝ) : ℂ) + (z - (v + ((ε / 2 : ℝ) : ℂ) * u)) * star u := by rw [hu1, mul_one]; ring
    by_cases him : 0 ≤ w.im
    · left
      have hz_ball : z ∈ Metric.ball v r_U := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - v‖ = ‖(z - m) + (m - v)‖ := by ring_nf
          _ ≤ ‖z - m‖ + ‖m - v‖ := norm_add_le _ _
          _ < ρ + ε / 2 := by
              have hmv : ‖m - v‖ = ε / 2 := by
                dsimp [m]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
              linarith
          _ < r_U := by linarith
      have hz_cone : z ∈ sectorCone v u α := by
        simp only [sectorCone, Set.mem_setOf_eq, hzv_eq, Complex.add_im, Complex.ofReal_im,
          zero_add, Complex.add_re, Complex.ofReal_re]
        refine ⟨him, ?_⟩
        have hsin1 : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
        have hcos1 : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
        have h1 : |w.re * Real.sin α| ≤ ρ := by
          rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hsin1 (abs_nonneg _)) (by linarith)
        have h2 : |w.im * Real.cos α| ≤ ρ := by
          rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hcos1 (abs_nonneg _)) (by linarith)
        have h1' := neg_abs_le (w.re * Real.sin α)
        have h2' := le_abs_self (w.im * Real.cos α)
        nlinarith
      have : z ∈ U.pts ∩ Metric.ball v r_U := by rw [hU_cone]; exact ⟨hz_cone, hz_ball⟩
      exact this.1
    · right
      push Not at him
      let y := z - (ε : ℂ) * u
      have hy_ball : y ∈ Metric.ball v r_P := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - v = (z - m) - ((ε / 2 : ℝ) : ℂ) * u := by dsimp [y, m]; push_cast; ring
        rw [hsub]
        calc ‖(z - m) - ((ε / 2 : ℝ) : ℂ) * u‖
            ≤ ‖z - m‖ + ‖((ε / 2 : ℝ) : ℂ) * u‖ := norm_sub_le _ _
          _ < ρ + ε / 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
              linarith
          _ < r_P := by linarith
      have hy_eq : (y - v) * star (-u) = ((ε / 2 : ℝ) : ℂ) - w := by
        dsimp [y]
        rw [map_neg]
        have hu1 : u * star u = 1 := mul_star_unit hu
        calc (z - (ε : ℂ) * u - v) * -(starRingEnd ℂ u)
            = (ε : ℂ) * (u * star u) - (z - v) * star u := by rw [Complex.star_def]; ring
          _ = (ε : ℂ) - (((ε / 2 : ℝ) : ℂ) + w) := by rw [hu1, mul_one, hzv_eq]
          _ = ((ε / 2 : ℝ) : ℂ) - w := by push_cast; ring
      have hy_cone : y ∈ sectorCone v (-u) P.minAngle := by
        simp only [sectorCone, Set.mem_setOf_eq, hy_eq, Complex.sub_im, Complex.ofReal_im,
          zero_sub, Complex.sub_re, Complex.ofReal_re]
        refine ⟨by linarith, ?_⟩
        have hsin1 : |Real.sin P.minAngle| ≤ 1 := Real.abs_sin_le_one _
        have hcos1 : |Real.cos P.minAngle| ≤ 1 := Real.abs_cos_le_one _
        have h1 : |w.re * Real.sin P.minAngle| ≤ ρ := by
          rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hsin1 (abs_nonneg _)) (by linarith)
        have h2 : |w.im * Real.cos P.minAngle| ≤ ρ := by
          rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hcos1 (abs_nonneg _)) (by linarith)
        have h1' := le_abs_self (w.re * Real.sin P.minAngle)
        have h2' := neg_abs_le (w.im * Real.cos P.minAngle)
        nlinarith
      have hyQ₀ : y ∈ Q₀ := by
        have : y ∈ Q₀ ∩ Metric.ball v r_P := by rw [hQ₀_cone]; exact ⟨hy_cone, hy_ball⟩
        exact this.1
      rw [hQ_eq]
      exact ⟨y, hyQ₀, by dsimp [y]; ring⟩
  -- `m + (ρ/2) * (u * I) ∈ B(m, ρ) ∩ interior U.pts` and `m - (ρ/2) * (u * I) ∈ B(m, ρ) ∩ interior Q`
  have hQ_int_conn : IsConnected (interior Q) := by
    have h1 : interior Q = M.apply '' interior P.pts := by
      dsimp [Q]; exact (M.toHomeo.image_interior P.pts).symm
    rw [h1]
    exact (P.isConvex.interior.isConnected P.interior_nonempty).image M.apply M.toHomeo.continuous.continuousOn
  have hQ_reg : Q = closure (interior Q) := by
    have h1 : interior Q = M.apply '' interior P.pts := (M.toHomeo.image_interior P.pts).symm
    have h2 : closure (M.apply '' interior P.pts) = M.apply '' closure (interior P.pts) :=
      (M.toHomeo.image_closure (interior P.pts)).symm
    rw [h1, h2, ← P.regularClosed]
  have hm_plus_mem : m + ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I) ∈ Metric.ball m ρ ∩ interior U.pts := by
    let p₁ := m + ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I)
    have hp₁_ball : p₁ ∈ Metric.ball m ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p₁ - m = ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I) := by dsimp [p₁]; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        hu, Complex.norm_I, mul_one, mul_one]
      linarith
    refine ⟨hp₁_ball, mem_interior.mpr ⟨Metric.ball p₁ (ρ / 4), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith)⟩⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzm : ‖z - m‖ < ρ := by
      calc ‖z - m‖ = ‖(z - p₁) + (p₁ - m)‖ := by ring_nf
        _ ≤ ‖z - p₁‖ + ‖p₁ - m‖ := norm_add_le _ _
        _ < ρ / 4 + ρ / 2 := by
            have hp1m : ‖p₁ - m‖ = ρ / 2 := by
              dsimp [p₁]; rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (by linarith), hu, Complex.norm_I, mul_one, mul_one]
            linarith
        _ < ρ := by linarith
    have hz_in : z ∈ U.pts ∪ Q := hball_sub (by rwa [Metric.mem_ball, dist_eq_norm])
    -- Moreover `((z - v) * star u).im > 0`, so `z ∉ Q`!
    have him_pos : 0 < ((z - v) * star u).im := by
      have hu1 : u * star u = 1 := mul_star_unit hu
      have h1 : (z - v) * star u = ((ε / 2 : ℝ) : ℂ) + ((ρ / 2 : ℝ) : ℂ) * Complex.I + (z - p₁) * star u := by
        dsimp [p₁, m]
        calc (z - v) * star u
            = ((ε / 2 : ℝ) : ℂ) * (u * star u) + ((ρ / 2 : ℝ) : ℂ) * (u * star u) * Complex.I +
              (z - (v + ((ε / 2 : ℝ) : ℂ) * u + ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I))) * star u := by ring
          _ = ((ε / 2 : ℝ) : ℂ) + ((ρ / 2 : ℝ) : ℂ) * Complex.I +
              (z - (v + ((ε / 2 : ℝ) : ℂ) * u + ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I))) * star u := by
              rw [hu1, mul_one, mul_one]
      rw [h1]
      have hbd : |((z - p₁) * star u).im| ≤ ‖(z - p₁) * star u‖ := Complex.abs_im_le_norm _
      have hnorm : ‖(z - p₁) * star u‖ < ρ / 4 := by
        rw [norm_mul, norm_star, hu, mul_one]; exact hz
      have hreim : (((ε / 2 : ℝ) : ℂ) + ((ρ / 2 : ℝ) : ℂ) * Complex.I + (z - p₁) * star u).im =
          ρ / 2 + ((z - p₁) * star u).im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [hreim]
      linarith [neg_abs_le ((z - p₁) * star u).im]
    rcases hz_in with hzU | hzQ
    · exact hzU
    · exfalso
      rw [hQ_eq] at hzQ
      rcases hzQ with ⟨y, hyQ₀, rfl⟩
      have hy_cone : y ∈ sectorCone v (-u) P.minAngle := hQ₀_sub_cone hyQ₀
      have h2 : ((y + (ε : ℂ) * u - v) * star u).im = -((y - v) * star (-u)).im := by
        rw [star_neg]
        have : (y + (ε : ℂ) * u - v) * star u = (ε : ℂ) * (u * star u) - (y - v) * -star u := by ring
        rw [this, mul_star_unit hu, mul_one, Complex.sub_im, Complex.ofReal_im, zero_sub]
      linarith [hy_cone.1]
  have hm_minus_mem : m - ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I) ∈ Metric.ball m ρ ∩ interior Q := by
    let p₂ := m - ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I)
    have hp₂_ball : p₂ ∈ Metric.ball m ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p₂ - m = -(((ρ / 2 : ℝ) : ℂ) * (u * Complex.I)) := by dsimp [p₂]; ring
      rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), hu, Complex.norm_I, mul_one, mul_one]
      linarith
    refine ⟨hp₂_ball, mem_interior.mpr ⟨Metric.ball p₂ (ρ / 4), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith)⟩⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzm : ‖z - m‖ < ρ := by
      calc ‖z - m‖ = ‖(z - p₂) + (p₂ - m)‖ := by ring_nf
        _ ≤ ‖z - p₂‖ + ‖p₂ - m‖ := norm_add_le _ _
        _ < ρ / 4 + ρ / 2 := by
            have hp2m : ‖p₂ - m‖ = ρ / 2 := by
              dsimp [p₂]; rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (by linarith), hu, Complex.norm_I, mul_one, mul_one]
            linarith
        _ < ρ := by linarith
    have hz_in : z ∈ U.pts ∪ Q := hball_sub (by rwa [Metric.mem_ball, dist_eq_norm])
    have him_neg : ((z - v) * star u).im < 0 := by
      have hu1 : u * star u = 1 := mul_star_unit hu
      have h1 : (z - v) * star u = ((ε / 2 : ℝ) : ℂ) - ((ρ / 2 : ℝ) : ℂ) * Complex.I + (z - p₂) * star u := by
        dsimp [p₂, m]
        calc (z - v) * star u
            = ((ε / 2 : ℝ) : ℂ) * (u * star u) - ((ρ / 2 : ℝ) : ℂ) * (u * star u) * Complex.I +
              (z - (v + ((ε / 2 : ℝ) : ℂ) * u - ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I))) * star u := by ring
          _ = ((ε / 2 : ℝ) : ℂ) - ((ρ / 2 : ℝ) : ℂ) * Complex.I +
              (z - (v + ((ε / 2 : ℝ) : ℂ) * u - ((ρ / 2 : ℝ) : ℂ) * (u * Complex.I))) * star u := by
              rw [hu1, mul_one, mul_one]
      rw [h1]
      have hbd : |((z - p₂) * star u).im| ≤ ‖(z - p₂) * star u‖ := Complex.abs_im_le_norm _
      have hnorm : ‖(z - p₂) * star u‖ < ρ / 4 := by
        rw [norm_mul, norm_star, hu, mul_one]; exact hz
      have hreim : (((ε / 2 : ℝ) : ℂ) - ((ρ / 2 : ℝ) : ℂ) * Complex.I + (z - p₂) * star u).im =
          -(ρ / 2) + ((z - p₂) * star u).im := by
        simp [Complex.add_im, Complex.sub_im, Complex.mul_im]
      rw [hreim]
      linarith [le_abs_self ((z - p₂) * star u).im]
    rcases hz_in with hzU | hzQ
    · exfalso
      have hz_ball_rU : z ∈ Metric.ball v r_U := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - v‖ = ‖(z - m) + (m - v)‖ := by ring_nf
          _ ≤ ‖z - m‖ + ‖m - v‖ := norm_add_le _ _
          _ < ρ + ε / 2 := by
              have hmv : ‖m - v‖ = ε / 2 := by
                dsimp [m]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
              linarith
          _ < r_U := by linarith
      have : z ∈ U.pts ∩ Metric.ball v r_U := ⟨hzU, hz_ball_rU⟩
      rw [hU_cone] at this
      linarith [this.1.1]
    · exact hzQ
  -- Conclude `IsConnected (interior (U.pts ∪ Q))`
  have hS_conn : IsConnected ((interior U.pts ∪ Metric.ball m ρ) ∪ interior Q) := by
    have hB_conn : IsConnected (Metric.ball m ρ) :=
      (convex_ball m ρ).isConnected ⟨m, Metric.mem_ball_self hρ_pos⟩
    have hUB_conn : IsConnected (interior U.pts ∪ Metric.ball m ρ) :=
      ⟨U.interior_connected.nonempty.mono Set.subset_union_left,
       U.interior_connected.isPreconnected.union' ⟨_, hm_plus_mem.2, hm_plus_mem.1⟩ hB_conn.isPreconnected⟩
    exact ⟨hUB_conn.nonempty.mono Set.subset_union_left,
      hUB_conn.isPreconnected.union' ⟨_, Or.inr hm_minus_mem.1, hm_minus_mem.2⟩ hQ_int_conn.isPreconnected⟩
  have hS_sub : (interior U.pts ∪ Metric.ball m ρ) ∪ interior Q ⊆ interior (U.pts ∪ Q) := by
    refine Set.union_subset (Set.union_subset (interior_mono Set.subset_union_left)
      (interior_maximal hball_sub Metric.isOpen_ball)) (interior_mono Set.subset_union_right)
  have hInt_sub_cl : interior (U.pts ∪ Q) ⊆ closure ((interior U.pts ∪ Metric.ball m ρ) ∪ interior Q) := by
    calc interior (U.pts ∪ Q) ⊆ U.pts ∪ Q := interior_subset
      _ = closure (interior U.pts) ∪ closure (interior Q) := by
          conv_lhs => rw [U.regularClosed, hQ_reg]
      _ = closure (interior U.pts ∪ interior Q) := closure_union.symm
      _ ⊆ closure ((interior U.pts ∪ Metric.ball m ρ) ∪ interior Q) :=
          closure_mono (Set.union_subset (Set.subset_union_of_subset_left Set.subset_union_left _)
            Set.subset_union_right)
  have hUnion_int_conn : IsConnected (interior (U.pts ∪ Q)) :=
    hS_conn.subset_closure hS_sub hInt_sub_cl
  have hUnion_reg : U.pts ∪ Q = closure (interior (U.pts ∪ Q)) := by
    apply Set.Subset.antisymm
    · calc U.pts ∪ Q = closure (interior U.pts) ∪ closure (interior Q) := by
            conv_lhs => rw [U.regularClosed, hQ_reg]
        _ = closure (interior U.pts ∪ interior Q) := closure_union.symm
        _ ⊆ closure (interior (U.pts ∪ Q)) :=
            closure_mono (Set.union_subset (interior_mono Set.subset_union_left)
              (interior_mono Set.subset_union_right))
    · exact closure_minimal interior_subset (U.isCompact.isClosed.union (P.isCompact.image M.toHomeo.continuous).isClosed)
  -- Vertex set and convex hull bound for `U.pts ∪ Q`
  let V' : Finset ℂ := U.verts ∪ P.verts.image M.apply
  have hV'_sub : (V' : Set ℂ) ⊆ U.pts ∪ Q := by
    intro z hz
    simp only [V', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hz
    rcases hz with hzU | ⟨w, hw, rfl⟩
    · exact Or.inl (U.verts_sub hzU)
    · exact Or.inr ⟨w, P.verts_sub hw, rfl⟩
  have hsub_hull' : U.pts ∪ Q ⊆ convexHull ℝ (V' : Set ℂ) := by
    refine Set.union_subset
      (U.sub_hull.trans (convexHull_mono (by simp [V']))) ?_
    rintro z ⟨w, hw, rfl⟩
    have hwH : w ∈ convexHull ℝ (P.verts : Set ℂ) := P.sub_hull hw
    let fAff : ℂ →ᵃ[ℝ] ℂ :=
      { toFun := M.apply
        linear :=
          { toFun := fun z => M.rot * z
            map_add' := fun x y => mul_add _ _ _
            map_smul' := fun c x => by simp [Complex.real_smul]; ring }
        map_vadd' := fun p v => by simp [RigidMotion.apply]; ring }
    have hmem : fAff w ∈ convexHull ℝ (fAff '' (P.verts : Set ℂ)) := by
      rw [← AffineMap.image_convexHull fAff]
      exact ⟨w, hwH, rfl⟩
    have hsub : fAff '' (P.verts : Set ℂ) ⊆ (V' : Set ℂ) := by
      rintro x ⟨y, hy, rfl⟩
      simp only [V', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      exact Or.inr ⟨y, hy, rfl⟩
    exact convexHull_mono hsub hmem
  -- Extreme cone invariant for `U.pts ∪ Q`!
  have hextreme' : ∀ (d' w : ℂ), IsUniqueMin (U.pts ∪ Q) d' w →
      ∃ (u' : ℂ) (α' r' : ℝ), ‖u'‖ = 1 ∧ P.minAngle ≤ α' ∧ α' < Real.pi ∧ 0 < r' ∧
        (U.pts ∪ Q) ∩ Metric.ball w r' = sectorCone w u' α' ∩ Metric.ball w r' := by
    intro d' w hmin'
    have hw_not_inter : w ∉ U.pts ∩ Q := by
      intro hwin
      rw [hinter_Q, segment_eq_image] at hwin
      rcases hwin with ⟨t, ⟨ht0, ht1⟩, hw_eq⟩
      have hpt : w = v + ((t * ε : ℝ) : ℂ) * u := by
        rw [← hw_eq]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_mul]; ring
      let η : ℝ := min (ε / 4) (min (r_U / 4) (r_P / 4))
      have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hη_rU : η ≤ r_U / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_rP : η ≤ r_P / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      -- `w + η u ∈ U.pts` and `w - η u ∈ Q`!
      have hp_plus : w + (η : ℂ) * u ∈ U.pts ∪ Q := by
        left
        have h1 : w + (η : ℂ) * u = v + ((t * ε + η : ℝ) : ℂ) * u := by rw [hpt]; push_cast; ring
        rw [h1]
        have hcone := sectorCone_ray (v := v) hu hα_pos hα_lt (by nlinarith : 0 ≤ t * ε + η)
        have hball : v + ((t * ε + η : ℝ) : ℂ) * u ∈ Metric.ball v r_U := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by nlinarith), hu, mul_one]
          nlinarith
        have hmem : v + ((t * ε + η : ℝ) : ℂ) * u ∈ U.pts ∩ Metric.ball v r_U := by
          rw [hU_cone]; exact ⟨hcone, hball⟩
        exact hmem.1
      have hp_minus : w - (η : ℂ) * u ∈ U.pts ∪ Q := by
        right
        rw [hQ_eq]
        let y := v + (((1 - t) * ε + η : ℝ) : ℂ) * (-u)
        have hy_cone : y ∈ sectorCone v (-u) P.minAngle :=
          sectorCone_ray (v := v) (u := -u) (by simpa using hu) hβ_pos P.minAngle_lt_pi (by nlinarith)
        have hy_ball : y ∈ Metric.ball v r_P := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - v = (((1 - t) * ε + η : ℝ) : ℂ) * (-u) := by dsimp [y]; ring
          rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by nlinarith), hu, mul_one]
          nlinarith
        have hyQ₀ : y ∈ Q₀ := by
          have : y ∈ Q₀ ∩ Metric.ball v r_P := by rw [hQ₀_cone]; exact ⟨hy_cone, hy_ball⟩
          exact this.1
        refine ⟨y, hyQ₀, ?_⟩
        rw [hpt]; dsimp [y]; push_cast; ring
      have hne1 : w + (η : ℂ) * u ≠ w := by
        intro h; have : (η : ℂ) * u = 0 := by simpa using congrArg (· - w) h
        rcases mul_eq_zero.mp this with h0 | hu0
        · exact ne_of_gt hη (Complex.ofReal_eq_zero.mp h0)
        · rw [hu0, norm_zero] at hu; norm_num at hu
      have hne2 : w - (η : ℂ) * u ≠ w := by
        intro h; have : -((η : ℂ) * u) = 0 := by simpa [sub_eq_add_neg] using congrArg (· - w) h
        have h' : (η : ℂ) * u = 0 := neg_eq_zero.mp this
        rcases mul_eq_zero.mp h' with h0 | hu0
        · exact ne_of_gt hη (Complex.ofReal_eq_zero.mp h0)
        · rw [hu0, norm_zero] at hu; norm_num at hu
      have hlt1 := hmin'.2.2 _ hp_plus hne1
      have hlt2 := hmin'.2.2 _ hp_minus hne2
      rw [linProj_add] at hlt1
      rw [linProj_sub] at hlt2
      linarith only [hlt1, hlt2]
    rcases hmin'.2.1 with hwU | hwQ
    · -- `w ∈ U.pts \ Q`: inherit cone from `U`
      have hwNotQ : w ∉ Q := fun h => hw_not_inter ⟨hwU, h⟩
      have hmin_wU : IsUniqueMin U.pts d' w :=
        ⟨hmin'.1, hwU, fun z hz hzw => hmin'.2.2 z (Or.inl hz) hzw⟩
      rcases U.extreme_cone d' w hmin_wU with ⟨u', α', r₁, hu', hα'_ge, hα'_lt, hr₁, hU_w⟩
      have hQclosed : IsClosed Q := (P.isCompact.image M.toHomeo.continuous).isClosed
      rcases Metric.mem_nhds_iff.mp (hQclosed.isOpen_compl.mem_nhds hwNotQ) with ⟨r₂, hr₂, hball_notQ⟩
      let r' := min r₁ r₂
      have hr' : 0 < r' := lt_min hr₁ hr₂
      refine ⟨u', α', r', hu', le_trans hβ hα'_ge, hα'_lt, hr', ?_⟩
      ext z
      constructor
      · rintro ⟨hzUQ, hzb⟩
        have hzU : z ∈ U.pts := hzUQ.elim id (fun hzQ => False.elim (hball_notQ (Metric.ball_subset_ball (min_le_right _ _) hzb) hzQ))
        have hmem : z ∈ U.pts ∩ Metric.ball w r₁ := ⟨hzU, Metric.ball_subset_ball (min_le_left _ _) hzb⟩
        rw [hU_w] at hmem
        exact ⟨hmem.1, hzb⟩
      · rintro ⟨hzc, hzb⟩
        have hmem : z ∈ sectorCone w u' α' ∩ Metric.ball w r₁ := ⟨hzc, Metric.ball_subset_ball (min_le_left _ _) hzb⟩
        rw [← hU_w] at hmem
        exact ⟨Or.inl hmem.1, hzb⟩
    · -- `w ∈ Q \ U.pts`: inherit cone from `P` via `M`
      have hwNotU : w ∉ U.pts := fun h => hw_not_inter ⟨h, hwQ⟩
      rcases hwQ with ⟨w₀, hw₀P, rfl⟩
      -- Pull back `IsUniqueMin Q d' (M.apply w₀)` to `IsUniqueMin P.pts (star M.rot * d') w₀`
      let d₀ : ℂ := star M.rot * d'
      have hd₀_ne : d₀ ≠ 0 := by
        intro h0
        rcases mul_eq_zero.mp h0 with hr0 | hd0
        · have := congrArg norm hr0; rw [norm_star, M.rot_unit, norm_zero] at this; norm_num at this
        · exact hmin'.1 hd0
      have hproj_pull : ∀ z : ℂ, linProj d' (M.apply z) = linProj d₀ z + linProj d' M.trans := by
        intro z
        simp only [linProj, RigidMotion.apply, d₀, star_mul, star_star]
        rw [add_mul]
        have h1 : M.rot * z * star d' = z * (star d' * M.rot) := by ring
        rw [h1, Complex.add_re]
      have hmin_P : IsUniqueMin P.pts d₀ w₀ := by
        refine ⟨hd₀_ne, hw₀P, fun z hz hzw => ?_⟩
        have hne : M.apply z ≠ M.apply w₀ := fun h => hzw (M.apply_injective h)
        have hlt := hmin'.2.2 (M.apply z) (Or.inr ⟨z, hz, rfl⟩) hne
        rw [hproj_pull, hproj_pull] at hlt
        linarith
      rcases P.extreme_cone d₀ w₀ hmin_P with ⟨u₀', α', r₁, hu₀', hα'_ge, hα'_lt, hr₁, hP_w⟩
      have hQ_w : Q ∩ Metric.ball (M.apply w₀) r₁ =
          sectorCone (M.apply w₀) (M.rot * u₀') α' ∩ Metric.ball (M.apply w₀) r₁ := by
        have h1 : M.apply '' (P.pts ∩ Metric.ball w₀ r₁) =
            M.apply '' (sectorCone w₀ u₀' α' ∩ Metric.ball w₀ r₁) := congrArg _ hP_w
        rw [Set.image_inter M.apply_injective, Set.image_inter M.apply_injective,
          M.image_ball, M.image_sectorCone] at h1
        exact h1
      rcases Metric.mem_nhds_iff.mp (U.isCompact.isClosed.isOpen_compl.mem_nhds hwNotU) with
        ⟨r₂, hr₂, hball_notU⟩
      let r' := min r₁ r₂
      have hr' : 0 < r' := lt_min hr₁ hr₂
      refine ⟨M.rot * u₀', α', r', by rw [norm_mul, M.rot_unit, hu₀', one_mul], hα'_ge, hα'_lt, hr', ?_⟩
      ext z
      constructor
      · rintro ⟨hzUQ, hzb⟩
        have hzQ : z ∈ Q := hzUQ.elim (fun hzU => False.elim (hball_notU (Metric.ball_subset_ball (min_le_right _ _) hzb) hzU)) id
        have hmem : z ∈ Q ∩ Metric.ball (M.apply w₀) r₁ := ⟨hzQ, Metric.ball_subset_ball (min_le_left _ _) hzb⟩
        rw [hQ_w] at hmem
        exact ⟨hmem.1, hzb⟩
      · rintro ⟨hzc, hzb⟩
        have hmem : z ∈ sectorCone (M.apply w₀) (M.rot * u₀') α' ∩ Metric.ball (M.apply w₀) r₁ :=
          ⟨hzc, Metric.ball_subset_ball (min_le_left _ _) hzb⟩
        rw [← hQ_w] at hmem
        exact ⟨Or.inr hmem.1, hzb⟩
  -- Assemble the new `PartialAssembly`
  let U' : PartialAssembly :=
    { pts := U.pts ∪ Q
      isCompact := U.isCompact.union (P.isCompact.image M.toHomeo.continuous)
      interior_connected := hUnion_int_conn
      regularClosed := hUnion_reg
      verts := V'
      verts_ne := U.verts_ne.mono Finset.subset_union_left
      verts_sub := hV'_sub
      sub_hull := hsub_hull'
      angleBound := P.minAngle
      angleBound_pos := P.minAngle_pos
      extreme_cone := hextreme' }
  exact ⟨M, v, u, ε, U', hu, hε_pos, rfl, rfl, hdisj_int, hinter_Q⟩

/-- Theorem 7.6 (Convex pieces): Every finite nonempty family of positive-area convex polygons
in the plane admits a placement by translations and proper rotations with pairwise disjoint
interiors whose union has connected interior; moreover, ordering the pieces by nonincreasing
smallest interior angle, each new piece meets the preceding union in a single boundary segment
of positive length. -/
theorem thm_convex_pieces {n : ℕ} (hn : 1 ≤ n) (P : Fin n → ConvexPolygon) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : Fin n → RigidMotion),
      (∀ i j : Fin n, i ≠ j →
        Disjoint (interior ((M i).apply '' (P (σ i)).pts))
                 (interior ((M j).apply '' (P (σ j)).pts))) ∧
      IsConnected (interior (⋃ i : Fin n, (M i).apply '' (P (σ i)).pts)) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        ∃ (v u : ℂ) (ε : ℝ), ‖u‖ = 1 ∧ 0 < ε ∧
          (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts) ∩
            ((M ⟨k + 1, hk⟩).apply '' (P (σ ⟨k + 1, hk⟩)).pts) =
          segment ℝ v (v + (ε : ℂ) * u)) := by
  rcases exists_perm_antitone n (fun i => (P i).minAngle) with ⟨σ, hσ⟩
  -- Inductively build placements `M` for prefixes `1 ≤ m ≤ n`
  suffices hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n),
      ∃ (M : Fin m → RigidMotion) (U : PartialAssembly),
        U.pts = (⋃ i : Fin m, (M i).apply '' (P (σ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).pts) ∧
        U.angleBound = (P (σ ⟨m - 1, by omega⟩)).minAngle ∧
        (∀ i j : Fin m, i ≠ j →
          Disjoint (interior ((M i).apply '' (P (σ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).pts))
                   (interior ((M j).apply '' (P (σ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).pts))) ∧
        (∀ (k : ℕ) (hk : k + 1 < m),
          ∃ (v u : ℂ) (ε : ℝ), ‖u‖ = 1 ∧ 0 < ε ∧
            (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts) ∩
              ((M ⟨k + 1, hk⟩).apply '' (P (σ ⟨k + 1, by omega⟩)).pts) =
            segment ℝ v (v + (ε : ℂ) * u)) by
    rcases hpref n hn le_rfl with ⟨M, U, hUpts, _, hdisj, hseg⟩
    refine ⟨σ, M, hdisj, ?_, hseg⟩
    rw [← hUpts]
    exact U.interior_connected
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ m ih =>
    intro hm1 hmn
    by_cases hm0 : m = 0
    · subst hm0
      let M : Fin 1 → RigidMotion := fun _ => RigidMotion.id
      let U : PartialAssembly := (P (σ ⟨0, hmn⟩)).toPartialAssembly
      refine ⟨M, U, ?_, rfl, ?_, fun k hk => by omega⟩
      · ext z
        simp only [U, ConvexPolygon.toPartialAssembly, M, Set.mem_iUnion, Set.mem_image,
          RigidMotion.apply_id]
        constructor
        · intro hz; exact ⟨⟨0, Nat.zero_lt_one⟩, z, hz, rfl⟩
        · rintro ⟨⟨j, hj⟩, w, hw, rfl⟩
          have : j = 0 := by omega
          subst this; exact hw
      · intro i j hne; exfalso; exact hne (Fin.ext (by have := i.2; have := j.2; omega))
    · have hm1' : 1 ≤ m := by omega
      rcases ih hm1' (Nat.le_of_succ_le hmn) with ⟨Mprev, Uprev, hUprev_pts, hUprev_ang, hdisj_prev, hseg_prev⟩
      have hβ : (P (σ ⟨m, hmn⟩)).minAngle ≤ Uprev.angleBound := by
        rw [hUprev_ang]
        exact hσ ⟨m - 1, by omega⟩ ⟨m, hmn⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      rcases attach_convex_step Uprev (P (σ ⟨m, hmn⟩)) hβ with
        ⟨Mnew, v, u, ε, U', hu, hε, hU'_pts, hU'_ang, hdisj_new, hinter_new⟩
      let M : Fin (m + 1) → RigidMotion := fun i =>
        if hi : i.1 < m then Mprev ⟨i.1, hi⟩ else Mnew
      have hM_lt : ∀ (j : Fin m), M ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = Mprev j := by
        intro j; simp [M, j.2]
      have hM_last : M ⟨m, Nat.lt_succ_self m⟩ = Mnew := by
        simp [M]
      have hU'_union : U'.pts =
          ⋃ i : Fin (m + 1), (M i).apply '' (P (σ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).pts := by
        rw [hU'_pts, hUprev_pts]
        ext z
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨j, hj⟩ | hnew)
          · exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, by simpa [hM_lt j] using hj⟩
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, by simpa [hM_last] using hnew⟩
        · rintro ⟨i, hi⟩
          by_cases hlt : i.1 < m
          · left
            refine ⟨⟨i.1, hlt⟩, ?_⟩
            have hMeq : M i = Mprev ⟨i.1, hlt⟩ := by simp [M, hlt]
            rwa [hMeq] at hi
          · right
            have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := i.2; omega)
            subst heq
            rwa [hM_last] at hi
      refine ⟨M, U', hU'_union, hU'_ang, ?_, ?_⟩
      · -- Pairwise disjoint interiors
        intro i j hne
        by_cases hi : i.1 < m
        · by_cases hj : j.1 < m
          · have hne' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h =>
              hne (Fin.ext (by simpa using congrArg Fin.val h))
            have hMi : M i = Mprev ⟨i.1, hi⟩ := by simp [M, hi]
            have hMj : M j = Mprev ⟨j.1, hj⟩ := by simp [M, hj]
            rw [hMi, hMj]
            exact hdisj_prev ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne'
          · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := j.2; omega)
            subst hj_eq
            have hMi : M i = Mprev ⟨i.1, hi⟩ := by simp [M, hi]
            rw [hMi, hM_last]
            have hsub : (Mprev ⟨i.1, hi⟩).apply '' (P (σ ⟨i.1, by omega⟩)).pts ⊆ Uprev.pts := by
              rw [hUprev_pts]
              exact Set.subset_iUnion (fun x : Fin m =>
                (Mprev x).apply '' (P (σ ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hmn)⟩)).pts) ⟨i.1, hi⟩
            exact Disjoint.mono_left (interior_mono hsub) hdisj_new
        · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := i.2; omega)
          subst hi_eq
          have hj : j.1 < m := by
            have := j.2
            by_contra hge; exact hne (Fin.ext (by dsimp; omega))
          have hMj : M j = Mprev ⟨j.1, hj⟩ := by simp [M, hj]
          rw [hM_last, hMj]
          have hsub : (Mprev ⟨j.1, hj⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts ⊆ Uprev.pts := by
            rw [hUprev_pts]
            exact Set.subset_iUnion (fun x : Fin m =>
              (Mprev x).apply '' (P (σ ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hmn)⟩)).pts) ⟨j.1, hj⟩
          exact (Disjoint.mono_left (interior_mono hsub) hdisj_new).symm
      · -- Segment contact at each step `k + 1 < m + 1`
        intro k hk
        by_cases hkm : k + 1 < m
        · rcases hseg_prev k hkm with ⟨v', u', ε', hu', hε', hseg'⟩
          refine ⟨v', u', ε', hu', hε', ?_⟩
          have h1 : (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts) =
              (⋃ j : Fin (k + 1), (Mprev ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts) := by
            congr 1; ext j
            have hj : j.1 < m := by omega
            simp [M, hj]
          have h2 : M ⟨k + 1, hk⟩ = Mprev ⟨k + 1, hkm⟩ := by simp [M, hkm]
          rw [h1, h2]
          exact hseg'
        · have hkeq : k + 1 = m := by omega
          refine ⟨v, u, ε, hu, hε, ?_⟩
          have h1 : (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts) =
              Uprev.pts := by
            rw [hUprev_pts]
            ext z
            simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨j, hj⟩
              refine ⟨⟨j.1, by omega⟩, ?_⟩
              have hMj : M ⟨j.1, by omega⟩ = Mprev ⟨j.1, by omega⟩ := by
                have : j.1 < m := by omega
                simp [M, this]
              rwa [hMj] at hj
            · rintro ⟨j, hj⟩
              refine ⟨⟨j.1, by omega⟩, ?_⟩
              have hMj : M ⟨j.1, by omega⟩ = Mprev j := by simp [M, j.2]
              rwa [hMj]
          have h2 : (M ⟨k + 1, hk⟩).apply '' (P (σ ⟨k + 1, by omega⟩)).pts =
              Mnew.apply '' (P (σ ⟨m, hmn⟩)).pts := by
            have hM1 : M ⟨k + 1, hk⟩ = Mnew := by simp [M, hkeq]
            rw [hM1]
            have hfin : (⟨k + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := Fin.ext hkeq
            rw [hfin]
          rw [h1, h2]
          exact hinter_new

end ConvexPieces

end ConnLean
