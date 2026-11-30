import ConnLean.Defs
import ConnLean.ExactZero
import ConnLean.CircuitBuilder

namespace ConnLean
open CircuitBuilder

/-!
# Theorem 4.2: Boolean-Choice Normal Form (`PLLETRInstance → WeakRowSystem`)

Faithful, sorry-free formalization of Section 4.1 (Theorem 4.2):
1. Monomial parity reduction (Eq. (3)).
2. Exact zero flag via Lemma 4.1 (`exactZeroTest_iff`).
3. Signed weak row `(2 t_E - 1) E ≥ 0` + zero exclusion equivalence.
4. Uniform compilation into a polynomial-size `BoolCircuit` and `WeakRowSystem`
   using `CircuitBuilder`, with `normalForm_accepted_iff`.
-/

section ParityAndSignedRow

/-- Total exponent of listed length `e` in `mon` under index choice `k`. -/
def expSum {m n : ℕ} (k : Fin n → Fin m) (mon : SparseMonomial n) (e : Fin m) : ℕ :=
  ∑ i : Fin n, if k i = e then mon.exps i else 0

/-- Sign contribution `∏_i σ_i^{ν_i} ∈ {-1, 1}` of `mon` under sign choice `σ`. -/
def monSign {n : ℕ} (σ : Fin n → Bool) (mon : SparseMonomial n) : ℤ :=
  ∏ i : Fin n, (if σ i then (1 : ℤ) else -1) ^ (mon.exps i)

/-- Parity-reduced integer coefficient `c * ∏_i σ_i^{ν_i} * ∏_e d_e^{⌊N_e/2⌋}` (Eq. (3)). -/
def monCoeff (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (mon : SparseMonomial X.n) : ℤ :=
  mon.coeff * monSign σ mon *
    ∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^ (expSum k mon e / 2)

/-- Parity bit `α_e = (N_e mod 2 == 1)` (Eq. (3)). -/
def monAlpha {m n : ℕ} (k : Fin n → Fin m) (mon : SparseMonomial n) (e : Fin m) : Bool :=
  (expSum k mon e % 2 == 1)

/-- Integer radicand `D = ∏_{e : α_e = 1} d_e`. -/
def monRadicand (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (mon : SparseMonomial X.n) : ℕ :=
  ∏ e : Fin X.m, if monAlpha k mon e then (X.pairs e).normSq else 1

lemma monRadicand_pos (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (mon : SparseMonomial X.n) :
    0 < monRadicand X k mon := by
  unfold monRadicand
  apply Finset.prod_pos
  intro e _
  cases monAlpha k mon e
  · simp
  · simpa using (X.pairs e).normSq_pos

/-- **Eq. (3) (Monomial Parity Reduction).** -/
theorem monomial_parity_reduction (X : PLLETRInstance)
    (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool) (mon : SparseMonomial X.n) :
    mon.eval (fun i => (if σ i then (1 : ℝ) else -1) * (X.pairs (k i)).len) =
      ((monCoeff X k σ mon : ℤ) : ℝ) *
        ∏ e : Fin X.m, if monAlpha k mon e then (X.pairs e).len else 1 := by
  unfold SparseMonomial.eval monCoeff monSign monAlpha
  simp only [mul_pow, Finset.prod_mul_distrib]
  -- Group `∏_i (X.pairs (k i)).len ^ (mon.exps i)` by fiber `e = k i`.
  have hfiber :
      ∏ i : Fin X.n, (X.pairs (k i)).len ^ mon.exps i =
      ∏ e : Fin X.m, (X.pairs e).len ^ expSum k mon e := by
    have h1 : ∏ e : Fin X.m, (X.pairs e).len ^ expSum k mon e =
        ∏ e : Fin X.m, ∏ i ∈ Finset.univ.filter (fun i : Fin X.n => k i = e),
          (X.pairs e).len ^ mon.exps i := by
      apply Finset.prod_congr rfl
      intro e _
      unfold expSum
      rw [← Finset.sum_filter, Finset.prod_pow_eq_pow_sum]
    rw [h1]
    have h2 : ∏ e : Fin X.m, ∏ i ∈ Finset.univ.filter (fun i : Fin X.n => k i = e),
          (X.pairs e).len ^ mon.exps i =
        ∏ e : Fin X.m, ∏ i ∈ Finset.univ.filter (fun i : Fin X.n => k i = e),
          (X.pairs (k i)).len ^ mon.exps i := by
      apply Finset.prod_congr rfl
      intro e _
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [h2]
    exact (Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hfiber]
  -- Split each `|u_e|^{N_e}` into `(|u_e|^2)^{N_e/2} * |u_e|^{N_e % 2}`.
  have hsplit : ∀ e : Fin X.m,
      (X.pairs e).len ^ expSum k mon e =
      (((X.pairs e).normSq : ℝ) ^ (expSum k mon e / 2)) *
        (if (expSum k mon e % 2 == 1) then (X.pairs e).len else 1) := by
    intro e
    have hsq : (X.pairs e).len ^ 2 = ((X.pairs e).normSq : ℝ) := by
      rw [IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hdiv : expSum k mon e = 2 * (expSum k mon e / 2) + expSum k mon e % 2 :=
      (Nat.div_add_mod (expSum k mon e) 2).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hsq]
    rcases Nat.mod_two_eq_zero_or_one (expSum k mon e) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  push_cast
  ring

/-- Product of selected lengths equals `√(monRadicand X k mon)`. -/
lemma prod_len_eq_sqrt_monRadicand (X : PLLETRInstance) (k : Fin X.n → Fin X.m)
    (mon : SparseMonomial X.n) :
    (∏ e : Fin X.m, if monAlpha k mon e then (X.pairs e).len else 1) =
      Real.sqrt ((monRadicand X k mon : ℕ) : ℝ) := by
  unfold monRadicand
  rw [Nat.cast_prod, Real.sqrt_prod Finset.univ (fun e _ => by
    cases monAlpha k mon e <;> simp [Nat.cast_nonneg])]
  apply Finset.prod_congr rfl
  intro e _
  cases monAlpha k mon e
  · simp
  · simp [IntVec2.len_eq_sqrt_normSq]

/-- Computable exact-zero test for a sparse polynomial under discrete choice `(k, σ)`. -/
def polyExactZero (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (f : SparsePoly X.n) : Bool :=
  exactZeroTest (f.map fun mon => ((monCoeff X k σ mon : ℚ), monRadicand X k mon))

/-- Exactness of `polyExactZero` via Lemma 4.1 (`exactZeroTest_iff`). -/
theorem polyExactZero_iff (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (f : SparsePoly X.n) :
    polyExactZero X k σ f = true ↔
      f.eval (fun i => (if σ i then (1 : ℝ) else -1) * (X.pairs (k i)).len) = 0 := by
  unfold polyExactZero
  have hpos : ∀ t ∈ f.map (fun mon => ((monCoeff X k σ mon : ℚ), monRadicand X k mon)), 0 < t.2 := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨mon, _, rfl⟩
    exact monRadicand_pos X k mon
  rw [exactZeroTest_iff _ hpos, List.map_map]
  unfold SparsePoly.eval
  have hmap : (f.map ((fun t : ℚ × ℕ => (t.1 : ℝ) * Real.sqrt (t.2 : ℝ)) ∘
      fun mon => ((monCoeff X k σ mon : ℚ), monRadicand X k mon))) =
      f.map (fun mon => mon.eval (fun i => (if σ i then (1 : ℝ) else -1) * (X.pairs (k i)).len)) := by
    apply List.map_congr_left
    intro mon _
    simp only [Function.comp_apply, Rat.cast_intCast]
    rw [monomial_parity_reduction, prod_len_eq_sqrt_monRadicand]
  rw [hmap]

/-- Equivalence of signed weak row `(2 t - 1) E ≥ 0` + zero exclusion with `t = true ↔ E ≥ 0`. -/
theorem signedWeakRow_iff (E : ℝ) (t z : Bool) (hz : z = true ↔ E = 0) :
    (0 ≤ (if t then (1 : ℝ) else -1) * E ∧ (!(t == false && z)) = true) ↔
      (t = true ↔ 0 ≤ E) := by
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, beq_self_eq_true, Bool.true_and,
      Bool.not_eq_true', false_iff, not_le]
    constructor
    · rintro ⟨hle, hzfalse⟩
      have hne : E ≠ 0 := fun h0 => by
        have := hz.mpr h0; rw [this] at hzfalse; cases hzfalse
      linarith [lt_of_le_of_ne (by linarith : E ≤ 0) hne]
    · intro hlt
      refine ⟨by linarith, ?_⟩
      cases hzv : z
      · rfl
      · exfalso; have := hz.mp hzv; linarith
  · simp

end ParityAndSignedRow

/-! ### Degenerate Case Helpers (`n = 0`) -/

/-- Exact integer evaluation of a 0-variable sparse polynomial. -/
def evalZeroVarPoly (f : SparsePoly 0) : ℤ :=
  (f.map (·.coeff)).sum

lemma evalZeroVarPoly_eq (f : SparsePoly 0) (x : Fin 0 → ℝ) :
    f.eval x = (evalZeroVarPoly f : ℝ) := by
  unfold SparsePoly.eval evalZeroVarPoly
  induction f with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    unfold SparseMonomial.eval
    simp

/-- Decidable evaluation of a 0-variable quantifier-free formula. -/
def evalZeroVarFormula : QFFormula 0 → Bool
  | .atom (.eqZero f) => decide (evalZeroVarPoly f = 0)
  | .atom (.geZero f) => decide (0 ≤ evalZeroVarPoly f)
  | .const b => b
  | .not φ => !(evalZeroVarFormula φ)
  | .and φ ψ => evalZeroVarFormula φ && evalZeroVarFormula ψ
  | .or φ ψ => evalZeroVarFormula φ || evalZeroVarFormula ψ

lemma evalZeroVarFormula_iff (φ : QFFormula 0) (x : Fin 0 → ℝ) :
    evalZeroVarFormula φ = true ↔ φ.eval x := by
  induction φ with
  | atom a =>
    cases a with
    | eqZero f =>
      simp only [evalZeroVarFormula, decide_eq_true_eq, QFFormula.eval, QFAtom.eval, evalZeroVarPoly_eq]
      exact_mod_cast Iff.rfl
    | geZero f =>
      simp only [evalZeroVarFormula, decide_eq_true_eq, QFFormula.eval, QFAtom.eval, evalZeroVarPoly_eq]
      exact_mod_cast Iff.rfl
  | const b => simp [evalZeroVarFormula, QFFormula.eval]
  | not ψ ih =>
    simp only [evalZeroVarFormula, QFFormula.eval, ← ih]
    cases evalZeroVarFormula ψ <;> simp
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [evalZeroVarFormula, QFFormula.eval, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [evalZeroVarFormula, QFFormula.eval, ih₁, ih₂]

/-- Trivial `WeakRowSystem` with 1 vector `(1, 0)`, 1 zero row, and constant acceptance `b`. -/
def trivialWeakRowSystem (b : Bool) : WeakRowSystem :=
  let cb0 := CircuitBuilder.empty 0
  let r := cb0.mkConst b
  { m := 1
    hm := le_rfl
    vecs := fun _ => ⟨1, 0, Or.inl one_ne_zero⟩
    circuit := r.cb'.toBoolCircuit
    accWire := ⟨r.wire, r.lt⟩
    coeffWidth := 0
    k := 1
    hk := le_rfl
    rowTerms := fun _ => [{ coeffWires := Fin.elim0, alphaWires := fun _ => ⟨r.wire, r.lt⟩ }]
    rowNonempty := fun _ => le_rfl }

lemma trivialWeakRowSystem_accepted_iff (b : Bool) :
    (trivialWeakRowSystem b).Accepted ↔ b = true := by
  unfold trivialWeakRowSystem WeakRowSystem.Accepted
  constructor
  · rintro ⟨w, hacc, _⟩
    have h := (CircuitBuilder.empty 0).mkConst b |>.correct w
    unfold CircuitBuilder.eval at h
    rw [h] at hacc
    exact hacc
  · intro hb
    refine ⟨Fin.elim0, ?_, ?_⟩
    · have h := (CircuitBuilder.empty 0).mkConst b |>.correct Fin.elim0
      unfold CircuitBuilder.eval at h
      rw [h]; exact hb
    · intro j
      simp [WeakRowSystem.evalRow, twosComplement]

/-! ### Two's-Complement Modular Arithmetic Lemmas -/

lemma intToTwosNat_mod_eq (W : ℕ) (z : ℤ) :
    (intToTwosNat W z : ℤ) % (2 : ℤ) ^ W = z % (2 : ℤ) ^ W := by
  unfold intToTwosNat
  have hpos : (0 : ℤ) < (2 : ℤ) ^ W := by positivity
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    rw [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, hzn, Int.emod_emod]
  · rw [if_neg hz]
    have hzn : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hlt : (-z).toNat % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
    rw [Int.natCast_mod, Nat.cast_sub (le_of_lt hlt), Int.natCast_mod,
        Nat.cast_pow, Nat.cast_ofNat, hzn]
    rw [Int.emod_emod]
    have h1 : ((2 : ℤ) ^ W - (-z) % (2 : ℤ) ^ W) % (2 : ℤ) ^ W =
        (-((-z) % (2 : ℤ) ^ W)) % (2 : ℤ) ^ W := by
      rw [sub_eq_add_neg, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
    rw [h1]
    have h2 : (-((-z) % (2 : ℤ) ^ W)) % (2 : ℤ) ^ W = z % (2 : ℤ) ^ W := by
      have hdiv : (-z) % (2 : ℤ) ^ W + (2 : ℤ) ^ W * ((-z) / (2 : ℤ) ^ W) = -z :=
        Int.emod_add_mul_ediv (-z) ((2 : ℤ) ^ W)
      have hz_eq : z = -((-z) % (2 : ℤ) ^ W) + (2 : ℤ) ^ W * (-((-z) / (2 : ℤ) ^ W)) := by linarith
      conv_rhs => rw [hz_eq, Int.add_mul_emod_self_left]
    exact h2

lemma intToTwosNat_lt (W : ℕ) (z : ℤ) : intToTwosNat W z < 2 ^ W := by
  unfold intToTwosNat; split_ifs <;> exact Nat.mod_lt _ (by positivity)

lemma intToTwosNat_add (W : ℕ) (z₁ z₂ : ℤ) :
    (intToTwosNat W z₁ + intToTwosNat W z₂) % 2 ^ W = intToTwosNat W (z₁ + z₂) := by
  have h1 : (((intToTwosNat W z₁ + intToTwosNat W z₂) % 2 ^ W : ℕ) : ℤ) =
      ((intToTwosNat W (z₁ + z₂) : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Int.add_emod, intToTwosNat_mod_eq, intToTwosNat_mod_eq, ← Int.add_emod,
        ← intToTwosNat_mod_eq]
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast intToTwosNat_lt W (z₁ + z₂))]
  exact_mod_cast h1

lemma intToTwosNat_mul_nat (W : ℕ) (z : ℤ) (c : ℕ) :
    (intToTwosNat W z * c) % 2 ^ W = intToTwosNat W (z * (c : ℤ)) := by
  have h1 : (((intToTwosNat W z * c) % 2 ^ W : ℕ) : ℤ) =
      ((intToTwosNat W (z * (c : ℤ)) : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.mul_emod, intToTwosNat_mod_eq, ← Int.mul_emod, ← intToTwosNat_mod_eq]
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast intToTwosNat_lt W (z * c))]
  exact_mod_cast h1

lemma intToTwosNat_neg (W : ℕ) (z : ℤ) :
    (intToTwosNat W (-1) * intToTwosNat W z) % 2 ^ W = intToTwosNat W (-z) := by
  have h1 : (((intToTwosNat W (-1) * intToTwosNat W z) % 2 ^ W : ℕ) : ℤ) =
      ((intToTwosNat W (-z) : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.mul_emod, intToTwosNat_mod_eq, intToTwosNat_mod_eq, ← Int.mul_emod,
        neg_one_mul, ← intToTwosNat_mod_eq]
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast intToTwosNat_lt W (-z))]
  exact_mod_cast h1

lemma intToTwosNat_eq_zero_iff {W : ℕ} (hW : 1 ≤ W) (z : ℤ)
    (hlo : -((2 : ℤ) ^ (W - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (W - 1)) :
    intToTwosNat W z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have htw := twosComplement_intToTwosNat hW z hlo hhi
    rw [h0] at htw
    have hzero : twosComplement (fun i : Fin W => (0 : ℕ).testBit i.1) = 0 := by
      unfold twosComplement
      rw [dif_neg (by omega)]
      simp
    linarith
  · rintro rfl
    simp [intToTwosNat]

/-! ### Main Case: Uniform Circuit Compilation (Theorem 4.2) -/

/-- Collect all `geZero` atoms of a quantifier-free formula in deterministic traversal order. -/
def collectGeAtoms {n : ℕ} : QFFormula n → List (SparsePoly n)
  | .atom (.geZero f) => [f]
  | .atom (.eqZero _) => []
  | .const _ => []
  | .not φ => collectGeAtoms φ
  | .and φ ψ => collectGeAtoms φ ++ collectGeAtoms ψ
  | .or φ ψ => collectGeAtoms φ ++ collectGeAtoms ψ

/-- Collect all polynomials (both `eqZero` and `geZero`) occurring in a formula. -/
def collectAllPolys {n : ℕ} : QFFormula n → List (SparsePoly n)
  | .atom (.geZero f) => [f]
  | .atom (.eqZero f) => [f]
  | .const _ => []
  | .not φ => collectAllPolys φ
  | .and φ ψ => collectAllPolys φ ++ collectAllPolys ψ
  | .or φ ψ => collectAllPolys φ ++ collectAllPolys ψ

/-- Upper bound on `|mon.coeff| * ∏_e d_e^{∑_i mon.exps i}`. -/
def maxNormSqProd (X : PLLETRInstance) : ℕ :=
  ∏ e : Fin X.m, (X.pairs e).normSq

lemma monRadicand_le_maxNormSqProd (X : PLLETRInstance) (k : Fin X.n → Fin X.m)
    (mon : SparseMonomial X.n) :
    monRadicand X k mon ≤ maxNormSqProd X := by
  unfold monRadicand maxNormSqProd
  apply Finset.prod_le_prod'
  intro e _
  cases monAlpha k mon e
  · exact (X.pairs e).normSq_pos
  · exact le_rfl

/-- Maximum total degree across all monomials in a polynomial. -/
def polyMaxDeg {n : ℕ} (f : SparsePoly n) : ℕ :=
  f.foldr (fun mon acc => max (∑ i : Fin n, mon.exps i) acc) 0

/-- Maximum `|mon.coeff|` across all monomials in a polynomial. -/
def polyMaxCoeff {n : ℕ} (f : SparsePoly n) : ℕ :=
  f.foldr (fun mon acc => max mon.coeff.natAbs acc) 0

/-- Uniform upper bound on `|monCoeff X k σ mon|` for every `mon ∈ f` and every `(k, σ)`. -/
def polyCoeffBound (X : PLLETRInstance) (f : SparsePoly X.n) : ℕ :=
  (polyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (polyMaxDeg f + 1)

lemma monCoeff_natAbs_le (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (f : SparsePoly X.n) (mon : SparseMonomial X.n) (hmon : mon ∈ f) :
    (monCoeff X k σ mon).natAbs ≤ polyCoeffBound X f := by
  have hc : mon.coeff.natAbs ≤ polyMaxCoeff f := by
    unfold polyMaxCoeff
    induction f with
    | nil => cases hmon
    | cons a l ih =>
      simp only [List.mem_cons] at hmon
      simp only [List.foldr_cons]
      rcases hmon with rfl | hl
      · exact le_max_left _ _
      · exact le_trans (ih hl) (le_max_right _ _)
  have hd : ∑ i : Fin X.n, mon.exps i ≤ polyMaxDeg f := by
    clear hc
    unfold polyMaxDeg
    induction f with
    | nil => cases hmon
    | cons a l ih =>
      simp only [List.mem_cons] at hmon
      simp only [List.foldr_cons]
      rcases hmon with rfl | hl
      · exact le_max_left _ _
      · exact le_trans (ih hl) (le_max_right _ _)
  have hsgn : (monSign σ mon).natAbs = 1 := by
    unfold monSign
    have h1 : ∀ (s : Finset (Fin X.n)), (∏ i ∈ s, (if σ i then (1 : ℤ) else -1) ^ mon.exps i).natAbs = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Int.natAbs_mul, ih, mul_one, Int.natAbs_pow]
        cases σ a <;> simp
    exact h1 Finset.univ
  unfold monCoeff polyCoeffBound
  rw [Int.natAbs_mul, Int.natAbs_mul, hsgn, mul_one]
  have hprod_nat : (∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^ (expSum k mon e / 2)).natAbs =
      ∏ e : Fin X.m, (X.pairs e).normSq ^ (expSum k mon e / 2) := by
    have hcast : (∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^ (expSum k mon e / 2)) =
        ((∏ e : Fin X.m, (X.pairs e).normSq ^ (expSum k mon e / 2) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, Int.natAbs_natCast]
  rw [hprod_nat]
  have hprod : ∏ e : Fin X.m, (X.pairs e).normSq ^ (expSum k mon e / 2) ≤
      (maxNormSqProd X + 1) ^ (polyMaxDeg f + 1) := by
    have h1 : ∀ e : Fin X.m,
        (X.pairs e).normSq ^ (expSum k mon e / 2) ≤
        (X.pairs e).normSq ^ (polyMaxDeg f + 1) := by
      intro e
      apply Nat.pow_le_pow_right (X.pairs e).normSq_pos
      have hle : expSum k mon e ≤ ∑ i : Fin X.n, mon.exps i := by
        unfold expSum
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> omega
      omega
    calc ∏ e : Fin X.m, (X.pairs e).normSq ^ (expSum k mon e / 2)
        ≤ ∏ e : Fin X.m, (X.pairs e).normSq ^ (polyMaxDeg f + 1) := Finset.prod_le_prod' fun e _ => h1 e
      _ = (maxNormSqProd X) ^ (polyMaxDeg f + 1) := by
            unfold maxNormSqProd; rw [Finset.prod_pow]
      _ ≤ (maxNormSqProd X + 1) ^ (polyMaxDeg f + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
  exact Nat.mul_le_mul (le_trans hc (Nat.le_succ _)) hprod

/-- Uniform bit width `W_all` large enough for all radicands `D_t * D_s`, all monomial
coefficients `±monCoeff`, and all exact-zero group sums `∑_t monCoeff * isqrt(D_t * D_s)`. -/
def uniformBitWidth (X : PLLETRInstance) : ℕ :=
  let polys := collectAllPolys X.formula
  let maxC := polys.foldr (fun f acc => max (polyCoeffBound X f) acc) 1
  let maxLen := polys.foldr (fun f acc => max f.length acc) 1
  let maxD := maxNormSqProd X + 1
  let B := maxLen * maxC * maxD + maxD * maxD + 4
  Nat.log 2 B + 4

lemma uniformBitWidth_ge_four (X : PLLETRInstance) : 4 ≤ uniformBitWidth X := by
  dsimp only [uniformBitWidth]; omega

lemma two_pow_uniformBitWidth_sub_one_gt (X : PLLETRInstance) :
    let polys := collectAllPolys X.formula
    let maxC := polys.foldr (fun f acc => max (polyCoeffBound X f) acc) 1
    let maxLen := polys.foldr (fun f acc => max f.length acc) 1
    let maxD := maxNormSqProd X + 1
    maxLen * maxC * maxD + maxD * maxD + 4 < 2 ^ (uniformBitWidth X - 1) := by
  dsimp only [uniformBitWidth]
  set B := (collectAllPolys X.formula).foldr (fun f acc => max f.length acc) 1 *
      (collectAllPolys X.formula).foldr (fun f acc => max (polyCoeffBound X f) acc) 1 *
      (maxNormSqProd X + 1) + (maxNormSqProd X + 1) * (maxNormSqProd X + 1) + 4
  have hB : B ≠ 0 := by omega
  have hlt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have hle : 2 ^ (Nat.log 2 B + 1) ≤ 2 ^ (Nat.log 2 B + 4 - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Witness bit count for the main case `X.m ≥ 1 ∧ X.n ≥ 1`. -/
def witnessLen (X : PLLETRInstance) : ℕ :=
  X.n * X.m + X.n + (collectGeAtoms X.formula).length

/-- Extract one-hot selection bit `(i, e)` from witness `w`. -/
def selBit (X : PLLETRInstance) (w : Fin (witnessLen X) → Bool) (i : Fin X.n) (e : Fin X.m) : Bool :=
  w ⟨i.1 * X.m + e.1, by
    unfold witnessLen
    have : i.1 * X.m + e.1 < X.n * X.m := by
      calc i.1 * X.m + e.1 < i.1 * X.m + X.m := by omega
        _ = (i.1 + 1) * X.m := by ring
        _ ≤ X.n * X.m := Nat.mul_le_mul_right X.m i.2
    omega⟩

/-- Extract sign bit `σ_i` from witness `w`. -/
def sgnBit (X : PLLETRInstance) (w : Fin (witnessLen X) → Bool) (i : Fin X.n) : Bool :=
  w ⟨X.n * X.m + i.1, by unfold witnessLen; omega⟩

/-- Extract guessed truth bit `t_j` for the `j`-th `geZero` atom from witness `w`. -/
def geBit (X : PLLETRInstance) (w : Fin (witnessLen X) → Bool)
    (j : Fin (collectGeAtoms X.formula).length) : Bool :=
  w ⟨X.n * X.m + X.n + j.1, by unfold witnessLen; omega⟩

/-- Check whether `w` encodes a valid one-hot selection `k : Fin X.n → Fin X.m`. -/
def validSelSpec (X : PLLETRInstance) (w : Fin (witnessLen X) → Bool) : Bool :=
  decide (∀ i : Fin X.n,
    (∃ e : Fin X.m, selBit X w i e = true) ∧
    (∀ e₁ e₂ : Fin X.m, selBit X w i e₁ = true → selBit X w i e₂ = true → e₁ = e₂))

/-- Decode `k : Fin X.n → Fin X.m` from witness `w` (defaulting to `0` when invalid). -/
def decodeK (X : PLLETRInstance) (hm : 1 ≤ X.m) (w : Fin (witnessLen X) → Bool) (i : Fin X.n) : Fin X.m :=
  match (List.finRange X.m).find? (fun e => selBit X w i e) with
  | some e => e
  | none => ⟨0, hm⟩

lemma decodeK_spec (X : PLLETRInstance) (hm : 1 ≤ X.m) (w : Fin (witnessLen X) → Bool)
    (hv : validSelSpec X w = true) (i : Fin X.n) (e : Fin X.m) :
    selBit X w i e = true ↔ decodeK X hm w i = e := by
  have hall := of_decide_eq_true hv i
  rcases hall with ⟨⟨e₀, he₀⟩, huniq⟩
  have hfind : (List.finRange X.m).find? (fun e => selBit X w i e) = some e₀ := by
    cases hf : (List.finRange X.m).find? (fun e => selBit X w i e) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf e₀ (List.mem_finRange e₀)
      exact hnone he₀
    | some e₁ =>
      have h1 : selBit X w i e₁ = true := List.find?_some hf
      have heq : e₁ = e₀ := huniq e₁ e₀ h1 he₀
      rw [heq]
  unfold decodeK
  rw [hfind]
  constructor
  · intro he; exact huniq e₀ e he₀ he
  · rintro rfl; exact he₀

/-- Encode a discrete choice `(k, σ, t)` into a valid witness bit vector `w`. -/
def encodeWitness (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (t : Fin (collectGeAtoms X.formula).length → Bool) : Fin (witnessLen X) → Bool :=
  fun idx =>
    if h1 : idx.1 < X.n * X.m then
      have hm : 0 < X.m := by
        by_contra hm0; simp [Nat.eq_zero_of_not_pos hm0] at h1
      decide (k ⟨idx.1 / X.m, (Nat.div_lt_iff_lt_mul hm).mpr h1⟩ = ⟨idx.1 % X.m, Nat.mod_lt _ hm⟩)
    else if h2 : idx.1 < X.n * X.m + X.n then
      σ ⟨idx.1 - X.n * X.m, by omega⟩
    else
      t ⟨idx.1 - (X.n * X.m + X.n), by have := idx.2; unfold witnessLen at this; omega⟩

lemma selBit_encodeWitness (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (t : Fin (collectGeAtoms X.formula).length → Bool) (i : Fin X.n) (e : Fin X.m) :
    selBit X (encodeWitness X k σ t) i e = decide (k i = e) := by
  unfold selBit encodeWitness
  have hlt : i.1 * X.m + e.1 < X.n * X.m := by
    calc i.1 * X.m + e.1 < i.1 * X.m + X.m := by omega
      _ = (i.1 + 1) * X.m := by ring
      _ ≤ X.n * X.m := Nat.mul_le_mul_right X.m i.2
  rw [dif_pos hlt]
  have hm : 0 < X.m := Nat.pos_of_ne_zero (by intro h0; have := e.2; omega)
  have hdiv : (i.1 * X.m + e.1) / X.m = i.1 := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt e.2, add_zero]
  have hmod : (i.1 * X.m + e.1) % X.m = e.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt e.2]
  have hi : (⟨(i.1 * X.m + e.1) / X.m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩ : Fin X.n) = i := by
    ext; exact hdiv
  have he : (⟨(i.1 * X.m + e.1) % X.m, Nat.mod_lt _ hm⟩ : Fin X.m) = e := by
    ext; exact hmod
  dsimp only
  rw [hi, he]

lemma sgnBit_encodeWitness (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (t : Fin (collectGeAtoms X.formula).length → Bool) (i : Fin X.n) :
    sgnBit X (encodeWitness X k σ t) i = σ i := by
  unfold sgnBit encodeWitness
  have h1 : ¬ (X.n * X.m + i.1 < X.n * X.m) := by omega
  have h2 : X.n * X.m + i.1 < X.n * X.m + X.n := by omega
  simp only [h1, ↓reduceDIte, h2]
  have hi : (⟨X.n * X.m + i.1 - X.n * X.m, by omega⟩ : Fin X.n) = i := by ext; simp
  rw [hi]

lemma geBit_encodeWitness (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (t : Fin (collectGeAtoms X.formula).length → Bool)
    (j : Fin (collectGeAtoms X.formula).length) :
    geBit X (encodeWitness X k σ t) j = t j := by
  unfold geBit encodeWitness
  have h1 : ¬ (X.n * X.m + X.n + j.1 < X.n * X.m) := by omega
  have h2 : ¬ (X.n * X.m + X.n + j.1 < X.n * X.m + X.n) := by omega
  simp only [h1, ↓reduceDIte, h2]
  have hj : (⟨X.n * X.m + X.n + j.1 - (X.n * X.m + X.n), by omega⟩ :
      Fin (collectGeAtoms X.formula).length) = j := by ext; simp
  rw [hj]

lemma validSelSpec_encodeWitness (X : PLLETRInstance) (k : Fin X.n → Fin X.m) (σ : Fin X.n → Bool)
    (t : Fin (collectGeAtoms X.formula).length → Bool) :
    validSelSpec X (encodeWitness X k σ t) = true := by
  unfold validSelSpec
  rw [decide_eq_true_iff]
  intro i
  refine ⟨⟨k i, by simp [selBit_encodeWitness]⟩, fun e₁ e₂ h1 h2 => ?_⟩
  rw [selBit_encodeWitness, decide_eq_true_iff] at h1 h2
  exact h1.symm.trans h2

/-! ### Circuit Compilation Helpers using `CircuitBuilder` -/

/-- Build the `validSel` wire checking one-hot selection for every variable `i : Fin X.n`. -/
def buildValidSel (X : PLLETRInstance) (cb : CircuitBuilder (witnessLen X)) :
    cb.WireResult (validSelSpec X) :=
  -- For a fixed `i : Fin X.n`, build `∃ e, selBit i e` and `∀ e₁ < e₂, ¬(selBit i e₁ ∧ selBit i e₂)`.
  let rec existsBit (i : Fin X.n) : (k : ℕ) → (hk : k ≤ X.m) →
      (c : CircuitBuilder (witnessLen X)) →
      c.WireResult (fun w => decide (∃ e : Fin k, selBit X w i ⟨e.1, by omega⟩ = true))
    | 0, _, c =>
      match c.mkConst false with
      | ⟨cb1, w0, ext1, lt1, cor1⟩ =>
        { cb' := cb1, wire := w0, ext := ext1, lt := lt1,
          correct := fun w => by rw [cor1]; simp }
    | k + 1, hk, c =>
      match existsBit i k (by omega) c with
      | ⟨cb1, wp, ext1, ltp, corp⟩ =>
        let idx : Fin (witnessLen X) := ⟨i.1 * X.m + k, by
          unfold witnessLen
          have : i.1 * X.m + k < X.n * X.m := by
            calc i.1 * X.m + k < i.1 * X.m + X.m := by omega
              _ = (i.1 + 1) * X.m := by ring
              _ ≤ X.n * X.m := Nat.mul_le_mul_right X.m i.2
          omega⟩
        match cb1.mkInput idx with
        | ⟨cb2, wi, ext2, lti, cori⟩ =>
          match cb2.mkOr wp wi (Nat.lt_of_lt_of_le ltp ext2.1) lti
            (spec₁ := fun w => decide (∃ e : Fin k, selBit X w i ⟨e.1, by omega⟩ = true))
            (spec₂ := fun w => w idx)
            (fun w => by rw [ext2.2 w wp ltp, corp]) cori with
          | ⟨cb3, wo, ext3, lto, coro⟩ =>
            { cb' := cb3, wire := wo, ext := ext1.trans (ext2.trans ext3), lt := lto,
              correct := fun w => by
                rw [coro]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                constructor
                · rintro (⟨e, he⟩ | htop)
                  · exact ⟨⟨e.1, by omega⟩, he⟩
                  · exact ⟨⟨k, Nat.lt_succ_self k⟩, htop⟩
                · rintro ⟨e, he⟩
                  by_cases hlt : e.1 < k
                  · exact Or.inl ⟨⟨e.1, hlt⟩, he⟩
                  · have hkeq : e.1 = k := by omega
                    right; simpa [selBit, idx, hkeq] using he }
  let rec atMostOnePairs (i : Fin X.n) : (e₁ : Fin X.m) → (k : ℕ) → (hk : k ≤ X.m) →
      (c : CircuitBuilder (witnessLen X)) →
      c.WireResult (fun w => decide (∀ e₂ : Fin k, e₁.1 < e₂.1 → ¬(selBit X w i e₁ = true ∧ selBit X w i ⟨e₂.1, by omega⟩ = true)))
    | _, 0, _, c =>
      match c.mkConst true with
      | ⟨cb1, w0, ext1, lt1, cor1⟩ =>
        { cb' := cb1, wire := w0, ext := ext1, lt := lt1,
          correct := fun w => by rw [cor1]; simp }
    | e₁, k + 1, hk, c =>
      match atMostOnePairs i e₁ k (by omega) c with
      | ⟨cb1, wp, ext1, ltp, corp⟩ =>
        if hlt : e₁.1 < k then
          let idx1 : Fin (witnessLen X) := ⟨i.1 * X.m + e₁.1, by
            unfold witnessLen
            have : i.1 * X.m + e₁.1 < X.n * X.m := by
              calc i.1 * X.m + e₁.1 < i.1 * X.m + X.m := by omega
                _ = (i.1 + 1) * X.m := by ring
                _ ≤ X.n * X.m := Nat.mul_le_mul_right X.m i.2
            omega⟩
          let idx2 : Fin (witnessLen X) := ⟨i.1 * X.m + k, by
            unfold witnessLen
            have : i.1 * X.m + k < X.n * X.m := by
              calc i.1 * X.m + k < i.1 * X.m + X.m := by omega
                _ = (i.1 + 1) * X.m := by ring
                _ ≤ X.n * X.m := Nat.mul_le_mul_right X.m i.2
            omega⟩
          match cb1.mkInput idx1 with
          | ⟨cb2, w1, ext2, lt1, cor1⟩ =>
            match cb2.mkInput idx2 with
            | ⟨cb3, w2, ext3, lt2, cor2⟩ =>
              match cb3.mkAnd w1 w2 (Nat.lt_of_lt_of_le lt1 ext3.1) lt2
                (spec₁ := fun w => w idx1) (spec₂ := fun w => w idx2)
                (fun w => by rw [ext3.2 w w1 lt1, cor1]) cor2 with
              | ⟨cb4, wa, ext4, lta, cora⟩ =>
                match cb4.mkNot wa lta (spec := fun w => w idx1 && w idx2) cora with
                | ⟨cb5, wn, ext5, ltn, corn⟩ =>
                  let he := ext2.trans (ext3.trans (ext4.trans ext5))
                  match cb5.mkAnd wp wn (Nat.lt_of_lt_of_le ltp he.1) ltn
                    (spec₁ := fun w => decide (∀ e₂ : Fin k, e₁.1 < e₂.1 → ¬(selBit X w i e₁ = true ∧ selBit X w i ⟨e₂.1, by omega⟩ = true)))
                    (spec₂ := fun w => !(w idx1 && w idx2))
                    (fun w => by rw [he.2 w wp ltp, corp]) corn with
                  | ⟨cb6, wr, ext6, ltr, corr⟩ =>
                    { cb' := cb6, wire := wr, ext := ext1.trans (he.trans ext6), lt := ltr,
                      correct := fun w => by
                        rw [corr]
                        apply Bool.eq_iff_iff.mpr
                        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                          decide_eq_true_eq, not_and]
                        constructor
                        · rintro ⟨hprev, hcur⟩ e₂ he₂ hs1 hs2
                          by_cases hk2 : e₂.1 < k
                          · exact hprev ⟨e₂.1, hk2⟩ he₂ hs1 hs2
                          · have heq : e₂.1 = k := by omega
                            have hs1' : w idx1 = true := hs1
                            have hs2' : w idx2 = true := by simpa [selBit, idx2, heq] using hs2
                            rcases hcur with h1 | h2 <;> simp_all
                        · intro hall
                          refine ⟨fun e₂ he₂ hs1 hs2 => hall ⟨e₂.1, by omega⟩ he₂ hs1 hs2, ?_⟩
                          cases h1 : w idx1
                          · left; rfl
                          · cases h2 : w idx2
                            · right; rfl
                            · exfalso; exact hall ⟨k, Nat.lt_succ_self k⟩ hlt h1 h2 }
        else
          { cb' := cb1, wire := wp, ext := ext1, lt := ltp,
            correct := fun w => by
              rw [corp]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro hall e₂ he₂
                have hk2 : e₂.1 < k := by omega
                exact hall ⟨e₂.1, hk2⟩ he₂
              · intro hall e₂ he₂
                exact hall ⟨e₂.1, by omega⟩ he₂ }
  let rec atMostOne (i : Fin X.n) : (k : ℕ) → (hk : k ≤ X.m) →
      (c : CircuitBuilder (witnessLen X)) →
      c.WireResult (fun w => decide (∀ e₁ : Fin k, ∀ e₂ : Fin X.m, e₁.1 < e₂.1 → ¬(selBit X w i ⟨e₁.1, by omega⟩ = true ∧ selBit X w i e₂ = true)))
    | 0, _, c =>
      match c.mkConst true with
      | ⟨cb1, w0, ext1, lt1, cor1⟩ =>
        { cb' := cb1, wire := w0, ext := ext1, lt := lt1,
          correct := fun w => by rw [cor1]; simp }
    | k + 1, hk, c =>
      match atMostOne i k (by omega) c with
      | ⟨cb1, wp, ext1, ltp, corp⟩ =>
        match atMostOnePairs i ⟨k, hk⟩ X.m le_rfl cb1 with
        | ⟨cb2, wc, ext2, ltc, corc⟩ =>
          match cb2.mkAnd wp wc (Nat.lt_of_lt_of_le ltp ext2.1) ltc
            (spec₁ := fun w => decide (∀ e₁ : Fin k, ∀ e₂ : Fin X.m, e₁.1 < e₂.1 → ¬(selBit X w i ⟨e₁.1, by omega⟩ = true ∧ selBit X w i e₂ = true)))
            (spec₂ := fun w => decide (∀ e₂ : Fin X.m, k < e₂.1 → ¬(selBit X w i ⟨k, hk⟩ = true ∧ selBit X w i ⟨e₂.1, e₂.2⟩ = true)))
            (fun w => by rw [ext2.2 w wp ltp, corp]) corc with
          | ⟨cb3, wr, ext3, ltr, corr⟩ =>
            { cb' := cb3, wire := wr, ext := ext1.trans (ext2.trans ext3), lt := ltr,
              correct := fun w => by
                rw [corr]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                constructor
                · rintro ⟨h1, h2⟩ e₁ e₂ hlt
                  by_cases hk1 : e₁.1 < k
                  · exact h1 ⟨e₁.1, hk1⟩ e₂ hlt
                  · have heq : e₁.1 = k := by omega
                    have hsub : (⟨e₁.1, by omega⟩ : Fin X.m) = ⟨k, hk⟩ := by ext; exact heq
                    rw [hsub]; exact h2 e₂ (by omega)
                · intro hall
                  exact ⟨fun e₁ e₂ hlt => hall ⟨e₁.1, by omega⟩ e₂ hlt,
                         fun e₂ hlt => hall ⟨k, Nat.lt_succ_self k⟩ e₂ hlt⟩ }
  let rec allVars : (k : ℕ) → (hk : k ≤ X.n) → (c : CircuitBuilder (witnessLen X)) →
      c.WireResult (fun w => decide (∀ i : Fin k,
        (∃ e : Fin X.m, selBit X w ⟨i.1, by omega⟩ e = true) ∧
        (∀ e₁ e₂ : Fin X.m, selBit X w ⟨i.1, by omega⟩ e₁ = true → selBit X w ⟨i.1, by omega⟩ e₂ = true → e₁ = e₂)))
    | 0, _, c =>
      match c.mkConst true with
      | ⟨cb1, w0, ext1, lt1, cor1⟩ =>
        { cb' := cb1, wire := w0, ext := ext1, lt := lt1,
          correct := fun w => by rw [cor1]; simp }
    | k + 1, hk, c =>
      match allVars k (by omega) c with
      | ⟨cb1, wp, ext1, ltp, corp⟩ =>
        let iv : Fin X.n := ⟨k, hk⟩
        match existsBit iv X.m le_rfl cb1 with
        | ⟨cb2, wex, ext2, ltex, corex⟩ =>
          match atMostOne iv X.m le_rfl cb2 with
          | ⟨cb3, wam, ext3, ltam, coram⟩ =>
            match cb3.mkAnd wex wam (Nat.lt_of_lt_of_le ltex ext3.1) ltam
              (spec₁ := fun w => decide (∃ e : Fin X.m, selBit X w iv ⟨e.1, e.2⟩ = true))
              (spec₂ := fun w => decide (∀ e₁ : Fin X.m, ∀ e₂ : Fin X.m, e₁.1 < e₂.1 → ¬(selBit X w iv ⟨e₁.1, e₁.2⟩ = true ∧ selBit X w iv e₂ = true)))
              (fun w => by rw [ext3.2 w wex ltex, corex]) coram with
            | ⟨cb4, wu, ext4, ltu, coru⟩ =>
              let he := ext2.trans (ext3.trans ext4)
              match cb4.mkAnd wp wu (Nat.lt_of_lt_of_le ltp he.1) ltu
                (spec₁ := fun w => decide (∀ i : Fin k,
                  (∃ e : Fin X.m, selBit X w ⟨i.1, by omega⟩ e = true) ∧
                  (∀ e₁ e₂ : Fin X.m, selBit X w ⟨i.1, by omega⟩ e₁ = true → selBit X w ⟨i.1, by omega⟩ e₂ = true → e₁ = e₂)))
                (spec₂ := fun w => decide (∃ e : Fin X.m, selBit X w iv ⟨e.1, e.2⟩ = true) &&
                  decide (∀ e₁ : Fin X.m, ∀ e₂ : Fin X.m, e₁.1 < e₂.1 → ¬(selBit X w iv ⟨e₁.1, e₁.2⟩ = true ∧ selBit X w iv e₂ = true)))
                (fun w => by rw [he.2 w wp ltp, corp]) coru with
              | ⟨cb5, wr, ext5, ltr, corr⟩ =>
                { cb' := cb5, wire := wr, ext := ext1.trans (he.trans ext5), lt := ltr,
                  correct := fun w => by
                    rw [corr]
                    apply Bool.eq_iff_iff.mpr
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    constructor
                    · rintro ⟨hprev, ⟨e₀, he₀⟩, ham⟩ i
                      by_cases hi : i.1 < k
                      · exact hprev ⟨i.1, hi⟩
                      · have heq : (⟨i.1, by omega⟩ : Fin X.n) = iv := by ext; dsimp [iv]; omega
                        rw [heq]
                        refine ⟨⟨e₀, he₀⟩, fun e₁ e₂ h1 h2 => ?_⟩
                        by_contra hne
                        have hlt_or : e₁.1 < e₂.1 ∨ e₂.1 < e₁.1 := by
                          have : e₁.1 ≠ e₂.1 := fun h => hne (Fin.ext h)
                          omega
                        rcases hlt_or with hlt | hlt
                        · exact ham e₁ e₂ hlt ⟨h1, h2⟩
                        · exact ham e₂ e₁ hlt ⟨h2, h1⟩
                    · intro hall
                      refine ⟨fun i => hall ⟨i.1, by omega⟩, ?_, ?_⟩
                      · exact (hall ⟨k, Nat.lt_succ_self k⟩).1
                      · intro e₁ e₂ hlt ⟨h1, h2⟩
                        have heq := (hall ⟨k, Nat.lt_succ_self k⟩).2 e₁ e₂ h1 h2
                        omega }
  allVars X.n le_rfl cb

/-! ### Monomial, Radicand, Exact-Zero, and Formula Circuit Compilation -/

/-- Exact integer specification of `monCoeff` evaluated on a witness `w` (assuming `1 ≤ X.m`). -/
def monCoeffW (X : PLLETRInstance) (hm : 1 ≤ X.m) (mon : SparseMonomial X.n)
    (w : Fin (witnessLen X) → Bool) : ℤ :=
  monCoeff X (decodeK X hm w) (sgnBit X w) mon

/-- Exact parity specification `monAlpha` evaluated on a witness `w`. -/
def monAlphaW (X : PLLETRInstance) (hm : 1 ≤ X.m) (mon : SparseMonomial X.n)
    (w : Fin (witnessLen X) → Bool) (e : Fin X.m) : Bool :=
  monAlpha (decodeK X hm w) mon e

/-- Exact radicand specification `monRadicand` evaluated on a witness `w`. -/
def monRadW (X : PLLETRInstance) (hm : 1 ≤ X.m) (mon : SparseMonomial X.n)
    (w : Fin (witnessLen X) → Bool) : ℕ :=
  monRadicand X (decodeK X hm w) mon

/-- Result of compiling a single monomial: `coeffWires` (signed `W`-bit two's complement),
`alphaWires` (`X.m` parity bits), and `radWires` (unsigned `W`-bit radicand `D`),
all verified to match `monCoeffW`, `monAlphaW`, `monRadW` whenever `validSelSpec X w = true`. -/
structure MonResult (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n) where
  cb' : CircuitBuilder (witnessLen X)
  coeffWires : Fin W → ℕ
  alphaWires : Fin X.m → ℕ
  radWires : Fin W → ℕ
  ext : cb.Extends cb'
  coeffLt : ∀ b, coeffWires b < cb'.numWires
  alphaLt : ∀ e, alphaWires e < cb'.numWires
  radLt : ∀ b, radWires b < cb'.numWires
  coeffCor : ∀ w, validSelSpec X w = true →
    natVal (fun b => cb'.eval w (coeffWires b) (coeffLt b)) =
      intToTwosNat W (monCoeffW X hm mon w)
  alphaCor : ∀ w, validSelSpec X w = true → ∀ e,
    cb'.eval w (alphaWires e) (alphaLt e) = monAlphaW X hm mon w e
  radCor : ∀ w, validSelSpec X w = true →
    natVal (fun b => cb'.eval w (radWires b) (radLt b)) =
      monRadW X hm mon w % 2 ^ W

/-- Multiply a `W`-bit vector by `intToTwosNat W (-1)` (exact two's-complement negation mod `2^W`). -/
def mkNegTwosVec {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) :
    cb.VecResult W (fun w => intToTwosNat W (-1) * natVal (fun i => cb.eval w (a i) (ha i))) :=
  match cb.mkConstVec W (intToTwosNat W (-1)) with
  | ⟨cb1, wm1, ext1, ltm1, corm1⟩ =>
    have ha1 : ∀ i, a i < cb1.numWires := fun i => Nat.lt_of_lt_of_le (ha i) ext1.1
    match cb1.mkMulVec W wm1 a ltm1 ha1
      (sa := fun _ => intToTwosNat W (-1))
      (sb := fun w => natVal (fun i => cb.eval w (a i) (ha i)))
      corm1
      (fun w => by
        have h : (fun i => cb1.eval w (a i) (ha1 i)) = fun i => cb.eval w (a i) (ha i) := by
          funext i; exact ext1.2 w (a i) (ha i)
        rw [h, Nat.mod_eq_of_lt (natVal_lt _)]) with
    | ⟨cb2, wr, ext2, ltr, corr⟩ =>
      { cb' := cb2, wires := wr, ext := ext1.trans ext2, lt := ltr, correct := corr }

/-- Compile the radicand `∏_e (if alpha_e then d_e else 1)` from `alphaWires`. -/
def buildRadicand (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n)
    (aw : Fin X.m → ℕ) (haw : ∀ e, aw e < cb.numWires)
    (hcorA : ∀ w, validSelSpec X w = true → ∀ e, cb.eval w (aw e) (haw e) = monAlphaW X hm mon w e) :
    { r : CircuitBuilder (witnessLen X) × (Fin W → ℕ) //
      cb.Extends r.1 ∧ (∀ b, r.2 b < r.1.numWires) ∧
      (∀ w, validSelSpec X w = true → ∀ (hr : ∀ b, r.2 b < r.1.numWires),
        natVal (fun b => r.1.eval w (r.2 b) (hr b)) = monRadW X hm mon w % 2 ^ W) } :=
  let rec go : (r : ℕ) → (hr : r ≤ X.m) →
      { res : CircuitBuilder (witnessLen X) × (Fin W → ℕ) //
        cb.Extends res.1 ∧ (∀ b, res.2 b < res.1.numWires) ∧
        (∀ w, validSelSpec X w = true → ∀ (hres : ∀ b, res.2 b < res.1.numWires),
          natVal (fun b => res.1.eval w (res.2 b) (hres b)) =
            (∏ e : Fin r, if monAlphaW X hm mon w ⟨e.1, by omega⟩ then (X.pairs ⟨e.1, by omega⟩).normSq else 1) % 2 ^ W) }
    | 0, _ =>
      match cb.mkConstVec W 1 with
      | ⟨cb1, w1, ext1, lt1, cor1⟩ =>
        ⟨(cb1, w1), ext1, lt1, fun w _ _ => by rw [cor1]; simp⟩
    | r + 1, hr =>
      match go r (by omega) with
      | ⟨(cb1, wp), ext1, ltp, corp⟩ =>
        let ev : Fin X.m := ⟨r, hr⟩
        match cb1.mkConstVec W (X.pairs ev).normSq with
        | ⟨cb2, wd, ext2, ltd, cord⟩ =>
          have hwp2 : ∀ b, wp b < cb2.numWires := fun b => Nat.lt_of_lt_of_le (ltp b) ext2.1
          match cb2.mkMulVec W wp wd hwp2 ltd
            (sa := fun w => natVal (fun b => cb1.eval w (wp b) (ltp b)))
            (sb := fun _ => (X.pairs ev).normSq)
            (fun w => by
              have h : (fun b => cb2.eval w (wp b) (hwp2 b)) = fun b => cb1.eval w (wp b) (ltp b) := by
                funext b; exact ext2.2 w (wp b) (ltp b)
              rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
            cord with
          | ⟨cb3, wm, ext3, ltm, corm⟩ =>
            let e13 := ext2.trans ext3
            let e03 := ext1.trans e13
            have hwp3 : ∀ b, wp b < cb3.numWires := fun b => Nat.lt_of_lt_of_le (ltp b) e13.1
            match cb3.mkMuxVec W (aw ev) (Nat.lt_of_lt_of_le (haw ev) e03.1)
              (sc := fun w => cb.eval w (aw ev) (haw ev))
              (fun w => e03.2 w (aw ev) (haw ev))
              wm wp ltm hwp3
              (sa := fun w => natVal (fun b => cb1.eval w (wp b) (ltp b)) * (X.pairs ev).normSq)
              (sb := fun w => natVal (fun b => cb1.eval w (wp b) (ltp b)))
              corm
              (fun w => by
                have h : (fun b => cb3.eval w (wp b) (hwp3 b)) = fun b => cb1.eval w (wp b) (ltp b) := by
                  funext b; exact e13.2 w (wp b) (ltp b)
                rw [h, Nat.mod_eq_of_lt (natVal_lt _)]) with
            | ⟨cb4, wr, ext4, ltr, corr⟩ =>
              ⟨(cb4, wr), e03.trans ext4, ltr, fun w hv _ => by
                rw [corr w, hcorA w hv ev, corp w hv ltp, Fin.prod_univ_castSucc]
                have hlast : (⟨(Fin.last r).1, by omega⟩ : Fin X.m) = ev := rfl
                rw [hlast]
                cases hma : monAlphaW X hm mon w ev
                · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Nat.mod_mod]
                  rfl
                · simp only [↓reduceIte, Nat.mod_mul_mod]
                  rfl⟩
  match go X.m le_rfl with
  | ⟨(cbF, wF), extF, ltF, corF⟩ =>
    ⟨(cbF, wF), extF, ltF, fun w hv _ => by rw [corF w hv ltF]; rfl⟩

/-- Compile a monomial `mon` by processing variables `i = 0 .. X.n - 1` one by one. -/
def buildMonomial (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n) :
    MonResult X hm W cb mon :=
  let prefExp (k : ℕ) (hk : k ≤ X.n) (w : Fin (witnessLen X) → Bool) (e : Fin X.m) : ℕ :=
    ∑ j : Fin k, if decodeK X hm w ⟨j.1, by omega⟩ = e then mon.exps ⟨j.1, by omega⟩ else 0
  let prefSign (k : ℕ) (hk : k ≤ X.n) (w : Fin (witnessLen X) → Bool) : ℤ :=
    ∏ j : Fin k, (if sgnBit X w ⟨j.1, by omega⟩ then (1 : ℤ) else -1) ^ mon.exps ⟨j.1, by omega⟩
  let prefCoeff (k : ℕ) (hk : k ≤ X.n) (w : Fin (witnessLen X) → Bool) : ℤ :=
    mon.coeff * prefSign k hk w * ∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^ (prefExp k hk w e / 2)
  let prefAlpha (k : ℕ) (hk : k ≤ X.n) (w : Fin (witnessLen X) → Bool) (e : Fin X.m) : Bool :=
    (prefExp k hk w e % 2 == 1)
  let rec applyVar (k : ℕ) (hk : k + 1 ≤ X.n)
      (c0 : CircuitBuilder (witnessLen X))
      (cw0 : Fin W → ℕ) (aw0 : Fin X.m → ℕ)
      (hcw0 : ∀ b, cw0 b < c0.numWires) (haw0 : ∀ e, aw0 e < c0.numWires)
      (hcorC0 : ∀ w, validSelSpec X w = true →
        natVal (fun b => c0.eval w (cw0 b) (hcw0 b)) =
          intToTwosNat W (mon.coeff * prefSign (k + 1) hk w *
            ∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^ (prefExp k (by omega) w e / 2)))
      (hcorA0 : ∀ w, validSelSpec X w = true → ∀ e,
        c0.eval w (aw0 e) (haw0 e) = prefAlpha k (by omega) w e) :
      (r : ℕ) → (hr : r ≤ X.m) →
      { res : CircuitBuilder (witnessLen X) × (Fin W → ℕ) × (Fin X.m → ℕ) //
        c0.Extends res.1 ∧
        (∀ b, res.2.1 b < res.1.numWires) ∧
        (∀ e, res.2.2 e < res.1.numWires) ∧
        (∀ w, validSelSpec X w = true → ∀ (hc : ∀ b, res.2.1 b < res.1.numWires),
          natVal (fun b => res.1.eval w (res.2.1 b) (hc b)) =
            intToTwosNat W (mon.coeff * prefSign (k + 1) hk w *
              ∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^
                ((if e.1 < r then prefExp (k + 1) hk w e else prefExp k (by omega) w e) / 2))) ∧
        (∀ w, validSelSpec X w = true → ∀ e (ha : res.2.2 e < res.1.numWires),
          res.1.eval w (res.2.2 e) ha =
            if e.1 < r then prefAlpha (k + 1) hk w e else prefAlpha k (by omega) w e) }
    | 0, _ =>
      ⟨(c0, cw0, aw0), Extends.refl c0, hcw0, haw0,
       fun w hv _ => by simpa using hcorC0 w hv,
       fun w hv e _ => by simpa using hcorA0 w hv e⟩
    | r + 1, hr =>
      match applyVar k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0 r (by omega) with
      | ⟨(cb1, cw1, aw1), ext1, hcw1, haw1, hcorC1, hcorA1⟩ =>
        let iv : Fin X.n := ⟨k, hk⟩
        let ev : Fin X.m := ⟨r, hr⟩
        let ν : ℕ := mon.exps iv
        let d : ℕ := (X.pairs ev).normSq
        let selIdx : Fin (witnessLen X) := ⟨iv.1 * X.m + ev.1, by
          unfold witnessLen
          have : iv.1 * X.m + ev.1 < X.n * X.m := by
            calc iv.1 * X.m + ev.1 < iv.1 * X.m + X.m := by omega
              _ = (iv.1 + 1) * X.m := by ring
              _ ≤ X.n * X.m := Nat.mul_le_mul_right X.m iv.2
          omega⟩
        match cb1.mkInput selIdx with
        | ⟨cb2, wSel, ext2, ltSel, corSel⟩ =>
          match cb2.mkConstVec W (d ^ (ν / 2)) with
          | ⟨cb3, wPow, ext3, ltPow, corPow⟩ =>
            let e13 := ext2.trans ext3
            have hcw3 : ∀ b, cw1 b < cb3.numWires := fun b => Nat.lt_of_lt_of_le (hcw1 b) e13.1
            match cb3.mkMulVec W cw1 wPow hcw3 ltPow
              (sa := fun w => natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)))
              (sb := fun _ => d ^ (ν / 2))
              (fun w => by
                have h : (fun b => cb3.eval w (cw1 b) (hcw3 b)) = fun b => cb1.eval w (cw1 b) (hcw1 b) := by
                  funext b; exact e13.2 w (cw1 b) (hcw1 b)
                rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
              corPow with
            | ⟨cb4, wMul1, ext4, ltMul1, corMul1⟩ =>
              match cb4.mkConstVec W d with
              | ⟨cb5, wD, ext5, ltD, corD⟩ =>
                have hM5 : ∀ b, wMul1 b < cb5.numWires := fun b => Nat.lt_of_lt_of_le (ltMul1 b) ext5.1
                match cb5.mkMulVec W wMul1 wD hM5 ltD
                  (sa := fun w => natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)) * d ^ (ν / 2))
                  (sb := fun _ => d)
                  (fun w => by
                    have h : (fun b => cb5.eval w (wMul1 b) (hM5 b)) = fun b => cb4.eval w (wMul1 b) (ltMul1 b) := by
                      funext b; exact ext5.2 w (wMul1 b) (ltMul1 b)
                    rw [h, corMul1 w])
                  corD with
                | ⟨cb6, wMul2, ext6, ltMul2, corMul2⟩ =>
                  let e16 := e13.trans (ext4.trans (ext5.trans ext6))
                  let e46 := ext5.trans ext6
                  match cb6.mkConst (ν % 2 == 1) with
                  | ⟨cb7, wOdd, ext7, ltOdd, corOdd⟩ =>
                    let e17 := e16.trans ext7
                    match cb7.mkAnd wOdd (aw1 ev) ltOdd (Nat.lt_of_lt_of_le (haw1 ev) e17.1)
                      (spec₁ := fun _ => (ν % 2 == 1))
                      (spec₂ := fun w => cb1.eval w (aw1 ev) (haw1 ev))
                      corOdd (fun w => e17.2 w (aw1 ev) (haw1 ev)) with
                    | ⟨cb8, wCarry, ext8, ltCarry, corCarry⟩ =>
                      let e68 := ext7.trans ext8
                      let e48 := e46.trans e68
                      have hM2_8 : ∀ b, wMul2 b < cb8.numWires := fun b => Nat.lt_of_lt_of_le (ltMul2 b) e68.1
                      have hM1_8 : ∀ b, wMul1 b < cb8.numWires := fun b => Nat.lt_of_lt_of_le (ltMul1 b) e48.1
                      match cb8.mkMuxVec W wCarry ltCarry
                        (sc := fun w => (ν % 2 == 1) && cb1.eval w (aw1 ev) (haw1 ev))
                        corCarry wMul2 wMul1 hM2_8 hM1_8
                        (sa := fun w => natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)) * d ^ (ν / 2) * d)
                        (sb := fun w => natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)) * d ^ (ν / 2))
                        (fun w => by
                          have h : (fun b => cb8.eval w (wMul2 b) (hM2_8 b)) = fun b => cb6.eval w (wMul2 b) (ltMul2 b) := by
                            funext b; exact e68.2 w (wMul2 b) (ltMul2 b)
                          rw [h, corMul2 w])
                        (fun w => by
                          have h : (fun b => cb8.eval w (wMul1 b) (hM1_8 b)) = fun b => cb4.eval w (wMul1 b) (ltMul1 b) := by
                            funext b; exact e48.2 w (wMul1 b) (ltMul1 b)
                          rw [h, corMul1 w]) with
                      | ⟨cb9, wIfSel, ext9, ltIfSel, corIfSel⟩ =>
                        let e29 := ext3.trans (ext4.trans (ext5.trans (ext6.trans (ext7.trans (ext8.trans ext9)))))
                        let e19 := ext2.trans e29
                        have hcw9 : ∀ b, cw1 b < cb9.numWires := fun b => Nat.lt_of_lt_of_le (hcw1 b) e19.1
                        match cb9.mkMuxVec W wSel (Nat.lt_of_lt_of_le ltSel e29.1)
                          (sc := fun w => w selIdx)
                          (fun w => by rw [e29.2 w wSel ltSel, corSel])
                          wIfSel cw1 ltIfSel hcw9
                          (sa := fun w => if ((ν % 2 == 1) && cb1.eval w (aw1 ev) (haw1 ev)) then
                            natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)) * d ^ (ν / 2) * d
                            else natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)) * d ^ (ν / 2))
                          (sb := fun w => natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)))
                          corIfSel
                          (fun w => by
                            have h : (fun b => cb9.eval w (cw1 b) (hcw9 b)) = fun b => cb1.eval w (cw1 b) (hcw1 b) := by
                              funext b; exact e19.2 w (cw1 b) (hcw1 b)
                            rw [h, Nat.mod_eq_of_lt (natVal_lt _)]) with
                        | ⟨cb10, cwNext, ext10, ltcwNext, corcwNext⟩ =>
                          let e7_10 := ext8.trans (ext9.trans ext10)
                          let e2_10 := e29.trans ext10
                          let e1_10 := e19.trans ext10
                          match cb10.mkAnd wSel wOdd (Nat.lt_of_lt_of_le ltSel e2_10.1) (Nat.lt_of_lt_of_le ltOdd e7_10.1)
                            (spec₁ := fun w => w selIdx) (spec₂ := fun _ => (ν % 2 == 1))
                            (fun w => by rw [e2_10.2 w wSel ltSel, corSel])
                            (fun w => by rw [e7_10.2 w wOdd ltOdd, corOdd]) with
                          | ⟨cb11, wTog, ext11, ltTog, corTog⟩ =>
                            let e1_11 := e1_10.trans ext11
                            match cb11.mkXor (aw1 ev) wTog (Nat.lt_of_lt_of_le (haw1 ev) e1_11.1) ltTog
                              (spec₁ := fun w => cb1.eval w (aw1 ev) (haw1 ev))
                              (spec₂ := fun w => w selIdx && (ν % 2 == 1))
                              (fun w => e1_11.2 w (aw1 ev) (haw1 ev)) corTog with
                            | ⟨cb12, wAlphaNew, ext12, ltAlphaNew, corAlphaNew⟩ =>
                              let e10_12 := ext11.trans ext12
                              let e1_12 := e1_11.trans ext12
                              let awNext : Fin X.m → ℕ := fun e => if e = ev then wAlphaNew else aw1 e
                              ⟨(cb12, cwNext, awNext),
                               ext1.trans e1_12,
                               fun b => Nat.lt_of_lt_of_le (ltcwNext b) e10_12.1,
                               fun e => by
                                 dsimp only [awNext]; split_ifs
                                 · exact ltAlphaNew
                                 · exact Nat.lt_of_lt_of_le (haw1 e) e1_12.1,
                               fun w hv hc_ => by
                                 have hevC : (fun b => cb12.eval w (cwNext b) (hc_ b)) =
                                     fun b => cb10.eval w (cwNext b) (ltcwNext b) := by
                                   funext b; exact e10_12.2 w (cwNext b) (ltcwNext b)
                                 rw [hevC, corcwNext w]
                                 have hc1 := hcorC1 w hv hcw1
                                 have ha1 := hcorA1 w hv ev (haw1 ev)
                                 have hnotlt : ¬ (ev.1 < r) := by dsimp [ev]; omega
                                 simp only [hnotlt, ↓reduceIte] at ha1
                                 have hsel : w selIdx = true ↔ decodeK X hm w iv = ev :=
                                   decodeK_spec X hm w hv iv ev
                                 have hpe_succ : ∀ e : Fin X.m,
                                     prefExp (k + 1) hk w e =
                                       prefExp k (by omega) w e +
                                         (if decodeK X hm w iv = e then ν else 0) := by
                                   intro e; unfold prefExp; rw [Fin.sum_univ_castSucc]; rfl
                                 have hprod_rel :
                                     (∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^
                                       ((if e.1 < r + 1 then prefExp (k + 1) hk w e else prefExp k (by omega) w e) / 2)) =
                                     (∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^
                                       ((if e.1 < r then prefExp (k + 1) hk w e else prefExp k (by omega) w e) / 2)) *
                                     (if decodeK X hm w iv = ev then
                                       ((d : ℤ) ^ (ν / 2)) * (if ((ν % 2 == 1) && prefAlpha k (by omega) w ev) then (d : ℤ) else 1)
                                      else 1) := by
                                   rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ev)]
                                   conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ev)]
                                   have hrest : ∏ e ∈ Finset.univ.erase ev, ((X.pairs e).normSq : ℤ) ^
                                         ((if e.1 < r + 1 then prefExp (k + 1) hk w e else prefExp k (by omega) w e) / 2) =
                                       ∏ e ∈ Finset.univ.erase ev, ((X.pairs e).normSq : ℤ) ^
                                         ((if e.1 < r then prefExp (k + 1) hk w e else prefExp k (by omega) w e) / 2) := by
                                     apply Finset.prod_congr rfl
                                     intro e he
                                     have hne : e.1 ≠ r := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
                                     have hiff : e.1 < r + 1 ↔ e.1 < r := by omega
                                     simp [hiff]
                                   rw [hrest]
                                   have hlt1 : ev.1 < r + 1 := by dsimp [ev]; omega
                                   simp only [hlt1, hnotlt, ↓reduceIte, hpe_succ ev]
                                   by_cases hke : decodeK X hm w iv = ev
                                   · simp only [hke, ↓reduceIte]
                                     have hdiv : (prefExp k (by omega) w ev + ν) / 2 =
                                         prefExp k (by omega) w ev / 2 + ν / 2 +
                                         (if ((ν % 2 == 1) && prefAlpha k (by omega) w ev) then 1 else 0) := by
                                       unfold prefAlpha
                                       have haux : ∀ a b : ℕ, (a + b) / 2 = a / 2 + b / 2 +
                                           (if ((b % 2 == 1) && (a % 2 == 1)) then 1 else 0) := by
                                         intro a b
                                         rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
                                         rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
                                         simp [ha, hb] <;> omega
                                       exact haux _ _
                                     rw [hdiv, pow_add, pow_add]
                                     cases ((ν % 2 == 1) && prefAlpha k (by omega) w ev) <;> simp [d] <;> ring
                                   · simp [hke]
                                 rw [hprod_rel, ← mul_assoc]
                                 cases hws : w selIdx
                                 · have hnot : ¬ (decodeK X hm w iv = ev) := fun h => by
                                     have := hsel.mpr h; rw [hws] at this; cases this
                                   simp only [Bool.false_eq_true, ↓reduceIte, hnot, mul_one]
                                   rw [hc1, Nat.mod_eq_of_lt (intToTwosNat_lt W _)]
                                 · have hyes : decodeK X hm w iv = ev := hsel.mp hws
                                   simp only [↓reduceIte, hyes, ha1]
                                   rw [hc1]
                                   cases hcond : ((ν % 2 == 1) && prefAlpha k (by omega) w ev)
                                   · simp only [Bool.false_eq_true, ↓reduceIte, mul_one,
                                       intToTwosNat_mul_nat, Nat.cast_pow]
                                   · simp only [↓reduceIte, mul_assoc, intToTwosNat_mul_nat]
                                     congr 1,
                               fun w hv e ha_ => by
                                 dsimp only [awNext] at ha_ ⊢
                                 by_cases he : e = ev
                                 · subst he
                                   simp only [↓reduceIte]
                                   rw [corAlphaNew w]
                                   have ha1 := hcorA1 w hv ev (haw1 ev)
                                   have hnotlt : ¬ (ev.1 < r) := by dsimp [ev]; omega
                                   have hlt1 : ev.1 < r + 1 := by dsimp [ev]; omega
                                   simp only [hnotlt, ↓reduceIte] at ha1
                                   simp only [hlt1, ↓reduceIte, ha1]
                                   have hsel : w selIdx = decide (decodeK X hm w iv = ev) := by
                                     apply Bool.eq_iff_iff.mpr
                                     rw [decide_eq_true_iff]
                                     exact decodeK_spec X hm w hv iv ev
                                   rw [hsel]
                                   unfold prefAlpha prefExp
                                   rw [Fin.sum_univ_castSucc]
                                   dsimp only [iv]
                                   by_cases hke : decodeK X hm w ⟨k, hk⟩ = ev
                                   · have hif : (if decodeK X hm w ⟨k, hk⟩ = ev then mon.exps ⟨k, hk⟩ else 0) = ν :=
                                       if_pos hke
                                     simp only [hke, decide_true, Bool.true_and]
                                     change ((∑ j : Fin k, if decodeK X hm w ⟨j.1, by omega⟩ = ev then mon.exps ⟨j.1, by omega⟩ else 0) % 2 == 1 ^^ ν % 2 == 1) =
                                       (((∑ j : Fin k, if decodeK X hm w ⟨j.1, by omega⟩ = ev then mon.exps ⟨j.1, by omega⟩ else 0) +
                                         if decodeK X hm w ⟨k, hk⟩ = ev then mon.exps ⟨k, hk⟩ else 0) % 2 == 1)
                                     rw [hif]
                                     set S := ∑ j : Fin k, if decodeK X hm w ⟨j.1, by omega⟩ = ev then mon.exps ⟨j.1, by omega⟩ else 0
                                     have hmod : (S + ν) % 2 = (S % 2 + ν % 2) % 2 := Nat.add_mod S ν 2
                                     rw [hmod]
                                     rcases Nat.mod_two_eq_zero_or_one S with hS | hS <;>
                                     rcases Nat.mod_two_eq_zero_or_one ν with hν | hν <;>
                                     simp [hS, hν]
                                   · simp [hke]
                                 · simp only [he, ↓reduceIte]
                                   rw [e1_12.2 w (aw1 e) (haw1 e), hcorA1 w hv e (haw1 e)]
                                   have hne : e.1 ≠ r := fun h => he (Fin.ext h)
                                   have hiff : e.1 < r + 1 ↔ e.1 < r := by omega
                                   simp [hiff]⟩
  let applyVarFn := applyVar
  let rec loopVars : (k : ℕ) → (hk : k ≤ X.n) →
      { res : CircuitBuilder (witnessLen X) × (Fin W → ℕ) × (Fin X.m → ℕ) //
        cb.Extends res.1 ∧
        (∀ b, res.2.1 b < res.1.numWires) ∧
        (∀ e, res.2.2 e < res.1.numWires) ∧
        (∀ w, validSelSpec X w = true → ∀ (hc : ∀ b, res.2.1 b < res.1.numWires),
          natVal (fun b => res.1.eval w (res.2.1 b) (hc b)) = intToTwosNat W (prefCoeff k hk w)) ∧
        (∀ w, validSelSpec X w = true → ∀ e (ha : res.2.2 e < res.1.numWires),
          res.1.eval w (res.2.2 e) ha = prefAlpha k hk w e) }
    | 0, _ =>
      match cb.mkConstVec W (intToTwosNat W mon.coeff) with
      | ⟨cb1, cw0, ext1, hcw0, corC0⟩ =>
        match cb1.mkConst false with
        | ⟨cb2, wf, ext2, ltf, corf⟩ =>
          ⟨(cb2, cw0, fun _ => wf), ext1.trans ext2,
           fun b => Nat.lt_of_lt_of_le (hcw0 b) ext2.1,
           fun _ => ltf,
           fun w _ hc_ => by
             have hev : (fun b => cb2.eval w (cw0 b) (hc_ b)) = fun b => cb1.eval w (cw0 b) (hcw0 b) := by
               funext b; exact ext2.2 w (cw0 b) (hcw0 b)
             rw [hev, corC0 w, Nat.mod_eq_of_lt (intToTwosNat_lt W _)]
             simp [prefCoeff, prefSign, prefExp],
           fun w _ e _ => by rw [corf w]; simp [prefAlpha, prefExp]⟩
    | k + 1, hk =>
      match loopVars k (by omega) with
      | ⟨(cb1, cw1, aw1), ext1, hcw1, haw1, hcorC1, hcorA1⟩ =>
        let iv : Fin X.n := ⟨k, hk⟩
        let ν : ℕ := mon.exps iv
        let sgnIdx : Fin (witnessLen X) := ⟨X.n * X.m + iv.1, by unfold witnessLen; omega⟩
        match cb1.mkInput sgnIdx with
        | ⟨cb2, wSgn, ext2, ltSgn, corSgn⟩ =>
          have hcw2 : ∀ b, cw1 b < cb2.numWires := fun b => Nat.lt_of_lt_of_le (hcw1 b) ext2.1
          match mkNegTwosVec cb2 W cw1 hcw2 with
          | ⟨cb3, cwNeg, ext3, hcwNeg, corNeg⟩ =>
            match cb3.mkConst (ν % 2 == 1) with
            | ⟨cb4, wOdd, ext4, ltOdd, corOdd⟩ =>
              let e24 := ext3.trans ext4
              match cb4.mkNot wSgn (Nat.lt_of_lt_of_le ltSgn e24.1)
                (spec := fun w => w sgnIdx)
                (fun w => by rw [e24.2 w wSgn ltSgn, corSgn]) with
              | ⟨cb5, wNotSgn, ext5, ltNotSgn, corNotSgn⟩ =>
                match cb5.mkAnd (Nat.lt_of_lt_of_le ltOdd ext5.1 |> fun _ => wOdd) wNotSgn
                  (Nat.lt_of_lt_of_le ltOdd ext5.1) ltNotSgn
                  (spec₁ := fun _ => (ν % 2 == 1)) (spec₂ := fun w => !(w sgnIdx))
                  (fun w => by rw [ext5.2 w wOdd ltOdd, corOdd]) corNotSgn with
                | ⟨cb6, wFlip, ext6, ltFlip, corFlip⟩ =>
                  let e36 := ext4.trans (ext5.trans ext6)
                  let e16 := ext2.trans (ext3.trans e36)
                  have hcwNeg6 : ∀ b, cwNeg b < cb6.numWires := fun b => Nat.lt_of_lt_of_le (hcwNeg b) e36.1
                  have hcw1_6 : ∀ b, cw1 b < cb6.numWires := fun b => Nat.lt_of_lt_of_le (hcw1 b) e16.1
                  match cb6.mkMuxVec W wFlip ltFlip
                    (sc := fun w => (ν % 2 == 1) && !(w sgnIdx)) corFlip
                    cwNeg cw1 hcwNeg6 hcw1_6
                    (sa := fun w => intToTwosNat W (-1) * natVal (fun b => cb2.eval w (cw1 b) (hcw2 b)))
                    (sb := fun w => natVal (fun b => cb1.eval w (cw1 b) (hcw1 b)))
                    (fun w => by
                      have h : (fun b => cb6.eval w (cwNeg b) (hcwNeg6 b)) = fun b => cb3.eval w (cwNeg b) (hcwNeg b) := by
                        funext b; exact e36.2 w (cwNeg b) (hcwNeg b)
                      rw [h, corNeg w])
                    (fun w => by
                      have h : (fun b => cb6.eval w (cw1 b) (hcw1_6 b)) = fun b => cb1.eval w (cw1 b) (hcw1 b) := by
                        funext b; exact e16.2 w (cw1 b) (hcw1 b)
                      rw [h, Nat.mod_eq_of_lt (natVal_lt _)]) with
                  | ⟨cb7, cwSgn, ext7, hcwSgn, corSgnVec⟩ =>
                    let e17 := e16.trans ext7
                    have haw7 : ∀ e, aw1 e < cb7.numWires := fun e => Nat.lt_of_lt_of_le (haw1 e) e17.1
                    have hcorC_sgn : ∀ w, validSelSpec X w = true →
                        natVal (fun b => cb7.eval w (cwSgn b) (hcwSgn b)) =
                          intToTwosNat W (mon.coeff * prefSign (k + 1) hk w *
                            ∏ e : Fin X.m, ((X.pairs e).normSq : ℤ) ^ (prefExp k (by omega) w e / 2)) := by
                      intro w hv
                      rw [corSgnVec w]
                      have hps : prefSign (k + 1) hk w =
                          prefSign k (by omega) w * (if sgnBit X w iv then (1 : ℤ) else -1) ^ ν := by
                        unfold prefSign; rw [Fin.prod_univ_castSucc]; rfl
                      have hev2 : natVal (fun b => cb2.eval w (cw1 b) (hcw2 b)) =
                          intToTwosNat W (prefCoeff k (by omega) w) := by
                        have h : (fun b => cb2.eval w (cw1 b) (hcw2 b)) = fun b => cb1.eval w (cw1 b) (hcw1 b) := by
                          funext b; exact ext2.2 w (cw1 b) (hcw1 b)
                        have hc1 := hcorC1 w hv hcw1; dsimp only at hc1
                        rw [h, hc1]
                      have hc1 := hcorC1 w hv hcw1; dsimp only at hc1
                      rw [hev2, hc1, hps]
                      have hpow : (if sgnBit X w iv then (1 : ℤ) else -1) ^ ν =
                          if ((ν % 2 == 1) && !(w sgnIdx)) then -1 else 1 := by
                        have hs : sgnBit X w iv = w sgnIdx := rfl
                        rw [hs]
                        cases w sgnIdx
                        · rcases Nat.mod_two_eq_zero_or_one ν with h0 | h1
                          · have heven : Even ν := Nat.even_iff.mpr h0
                            simp [h0, heven.neg_one_pow]
                          · have hodd : Odd ν := Nat.odd_iff.mpr h1
                            simp [h1, hodd.neg_one_pow]
                        · simp
                      rw [hpow]
                      cases ((ν % 2 == 1) && !(w sgnIdx))
                      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one,
                          Nat.mod_eq_of_lt (intToTwosNat_lt W _)]; rfl
                      · simp only [↓reduceIte, intToTwosNat_neg]
                        congr 1; unfold prefCoeff; ring
                    match applyVarFn k hk cb7 cwSgn aw1 hcwSgn haw7 hcorC_sgn
                      (fun w hv e => by
                        have ha1 := hcorA1 w hv e (haw1 e); dsimp only at ha1
                        rw [e17.2 w (aw1 e) (haw1 e), ha1])
                      X.m le_rfl with
                    | ⟨(cb8, cwF, awF), ext8, hcwF, hawF, hcorCF, hcorAF⟩ =>
                      ⟨(cb8, cwF, awF), ext1.trans (e17.trans ext8), hcwF, hawF,
                       fun w hv hc_ => by
                         have hcf := hcorCF w hv hc_; dsimp only at hcf
                         rw [hcf]
                         congr 1; unfold prefCoeff; congr 1
                         apply Finset.prod_congr rfl; intro e _; simp [e.2],
                       fun w hv e ha_ => by
                         have haf := hcorAF w hv e ha_; dsimp only at haf
                         rw [haf]; simp [e.2]⟩
  match loopVars X.n le_rfl with
  | ⟨(cb1, cw1, aw1), ext1, hcw1, haw1, hcorC1, hcorA1⟩ =>
    have hcorA_mon : ∀ w, validSelSpec X w = true → ∀ e, cb1.eval w (aw1 e) (haw1 e) = monAlphaW X hm mon w e :=
      fun w hv e => by
        have ha1 := hcorA1 w hv e (haw1 e); dsimp only at ha1
        rw [ha1]; rfl
    match buildRadicand X hm W cb1 mon aw1 haw1 hcorA_mon with
    | ⟨(cb2, rw2), ext2, hrw2, hcorR2⟩ =>
      { cb' := cb2
        coeffWires := cw1
        alphaWires := aw1
        radWires := rw2
        ext := ext1.trans ext2
        coeffLt := fun b => Nat.lt_of_lt_of_le (hcw1 b) ext2.1
        alphaLt := fun e => Nat.lt_of_lt_of_le (haw1 e) ext2.1
        radLt := hrw2
        coeffCor := fun w hv => by
          have hcw2 : ∀ b, cw1 b < cb2.numWires := fun b => Nat.lt_of_lt_of_le (hcw1 b) ext2.1
          have h : (fun b => cb2.eval w (cw1 b) (hcw2 b)) = fun b => cb1.eval w (cw1 b) (hcw1 b) := by
            funext b; exact ext2.2 w (cw1 b) (hcw1 b)
          have hc1 := hcorC1 w hv hcw1; dsimp only at hc1
          rw [h, hc1]; rfl
        alphaCor := fun w hv e => by rw [ext2.2 w (aw1 e) (haw1 e), hcorA_mon w hv e]
        radCor := fun w hv => by have hr2 := hcorR2 w hv hrw2; dsimp only at hr2; exact hr2 }

/-! ### Exact-Zero Circuit Compilation for a Polynomial `f ∈ collectAllPolys X.formula` -/

/-- Bounds from `f ∈ collectAllPolys X.formula` relative to `uniformBitWidth X`. -/
lemma poly_bounds_of_mem (X : PLLETRInstance) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula) :
    let W := uniformBitWidth X
    f.length * polyCoeffBound X f * (maxNormSqProd X + 1) +
      (maxNormSqProd X + 1) * (maxNormSqProd X + 1) + 4 < 2 ^ (W - 1) := by
  have htop := two_pow_uniformBitWidth_sub_one_gt X
  dsimp only at htop ⊢
  have hC : polyCoeffBound X f ≤ (collectAllPolys X.formula).foldr (fun g acc => max (polyCoeffBound X g) acc) 1 := by
    suffices ∀ (l : List (SparsePoly X.n)), f ∈ l → polyCoeffBound X f ≤ l.foldr (fun g acc => max (polyCoeffBound X g) acc) 1 from
      this (collectAllPolys X.formula) hf
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [List.mem_cons] at hl
      simp only [List.foldr_cons]
      rcases hl with rfl | hl'
      · exact le_max_left _ _
      · exact le_trans (ih hl') (le_max_right _ _)
  have hL : f.length ≤ (collectAllPolys X.formula).foldr (fun g acc => max g.length acc) 1 := by
    suffices ∀ (l : List (SparsePoly X.n)), f ∈ l → f.length ≤ l.foldr (fun g acc => max g.length acc) 1 from
      this (collectAllPolys X.formula) hf
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [List.mem_cons] at hl
      simp only [List.foldr_cons]
      rcases hl with rfl | hl'
      · exact le_max_left _ _
      · exact le_trans (ih hl') (le_max_right _ _)
  have hmul : f.length * polyCoeffBound X f * (maxNormSqProd X + 1) ≤
      (collectAllPolys X.formula).foldr (fun g acc => max g.length acc) 1 *
      (collectAllPolys X.formula).foldr (fun g acc => max (polyCoeffBound X g) acc) 1 *
      (maxNormSqProd X + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hC)
  omega

/-- Compiled wire bundle for every monomial in a polynomial `f`. -/
structure PolyTermsResult (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n) where
  cb' : CircuitBuilder (witnessLen X)
  coeffW : Fin f.length → Fin W → ℕ
  alphaW : Fin f.length → Fin X.m → ℕ
  radW : Fin f.length → Fin W → ℕ
  ext : cb.Extends cb'
  coeffLt : ∀ t b, coeffW t b < cb'.numWires
  alphaLt : ∀ t e, alphaW t e < cb'.numWires
  radLt : ∀ t b, radW t b < cb'.numWires
  coeffCor : ∀ w, validSelSpec X w = true → ∀ t,
    natVal (fun b => cb'.eval w (coeffW t b) (coeffLt t b)) =
      intToTwosNat W (monCoeffW X hm (f[t.1]'t.2) w)
  alphaCor : ∀ w, validSelSpec X w = true → ∀ t e,
    cb'.eval w (alphaW t e) (alphaLt t e) = monAlphaW X hm (f[t.1]'t.2) w e
  radCor : ∀ w, validSelSpec X w = true → ∀ t,
    natVal (fun b => cb'.eval w (radW t b) (radLt t b)) =
      monRadW X hm (f[t.1]'t.2) w % 2 ^ W

/-- Compile all monomials of `f` into one common `CircuitBuilder`. -/
def buildPolyTerms (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n) :
    PolyTermsResult X hm W cb f :=
  let rec go : (k : ℕ) → (hk : k ≤ f.length) →
      { r : CircuitBuilder (witnessLen X) × (Fin k → Fin W → ℕ) × (Fin k → Fin X.m → ℕ) × (Fin k → Fin W → ℕ) //
        cb.Extends r.1 ∧
        (∀ t b, r.2.1 t b < r.1.numWires) ∧
        (∀ t e, r.2.2.1 t e < r.1.numWires) ∧
        (∀ t b, r.2.2.2 t b < r.1.numWires) ∧
        (∀ w, validSelSpec X w = true → ∀ t (hc : ∀ b, r.2.1 t b < r.1.numWires),
          natVal (fun b => r.1.eval w (r.2.1 t b) (hc b)) =
            intToTwosNat W (monCoeffW X hm (f[t.1]'(by omega)) w)) ∧
        (∀ w, validSelSpec X w = true → ∀ t e (ha : r.2.2.1 t e < r.1.numWires),
          r.1.eval w (r.2.2.1 t e) ha = monAlphaW X hm (f[t.1]'(by omega)) w e) ∧
        (∀ w, validSelSpec X w = true → ∀ t (hr : ∀ b, r.2.2.2 t b < r.1.numWires),
          natVal (fun b => r.1.eval w (r.2.2.2 t b) (hr b)) =
            monRadW X hm (f[t.1]'(by omega)) w % 2 ^ W) }
    | 0, _ =>
      ⟨(cb, Fin.elim0, Fin.elim0, Fin.elim0), Extends.refl cb,
       fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
       fun _ _ t => t.elim0, fun _ _ t => t.elim0, fun _ _ t => t.elim0⟩
    | k + 1, hk =>
      match go k (by omega) with
      | ⟨(cb1, cw1, aw1, rw1), ext1, ltc1, lta1, ltr1, corC1, corA1, corR1⟩ =>
        let mon := f[k]'hk
        match buildMonomial X hm W cb1 mon with
        | ⟨cb2, cwM, awM, rwM, ext2, ltcM, ltaM, ltrM, corCM, corAM, corRM⟩ =>
          let cwN : Fin (k + 1) → Fin W → ℕ := fun t => if h : t.1 < k then cw1 ⟨t.1, h⟩ else cwM
          let awN : Fin (k + 1) → Fin X.m → ℕ := fun t => if h : t.1 < k then aw1 ⟨t.1, h⟩ else awM
          let rwN : Fin (k + 1) → Fin W → ℕ := fun t => if h : t.1 < k then rw1 ⟨t.1, h⟩ else rwM
          ⟨(cb2, cwN, awN, rwN), ext1.trans ext2,
           fun t b => by
             dsimp only [cwN]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (ltc1 ⟨t.1, h⟩ b) ext2.1
             · exact ltcM b,
           fun t e => by
             dsimp only [awN]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (lta1 ⟨t.1, h⟩ e) ext2.1
             · exact ltaM e,
           fun t b => by
             dsimp only [rwN]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (ltr1 ⟨t.1, h⟩ b) ext2.1
             · exact ltrM b,
           fun w hv t hc => by
             dsimp only [cwN] at hc ⊢; split_ifs with h
             · have hc' : ∀ b, cw1 ⟨t.1, h⟩ b < cb2.numWires := fun b => by
                 have := hc b; simp only [h, ↓reduceDIte] at this; exact this
               have hev : (fun b => cb2.eval w (cw1 ⟨t.1, h⟩ b) (hc' b)) =
                   fun b => cb1.eval w (cw1 ⟨t.1, h⟩ b) (ltc1 ⟨t.1, h⟩ b) := by
                 funext b; exact ext2.2 w (cw1 ⟨t.1, h⟩ b) (ltc1 ⟨t.1, h⟩ b)
               have h1 := corC1 w hv ⟨t.1, h⟩ (ltc1 ⟨t.1, h⟩); dsimp only at h1
               exact (congrArg natVal hev).trans h1
             · have heq : t.1 = k := by omega
               simp only [heq, mon] at *
               exact corCM w hv,
           fun w hv t e ha => by
             dsimp only [awN] at ha ⊢; split_ifs with h
             · have h1 := corA1 w hv ⟨t.1, h⟩ e (lta1 ⟨t.1, h⟩ e); dsimp only at h1
               rw [ext2.2 w (aw1 ⟨t.1, h⟩ e) (lta1 ⟨t.1, h⟩ e), h1]
             · have heq : t.1 = k := by omega
               simp only [heq, mon] at *
               exact corAM w hv e,
           fun w hv t hr => by
             dsimp only [rwN] at hr ⊢; split_ifs with h
             · have hr' : ∀ b, rw1 ⟨t.1, h⟩ b < cb2.numWires := fun b => by
                 have := hr b; simp only [h, ↓reduceDIte] at this; exact this
               have hev : (fun b => cb2.eval w (rw1 ⟨t.1, h⟩ b) (hr' b)) =
                   fun b => cb1.eval w (rw1 ⟨t.1, h⟩ b) (ltr1 ⟨t.1, h⟩ b) := by
                 funext b; exact ext2.2 w (rw1 ⟨t.1, h⟩ b) (ltr1 ⟨t.1, h⟩ b)
               have h1 := corR1 w hv ⟨t.1, h⟩ (ltr1 ⟨t.1, h⟩); dsimp only at h1
               exact (congrArg natVal hev).trans h1
             · have heq : t.1 = k := by omega
               simp only [heq, mon] at *
               exact corRM w hv⟩
  match go f.length le_rfl with
  | ⟨(cbF, cwF, awF, rwF), extF, ltcF, ltaF, ltrF, corCF, corAF, corRF⟩ =>
    { cb' := cbF, coeffW := cwF, alphaW := awF, radW := rwF, ext := extF,
      coeffLt := ltcF, alphaLt := ltaF, radLt := ltrF,
      coeffCor := fun w hv t => by have h := corCF w hv t (ltcF t); dsimp only at h; exact h,
      alphaCor := fun w hv t e => by have h := corAF w hv t e (ltaF t e); dsimp only at h; exact h,
      radCor := fun w hv t => by have h := corRF w hv t (ltrF t); dsimp only at h; exact h }

/-- Integer group sum for index `s` in `exactZeroTest`, matching the rational foldl in `ExactZero.lean`. -/
def groupSumInt (X : PLLETRInstance) (hm : 1 ≤ X.m) (f : SparsePoly X.n)
    (w : Fin (witnessLen X) → Bool) (s : Fin f.length) : ℤ :=
  ∑ t : Fin f.length,
    let dt := monRadW X hm (f[t.1]'t.2) w
    let ds := monRadW X hm (f[s.1]'s.2) w
    if sameSquareClass dt ds then monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (dt * ds) : ℤ) else 0

lemma groupSumInt_eq_zero_iff_exactZeroTest (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (f : SparsePoly X.n) (w : Fin (witnessLen X) → Bool) :
    (∀ s : Fin f.length, groupSumInt X hm f w s = 0) ↔
      polyExactZero X (decodeK X hm w) (sgnBit X w) f = true := by
  unfold polyExactZero exactZeroTest
  rw [List.all_eq_true]
  have hfold : ∀ (l : List (SparseMonomial X.n)) (ds : ℕ),
      (((l.map fun mon => ((monCoeff X (decodeK X hm w) (sgnBit X w) mon : ℚ),
          monRadicand X (decodeK X hm w) mon)).filter fun (_, dt) => sameSquareClass dt ds).foldl
        (fun acc (ct, dt) => acc + ct * (Nat.sqrt (dt * ds) : ℚ)) 0) =
      ((∑ t : Fin l.length,
        let dt := monRadW X hm (l[t.1]'t.2) w
        if sameSquareClass dt ds then monCoeffW X hm (l[t.1]'t.2) w * (Nat.sqrt (dt * ds) : ℤ) else 0 : ℤ) : ℚ) := by
    intro l ds
    rw [foldl_add_eq_sum, zero_add]
    induction l with
    | nil => simp
    | cons a tail ih =>
      simp only [List.map_cons, List.filter_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      cases hsc : sameSquareClass (monRadicand X (decodeK X hm w) a) ds
      · simp only [monRadW, hsc, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
      · simp only [monRadW, monCoeffW, hsc, ↓reduceIte, List.map_cons, List.sum_cons, ih,
          Int.cast_add, Int.cast_mul, Int.cast_natCast]
  constructor
  · intro hall x hx
    rcases List.mem_map.mp hx with ⟨mon, hmon, rfl⟩
    rcases List.mem_iff_getElem.mp hmon with ⟨idx, hidx, rfl⟩
    simp only [beq_iff_eq]
    rw [hfold f (monRadicand X (decodeK X hm w) (f[idx]'hidx))]
    have h0 := hall ⟨idx, hidx⟩
    unfold groupSumInt at h0
    exact_mod_cast h0
  · intro hall s
    have hmem : ((monCoeff X (decodeK X hm w) (sgnBit X w) (f[s.1]'s.2) : ℚ),
        monRadicand X (decodeK X hm w) (f[s.1]'s.2)) ∈
        f.map (fun mon => ((monCoeff X (decodeK X hm w) (sgnBit X w) mon : ℚ),
          monRadicand X (decodeK X hm w) mon)) :=
      List.mem_map.mpr ⟨f[s.1]'s.2, List.getElem_mem s.2, rfl⟩
    have hq := hall _ hmem
    simp only [beq_iff_eq] at hq
    rw [hfold f _] at hq
    unfold groupSumInt
    exact_mod_cast hq

lemma groupSumInt_natAbs_lt (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (f : SparsePoly X.n) (hf : f ∈ collectAllPolys X.formula)
    (w : Fin (witnessLen X) → Bool) (s : Fin f.length) :
    (groupSumInt X hm f w s).natAbs < 2 ^ (uniformBitWidth X - 1) := by
  have hb := poly_bounds_of_mem X f hf
  dsimp only at hb
  unfold groupSumInt
  have hterm : ∀ t : Fin f.length,
      (if sameSquareClass (monRadW X hm (f[t.1]'t.2) w) (monRadW X hm (f[s.1]'s.2) w) then
        monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) : ℤ)
       else 0).natAbs ≤ polyCoeffBound X f * (maxNormSqProd X + 1) := by
    intro t
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hc : (monCoeffW X hm (f[t.1]'t.2) w).natAbs ≤ polyCoeffBound X f :=
        monCoeff_natAbs_le X (decodeK X hm w) (sgnBit X w) f _ (List.getElem_mem t.2)
      have hdt : monRadW X hm (f[t.1]'t.2) w ≤ maxNormSqProd X :=
        monRadicand_le_maxNormSqProd X _ _
      have hds : monRadW X hm (f[s.1]'s.2) w ≤ maxNormSqProd X :=
        monRadicand_le_maxNormSqProd X _ _
      have hsq : Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) ≤ maxNormSqProd X + 1 := by
        calc Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w)
            ≤ Nat.sqrt ((maxNormSqProd X + 1) * (maxNormSqProd X + 1)) :=
                Nat.sqrt_le_sqrt (by nlinarith)
          _ = maxNormSqProd X + 1 := Nat.sqrt_eq _
      exact Nat.mul_le_mul hc hsq
    · simp
  have hsum : (∑ t : Fin f.length,
      if sameSquareClass (monRadW X hm (f[t.1]'t.2) w) (monRadW X hm (f[s.1]'s.2) w) then
        monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) : ℤ)
      else 0).natAbs ≤
      ∑ t : Fin f.length,
        (if sameSquareClass (monRadW X hm (f[t.1]'t.2) w) (monRadW X hm (f[s.1]'s.2) w) then
          monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) : ℤ)
         else 0).natAbs := by
    have habs : |∑ t : Fin f.length,
        (if sameSquareClass (monRadW X hm (f[t.1]'t.2) w) (monRadW X hm (f[s.1]'s.2) w) then
          monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) : ℤ)
         else 0)| ≤
        ∑ t : Fin f.length,
        |if sameSquareClass (monRadW X hm (f[t.1]'t.2) w) (monRadW X hm (f[s.1]'s.2) w) then
          monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) : ℤ)
         else 0| := Finset.abs_sum_le_sum_abs _ _
    have hnat : ∀ z : ℤ, (z.natAbs : ℤ) = |z| := fun z => Int.natCast_natAbs z
    zify
    simpa only [hnat] using habs
  have hle : ∑ t : Fin f.length,
      (if sameSquareClass (monRadW X hm (f[t.1]'t.2) w) (monRadW X hm (f[s.1]'s.2) w) then
        monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w * monRadW X hm (f[s.1]'s.2) w) : ℤ)
       else 0).natAbs ≤ f.length * (polyCoeffBound X f * (maxNormSqProd X + 1)) := by
    calc _ ≤ ∑ _t : Fin f.length, polyCoeffBound X f * (maxNormSqProd X + 1) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = f.length * (polyCoeffBound X f * (maxNormSqProd X + 1)) := by simp
  have hmul_eq : f.length * (polyCoeffBound X f * (maxNormSqProd X + 1)) =
      f.length * polyCoeffBound X f * (maxNormSqProd X + 1) := by ring
  dsimp only
  omega

/-- Compile `exactZeroTest` for a polynomial `f ∈ collectAllPolys X.formula` from its compiled terms. -/
def buildExactZero (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f) :
    { r : CircuitBuilder (witnessLen X) × ℕ //
      pt.cb'.Extends r.1 ∧ r.2 < r.1.numWires ∧
      (∀ w, validSelSpec X w = true → ∀ (hr : r.2 < r.1.numWires),
        r.1.eval w r.2 hr = polyExactZero X (decodeK X hm w) (sgnBit X w) f) } :=
  let W := uniformBitWidth X
  have hW4 : 4 ≤ W := uniformBitWidth_ge_four X
  have hb := poly_bounds_of_mem X f hf
  -- For a fixed `s : Fin f.length`, accumulate `groupSumInt` over `t ∈ Fin k`.
  let rec accGroup (s : Fin f.length) : (k : ℕ) → (hk : k ≤ f.length) →
      (c : CircuitBuilder (witnessLen X)) → pt.cb'.Extends c →
      { r : CircuitBuilder (witnessLen X) × (Fin W → ℕ) //
        c.Extends r.1 ∧ (∀ b, r.2 b < r.1.numWires) ∧
        (∀ w, validSelSpec X w = true → ∀ (hr : ∀ b, r.2 b < r.1.numWires),
          natVal (fun b => r.1.eval w (r.2 b) (hr b)) =
            intToTwosNat W (∑ t : Fin k,
              let dt := monRadW X hm (f[t.1]'(by omega)) w
              let ds := monRadW X hm (f[s.1]'s.2) w
              if sameSquareClass dt ds then
                monCoeffW X hm (f[t.1]'(by omega)) w * (Nat.sqrt (dt * ds) : ℤ)
              else 0)) }
    | 0, _, c, _ =>
      match c.mkConstVec W 0 with
      | ⟨cb1, w0, ext1, lt0, cor0⟩ =>
        ⟨(cb1, w0), ext1, lt0, fun w _ _ => by rw [cor0]; simp [intToTwosNat]⟩
    | k + 1, hk, c, hext =>
      match accGroup s k (by omega) c hext with
      | ⟨(cb1, wSum), ext1, ltSum, corSum⟩ =>
        let e1 := hext.trans ext1
        let tv : Fin f.length := ⟨k, hk⟩
        have hrt1 : ∀ b, pt.radW tv b < cb1.numWires := fun b => Nat.lt_of_lt_of_le (pt.radLt tv b) e1.1
        have hrs1 : ∀ b, pt.radW s b < cb1.numWires := fun b => Nat.lt_of_lt_of_le (pt.radLt s b) e1.1
        -- `prodTS = rad_t * rad_s`
        match cb1.mkMulVec W (pt.radW tv) (pt.radW s) hrt1 hrs1
          (sa := fun w => natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)))
          (sb := fun w => natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b)))
          (fun w => by
            have h : (fun b => cb1.eval w (pt.radW tv b) (hrt1 b)) = fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b) := by
              funext b; exact e1.2 w (pt.radW tv b) (pt.radLt tv b)
            rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
          (fun w => by
            have h : (fun b => cb1.eval w (pt.radW s b) (hrs1 b)) = fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b) := by
              funext b; exact e1.2 w (pt.radW s b) (pt.radLt s b)
            rw [h, Nat.mod_eq_of_lt (natVal_lt _)]) with
        | ⟨cb2, wProd, ext2, ltProd, corProd⟩ =>
          -- `rootTS = Nat.sqrt (prodTS % 2^W)`
          match cb2.mkSqrtVec W wProd ltProd
            (sa := fun w => (natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
              natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W)
            (fun w => by rw [corProd w, Nat.mod_mod])
            (fun _ => Nat.mod_lt _ (by positivity)) with
          | ⟨cb3, wRoot, ext3, ltRoot, corRoot⟩ =>
            -- `sqTS = rootTS * rootTS`
            match cb3.mkMulVec W wRoot wRoot ltRoot ltRoot
              (sa := fun w => Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
              (sb := fun w => Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
              corRoot corRoot with
            | ⟨cb4, wSq, ext4, ltSq, corSq⟩ =>
              let e24 := ext3.trans ext4
              have hProd4 : ∀ b, wProd b < cb4.numWires := fun b => Nat.lt_of_lt_of_le (ltProd b) e24.1
              -- `sameTS = (sqTS == prodTS)`
              match cb4.mkEqVec W wSq wProd ltSq hProd4
                (sa := fun w => Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                  natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W) *
                  Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                  natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
                (sb := fun w => natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                  natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b)))
                corSq
                (fun w => by
                  have h : (fun b => cb4.eval w (wProd b) (hProd4 b)) = fun b => cb2.eval w (wProd b) (ltProd b) := by
                    funext b; exact e24.2 w (wProd b) (ltProd b)
                  rw [h, corProd w]) with
              | ⟨cb5, wSame, ext5, ltSame, corSame⟩ =>
                -- `termTS = coeff_t * rootTS`
                let e15 := ext2.trans (ext3.trans (ext4.trans ext5))
                let e05 := e1.trans e15
                let e35 := ext4.trans ext5
                have hct5 : ∀ b, pt.coeffW tv b < cb5.numWires := fun b => Nat.lt_of_lt_of_le (pt.coeffLt tv b) e05.1
                have hRoot5 : ∀ b, wRoot b < cb5.numWires := fun b => Nat.lt_of_lt_of_le (ltRoot b) e35.1
                match cb5.mkMulVec W (pt.coeffW tv) wRoot hct5 hRoot5
                  (sa := fun w => natVal (fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b)))
                  (sb := fun w => Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                    natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
                  (fun w => by
                    have h : (fun b => cb5.eval w (pt.coeffW tv b) (hct5 b)) = fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b) := by
                      funext b; exact e05.2 w (pt.coeffW tv b) (pt.coeffLt tv b)
                    rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
                  (fun w => by
                    have h : (fun b => cb5.eval w (wRoot b) (hRoot5 b)) = fun b => cb3.eval w (wRoot b) (ltRoot b) := by
                      funext b; exact e35.2 w (wRoot b) (ltRoot b)
                    rw [h, corRoot w]) with
                | ⟨cb6, wTerm, ext6, ltTerm, corTerm⟩ =>
                  let e16 := e15.trans ext6
                  have hSum6 : ∀ b, wSum b < cb6.numWires := fun b => Nat.lt_of_lt_of_le (ltSum b) e16.1
                  match cb6.mkAddVec W wSum wTerm hSum6 ltTerm
                    (sa := fun w => natVal (fun b => cb1.eval w (wSum b) (ltSum b)))
                    (sb := fun w => natVal (fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b)) *
                      Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                        natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
                    (fun w => by
                      have h : (fun b => cb6.eval w (wSum b) (hSum6 b)) = fun b => cb1.eval w (wSum b) (ltSum b) := by
                        funext b; exact e16.2 w (wSum b) (ltSum b)
                      rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
                    corTerm with
                  | ⟨cb7, wAdd, ext7, ltAdd, corAdd⟩ =>
                    let e57 := ext6.trans ext7
                    let e17 := e16.trans ext7
                    have hSum7 : ∀ b, wSum b < cb7.numWires := fun b => Nat.lt_of_lt_of_le (ltSum b) e17.1
                    match cb7.mkMuxVec W wSame (Nat.lt_of_lt_of_le ltSame e57.1)
                      (sc := fun w => decide (
                        (Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                          natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W) *
                         Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                          natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W)) % 2 ^ W =
                        (natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                          natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
                      (fun w => by rw [e57.2 w wSame ltSame, corSame w])
                      wAdd wSum ltAdd hSum7
                      (sa := fun w => natVal (fun b => cb1.eval w (wSum b) (ltSum b)) +
                        natVal (fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b)) *
                          Nat.sqrt ((natVal (fun b => pt.cb'.eval w (pt.radW tv b) (pt.radLt tv b)) *
                            natVal (fun b => pt.cb'.eval w (pt.radW s b) (pt.radLt s b))) % 2 ^ W))
                      (sb := fun w => natVal (fun b => cb1.eval w (wSum b) (ltSum b)))
                      corAdd
                      (fun w => by
                        have h : (fun b => cb7.eval w (wSum b) (hSum7 b)) = fun b => cb1.eval w (wSum b) (ltSum b) := by
                          funext b; exact e17.2 w (wSum b) (ltSum b)
                        rw [h, Nat.mod_eq_of_lt (natVal_lt _)]) with
                    | ⟨cb8, wNext, ext8, ltNext, corNext⟩ =>
                      ⟨(cb8, wNext), ext1.trans (e17.trans ext8), ltNext, fun w hv _ => by
                        rw [corNext w]
                        have hdt_le : monRadW X hm (f[tv.1]'tv.2) w ≤ maxNormSqProd X :=
                          monRadicand_le_maxNormSqProd X _ _
                        have hds_le : monRadW X hm (f[s.1]'s.2) w ≤ maxNormSqProd X :=
                          monRadicand_le_maxNormSqProd X _ _
                        have h2pow : 2 ^ (W - 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
                        have hsq_ge : maxNormSqProd X ≤ (maxNormSqProd X + 1) * (maxNormSqProd X + 1) := by nlinarith
                        have hdt_lt : monRadW X hm (f[tv.1]'tv.2) w < 2 ^ W := by
                          dsimp only [W] at h2pow hb ⊢; omega
                        have hds_lt : monRadW X hm (f[s.1]'s.2) w < 2 ^ W := by
                          dsimp only [W] at h2pow hb ⊢; omega
                        have hprod_lt : monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w < 2 ^ W := by
                          have hle : monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w ≤
                              (maxNormSqProd X + 1) * (maxNormSqProd X + 1) := by nlinarith
                          dsimp only [W] at h2pow hb ⊢; omega
                        have hrt := pt.radCor w hv tv
                        have hrs := pt.radCor w hv s
                        rw [Nat.mod_eq_of_lt hdt_lt] at hrt
                        rw [Nat.mod_eq_of_lt hds_lt] at hrs
                        have hct := pt.coeffCor w hv tv
                        have hsum1 := corSum w hv ltSum; dsimp only at hsum1
                        rw [hrt, hrs, hct, hsum1, Nat.mod_eq_of_lt hprod_lt]
                        have hsq_lt : Nat.sqrt (monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w) *
                            Nat.sqrt (monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w) < 2 ^ W :=
                          lt_of_le_of_lt (Nat.sqrt_le _) hprod_lt
                        rw [Nat.mod_eq_of_lt hsq_lt, Fin.sum_univ_castSucc]
                        have hsame_eq : decide (Nat.sqrt (monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w) *
                            Nat.sqrt (monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w) =
                            monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w) =
                            sameSquareClass (monRadW X hm (f[tv.1]'tv.2) w) (monRadW X hm (f[s.1]'s.2) w) := by
                          unfold sameSquareClass
                          rw [sq]
                          cases h : ((monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w).sqrt *
                              (monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w).sqrt ==
                              monRadW X hm (f[tv.1]'tv.2) w * monRadW X hm (f[s.1]'s.2) w) <;>
                            simp_all
                        rw [hsame_eq]
                        have hlast_eq : (⟨(Fin.last k).1, by omega⟩ : Fin f.length) = tv := rfl
                        cases hsc : sameSquareClass (monRadW X hm (f[tv.1]'tv.2) w) (monRadW X hm (f[s.1]'s.2) w)
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          have hsc' : sameSquareClass (monRadW X hm (f[(Fin.last k).1]'(by omega)) w) (monRadW X hm (f[s.1]'s.2) w) = false := hsc
                          simp only [hsc', Bool.false_eq_true, ↓reduceIte, add_zero]
                          rw [Nat.mod_eq_of_lt (intToTwosNat_lt W _)]; rfl
                        · simp only [↓reduceIte]
                          have hsc' : sameSquareClass (monRadW X hm (f[(Fin.last k).1]'(by omega)) w) (monRadW X hm (f[s.1]'s.2) w) = true := hsc
                          simp only [hsc', ↓reduceIte]
                          rw [Nat.add_mod, intToTwosNat_mul_nat, Nat.mod_eq_of_lt (intToTwosNat_lt W _)]
                          change (intToTwosNat W _ + intToTwosNat W _) % 2 ^ W = intToTwosNat W _
                          rw [intToTwosNat_add]
                          rfl⟩
  let accGroupFn := accGroup
  -- Outer loop over `s ∈ Fin k` (`k ≤ f.length`), checking `groupSumInt s == 0` for all `s`.
  let rec allGroups : (k : ℕ) → (hk : k ≤ f.length) →
      { r : CircuitBuilder (witnessLen X) × ℕ //
        pt.cb'.Extends r.1 ∧ r.2 < r.1.numWires ∧
        (∀ w, validSelSpec X w = true → ∀ (hr : r.2 < r.1.numWires),
          r.1.eval w r.2 hr = decide (∀ s : Fin k, groupSumInt X hm f w ⟨s.1, by omega⟩ = 0)) }
    | 0, _ =>
      match pt.cb'.mkConst true with
      | ⟨cb1, wt, ext1, ltt, cort⟩ =>
        ⟨(cb1, wt), ext1, ltt, fun w _ _ => by rw [cort]; simp⟩
    | k + 1, hk =>
      match allGroups k (by omega) with
      | ⟨(cb1, wPrev), ext1, ltPrev, corPrev⟩ =>
        let sv : Fin f.length := ⟨k, hk⟩
        match accGroupFn sv f.length le_rfl cb1 ext1 with
        | ⟨(cb2, wGS), ext2, ltGS, corGS⟩ =>
          match cb2.mkConstVec W 0 with
          | ⟨cb3, wZero, ext3, ltZero, corZero⟩ =>
            have hGS3 : ∀ b, wGS b < cb3.numWires := fun b => Nat.lt_of_lt_of_le (ltGS b) ext3.1
            match cb3.mkEqVec W wGS wZero hGS3 ltZero
              (sa := fun w => natVal (fun b => cb2.eval w (wGS b) (ltGS b)))
              (sb := fun _ => 0)
              (fun w => by
                have h : (fun b => cb3.eval w (wGS b) (hGS3 b)) = fun b => cb2.eval w (wGS b) (ltGS b) := by
                  funext b; exact ext3.2 w (wGS b) (ltGS b)
                rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
              corZero with
            | ⟨cb4, wEq0, ext4, ltEq0, corEq0⟩ =>
              let e14 := ext2.trans (ext3.trans ext4)
              match cb4.mkAnd wPrev wEq0 (Nat.lt_of_lt_of_le ltPrev e14.1) ltEq0
                (spec₁ := fun w => cb1.eval w wPrev ltPrev)
                (spec₂ := fun w => decide (natVal (fun b => cb2.eval w (wGS b) (ltGS b)) % 2 ^ W = 0 % 2 ^ W))
                (fun w => e14.2 w wPrev ltPrev) corEq0 with
              | ⟨cb5, wAll, ext5, ltAll, corAll⟩ =>
                ⟨(cb5, wAll), ext1.trans (e14.trans ext5), ltAll, fun w hv _ => by
                  rw [corAll w]
                  have hp := corPrev w hv ltPrev; dsimp only at hp
                  have hgs := corGS w hv ltGS; dsimp only at hgs
                  rw [hp, hgs, Nat.mod_eq_of_lt (intToTwosNat_lt W _), Nat.zero_mod]
                  have hbd := groupSumInt_natAbs_lt X hm f hf w sv
                  have hlo : -((2 : ℤ) ^ (W - 1)) ≤ groupSumInt X hm f w sv := by
                    have : (groupSumInt X hm f w sv).natAbs < 2 ^ (W - 1) := hbd
                    have hcast : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
                    omega
                  have hhi : groupSumInt X hm f w sv < (2 : ℤ) ^ (W - 1) := by
                    have : (groupSumInt X hm f w sv).natAbs < 2 ^ (W - 1) := hbd
                    have hcast : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
                    omega
                  have heq0 : intToTwosNat W (groupSumInt X hm f w sv) = 0 ↔ groupSumInt X hm f w sv = 0 :=
                    intToTwosNat_eq_zero_iff (by omega) _ hlo hhi
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  rw [show (∑ t : Fin f.length, if sameSquareClass (monRadW X hm (f[t.1]'t.2) w)
                        (monRadW X hm (f[sv.1]'sv.2) w) then
                        monCoeffW X hm (f[t.1]'t.2) w * (Nat.sqrt (monRadW X hm (f[t.1]'t.2) w *
                          monRadW X hm (f[sv.1]'sv.2) w) : ℤ) else 0) = groupSumInt X hm f w sv from rfl, heq0]
                  constructor
                  · rintro ⟨h1, h2⟩ s
                    by_cases hs : s.1 < k
                    · exact h1 ⟨s.1, hs⟩
                    · have heq : (⟨s.1, by omega⟩ : Fin f.length) = sv := by ext; dsimp [sv]; omega
                      rw [heq]; exact h2
                  · intro hall
                    exact ⟨fun s => hall ⟨s.1, by omega⟩, hall ⟨k, Nat.lt_succ_self k⟩⟩⟩
  match allGroups f.length le_rfl with
  | ⟨(cbF, wF), extF, ltF, corF⟩ =>
    ⟨(cbF, wF), extF, ltF, fun w hv hr => by
      have h := corF w hv hr; dsimp only at h
      rw [h]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      exact groupSumInt_eq_zero_iff_exactZeroTest X hm f w⟩

/-! ### Full Formula & Signed Weak Row Compilation (Theorem 4.2) -/

/-- A raw row term before bounding wire indices by the final `cb.numWires`. -/
structure RawRowTerm (m W : ℕ) where
  coeffW : Fin W → ℕ
  alphaW : Fin m → ℕ

/-- Evaluate a list of `RawRowTerm`s in a `CircuitBuilder` `cb`. -/
noncomputable def evalRawRow {numInputs m W : ℕ} (cb : CircuitBuilder numInputs)
    (vecs : Fin m → IntVec2) (w : Fin numInputs → Bool)
    (row : List (RawRowTerm m W))
    (hlt : ∀ t ∈ row, (∀ b, t.coeffW b < cb.numWires) ∧ (∀ e, t.alphaW e < cb.numWires)) : ℝ :=
  (row.attach.map fun ⟨t, ht⟩ =>
    let h : ℤ := twosComplement (fun b => cb.eval w (t.coeffW b) ((hlt t ht).1 b))
    let prod : ℝ := ∏ e : Fin m, if cb.eval w (t.alphaW e) ((hlt t ht).2 e) then (vecs e).len else 1
    (h : ℝ) * prod).sum

lemma evalRawRow_extends {numInputs m W : ℕ} {cb₁ cb₂ : CircuitBuilder numInputs}
    (hext : cb₁.Extends cb₂) (vecs : Fin m → IntVec2) (w : Fin numInputs → Bool)
    (row : List (RawRowTerm m W))
    (hlt₁ : ∀ t ∈ row, (∀ b, t.coeffW b < cb₁.numWires) ∧ (∀ e, t.alphaW e < cb₁.numWires))
    (hlt₂ : ∀ t ∈ row, (∀ b, t.coeffW b < cb₂.numWires) ∧ (∀ e, t.alphaW e < cb₂.numWires)) :
    evalRawRow cb₂ vecs w row hlt₂ = evalRawRow cb₁ vecs w row hlt₁ := by
  unfold evalRawRow
  congr 1
  apply List.map_congr_left
  rintro ⟨t, ht⟩ _
  have hc : (fun b => cb₂.eval w (t.coeffW b) ((hlt₂ t ht).1 b)) =
      fun b => cb₁.eval w (t.coeffW b) ((hlt₁ t ht).1 b) := by
    funext b; exact hext.2 w (t.coeffW b) ((hlt₁ t ht).1 b)
  have ha : ∀ e, cb₂.eval w (t.alphaW e) ((hlt₂ t ht).2 e) =
      cb₁.eval w (t.alphaW e) ((hlt₁ t ht).2 e) :=
    fun e => hext.2 w (t.alphaW e) ((hlt₁ t ht).2 e)
  dsimp only
  rw [hc]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [ha e]

lemma evalRawRow_append {n m W : ℕ} (cb : CircuitBuilder n) (vecs : Fin m → IntVec2)
    (w : Fin n → Bool) (r₁ r₂ : List (RawRowTerm m W))
    (hlt : ∀ t ∈ r₁ ++ r₂, (∀ b, t.coeffW b < cb.numWires) ∧ (∀ e, t.alphaW e < cb.numWires)) :
    evalRawRow cb vecs w (r₁ ++ r₂) hlt =
      evalRawRow cb vecs w r₁ (fun t ht => hlt t (List.mem_append_left _ ht)) +
      evalRawRow cb vecs w r₂ (fun t ht => hlt t (List.mem_append_right _ ht)) := by
  unfold evalRawRow
  rw [List.attach_append, List.map_append, List.sum_append]
  congr 1 <;> (rw [List.map_map]; rfl)

/-- Proposed truth value of `φ` when `eqZero` uses `polyExactZero` and `geZero` uses `geBit`
starting at offset `geOff`. -/
def proposedFormulaVal (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (w : Fin (witnessLen X) → Bool) :
    (φ : QFFormula X.n) → (geOff : ℕ) →
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length) → Bool
  | .atom (.eqZero f), _, _ => polyExactZero X (decodeK X hm w) (sgnBit X w) f
  | .atom (.geZero _), geOff, hge =>
    geBit X w ⟨geOff, by simp [collectGeAtoms] at hge; omega⟩
  | .const b, _, _ => b
  | .not ψ, geOff, hge => !(proposedFormulaVal X hm w ψ geOff hge)
  | .and ψ₁ ψ₂, geOff, hge =>
    proposedFormulaVal X hm w ψ₁ geOff (by simp [collectGeAtoms] at hge; omega) &&
    proposedFormulaVal X hm w ψ₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega)
  | .or ψ₁ ψ₂, geOff, hge =>
    proposedFormulaVal X hm w ψ₁ geOff (by simp [collectGeAtoms] at hge; omega) ||
    proposedFormulaVal X hm w ψ₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega)

/-- Zero-exclusion condition across all `geZero` atoms in `φ` starting at offset `geOff`. -/
def zeroExclVal (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (w : Fin (witnessLen X) → Bool) :
    (φ : QFFormula X.n) → (geOff : ℕ) →
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length) → Bool
  | .atom (.eqZero _), _, _ => true
  | .atom (.geZero f), geOff, hge =>
    let t := geBit X w ⟨geOff, by simp [collectGeAtoms] at hge; omega⟩
    let z := polyExactZero X (decodeK X hm w) (sgnBit X w) f
    !(t == false && z)
  | .const _, _, _ => true
  | .not ψ, geOff, hge => zeroExclVal X hm w ψ geOff hge
  | .and ψ₁ ψ₂, geOff, hge =>
    zeroExclVal X hm w ψ₁ geOff (by simp [collectGeAtoms] at hge; omega) &&
    zeroExclVal X hm w ψ₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega)
  | .or ψ₁ ψ₂, geOff, hge =>
    zeroExclVal X hm w ψ₁ geOff (by simp [collectGeAtoms] at hge; omega) &&
    zeroExclVal X hm w ψ₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega)

/-- Result of compiling a subformula `φ` at offset `geOff`. -/
structure FormulaResult (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X))
    (φ : QFFormula X.n) (geOff : ℕ)
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length) where
  cb' : CircuitBuilder (witnessLen X)
  valW : ℕ
  exclW : ℕ
  rows : List (List (RawRowTerm X.m (uniformBitWidth X)))
  ext : cb.Extends cb'
  valLt : valW < cb'.numWires
  exclLt : exclW < cb'.numWires
  rowsLt : ∀ row ∈ rows, ∀ t ∈ row,
    (∀ b, t.coeffW b < cb'.numWires) ∧ (∀ e, t.alphaW e < cb'.numWires)
  rowsNonempty : ∀ row ∈ rows, 1 ≤ row.length
  rowsLen : rows.length = (collectGeAtoms φ).length
  valCor : ∀ w, validSelSpec X w = true →
    cb'.eval w valW valLt = proposedFormulaVal X hm w φ geOff hge
  exclCor : ∀ w, validSelSpec X w = true →
    cb'.eval w exclW exclLt = zeroExclVal X hm w φ geOff hge
  rowsCor : ∀ w, validSelSpec X w = true → ∀ (j : Fin rows.length),
    let f := (collectGeAtoms φ)[j.1]'(rowsLen ▸ j.2)
    let t := geBit X w ⟨geOff + j.1, by omega⟩
    let x : Fin X.n → ℝ := fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len
    evalRawRow cb' X.pairs w (rows[j.1]'j.2) (rowsLt _ (List.getElem_mem j.2)) =
      (if t then (1 : ℝ) else -1) * f.eval x

set_option maxHeartbeats 800000 in
/-- Compile a single signed row `(2 t - 1) * f` from `PolyTermsResult` and a sign-bit wire `wT`. -/
def buildSignedRow (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f)
    (wT : ℕ) (ltT : wT < pt.cb'.numWires) {sT : (Fin (witnessLen X) → Bool) → Bool}
    (corT : ∀ w, pt.cb'.eval w wT ltT = sT w) :
    { r : CircuitBuilder (witnessLen X) × List (RawRowTerm X.m (uniformBitWidth X)) //
      pt.cb'.Extends r.1 ∧ 1 ≤ r.2.length ∧
      (∀ t ∈ r.2, (∀ b, t.coeffW b < r.1.numWires) ∧ (∀ e, t.alphaW e < r.1.numWires)) ∧
      (∀ w, validSelSpec X w = true →
        ∀ (hlt : ∀ t ∈ r.2, (∀ b, t.coeffW b < r.1.numWires) ∧ (∀ e, t.alphaW e < r.1.numWires)),
          evalRawRow r.1 X.pairs w r.2 hlt =
            (if sT w then (1 : ℝ) else -1) *
              f.eval (fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len)) } :=
  let W := uniformBitWidth X
  have hW4 : 4 ≤ W := uniformBitWidth_ge_four X
  have hb := poly_bounds_of_mem X f hf
  match hlen : f.length with
  | 0 =>
    -- Empty polynomial: emit a single zero term!
    match pt.cb'.mkConstVec W 0 with
    | ⟨cb1, w0, ext1, lt0, cor0⟩ =>
      match cb1.mkConst false with
      | ⟨cb2, wf, ext2, ltf, _⟩ =>
        let term : RawRowTerm X.m W := ⟨w0, fun _ => wf⟩
        ⟨(cb2, [term]), ext1.trans ext2, le_rfl,
         fun t ht => by
           simp only [List.mem_singleton] at ht; subst ht
           exact ⟨fun b => Nat.lt_of_lt_of_le (lt0 b) ext2.1, fun _ => ltf⟩,
         fun w _ hlt => by
           have hf_nil : f = [] := List.eq_nil_of_length_eq_zero hlen
           subst hf_nil
           unfold evalRawRow SparsePoly.eval
           simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.sum_cons,
             List.sum_nil, add_zero, mul_zero]
           have h0 : twosComplement (fun b => cb2.eval w (w0 b) ((hlt term (List.mem_cons_self ..)).1 b)) = 0 := by
             have hev : (fun b => cb2.eval w (w0 b) ((hlt term (List.mem_cons_self ..)).1 b)) =
                 fun b => (0 : ℕ).testBit b.1 := by
               funext b
               rw [ext2.2 w (w0 b) (lt0 b)]
               have hnv := cor0 w
               rw [Nat.zero_mod] at hnv
               have htb := natVal_testBit_eq (fun i => cb1.eval w (w0 i) (lt0 i)) b
               rw [hnv] at htb; exact htb.symm
             rw [hev]
             have := twosComplement_intToTwosNat (W := W) (by omega) 0
               (neg_nonpos.mpr (by positivity)) (by positivity)
             simpa [intToTwosNat] using this
           change (twosComplement (fun b => cb2.eval w (w0 b) ((hlt term (List.mem_cons_self ..)).1 b)) : ℝ) * _ = _
           rw [h0]; simp⟩
  | n + 1 =>
    -- Build negated/muxed coefficient wires for each `k < f.length`.
    let rec go : (k : ℕ) → (hk : k ≤ f.length) →
        { r : CircuitBuilder (witnessLen X) × List (RawRowTerm X.m W) //
          pt.cb'.Extends r.1 ∧ r.2.length = k ∧
          (∀ t ∈ r.2, (∀ b, t.coeffW b < r.1.numWires) ∧ (∀ e, t.alphaW e < r.1.numWires)) ∧
          (∀ w, validSelSpec X w = true →
            ∀ (hlt : ∀ t ∈ r.2, (∀ b, t.coeffW b < r.1.numWires) ∧ (∀ e, t.alphaW e < r.1.numWires)),
              evalRawRow r.1 X.pairs w r.2 hlt =
                (if sT w then (1 : ℝ) else -1) *
                  ((f.take k).map fun mon =>
                    mon.eval (fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len)).sum) }
      | 0, _ =>
        ⟨(pt.cb', []), Extends.refl pt.cb', rfl, fun _ h => absurd h List.not_mem_nil,
         fun _ _ _ => by simp [evalRawRow]⟩
      | k + 1, hk =>
        match go k (by omega) with
        | ⟨(cb1, prevRows), ext1, len1, lt1, cor1⟩ =>
          let tv : Fin f.length := ⟨k, hk⟩
          have hct1 : ∀ b, pt.coeffW tv b < cb1.numWires := fun b => Nat.lt_of_lt_of_le (pt.coeffLt tv b) ext1.1
          match mkNegTwosVec cb1 W (pt.coeffW tv) hct1 with
          | ⟨cb2, wNeg, ext2, ltNeg, corNeg⟩ =>
            let e02 := ext1.trans ext2
            have hct2 : ∀ b, pt.coeffW tv b < cb2.numWires := fun b => Nat.lt_of_lt_of_le (pt.coeffLt tv b) e02.1
            match cb2.mkMuxVec W wT (Nat.lt_of_lt_of_le ltT e02.1) (sc := sT)
              (fun w => by rw [e02.2 w wT ltT, corT w])
              (pt.coeffW tv) wNeg hct2 ltNeg
              (sa := fun w => natVal (fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b)))
              (sb := fun w => intToTwosNat W (-1) * natVal (fun b => cb1.eval w (pt.coeffW tv b) (hct1 b)))
              (fun w => by
                have h : (fun b => cb2.eval w (pt.coeffW tv b) (hct2 b)) = fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b) := by
                  funext b; exact e02.2 w (pt.coeffW tv b) (pt.coeffLt tv b)
                rw [h, Nat.mod_eq_of_lt (natVal_lt _)])
              corNeg with
            | ⟨cb3, wSigned, ext3, ltSigned, corSigned⟩ =>
              let e13 := ext2.trans ext3
              let e03 := ext1.trans e13
              let term : RawRowTerm X.m W := ⟨wSigned, pt.alphaW tv⟩
              ⟨(cb3, prevRows ++ [term]), e03, by simp [len1],
               fun t ht => by
                 rcases List.mem_append.mp ht with hp | hs
                 · exact ⟨fun b => Nat.lt_of_lt_of_le ((lt1 t hp).1 b) e13.1,
                          fun e => Nat.lt_of_lt_of_le ((lt1 t hp).2 e) e13.1⟩
                 · simp only [List.mem_singleton] at hs; subst hs
                   exact ⟨ltSigned, fun e => Nat.lt_of_lt_of_le (pt.alphaLt tv e) e03.1⟩,
               fun w hv hlt => by
                 have hsplit : evalRawRow cb3 X.pairs w (prevRows ++ [term]) hlt =
                     evalRawRow cb1 X.pairs w prevRows lt1 +
                     evalRawRow cb3 X.pairs w [term] (fun t ht => hlt t (List.mem_append_right _ ht)) := by
                   rw [evalRawRow_append, evalRawRow_extends e13 X.pairs w prevRows lt1]
                 rw [hsplit, cor1 w hv lt1]
                 have htake : f.take (k + 1) = f.take k ++ [f[k]'hk] := List.take_succ_eq_append_getElem hk
                 rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, mul_add]
                 congr 1
                 -- Show the single `term` evaluates to `(if sT w then 1 else -1) * (f[k]).eval x`
                 unfold evalRawRow
                 simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.sum_cons,
                   List.sum_nil, add_zero]
                 have halpha : (fun e => cb3.eval w (pt.alphaW tv e) (Nat.lt_of_lt_of_le (pt.alphaLt tv e) e03.1)) =
                     monAlpha (decodeK X hm w) (f[k]'hk) := by
                   funext e
                   rw [e03.2 w (pt.alphaW tv e) (pt.alphaLt tv e), pt.alphaCor w hv tv e]; rfl
                 have hsigned_val : twosComplement (fun b => cb3.eval w (wSigned b) (ltSigned b)) =
                     (if sT w then (1 : ℤ) else -1) * monCoeffW X hm (f[k]'hk) w := by
                   have hnv := corSigned w
                   have hct := pt.coeffCor w hv tv
                   have hev1 : natVal (fun b => cb1.eval w (pt.coeffW tv b) (hct1 b)) =
                       intToTwosNat W (monCoeffW X hm (f[k]'hk) w) := by
                     have h : (fun b => cb1.eval w (pt.coeffW tv b) (hct1 b)) = fun b => pt.cb'.eval w (pt.coeffW tv b) (pt.coeffLt tv b) := by
                       funext b; exact ext1.2 w (pt.coeffW tv b) (pt.coeffLt tv b)
                     rw [h, hct]; rfl
                   rw [hct, hev1] at hnv
                   have hnat_eq : natVal (fun b => cb3.eval w (wSigned b) (ltSigned b)) =
                       intToTwosNat W ((if sT w then (1 : ℤ) else -1) * monCoeffW X hm (f[k]'hk) w) := by
                     rw [hnv]
                     cases sT w
                     · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, intToTwosNat_neg]
                     · simp only [↓reduceIte, one_mul]
                       dsimp only [W, tv]
                       exact Nat.mod_eq_of_lt (intToTwosNat_lt (uniformBitWidth X) _)
                   have hbits : (fun b => cb3.eval w (wSigned b) (ltSigned b)) =
                       fun b => (intToTwosNat W ((if sT w then (1 : ℤ) else -1) * monCoeffW X hm (f[k]'hk) w)).testBit b.1 := by
                     funext b
                     rw [← hnat_eq, natVal_testBit_eq]
                   rw [hbits]
                   have hmc_le : (monCoeffW X hm (f[k]'hk) w).natAbs ≤ polyCoeffBound X f :=
                     monCoeff_natAbs_le X (decodeK X hm w) (sgnBit X w) f _ (List.getElem_mem hk)
                   have hpos_len : 1 ≤ f.length := by omega
                   have hpos_d : 1 ≤ maxNormSqProd X + 1 := by omega
                   have hmc_lt : (monCoeffW X hm (f[k]'hk) w).natAbs < 2 ^ (W - 1) := by
                     have hmul : polyCoeffBound X f ≤ f.length * polyCoeffBound X f * (maxNormSqProd X + 1) := by
                       calc polyCoeffBound X f = 1 * polyCoeffBound X f * 1 := by ring
                         _ ≤ f.length * polyCoeffBound X f * (maxNormSqProd X + 1) :=
                             Nat.mul_le_mul (Nat.mul_le_mul_right _ hpos_len) hpos_d
                     dsimp only [W] at hb ⊢; omega
                   have hcast_pow : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
                   apply twosComplement_intToTwosNat (by omega)
                   · cases sT w <;> simp <;> omega
                   · cases sT w <;> simp <;> omega
                 dsimp only [term]
                 rw [hsigned_val]
                 have hprod_eq : (∏ e : Fin X.m, if cb3.eval w (pt.alphaW tv e) (Nat.lt_of_lt_of_le (pt.alphaLt tv e) e03.1) then (X.pairs e).len else 1) =
                     ∏ e : Fin X.m, if monAlpha (decodeK X hm w) (f[k]'hk) e then (X.pairs e).len else 1 := by
                   apply Finset.prod_congr rfl; intro e _
                   rw [e03.2 w (pt.alphaW tv e) (pt.alphaLt tv e), pt.alphaCor w hv tv e]; rfl
                 rw [hprod_eq, monomial_parity_reduction]
                 unfold monCoeffW
                 cases sT w <;> simp⟩
    match go f.length le_rfl with
    | ⟨(cbF, rowsF), extF, lenF, ltF, corF⟩ =>
      ⟨(cbF, rowsF), extF, by omega, ltF, fun w hv hlt => by
        have h := corF w hv hlt; dsimp only at h
        rw [h, List.take_length]; rfl⟩

set_option maxHeartbeats 800000 in
/-- Compile any quantifier-free subformula `φ` of `X.formula` into `FormulaResult`. -/
def buildFormula (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) :
    (φ : QFFormula X.n) → (geOff : ℕ) →
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length) →
    (hpol : ∀ f ∈ collectAllPolys φ, f ∈ collectAllPolys X.formula) →
    FormulaResult X hm cb φ geOff hge
  | .atom (.eqZero f), geOff, hge, hpol =>
    have hf : f ∈ collectAllPolys X.formula := hpol f (by simp [collectAllPolys])
    let pt := buildPolyTerms X hm (uniformBitWidth X) cb f
    match buildExactZero X hm cb f hf pt with
    | ⟨(cb1, wZ), ext1, ltZ, corZ⟩ =>
      match cb1.mkConst true with
      | ⟨cb2, wTrue, ext2, ltTrue, corTrue⟩ =>
        { cb' := cb2, valW := wZ, exclW := wTrue, rows := [],
          ext := pt.ext.trans (ext1.trans ext2),
          valLt := Nat.lt_of_lt_of_le ltZ ext2.1,
          exclLt := ltTrue,
          rowsLt := fun _ h => absurd h List.not_mem_nil,
          rowsNonempty := fun _ h => absurd h List.not_mem_nil,
          rowsLen := rfl,
          valCor := fun w hv => by
            rw [ext2.2 w wZ ltZ]; have h := corZ w hv ltZ; dsimp only at h; exact h,
          exclCor := fun w _ => corTrue w,
          rowsCor := fun _ _ j => j.elim0 }
  | .atom (.geZero f), geOff, hge, hpol =>
    have hf : f ∈ collectAllPolys X.formula := hpol f (by simp [collectAllPolys])
    let tIdx : Fin (witnessLen X) := ⟨X.n * X.m + X.n + geOff, by
      unfold witnessLen; simp [collectGeAtoms] at hge; omega⟩
    let pt := buildPolyTerms X hm (uniformBitWidth X) cb f
    match buildExactZero X hm cb f hf pt with
    | ⟨(cb1, wZ), ext1, ltZ, corZ⟩ =>
      match cb1.mkInput tIdx with
      | ⟨cb2, wT, ext2, ltT, corT⟩ =>
        match cb2.mkNot wT ltT (spec := fun w => w tIdx) corT with
        | ⟨cb3, wNotT, ext3, ltNotT, corNotT⟩ =>
          let e13 := ext2.trans ext3
          match cb3.mkAnd wNotT wZ ltNotT (Nat.lt_of_lt_of_le ltZ e13.1)
            (spec₁ := fun w => !(w tIdx)) (spec₂ := fun w => cb1.eval w wZ ltZ)
            corNotT (fun w => e13.2 w wZ ltZ) with
          | ⟨cb4, wBad, ext4, ltBad, corBad⟩ =>
            match cb4.mkNot wBad ltBad (spec := fun w => !(w tIdx) && cb1.eval w wZ ltZ) corBad with
            | ⟨cb5, wExcl, ext5, ltExcl, corExcl⟩ =>
              -- Build the signed row `(2 t - 1) * f` starting from `pt`? Wait: build `wT` on `pt.cb'`!
              -- Even cleaner: build the signed row on `pt` first, or use `cb5`!
              -- Since `buildSignedRow` takes `pt`, let's build the signed row directly on `pt` BEFORE `buildExactZero`?
              -- Wait: `wT` is just `tIdx` (an input wire, already `< pt.cb'.numWires`!).
              -- Let's pass `tIdx.1` directly to `buildSignedRow` using `eval_input`!
              let e_pt5 := ext1.trans (e13.trans (ext4.trans ext5))
              have ht_pt : tIdx.1 < pt.cb'.numWires := by unfold CircuitBuilder.numWires; omega
              -- Actually, we need `cb5` AND `rows` in the SAME `CircuitBuilder`!
              -- So let's build `buildSignedRow` from `cb5` by lifting `pt` to `cb5`!
              let pt5 : PolyTermsResult X hm (uniformBitWidth X) cb f :=
                { cb' := cb5, coeffW := pt.coeffW, alphaW := pt.alphaW, radW := pt.radW,
                  ext := pt.ext.trans e_pt5,
                  coeffLt := fun t b => Nat.lt_of_lt_of_le (pt.coeffLt t b) e_pt5.1,
                  alphaLt := fun t e => Nat.lt_of_lt_of_le (pt.alphaLt t e) e_pt5.1,
                  radLt := fun t b => Nat.lt_of_lt_of_le (pt.radLt t b) e_pt5.1,
                  coeffCor := fun w hv t => by
                    have hlt5 : ∀ b, pt.coeffW t b < cb5.numWires := fun b => Nat.lt_of_lt_of_le (pt.coeffLt t b) e_pt5.1
                    have h : (fun b => cb5.eval w (pt.coeffW t b) (hlt5 b)) = fun b => pt.cb'.eval w (pt.coeffW t b) (pt.coeffLt t b) := by
                      funext b; exact e_pt5.2 w (pt.coeffW t b) (pt.coeffLt t b)
                    rw [h, pt.coeffCor w hv t],
                  alphaCor := fun w hv t e => by rw [e_pt5.2 w (pt.alphaW t e) (pt.alphaLt t e), pt.alphaCor w hv t e],
                  radCor := fun w hv t => by
                    have hlt5 : ∀ b, pt.radW t b < cb5.numWires := fun b => Nat.lt_of_lt_of_le (pt.radLt t b) e_pt5.1
                    have h : (fun b => cb5.eval w (pt.radW t b) (hlt5 b)) = fun b => pt.cb'.eval w (pt.radW t b) (pt.radLt t b) := by
                      funext b; exact e_pt5.2 w (pt.radW t b) (pt.radLt t b)
                    rw [h, pt.radCor w hv t] }
              let e25 := ext3.trans (ext4.trans ext5)
              match buildSignedRow X hm cb f hf pt5 wT (Nat.lt_of_lt_of_le ltT e25.1)
                (sT := fun w => w tIdx) (fun w => by rw [e25.2 w wT ltT, corT w]) with
              | ⟨(cb6, row6), ext6, hne6, hlt6, hcor6⟩ =>
                { cb' := cb6, valW := wT, exclW := wExcl, rows := [row6],
                  ext := pt5.ext.trans ext6,
                  valLt := Nat.lt_of_lt_of_le ltT (e25.trans ext6).1,
                  exclLt := Nat.lt_of_lt_of_le ltExcl ext6.1,
                  rowsLt := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hlt6,
                  rowsNonempty := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hne6,
                  rowsLen := rfl,
                  valCor := fun w _ => by
                    rw [(e25.trans ext6).2 w wT ltT, corT w]; rfl,
                  exclCor := fun w hv => by
                    rw [ext6.2 w wExcl ltExcl, corExcl w]
                    have hz := corZ w hv ltZ; dsimp only at hz
                    rw [hz]; unfold zeroExclVal
                    have hge_eq : geBit X w ⟨geOff, by simp [collectGeAtoms] at hge; omega⟩ = w tIdx := rfl
                    rw [hge_eq]
                    cases w tIdx <;> simp,
                  rowsCor := fun w hv j => by
                    have hj0 : j.1 = 0 := by have := j.2; simp only [List.length_singleton] at this; omega
                    have h := hcor6 w hv hlt6; dsimp only at h
                    simp only [hj0, List.getElem_cons_zero, add_zero]
                    exact h }
  | .const b, geOff, hge, _ =>
    match cb.mkConst b with
    | ⟨cb1, wb, ext1, ltb, corb⟩ =>
      match cb1.mkConst true with
      | ⟨cb2, wt, ext2, ltt, cort⟩ =>
        { cb' := cb2, valW := wb, exclW := wt, rows := [],
          ext := ext1.trans ext2,
          valLt := Nat.lt_of_lt_of_le ltb ext2.1, exclLt := ltt,
          rowsLt := fun _ h => absurd h List.not_mem_nil,
          rowsNonempty := fun _ h => absurd h List.not_mem_nil,
          rowsLen := rfl,
          valCor := fun w _ => by rw [ext2.2 w wb ltb, corb w]; rfl,
          exclCor := fun w _ => cort w,
          rowsCor := fun _ _ j => j.elim0 }
  | .not ψ, geOff, hge, hpol =>
    let r := buildFormula X hm cb ψ geOff hge hpol
    match r.cb'.mkNot r.valW r.valLt (spec := fun w => r.cb'.eval w r.valW r.valLt) (fun _ => rfl) with
    | ⟨cb1, wn, ext1, ltn, corn⟩ =>
      { cb' := cb1, valW := wn, exclW := r.exclW, rows := r.rows,
        ext := r.ext.trans ext1,
        valLt := ltn, exclLt := Nat.lt_of_lt_of_le r.exclLt ext1.1,
        rowsLt := fun row hrow t ht =>
          ⟨fun b => Nat.lt_of_lt_of_le ((r.rowsLt row hrow t ht).1 b) ext1.1,
           fun e => Nat.lt_of_lt_of_le ((r.rowsLt row hrow t ht).2 e) ext1.1⟩,
        rowsNonempty := r.rowsNonempty,
        rowsLen := r.rowsLen,
        valCor := fun w hv => by rw [corn w, r.valCor w hv]; rfl,
        exclCor := fun w hv => by rw [ext1.2 w r.exclW r.exclLt, r.exclCor w hv]; rfl,
        rowsCor := fun w hv j => by
          rw [evalRawRow_extends ext1 X.pairs w (r.rows[j.1]'j.2) (r.rowsLt _ (List.getElem_mem j.2))]
          exact r.rowsCor w hv j }
  | .and ψ₁ ψ₂, geOff, hge, hpol =>
    have hge1 : geOff + (collectGeAtoms ψ₁).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hge2 : geOff + (collectGeAtoms ψ₁).length + (collectGeAtoms ψ₂).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    let r₁ := buildFormula X hm cb ψ₁ geOff hge1 (fun f hf => hpol f (by simp [collectAllPolys, hf]))
    let r₂ := buildFormula X hm r₁.cb' ψ₂ (geOff + (collectGeAtoms ψ₁).length) hge2
      (fun f hf => hpol f (by simp [collectAllPolys, hf]))
    match r₂.cb'.mkAnd r₁.valW r₂.valW (Nat.lt_of_lt_of_le r₁.valLt r₂.ext.1) r₂.valLt
      (spec₁ := fun w => r₁.cb'.eval w r₁.valW r₁.valLt)
      (spec₂ := fun w => r₂.cb'.eval w r₂.valW r₂.valLt)
      (fun w => r₂.ext.2 w r₁.valW r₁.valLt) (fun _ => rfl) with
    | ⟨cb3, wVal, ext3, ltVal, corVal⟩ =>
      let e13 := r₂.ext.trans ext3
      match cb3.mkAnd r₁.exclW r₂.exclW (Nat.lt_of_lt_of_le r₁.exclLt e13.1) (Nat.lt_of_lt_of_le r₂.exclLt ext3.1)
        (spec₁ := fun w => r₁.cb'.eval w r₁.exclW r₁.exclLt)
        (spec₂ := fun w => r₂.cb'.eval w r₂.exclW r₂.exclLt)
        (fun w => e13.2 w r₁.exclW r₁.exclLt) (fun w => ext3.2 w r₂.exclW r₂.exclLt) with
      | ⟨cb4, wExcl, ext4, ltExcl, corExcl⟩ =>
        let e24 := ext3.trans ext4
        let e14 := r₂.ext.trans e24
        { cb' := cb4, valW := wVal, exclW := wExcl, rows := r₁.rows ++ r₂.rows,
          ext := r₁.ext.trans e14,
          valLt := Nat.lt_of_lt_of_le ltVal ext4.1, exclLt := ltExcl,
          rowsLt := fun row hrow t ht => by
            rcases List.mem_append.mp hrow with h1 | h2
            · exact ⟨fun b => Nat.lt_of_lt_of_le ((r₁.rowsLt row h1 t ht).1 b) e14.1,
                     fun e => Nat.lt_of_lt_of_le ((r₁.rowsLt row h1 t ht).2 e) e14.1⟩
            · exact ⟨fun b => Nat.lt_of_lt_of_le ((r₂.rowsLt row h2 t ht).1 b) e24.1,
                     fun e => Nat.lt_of_lt_of_le ((r₂.rowsLt row h2 t ht).2 e) e24.1⟩,
          rowsNonempty := fun row hrow => by
            rcases List.mem_append.mp hrow with h1 | h2
            · exact r₁.rowsNonempty row h1
            · exact r₂.rowsNonempty row h2,
          rowsLen := by simp [collectGeAtoms, r₁.rowsLen, r₂.rowsLen],
          valCor := fun w hv => by
            rw [ext4.2 w wVal ltVal, corVal w, r₁.valCor w hv, r₂.valCor w hv]; rfl,
          exclCor := fun w hv => by
            rw [corExcl w, r₁.exclCor w hv, r₂.exclCor w hv]; rfl,
          rowsCor := fun w hv j => by
            have hlen1 := r₁.rowsLen; have hlen2 := r₂.rowsLen
            have hjlt : j.1 < r₁.rows.length + r₂.rows.length := by simpa only [List.length_append] using j.2
            by_cases hj : j.1 < r₁.rows.length
            · have hget1 : (r₁.rows ++ r₂.rows)[j.1]'j.2 = r₁.rows[j.1]'hj := List.getElem_append_left hj
              have hj' : j.1 < (collectGeAtoms ψ₁).length := by omega
              have hgetA : (collectGeAtoms (.and ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
                  (collectGeAtoms ψ₁)[j.1]'hj' := by
                simp only [collectGeAtoms]; exact List.getElem_append_left hj'
              simp only [hget1, hgetA]
              rw [evalRawRow_extends e14 X.pairs w (r₁.rows[j.1]'hj) (r₁.rowsLt _ (List.getElem_mem hj))]
              exact r₁.rowsCor w hv ⟨j.1, hj⟩
            · have hj2 : j.1 - r₁.rows.length < r₂.rows.length := by omega
              have hget2 : (r₁.rows ++ r₂.rows)[j.1]'j.2 = r₂.rows[j.1 - r₁.rows.length]'hj2 :=
                List.getElem_append_right (by omega)
              have hj2' : j.1 - (collectGeAtoms ψ₁).length < (collectGeAtoms ψ₂).length := by omega
              have hgetA : (collectGeAtoms (.and ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
                  (collectGeAtoms ψ₂)[j.1 - (collectGeAtoms ψ₁).length]'hj2' := by
                simp only [collectGeAtoms]; exact List.getElem_append_right (by omega)
              simp only [hget2, hgetA]
              rw [evalRawRow_extends e24 X.pairs w (r₂.rows[j.1 - r₁.rows.length]'hj2) (r₂.rowsLt _ (List.getElem_mem hj2))]
              have hcor2 := r₂.rowsCor w hv ⟨j.1 - r₁.rows.length, hj2⟩
              have hoff : geOff + (collectGeAtoms ψ₁).length + (j.1 - r₁.rows.length) = geOff + j.1 := by omega
              have hidx : j.1 - r₁.rows.length = j.1 - (collectGeAtoms ψ₁).length := by omega
              have hge_eq : geBit X w ⟨geOff + (collectGeAtoms ψ₁).length + (j.1 - r₁.rows.length), by omega⟩ =
                  geBit X w ⟨geOff + j.1, by omega⟩ := by congr 1; ext; exact hoff
              rw [hge_eq] at hcor2
              simpa [hidx] using hcor2 }
  | .or ψ₁ ψ₂, geOff, hge, hpol =>
    have hge1 : geOff + (collectGeAtoms ψ₁).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hge2 : geOff + (collectGeAtoms ψ₁).length + (collectGeAtoms ψ₂).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    let r₁ := buildFormula X hm cb ψ₁ geOff hge1 (fun f hf => hpol f (by simp [collectAllPolys, hf]))
    let r₂ := buildFormula X hm r₁.cb' ψ₂ (geOff + (collectGeAtoms ψ₁).length) hge2
      (fun f hf => hpol f (by simp [collectAllPolys, hf]))
    match r₂.cb'.mkOr r₁.valW r₂.valW (Nat.lt_of_lt_of_le r₁.valLt r₂.ext.1) r₂.valLt
      (spec₁ := fun w => r₁.cb'.eval w r₁.valW r₁.valLt)
      (spec₂ := fun w => r₂.cb'.eval w r₂.valW r₂.valLt)
      (fun w => r₂.ext.2 w r₁.valW r₁.valLt) (fun _ => rfl) with
    | ⟨cb3, wVal, ext3, ltVal, corVal⟩ =>
      let e13 := r₂.ext.trans ext3
      match cb3.mkAnd r₁.exclW r₂.exclW (Nat.lt_of_lt_of_le r₁.exclLt e13.1) (Nat.lt_of_lt_of_le r₂.exclLt ext3.1)
        (spec₁ := fun w => r₁.cb'.eval w r₁.exclW r₁.exclLt)
        (spec₂ := fun w => r₂.cb'.eval w r₂.exclW r₂.exclLt)
        (fun w => e13.2 w r₁.exclW r₁.exclLt) (fun w => ext3.2 w r₂.exclW r₂.exclLt) with
      | ⟨cb4, wExcl, ext4, ltExcl, corExcl⟩ =>
        let e24 := ext3.trans ext4
        let e14 := r₂.ext.trans e24
        { cb' := cb4, valW := wVal, exclW := wExcl, rows := r₁.rows ++ r₂.rows,
          ext := r₁.ext.trans e14,
          valLt := Nat.lt_of_lt_of_le ltVal ext4.1, exclLt := ltExcl,
          rowsLt := fun row hrow t ht => by
            rcases List.mem_append.mp hrow with h1 | h2
            · exact ⟨fun b => Nat.lt_of_lt_of_le ((r₁.rowsLt row h1 t ht).1 b) e14.1,
                     fun e => Nat.lt_of_lt_of_le ((r₁.rowsLt row h1 t ht).2 e) e14.1⟩
            · exact ⟨fun b => Nat.lt_of_lt_of_le ((r₂.rowsLt row h2 t ht).1 b) e24.1,
                     fun e => Nat.lt_of_lt_of_le ((r₂.rowsLt row h2 t ht).2 e) e24.1⟩,
          rowsNonempty := fun row hrow => by
            rcases List.mem_append.mp hrow with h1 | h2
            · exact r₁.rowsNonempty row h1
            · exact r₂.rowsNonempty row h2,
          rowsLen := by simp [collectGeAtoms, r₁.rowsLen, r₂.rowsLen],
          valCor := fun w hv => by
            rw [ext4.2 w wVal ltVal, corVal w, r₁.valCor w hv, r₂.valCor w hv]; rfl,
          exclCor := fun w hv => by
            rw [corExcl w, r₁.exclCor w hv, r₂.exclCor w hv]; rfl,
          rowsCor := fun w hv j => by
            have hlen1 := r₁.rowsLen; have hlen2 := r₂.rowsLen
            have hjlt : j.1 < r₁.rows.length + r₂.rows.length := by simpa only [List.length_append] using j.2
            by_cases hj : j.1 < r₁.rows.length
            · have hget1 : (r₁.rows ++ r₂.rows)[j.1]'j.2 = r₁.rows[j.1]'hj := List.getElem_append_left hj
              have hj' : j.1 < (collectGeAtoms ψ₁).length := by omega
              have hgetA : (collectGeAtoms (.or ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
                  (collectGeAtoms ψ₁)[j.1]'hj' := by
                simp only [collectGeAtoms]; exact List.getElem_append_left hj'
              simp only [hget1, hgetA]
              rw [evalRawRow_extends e14 X.pairs w (r₁.rows[j.1]'hj) (r₁.rowsLt _ (List.getElem_mem hj))]
              exact r₁.rowsCor w hv ⟨j.1, hj⟩
            · have hj2 : j.1 - r₁.rows.length < r₂.rows.length := by omega
              have hget2 : (r₁.rows ++ r₂.rows)[j.1]'j.2 = r₂.rows[j.1 - r₁.rows.length]'hj2 :=
                List.getElem_append_right (by omega)
              have hj2' : j.1 - (collectGeAtoms ψ₁).length < (collectGeAtoms ψ₂).length := by omega
              have hgetA : (collectGeAtoms (.or ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
                  (collectGeAtoms ψ₂)[j.1 - (collectGeAtoms ψ₁).length]'hj2' := by
                simp only [collectGeAtoms]; exact List.getElem_append_right (by omega)
              simp only [hget2, hgetA]
              rw [evalRawRow_extends e24 X.pairs w (r₂.rows[j.1 - r₁.rows.length]'hj2) (r₂.rowsLt _ (List.getElem_mem hj2))]
              have hcor2 := r₂.rowsCor w hv ⟨j.1 - r₁.rows.length, hj2⟩
              have hoff : geOff + (collectGeAtoms ψ₁).length + (j.1 - r₁.rows.length) = geOff + j.1 := by omega
              have hidx : j.1 - r₁.rows.length = j.1 - (collectGeAtoms ψ₁).length := by omega
              have hge_eq : geBit X w ⟨geOff + (collectGeAtoms ψ₁).length + (j.1 - r₁.rows.length), by omega⟩ =
                  geBit X w ⟨geOff + j.1, by omega⟩ := by congr 1; ext; exact hoff
              rw [hge_eq] at hcor2
              simpa [hidx] using hcor2 }

/-- When `zeroExclVal = true` and every signed `geZero` row is `≥ 0`, `proposedFormulaVal`
matches the true real semantics `φ.eval x`. -/
lemma proposedFormulaVal_iff (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (w : Fin (witnessLen X) → Bool)
    (φ : QFFormula X.n) (geOff : ℕ)
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length) :
    let x : Fin X.n → ℝ := fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len
    zeroExclVal X hm w φ geOff hge = true →
    (∀ (j : Fin (collectGeAtoms φ).length),
      0 ≤ (if geBit X w ⟨geOff + j.1, by omega⟩ then (1 : ℝ) else -1) * ((collectGeAtoms φ)[j.1]'j.2).eval x) →
    (proposedFormulaVal X hm w φ geOff hge = true ↔ φ.eval x) := by
  intro x hexcl hrows
  induction φ generalizing geOff with
  | atom a =>
    cases a with
    | eqZero f =>
      simp only [proposedFormulaVal, QFFormula.eval, QFAtom.eval]
      exact polyExactZero_iff X (decodeK X hm w) (sgnBit X w) f
    | geZero f =>
      simp only [proposedFormulaVal, QFFormula.eval, QFAtom.eval]
      have hrow0 := hrows ⟨0, by simp [collectGeAtoms]⟩
      simp only [collectGeAtoms, List.getElem_cons_zero, add_zero] at hrow0
      simp only [zeroExclVal] at hexcl
      exact (signedWeakRow_iff (f.eval x) _ _ (polyExactZero_iff X (decodeK X hm w) (sgnBit X w) f)).mp
        ⟨hrow0, hexcl⟩
  | const b => simp [proposedFormulaVal, QFFormula.eval]
  | not ψ ih =>
    have h := ih geOff hge hexcl hrows
    simp only [proposedFormulaVal, QFFormula.eval, ← h]
    cases proposedFormulaVal X hm w ψ geOff hge <;> simp
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [zeroExclVal, Bool.and_eq_true] at hexcl
    have h1 := ih₁ geOff (by simp [collectGeAtoms] at hge; omega) hexcl.1 (fun j => by
      have hj := hrows ⟨j.1, by simp [collectGeAtoms]; omega⟩
      have hget : (collectGeAtoms (.and ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
          (collectGeAtoms ψ₁)[j.1]'j.2 := by
        simp only [collectGeAtoms]; exact List.getElem_append_left j.2
      simpa [hget] using hj)
    have h2 := ih₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega) hexcl.2 (fun j => by
      have hj := hrows ⟨(collectGeAtoms ψ₁).length + j.1, by simp [collectGeAtoms]⟩
      have hget : (collectGeAtoms (.and ψ₁ ψ₂))[(collectGeAtoms ψ₁).length + j.1]'(by simp [collectGeAtoms]) =
          (collectGeAtoms ψ₂)[j.1]'j.2 := by
        simp only [collectGeAtoms]
        rw [List.getElem_append_right (by omega)]
        simp
      have hoff : geOff + ((collectGeAtoms ψ₁).length + j.1) = geOff + (collectGeAtoms ψ₁).length + j.1 := by omega
      simpa [hget, hoff] using hj)
    simp only [proposedFormulaVal, Bool.and_eq_true, QFFormula.eval, h1, h2]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [zeroExclVal, Bool.and_eq_true] at hexcl
    have h1 := ih₁ geOff (by simp [collectGeAtoms] at hge; omega) hexcl.1 (fun j => by
      have hj := hrows ⟨j.1, by simp [collectGeAtoms]; omega⟩
      have hget : (collectGeAtoms (.or ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
          (collectGeAtoms ψ₁)[j.1]'j.2 := by
        simp only [collectGeAtoms]; exact List.getElem_append_left j.2
      simpa [hget] using hj)
    have h2 := ih₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega) hexcl.2 (fun j => by
      have hj := hrows ⟨(collectGeAtoms ψ₁).length + j.1, by simp [collectGeAtoms]⟩
      have hget : (collectGeAtoms (.or ψ₁ ψ₂))[(collectGeAtoms ψ₁).length + j.1]'(by simp [collectGeAtoms]) =
          (collectGeAtoms ψ₂)[j.1]'j.2 := by
        simp only [collectGeAtoms]
        rw [List.getElem_append_right (by omega)]
        simp
      have hoff : geOff + ((collectGeAtoms ψ₁).length + j.1) = geOff + (collectGeAtoms ψ₁).length + j.1 := by omega
      simpa [hget, hoff] using hj)
    simp only [proposedFormulaVal, Bool.or_eq_true, QFFormula.eval, h1, h2]

lemma zeroExclVal_of_true_bits (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (w : Fin (witnessLen X) → Bool)
    (φ : QFFormula X.n) (geOff : ℕ)
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length) :
    let x : Fin X.n → ℝ := fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len
    (∀ (j : Fin (collectGeAtoms φ).length),
      geBit X w ⟨geOff + j.1, by omega⟩ = true ↔ 0 ≤ ((collectGeAtoms φ)[j.1]'j.2).eval x) →
    zeroExclVal X hm w φ geOff hge = true ∧
    (∀ (j : Fin (collectGeAtoms φ).length),
      0 ≤ (if geBit X w ⟨geOff + j.1, by omega⟩ then (1 : ℝ) else -1) * ((collectGeAtoms φ)[j.1]'j.2).eval x) := by
  intro x hmatch
  induction φ generalizing geOff with
  | atom a =>
    cases a with
    | eqZero f =>
      exact ⟨rfl, fun j => j.elim0⟩
    | geZero f =>
      have hm0 := hmatch ⟨0, by simp [collectGeAtoms]⟩
      simp only [collectGeAtoms, List.getElem_cons_zero, add_zero] at hm0
      have hsr := (signedWeakRow_iff (f.eval x) (geBit X w ⟨geOff, by simp [collectGeAtoms] at hge; omega⟩)
        (polyExactZero X (decodeK X hm w) (sgnBit X w) f)
        (polyExactZero_iff X (decodeK X hm w) (sgnBit X w) f)).mpr hm0
      refine ⟨hsr.2, fun j => ?_⟩
      have hj0 : j.1 = 0 := by have := j.2; simp only [collectGeAtoms, List.length_singleton] at this; omega
      simp only [hj0, add_zero, collectGeAtoms, List.getElem_cons_zero]
      exact hsr.1
  | const _ => exact ⟨rfl, fun j => j.elim0⟩
  | not ψ ih => exact ih geOff hge hmatch
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 := ih₁ geOff (by simp [collectGeAtoms] at hge; omega) (fun j => by
      have hj := hmatch ⟨j.1, by simp [collectGeAtoms]; omega⟩
      have hget : (collectGeAtoms (.and ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
          (collectGeAtoms ψ₁)[j.1]'j.2 := by
        simp only [collectGeAtoms]; exact List.getElem_append_left j.2
      simpa [hget] using hj)
    have h2 := ih₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega) (fun j => by
      have hj := hmatch ⟨(collectGeAtoms ψ₁).length + j.1, by simp [collectGeAtoms]⟩
      have hget : (collectGeAtoms (.and ψ₁ ψ₂))[(collectGeAtoms ψ₁).length + j.1]'(by simp [collectGeAtoms]) =
          (collectGeAtoms ψ₂)[j.1]'j.2 := by
        simp only [collectGeAtoms]; rw [List.getElem_append_right (by omega)]; simp
      have hoff : geOff + ((collectGeAtoms ψ₁).length + j.1) = geOff + (collectGeAtoms ψ₁).length + j.1 := by omega
      simpa [hget, hoff] using hj)
    refine ⟨by simp [zeroExclVal, h1.1, h2.1], fun j => ?_⟩
    by_cases hj : j.1 < (collectGeAtoms ψ₁).length
    · have hget : (collectGeAtoms (.and ψ₁ ψ₂))[j.1]'j.2 = (collectGeAtoms ψ₁)[j.1]'hj := by
        simp only [collectGeAtoms]; exact List.getElem_append_left hj
      rw [hget]; exact h1.2 ⟨j.1, hj⟩
    · have hj2 : j.1 - (collectGeAtoms ψ₁).length < (collectGeAtoms ψ₂).length := by
        have := j.2; simp [collectGeAtoms] at this; omega
      have hget : (collectGeAtoms (.and ψ₁ ψ₂))[j.1]'j.2 = (collectGeAtoms ψ₂)[j.1 - (collectGeAtoms ψ₁).length]'hj2 := by
        simp only [collectGeAtoms]; exact List.getElem_append_right (by omega)
      rw [hget]
      have hoff : geOff + (collectGeAtoms ψ₁).length + (j.1 - (collectGeAtoms ψ₁).length) = geOff + j.1 := by omega
      simpa [hoff] using h2.2 ⟨j.1 - (collectGeAtoms ψ₁).length, hj2⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 := ih₁ geOff (by simp [collectGeAtoms] at hge; omega) (fun j => by
      have hj := hmatch ⟨j.1, by simp [collectGeAtoms]; omega⟩
      have hget : (collectGeAtoms (.or ψ₁ ψ₂))[j.1]'(by simp [collectGeAtoms]; omega) =
          (collectGeAtoms ψ₁)[j.1]'j.2 := by
        simp only [collectGeAtoms]; exact List.getElem_append_left j.2
      simpa [hget] using hj)
    have h2 := ih₂ (geOff + (collectGeAtoms ψ₁).length) (by simp [collectGeAtoms] at hge; omega) (fun j => by
      have hj := hmatch ⟨(collectGeAtoms ψ₁).length + j.1, by simp [collectGeAtoms]⟩
      have hget : (collectGeAtoms (.or ψ₁ ψ₂))[(collectGeAtoms ψ₁).length + j.1]'(by simp [collectGeAtoms]) =
          (collectGeAtoms ψ₂)[j.1]'j.2 := by
        simp only [collectGeAtoms]; rw [List.getElem_append_right (by omega)]; simp
      have hoff : geOff + ((collectGeAtoms ψ₁).length + j.1) = geOff + (collectGeAtoms ψ₁).length + j.1 := by omega
      simpa [hget, hoff] using hj)
    refine ⟨by simp [zeroExclVal, h1.1, h2.1], fun j => ?_⟩
    by_cases hj : j.1 < (collectGeAtoms ψ₁).length
    · have hget : (collectGeAtoms (.or ψ₁ ψ₂))[j.1]'j.2 = (collectGeAtoms ψ₁)[j.1]'hj := by
        simp only [collectGeAtoms]; exact List.getElem_append_left hj
      rw [hget]; exact h1.2 ⟨j.1, hj⟩
    · have hj2 : j.1 - (collectGeAtoms ψ₁).length < (collectGeAtoms ψ₂).length := by
        have := j.2; simp [collectGeAtoms] at this; omega
      have hget : (collectGeAtoms (.or ψ₁ ψ₂))[j.1]'j.2 = (collectGeAtoms ψ₂)[j.1 - (collectGeAtoms ψ₁).length]'hj2 := by
        simp only [collectGeAtoms]; exact List.getElem_append_right (by omega)
      rw [hget]
      have hoff : geOff + (collectGeAtoms ψ₁).length + (j.1 - (collectGeAtoms ψ₁).length) = geOff + j.1 := by omega
      simpa [hoff] using h2.2 ⟨j.1 - (collectGeAtoms ψ₁).length, hj2⟩

set_option maxHeartbeats 800000 in
/-- Compile the main case (`1 ≤ X.m`) into a `WeakRowSystem` bundled with its acceptance equivalence. -/
def toWeakRowSystemMainSpec (X : PLLETRInstance) (hm : 1 ≤ X.m) :
    { S : WeakRowSystem // S.Accepted ↔ PLLETR.Accepted X } :=
  let W := uniformBitWidth X
  let cb0 := CircuitBuilder.empty (witnessLen X)
  match buildValidSel X cb0 with
  | ⟨cb1, wValSel, ext1, ltValSel, corValSel⟩ =>
    match buildFormula X hm cb1 X.formula 0 (by omega) (fun _ h => h) with
    | ⟨cb2, wFormVal, wExcl, rows, ext2, ltFormVal, ltExcl, rowsLt, rowsNonempty, rowsLen, valCor, exclCor, rowsCor⟩ =>
      match cb2.mkAnd wValSel wExcl (Nat.lt_of_lt_of_le ltValSel ext2.1) ltExcl
        (spec₁ := validSelSpec X) (spec₂ := fun w => cb2.eval w wExcl ltExcl)
        (fun w => by rw [ext2.2 w wValSel ltValSel, corValSel w]) (fun _ => rfl) with
      | ⟨cb3, wAnd1, ext3, ltAnd1, corAnd1⟩ =>
        match cb3.mkAnd wAnd1 wFormVal ltAnd1 (Nat.lt_of_lt_of_le ltFormVal ext3.1)
          (spec₁ := fun w => validSelSpec X w && cb2.eval w wExcl ltExcl)
          (spec₂ := fun w => cb2.eval w wFormVal ltFormVal)
          corAnd1 (fun w => ext3.2 w wFormVal ltFormVal) with
        | ⟨cb4, wAcc, ext4, ltAcc, corAcc⟩ =>
          match cb4.mkConstVec W 0 with
          | ⟨cb5, wZeroVec, ext5, ltZeroVec, corZeroVec⟩ =>
            match cb5.mkConst false with
            | ⟨cb6, wFalse, ext6, ltFalse, _⟩ =>
              let eAccFinal := ext5.trans ext6
              let eFormFinal := (ext3.trans ext4).trans eAccFinal
              let zeroTerm : RowTermSpec cb6.numWires X.m W :=
                { coeffWires := fun b => ⟨wZeroVec b, Nat.lt_of_lt_of_le (ltZeroVec b) ext6.1⟩
                  alphaWires := fun _ => ⟨wFalse, ltFalse⟩ }
              let convertRow (row : List (RawRowTerm X.m W))
                  (hlt : ∀ t ∈ row, (∀ b, t.coeffW b < cb2.numWires) ∧ (∀ e, t.alphaW e < cb2.numWires)) :
                  List (RowTermSpec cb6.numWires X.m W) :=
                row.attach.map fun (x : { t // t ∈ row }) =>
                  ({ coeffWires := fun b => ⟨x.1.coeffW b, Nat.lt_of_lt_of_le ((hlt x.1 x.2).1 b) eFormFinal.1⟩
                     alphaWires := fun e => ⟨x.1.alphaW e, Nat.lt_of_lt_of_le ((hlt x.1 x.2).2 e) eFormFinal.1⟩ } :
                    RowTermSpec cb6.numWires X.m W)
              have hacc_eval : ∀ w : Fin (witnessLen X) → Bool,
                  cb6.toBoolCircuit.evalWire w wAcc (Nat.lt_of_lt_of_le ltAcc eAccFinal.1) = true ↔
                  (validSelSpec X w = true ∧
                   zeroExclVal X hm w X.formula 0 (by omega) = true ∧
                   proposedFormulaVal X hm w X.formula 0 (by omega) = true) := by
                intro w
                have h1 : cb6.eval w wAcc (Nat.lt_of_lt_of_le ltAcc eAccFinal.1) =
                    ((validSelSpec X w && cb2.eval w wExcl ltExcl) &&
                     cb2.eval w wFormVal ltFormVal) := by
                  rw [eAccFinal.2 w wAcc ltAcc, corAcc w]
                change cb6.eval w wAcc _ = true ↔ _
                rw [h1, Bool.and_eq_true, Bool.and_eq_true]
                constructor
                · rintro ⟨⟨hv, hexcl⟩, hval⟩
                  rw [exclCor w hv] at hexcl
                  rw [valCor w hv] at hval
                  exact ⟨hv, hexcl, hval⟩
                · rintro ⟨hv, hexcl, hval⟩
                  rw [exclCor w hv, valCor w hv]
                  exact ⟨⟨hv, hexcl⟩, hval⟩
              have hrow_eval : ∀ (w : Fin (witnessLen X) → Bool), validSelSpec X w = true →
                  ∀ (j : Fin rows.length),
                    let row := rows[j.1]'j.2
                    let hlt := rowsLt row (List.getElem_mem j.2)
                    ((convertRow row hlt).map fun (term : RowTermSpec cb6.numWires X.m W) =>
                      let h : ℤ := twosComplement (fun b => cb6.toBoolCircuit.evalWire w (term.coeffWires b).1 (term.coeffWires b).2)
                      let prod : ℝ := ∏ e : Fin X.m, if cb6.toBoolCircuit.evalWire w (term.alphaWires e).1 (term.alphaWires e).2 then (X.pairs e).len else 1
                      (h : ℝ) * prod).sum =
                    (if geBit X w ⟨0 + j.1, by omega⟩ then (1 : ℝ) else -1) *
                      ((collectGeAtoms X.formula)[j.1]'(by rw [← rowsLen]; exact j.2)).eval
                        (fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len) := by
                intro w hv j
                dsimp only [convertRow]
                rw [List.map_map]
                have hEq : evalRawRow cb6 X.pairs w (rows[j.1]'j.2)
                    (fun t ht => ⟨fun b => Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem j.2) t ht).1 b) eFormFinal.1,
                                  fun e => Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem j.2) t ht).2 e) eFormFinal.1⟩) =
                    evalRawRow cb2 X.pairs w (rows[j.1]'j.2) (rowsLt _ (List.getElem_mem j.2)) :=
                  evalRawRow_extends eFormFinal X.pairs w _ _ _
                have hcor := rowsCor w hv j
                rw [← hcor, ← hEq]
                rfl
              if hk : 1 ≤ rows.length then
                ⟨{ m := X.m
                   hm := hm
                   vecs := X.pairs
                   circuit := cb6.toBoolCircuit
                   accWire := ⟨wAcc, Nat.lt_of_lt_of_le ltAcc eAccFinal.1⟩
                   coeffWidth := W
                   k := rows.length
                   hk := hk
                   rowTerms := fun j => convertRow (rows[j.1]'j.2) (rowsLt _ (List.getElem_mem j.2))
                   rowNonempty := fun j => by
                     change (convertRow (rows[j.1]'j.2) (rowsLt _ (List.getElem_mem j.2))).length ≥ 1
                     have h := rowsNonempty (rows[j.1]'j.2) (List.getElem_mem j.2)
                     have hl : (convertRow (rows[j.1]'j.2) (rowsLt _ (List.getElem_mem j.2))).length =
                         (rows[j.1]'j.2).length := by
                       dsimp only [convertRow]; rw [List.length_map, List.length_attach]
                     rw [hl]; exact h },
                 by
                  unfold WeakRowSystem.Accepted
                  constructor
                  · rintro ⟨w, hacc, hrows⟩
                    dsimp only at hacc hrows
                    rcases (hacc_eval w).mp hacc with ⟨hv, hexcl, hval⟩
                    let x : Fin X.n → ℝ := fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len
                    refine ⟨x, fun i => ⟨decodeK X hm w i, sgnBit X w i, rfl⟩, ?_⟩
                    have hrows' : ∀ (j : Fin (collectGeAtoms X.formula).length),
                        0 ≤ (if geBit X w ⟨0 + j.1, by omega⟩ then (1 : ℝ) else -1) * ((collectGeAtoms X.formula)[j.1]'j.2).eval x := by
                      intro j
                      have hj := hrows ⟨j.1, by rw [rowsLen]; exact j.2⟩
                      have hev := hrow_eval w hv ⟨j.1, by rw [rowsLen]; exact j.2⟩
                      calc (0 : ℝ) ≤ _ := hj
                        _ = _ := hev
                    exact (proposedFormulaVal_iff X hm w X.formula 0 (by omega) hexcl hrows').mp hval
                  · rintro ⟨x, hdom, hx⟩
                    let k : Fin X.n → Fin X.m := fun i => (hdom i).choose
                    let σ : Fin X.n → Bool := fun i => (hdom i).choose_spec.choose
                    have hx_eq : ∀ i, x i = (if σ i then (1 : ℝ) else -1) * (X.pairs (k i)).len :=
                      fun i => (hdom i).choose_spec.choose_spec
                    let t : Fin (collectGeAtoms X.formula).length → Bool :=
                      fun j => decide (0 ≤ ((collectGeAtoms X.formula)[j.1]'j.2).eval x)
                    let w := encodeWitness X k σ t
                    have hv : validSelSpec X w = true := validSelSpec_encodeWitness X k σ t
                    have hk_eq : decodeK X hm w = k := by
                      funext i
                      exact (decodeK_spec X hm w hv i (k i)).mp (by simp [w, selBit_encodeWitness])
                    have hσ_eq : sgnBit X w = σ := funext fun i => sgnBit_encodeWitness X k σ t i
                    have ht_eq : geBit X w = t := funext fun j => geBit_encodeWitness X k σ t j
                    have hx_w : (fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len) = x := by
                      funext i; rw [hk_eq, hσ_eq, hx_eq i]
                    have hmatch : ∀ (j : Fin (collectGeAtoms X.formula).length),
                        geBit X w ⟨0 + j.1, by omega⟩ = true ↔
                        0 ≤ ((collectGeAtoms X.formula)[j.1]'j.2).eval
                          (fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len) := by
                      intro j
                      rw [hx_w, ht_eq]
                      have hj : (⟨0 + j.1, by omega⟩ : Fin (collectGeAtoms X.formula).length) = j := by ext; simp
                      rw [hj]; dsimp only [t]; exact decide_eq_true_iff
                    rcases zeroExclVal_of_true_bits X hm w X.formula 0 (by omega) hmatch with ⟨hexcl, hrows_ge⟩
                    have hval : proposedFormulaVal X hm w X.formula 0 (by omega) = true :=
                      (proposedFormulaVal_iff X hm w X.formula 0 (by omega) hexcl hrows_ge).mpr (by rwa [hx_w])
                    refine ⟨w, (hacc_eval w).mpr ⟨hv, hexcl, hval⟩, fun j => ?_⟩
                    calc (0 : ℝ) ≤ _ := hrows_ge ⟨j.1, by rw [← rowsLen]; exact j.2⟩
                      _ = _ := (hrow_eval w hv j).symm⟩
              else
                ⟨{ m := X.m
                   hm := hm
                   vecs := X.pairs
                   circuit := cb6.toBoolCircuit
                   accWire := ⟨wAcc, Nat.lt_of_lt_of_le ltAcc eAccFinal.1⟩
                   coeffWidth := W
                   k := 1
                   hk := le_rfl
                   rowTerms := fun _ => [zeroTerm]
                   rowNonempty := fun _ => le_rfl },
                 by
                  have hlen0 : (collectGeAtoms X.formula).length = 0 := by omega
                  unfold WeakRowSystem.Accepted
                  constructor
                  · rintro ⟨w, hacc, _⟩
                    dsimp only at hacc
                    rcases (hacc_eval w).mp hacc with ⟨hv, hexcl, hval⟩
                    let x : Fin X.n → ℝ := fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len
                    refine ⟨x, fun i => ⟨decodeK X hm w i, sgnBit X w i, rfl⟩, ?_⟩
                    exact (proposedFormulaVal_iff X hm w X.formula 0 (by omega) hexcl (fun j => by have := j.2; omega)).mp hval
                  · rintro ⟨x, hdom, hx⟩
                    let k : Fin X.n → Fin X.m := fun i => (hdom i).choose
                    let σ : Fin X.n → Bool := fun i => (hdom i).choose_spec.choose
                    have hx_eq : ∀ i, x i = (if σ i then (1 : ℝ) else -1) * (X.pairs (k i)).len :=
                      fun i => (hdom i).choose_spec.choose_spec
                    let t : Fin (collectGeAtoms X.formula).length → Bool := fun j => by have := j.2; omega
                    let w := encodeWitness X k σ t
                    have hv : validSelSpec X w = true := validSelSpec_encodeWitness X k σ t
                    have hk_eq : decodeK X hm w = k := by
                      funext i
                      exact (decodeK_spec X hm w hv i (k i)).mp (by simp [w, selBit_encodeWitness])
                    have hσ_eq : sgnBit X w = σ := funext fun i => sgnBit_encodeWitness X k σ t i
                    have hx_w : (fun i => (if sgnBit X w i then (1 : ℝ) else -1) * (X.pairs (decodeK X hm w i)).len) = x := by
                      funext i; rw [hk_eq, hσ_eq, hx_eq i]
                    rcases zeroExclVal_of_true_bits X hm w X.formula 0 (by omega) (fun j => by have := j.2; omega) with ⟨hexcl, hrows_ge⟩
                    have hval : proposedFormulaVal X hm w X.formula 0 (by omega) = true :=
                      (proposedFormulaVal_iff X hm w X.formula 0 (by omega) hexcl hrows_ge).mpr (by rwa [hx_w])
                    refine ⟨w, (hacc_eval w).mpr ⟨hv, hexcl, hval⟩, fun _ => ?_⟩
                    unfold WeakRowSystem.evalRow
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                    have h0 : twosComplement (fun b => cb6.toBoolCircuit.evalWire w (wZeroVec b)
                        (Nat.lt_of_lt_of_le (ltZeroVec b) ext6.1)) = 0 := by
                      have hev : (fun b => cb6.eval w (wZeroVec b) (Nat.lt_of_lt_of_le (ltZeroVec b) ext6.1)) =
                          fun b => (0 : ℕ).testBit b.1 := by
                        funext b
                        rw [ext6.2 w (wZeroVec b) (ltZeroVec b)]
                        have hnv := corZeroVec w
                        rw [Nat.zero_mod] at hnv
                        have htb := natVal_testBit_eq (fun i => cb5.eval w (wZeroVec i) (ltZeroVec i)) b
                        rw [hnv] at htb; exact htb.symm
                      change twosComplement (fun b => cb6.eval w (wZeroVec b) _) = 0
                      rw [hev]
                      have hW4 := uniformBitWidth_ge_four X
                      have := twosComplement_intToTwosNat (W := W) (by omega) 0
                        (neg_nonpos.mpr (by positivity)) (by positivity)
                      simpa [intToTwosNat] using this
                    rw [h0]; simp⟩

/-- Compile the main case (`1 ≤ X.m`) into a `WeakRowSystem`. -/
def toWeakRowSystemMain (X : PLLETRInstance) (hm : 1 ≤ X.m) : WeakRowSystem :=
  (toWeakRowSystemMainSpec X hm).1

/-- **Theorem 4.2 (Boolean-Choice Normal Form)**: Explicit computable reduction from
`PLLETRInstance` to `WeakRowSystem`. -/
def toWeakRowSystem (X : PLLETRInstance) : WeakRowSystem :=
  if h0 : X.n = 0 then
    trivialWeakRowSystem (evalZeroVarFormula (h0 ▸ X.formula))
  else if hm : 1 ≤ X.m then
    toWeakRowSystemMain X hm
  else
    trivialWeakRowSystem false

/-- **Theorem 4.2 (Acceptance Equivalence)**: `toWeakRowSystem X` is accepted if and only if
the input `PLLETRInstance X` is accepted. -/
theorem normalForm_accepted_iff (X : PLLETRInstance) :
    (toWeakRowSystem X).Accepted ↔ PLLETR.Accepted X := by
  unfold toWeakRowSystem
  split_ifs with h0 hm
  · -- Case `X.n = 0`
    rw [trivialWeakRowSystem_accepted_iff]
    cases X with | mk m pairs n formula =>
    dsimp only at h0 ⊢
    subst h0
    rw [evalZeroVarFormula_iff formula Fin.elim0]
    constructor
    · intro h; exact ⟨Fin.elim0, fun i => i.elim0, h⟩
    · rintro ⟨x, _, hx⟩
      have : x = Fin.elim0 := funext fun i => i.elim0
      rwa [← this]
  · -- Main case `X.n ≥ 1 ∧ X.m ≥ 1`
    exact (toWeakRowSystemMainSpec X hm).2
  · -- Case `X.n ≥ 1 ∧ X.m = 0`
    rw [trivialWeakRowSystem_accepted_iff]
    constructor
    · intro h; cases h
    · rintro ⟨x, hdom, _⟩
      rcases hdom ⟨0, by omega⟩ with ⟨e, _⟩
      have := e.2; omega

end ConnLean
