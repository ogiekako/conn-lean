import ConnLean.NormalForm
import ConnLean.PairedWord
import ConnLean.TM2Main

/-!
# Strictified `PLL-ETR` (`StrictPLLETR`)

Computable polynomial-time reduction `strictifyPLLETR : PLLETRInstance → PLLETRInstance`
such that:
1. `PLLETR.Accepted (strictifyPLLETR X) ↔ PLLETR.Accepted X`.
2. Whenever `PLLETR.Accepted X` holds, `toWeakRowSystem (strictifyPLLETR X)` admits a witness
   with **strictly positive** evaluation on every row (`0 < S.evalRow w j`).
3. Consequently, `compileWeakRowSystem (toWeakRowSystem (strictifyPLLETR X))` preserves
   acceptance and admits a witness with **strict** wall clearances (`< 0`) at every marked
   level and at the terminal forward state.
4. `Sized.bitSize (strictifyPLLETR X)` is bounded by a polynomial in `Sized.bitSize X`, and
   `strictifyPLLETR` is computable in `PolyTM encodePLLETRStd encodePLLETRStd`.
-/

namespace ConnLean

/-! ## 1. Polynomial and Formula Constructions -/

/-- The unit horizontal vector `(1, 0) ≠ (0, 0)`, having length `1` and `normSq = 1`. -/
def unitPair : IntVec2 := ⟨1, 0, Or.inl one_ne_zero⟩

@[simp] lemma unitPair_normSq : unitPair.normSq = 1 := by
  simp [unitPair, IntVec2.normSq]

@[simp] lemma unitPair_len : unitPair.len = 1 := by
  simp [unitPair, IntVec2.len]

/-- Prepend a pair `u` to `pairs : Fin m → IntVec2`. -/
def consPair {m : ℕ} (u : IntVec2) (pairs : Fin m → IntVec2) : Fin (m + 1) → IntVec2 :=
  fun e => if h : e.1 = 0 then u else pairs ⟨e.1 - 1, by omega⟩

lemma consPair_zero {m : ℕ} (u : IntVec2) (pairs : Fin m → IntVec2) :
    consPair u pairs ⟨0, Nat.succ_pos m⟩ = u := by
  simp [consPair]

lemma consPair_succ {m : ℕ} (u : IntVec2) (pairs : Fin m → IntVec2) (e : Fin m) :
    consPair u pairs ⟨e.1 + 1, by omega⟩ = pairs e := by
  simp [consPair]

lemma list_ofFn_consPair {m : ℕ} (u : IntVec2) (pairs : Fin m → IntVec2) :
    List.ofFn (consPair u pairs) = u :: List.ofFn pairs := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_ofFn]
    cases i with
    | zero => simp [consPair]
    | succ k => simp [consPair]

/-- Constant polynomial `1` over `N` variables. -/
def constOnePoly (N : ℕ) : SparsePoly N :=
  [⟨1, fun _ => 0⟩]

/-- Polynomial `x_i - 1` over `N` variables. -/
def varMinusOne (N i : ℕ) : SparsePoly N :=
  [⟨1, fun r => if r.1 = i then 1 else 0⟩, ⟨-1, fun _ => 0⟩]

/-- Polynomial `x_i + 1` over `N` variables. -/
def varPlusOne (N i : ℕ) : SparsePoly N :=
  [⟨1, fun r => if r.1 = i then 1 else 0⟩, ⟨1, fun _ => 0⟩]

/-- Polynomial `x_i^2 - d` over `N` variables. -/
def varSqMinusNat (N i d : ℕ) : SparsePoly N :=
  [⟨1, fun r => if r.1 = i then 2 else 0⟩, ⟨-(d : ℤ), fun _ => 0⟩]

private lemma prod_ite_eq_pow {N i : ℕ} (hi : i < N) (k : ℕ) (y : Fin N → ℝ) :
    (∏ r : Fin N, y r ^ (if r.1 = i then k else 0)) = (y ⟨i, hi⟩) ^ k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, hi⟩)]
  have h1 : y ⟨i, hi⟩ ^ (if (⟨i, hi⟩ : Fin N).1 = i then k else 0) = y ⟨i, hi⟩ ^ k := by simp
  have h2 : (∏ r ∈ Finset.univ.erase ⟨i, hi⟩, y r ^ (if r.1 = i then k else 0)) = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    have hne : r.1 ≠ i := by
      intro h; apply (Finset.mem_erase.mp hr).1; ext; exact h
    simp [hne]
  rw [h1, h2, mul_one]

@[simp] lemma constOnePoly_eval (N : ℕ) (y : Fin N → ℝ) :
    (constOnePoly N).eval y = 1 := by
  simp [constOnePoly, SparsePoly.eval, SparseMonomial.eval]

lemma varMinusOne_eval {N i : ℕ} (hi : i < N) (y : Fin N → ℝ) :
    (varMinusOne N i).eval y = y ⟨i, hi⟩ - 1 := by
  simp only [varMinusOne, SparsePoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, SparseMonomial.eval, Int.cast_one, one_mul, Int.cast_neg, pow_zero,
    Finset.prod_const_one, mul_one]
  rw [prod_ite_eq_pow hi 1 y, pow_one]
  ring

lemma varPlusOne_eval {N i : ℕ} (hi : i < N) (y : Fin N → ℝ) :
    (varPlusOne N i).eval y = y ⟨i, hi⟩ + 1 := by
  simp only [varPlusOne, SparsePoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, SparseMonomial.eval, Int.cast_one, one_mul, pow_zero, Finset.prod_const_one, mul_one]
  rw [prod_ite_eq_pow hi 1 y, pow_one]

lemma varSqMinusNat_eval {N i : ℕ} (hi : i < N) (d : ℕ) (y : Fin N → ℝ) :
    (varSqMinusNat N i d).eval y = y ⟨i, hi⟩ ^ 2 - (d : ℝ) := by
  simp only [varSqMinusNat, SparsePoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, SparseMonomial.eval, Int.cast_one, one_mul, Int.cast_neg, Int.cast_natCast,
    pow_zero, Finset.prod_const_one, mul_one]
  rw [prod_ite_eq_pow hi 2 y]
  ring

/-- Pad an exponent vector from `Fin n` to `Fin N` with zeros (`n ≤ N`). -/
def liftExps (N : ℕ) {n : ℕ} (_hn : n ≤ N) (e : Fin n → ℕ) : Fin N → ℕ :=
  fun r => if h : r.1 < n then e ⟨r.1, h⟩ else 0

/-- Lift a monomial from `n` variables to `N` variables (`n ≤ N`). -/
def liftMon (N : ℕ) {n : ℕ} (hn : n ≤ N) (mon : SparseMonomial n) : SparseMonomial N :=
  ⟨mon.coeff, liftExps N hn mon.exps⟩

/-- Lift a polynomial from `n` variables to `N` variables (`n ≤ N`). -/
def liftPoly (N : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) : SparsePoly N :=
  f.map (liftMon N hn)

private lemma prod_liftExps {N n : ℕ} (hn : n ≤ N) (e : Fin n → ℕ) (y : Fin N → ℝ) :
    (∏ r : Fin N, y r ^ liftExps N hn e r) =
      ∏ i : Fin n, y ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ^ e i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin N => r.1 < n)]
  have hzero : (∏ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < n),
      y r ^ liftExps N hn e r) = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    have hnot : ¬ r.1 < n := (Finset.mem_filter.mp hr).2
    simp [liftExps, hnot]
  rw [hzero, mul_one]
  symm
  refine Finset.prod_bij (fun (i : Fin n) _ => ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ => by simp [liftExps])

lemma liftPoly_eval (N : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) (y : Fin N → ℝ) :
    (liftPoly N hn f).eval y = f.eval (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) := by
  unfold liftPoly SparsePoly.eval
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro mon _
  simp only [Function.comp_apply, liftMon, SparseMonomial.eval, prod_liftExps]

/-- Multiply a monomial over `N` variables by `(y_v + 1)`. -/
def mulVarPlusOneMon (N v : ℕ) (mon : SparseMonomial N) : List (SparseMonomial N) :=
  [⟨mon.coeff, fun r => if r.1 = v then mon.exps r + 1 else mon.exps r⟩, mon]

private lemma mulVarPlusOneMon_eval {N v : ℕ} (hv : v < N) (mon : SparseMonomial N) (y : Fin N → ℝ) :
    ((mulVarPlusOneMon N v mon).map fun m => m.eval y).sum = (y ⟨v, hv⟩ + 1) * mon.eval y := by
  simp only [mulVarPlusOneMon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hprod : (∏ r : Fin N, y r ^ (if r.1 = v then mon.exps r + 1 else mon.exps r)) =
      y ⟨v, hv⟩ * ∏ r : Fin N, y r ^ mon.exps r := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨v, hv⟩)]
    have hrest : (∏ r ∈ Finset.univ.erase ⟨v, hv⟩,
        y r ^ (if r.1 = v then mon.exps r + 1 else mon.exps r)) =
        ∏ r ∈ Finset.univ.erase ⟨v, hv⟩, y r ^ mon.exps r := by
      apply Finset.prod_congr rfl
      intro r hr
      have hne : r.1 ≠ v := by intro h; apply (Finset.mem_erase.mp hr).1; ext; exact h
      simp [hne]
    rw [hrest]
    have hhead : y ⟨v, hv⟩ ^ (if (⟨v, hv⟩ : Fin N).1 = v then mon.exps ⟨v, hv⟩ + 1 else mon.exps ⟨v, hv⟩) =
        y ⟨v, hv⟩ * y ⟨v, hv⟩ ^ mon.exps ⟨v, hv⟩ := by
      simp [pow_succ']
    rw [hhead, mul_assoc]
    have herase := Finset.mul_prod_erase Finset.univ (fun r : Fin N => y r ^ mon.exps r)
      (Finset.mem_univ (⟨v, hv⟩ : Fin N))
    rw [herase]
  simp only [SparseMonomial.eval]
  rw [hprod]
  ring

private lemma sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Build `P(y) = (y_v + 1) * f(y_{0..n-1}) + (1 - y_v)` over `N` variables. -/
def strictGePoly (N v : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) : SparsePoly N :=
  ((liftPoly N hn f).flatMap (mulVarPlusOneMon N v)) ++
    [⟨1, fun _ => 0⟩, ⟨-1, fun r => if r.1 = v then 1 else 0⟩]

lemma strictGePoly_eval {N v : ℕ} (hv : v < N) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n)
    (y : Fin N → ℝ) :
    (strictGePoly N v hn f).eval y =
      (y ⟨v, hv⟩ + 1) * f.eval (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) +
        (1 - y ⟨v, hv⟩) := by
  unfold strictGePoly SparsePoly.eval
  rw [List.map_append, List.sum_append]
  have hfirst : (((liftPoly N hn f).flatMap (mulVarPlusOneMon N v)).map fun m => m.eval y).sum =
      (y ⟨v, hv⟩ + 1) * (liftPoly N hn f).eval y := by
    rw [sum_map_flatMap]
    have hcongr : (liftPoly N hn f).map (fun m => ((mulVarPlusOneMon N v m).map fun m' => m'.eval y).sum) =
        (liftPoly N hn f).map (fun m => (y ⟨v, hv⟩ + 1) * m.eval y) := by
      apply List.map_congr_left
      intro m _
      exact mulVarPlusOneMon_eval hv m y
    rw [hcongr]
    clear hcongr
    unfold SparsePoly.eval
    induction liftPoly N hn f with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  have hsecond : ([⟨1, fun _ => 0⟩, ⟨-1, fun r => if r.1 = v then 1 else 0⟩].map
      fun (m : SparseMonomial N) => m.eval y).sum = 1 - y ⟨v, hv⟩ := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      SparseMonomial.eval, Int.cast_one, Int.cast_neg, pow_zero,
      Finset.prod_const_one, mul_one]
    rw [prod_ite_eq_pow hv 1 y, pow_one]
    ring
  rw [hfirst, hsecond]
  have hlift : (liftPoly N hn f).eval y = f.eval (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) :=
    liftPoly_eval N hn f y
  rw [hlift]
  rfl

/-! ## 2. Formula Strictification -/

/-- Domain disjunction for variable `i`: `⋁_{u ∈ pairs} (x_i^2 - u.normSq = 0)`. -/
def domVarFormula (N : ℕ) (pairs : List IntVec2) (i : ℕ) : QFFormula N :=
  pairs.foldl (fun acc u => .or acc (.atom (.eqZero (varSqMinusNat N i u.normSq)))) (.const false)

/-- Domain conjunction across original variables `0, ..., n - 1`. -/
def domFormula (N : ℕ) (pairs : List IntVec2) (n : ℕ) : QFFormula N :=
  (List.range n).foldl (fun acc i => .and acc (domVarFormula N pairs i)) (.const true)

private lemma collectGeAtoms_foldl_or (N : ℕ) (pairs : List IntVec2) (i : ℕ) (b : QFFormula N)
    (hb : collectGeAtoms b = []) :
    collectGeAtoms (pairs.foldl (fun acc u => .or acc (.atom (.eqZero (varSqMinusNat N i u.normSq)))) b) = [] := by
  induction pairs generalizing b with
  | nil => exact hb
  | cons u us ih =>
    simp only [List.foldl_cons]
    apply ih
    simp [collectGeAtoms, hb]

lemma collectGeAtoms_domVarFormula (N : ℕ) (pairs : List IntVec2) (i : ℕ) :
    collectGeAtoms (domVarFormula N pairs i) = [] :=
  collectGeAtoms_foldl_or N pairs i (.const false) rfl

private lemma collectGeAtoms_foldl_and (N : ℕ) (pairs : List IntVec2) (l : List ℕ) (b : QFFormula N)
    (hb : collectGeAtoms b = []) :
    collectGeAtoms (l.foldl (fun acc i => .and acc (domVarFormula N pairs i)) b) = [] := by
  induction l generalizing b with
  | nil => exact hb
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    simp [collectGeAtoms, hb, collectGeAtoms_domVarFormula]

lemma collectGeAtoms_domFormula (N : ℕ) (pairs : List IntVec2) (n : ℕ) :
    collectGeAtoms (domFormula N pairs n) = [] :=
  collectGeAtoms_foldl_and N pairs (List.range n) (.const true) rfl

private lemma domVarFormula_eval_aux {N i : ℕ} (hi : i < N) (pairs : List IntVec2)
    (b : QFFormula N) (y : Fin N → ℝ) :
    (pairs.foldl (fun acc u => .or acc (.atom (.eqZero (varSqMinusNat N i u.normSq)))) b).eval y ↔
      b.eval y ∨ ∃ u ∈ pairs, y ⟨i, hi⟩ ^ 2 - (u.normSq : ℝ) = 0 := by
  induction pairs generalizing b with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons, ih, QFFormula.eval, QFAtom.eval, varSqMinusNat_eval hi,
      List.mem_cons]
    constructor
    · rintro ((hb | hu) | ⟨v, hv, hsq⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨u, Or.inl rfl, hu⟩
      · exact Or.inr ⟨v, Or.inr hv, hsq⟩
    · rintro (hb | ⟨v, rfl | hv, hsq⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hsq)
      · exact Or.inr ⟨v, hv, hsq⟩

lemma domVarFormula_eval {N i : ℕ} (hi : i < N) (pairs : List IntVec2) (y : Fin N → ℝ) :
    (domVarFormula N pairs i).eval y ↔ ∃ u ∈ pairs, y ⟨i, hi⟩ ^ 2 = (u.normSq : ℝ) := by
  unfold domVarFormula
  rw [domVarFormula_eval_aux hi pairs (.const false) y]
  simp [QFFormula.eval, sub_eq_zero]

private lemma domFormula_eval_aux {N : ℕ} (pairs : List IntVec2) (l : List ℕ)
    (hl : ∀ i ∈ l, i < N) (b : QFFormula N) (y : Fin N → ℝ) :
    (l.foldl (fun acc i => .and acc (domVarFormula N pairs i)) b).eval y ↔
      b.eval y ∧ ∀ (i : ℕ) (_hi : i ∈ l), (domVarFormula N pairs i).eval y := by
  induction l generalizing b with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.mem_cons] at hl ⊢
    rw [ih (fun k hk => hl k (Or.inr hk)) (.and b (domVarFormula N pairs i))]
    simp only [QFFormula.eval]
    constructor
    · rintro ⟨⟨hb, hi⟩, hrest⟩
      exact ⟨hb, fun k hk => hk.elim (fun h => h ▸ hi) (fun h => hrest k h)⟩
    · rintro ⟨hb, hall⟩
      exact ⟨⟨hb, hall i (Or.inl rfl)⟩, fun k hk => hall k (Or.inr hk)⟩

lemma domFormula_eval {N n : ℕ} (hn : n ≤ N) (pairs : List IntVec2) (y : Fin N → ℝ) :
    (domFormula N pairs n).eval y ↔
      ∀ i : Fin n, ∃ u ∈ pairs, y ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ^ 2 = (u.normSq : ℝ) := by
  unfold domFormula
  rw [domFormula_eval_aux pairs (List.range n) (fun i hi => lt_of_lt_of_le (List.mem_range.mp hi) hn)
    (.const true) y]
  simp only [QFFormula.eval, true_and]
  constructor
  · intro h i
    exact (domVarFormula_eval (lt_of_lt_of_le i.2 hn) pairs y).mp (h i.1 (List.mem_range.mpr i.2))
  · intro h i hi
    have hi' : i < n := List.mem_range.mp hi
    exact (domVarFormula_eval (lt_of_lt_of_le hi' hn) pairs y).mpr (h ⟨i, hi'⟩)

/-- Side condition forcing `y_v = -1` when `f'(y) = 0` and `y_v = 1` when `f'(y) ≠ 0`,
using only `eqZero` atoms. -/
def sideAtom (N v : ℕ) (f' : SparsePoly N) : QFFormula N :=
  .or (.and (.atom (.eqZero f')) (.atom (.eqZero (varPlusOne N v))))
      (.and (.not (.atom (.eqZero f'))) (.atom (.eqZero (varMinusOne N v))))

@[simp] lemma collectGeAtoms_sideAtom (N v : ℕ) (f' : SparsePoly N) :
    collectGeAtoms (sideAtom N v f') = [] := by
  simp [sideAtom, collectGeAtoms]

lemma sideAtom_eval {N v : ℕ} (hv : v < N) (f' : SparsePoly N) (y : Fin N → ℝ) :
    (sideAtom N v f').eval y ↔ y ⟨v, hv⟩ = if f'.eval y = 0 then -1 else 1 := by
  simp only [sideAtom, QFFormula.eval, QFAtom.eval, varPlusOne_eval hv, varMinusOne_eval hv]
  by_cases hf : f'.eval y = 0
  · simp [hf]
    constructor <;> intro h <;> linarith
  · simp [hf]
    constructor <;> intro h <;> linarith

/-- Recursively strictify a subformula `φ : QFFormula n` starting at slack-variable offset
`geOff`, returning `(strictPhi, sidePsi, numGe)`. -/
def strictifySubformula (N : ℕ) {n : ℕ} (hn : n ≤ N) :
    QFFormula n → ℕ → QFFormula N × QFFormula N × ℕ
  | .atom (.eqZero f), _ =>
    (.atom (.eqZero (liftPoly N hn f)), .const true, 0)
  | .atom (.geZero f), geOff =>
    let v := n + 1 + geOff
    let f' := liftPoly N hn f
    (.atom (.geZero (strictGePoly N v hn f)), sideAtom N v f', 1)
  | .const b, _ =>
    (.const b, .const true, 0)
  | .not ψ, geOff =>
    let r := strictifySubformula N hn ψ geOff
    (.not r.1, r.2.1, r.2.2)
  | .and ψ₁ ψ₂, geOff =>
    let r₁ := strictifySubformula N hn ψ₁ geOff
    let r₂ := strictifySubformula N hn ψ₂ (geOff + r₁.2.2)
    (.and r₁.1 r₂.1, .and r₁.2.1 r₂.2.1, r₁.2.2 + r₂.2.2)
  | .or ψ₁ ψ₂, geOff =>
    let r₁ := strictifySubformula N hn ψ₁ geOff
    let r₂ := strictifySubformula N hn ψ₂ (geOff + r₁.2.2)
    (.or r₁.1 r₂.1, .and r₁.2.1 r₂.2.1, r₁.2.2 + r₂.2.2)

lemma strictifySubformula_count (N : ℕ) {n : ℕ} (hn : n ≤ N) (φ : QFFormula n) (geOff : ℕ) :
    (strictifySubformula N hn φ geOff).2.2 = (collectGeAtoms φ).length := by
  induction φ generalizing geOff with
  | atom a => cases a <;> simp [strictifySubformula, collectGeAtoms]
  | const b => simp [strictifySubformula, collectGeAtoms]
  | not ψ ih => simp [strictifySubformula, collectGeAtoms, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [strictifySubformula, collectGeAtoms, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [strictifySubformula, collectGeAtoms, ih₁, ih₂]

lemma collectGeAtoms_strictifySubformula_side (N : ℕ) {n : ℕ} (hn : n ≤ N) (φ : QFFormula n)
    (geOff : ℕ) :
    collectGeAtoms (strictifySubformula N hn φ geOff).2.1 = [] := by
  induction φ generalizing geOff with
  | atom a => cases a <;> simp [strictifySubformula, collectGeAtoms]
  | const b => simp [strictifySubformula, collectGeAtoms]
  | not ψ ih => simp [strictifySubformula, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [strictifySubformula, collectGeAtoms, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [strictifySubformula, collectGeAtoms, ih₁, ih₂]

lemma collectGeAtoms_strictifySubformula_fst (N : ℕ) {n : ℕ} (hn : n ≤ N) (φ : QFFormula n)
    (geOff : ℕ) :
    collectGeAtoms (strictifySubformula N hn φ geOff).1 =
      ((collectGeAtoms φ).zipIdx geOff).map fun p => strictGePoly N (n + 1 + p.2) hn p.1 := by
  induction φ generalizing geOff with
  | atom a =>
    cases a <;> simp [strictifySubformula, collectGeAtoms]
  | const b =>
    simp [strictifySubformula, collectGeAtoms]
  | not ψ ih =>
    simp [strictifySubformula, collectGeAtoms, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [strictifySubformula, collectGeAtoms, ih₁, ih₂,
      strictifySubformula_count, List.zipIdx_append, List.map_append]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [strictifySubformula, collectGeAtoms, ih₁, ih₂,
      strictifySubformula_count, List.zipIdx_append, List.map_append]

private lemma strictifySubformula_side_combine {N n : ℕ} (hn : n ≤ N) (y : Fin N → ℝ)
    (l₁ l₂ : List (SparsePoly n)) (geOff : ℕ) (hN : n + 1 + geOff + (l₁.length + l₂.length) ≤ N) :
    ((∀ (j : ℕ) (hj : j < l₁.length),
        y ⟨n + 1 + geOff + j, by omega⟩ =
          if (l₁[j]'hj).eval (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) = 0 then -1 else 1) ∧
     (∀ (j : ℕ) (hj : j < l₂.length),
        y ⟨n + 1 + (geOff + l₁.length) + j, by omega⟩ =
          if (l₂[j]'hj).eval (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) = 0 then -1 else 1)) ↔
    (∀ (j : ℕ) (hj : j < (l₁ ++ l₂).length),
        y ⟨n + 1 + geOff + j, by simp only [List.length_append] at hj; omega⟩ =
          if ((l₁ ++ l₂)[j]'hj).eval (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) = 0 then -1 else 1) := by
  constructor
  · rintro ⟨h1, h2⟩ j hj
    have hj' : j < l₁.length + l₂.length := by simpa only [List.length_append] using hj
    by_cases hj1 : j < l₁.length
    · have hget : (l₁ ++ l₂)[j]'hj = l₁[j]'hj1 := List.getElem_append_left hj1
      have h := h1 j hj1
      rw [hget]
      exact h
    · have hj2 : j - l₁.length < l₂.length := by omega
      have hget : (l₁ ++ l₂)[j]'hj = l₂[j - l₁.length]'hj2 := List.getElem_append_right (by omega)
      have h := h2 (j - l₁.length) hj2
      have hidx : n + 1 + (geOff + l₁.length) + (j - l₁.length) = n + 1 + geOff + j := by omega
      have hfin : (⟨n + 1 + (geOff + l₁.length) + (j - l₁.length), by omega⟩ : Fin N) =
          ⟨n + 1 + geOff + j, by simp only [List.length_append] at hj; omega⟩ := Fin.ext hidx
      rw [hget, ← hfin]
      exact h
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj' : j < (l₁ ++ l₂).length := by simp only [List.length_append]; omega
      have hget : (l₁ ++ l₂)[j]'hj' = l₁[j]'hj := List.getElem_append_left hj
      have h' := h j hj'
      rw [hget] at h'
      exact h'
    · have hj' : l₁.length + j < (l₁ ++ l₂).length := by simp only [List.length_append]; omega
      have hget : (l₁ ++ l₂)[l₁.length + j]'hj' = l₂[j]'hj := by
        rw [List.getElem_append_right (by omega)]; simp
      have h' := h (l₁.length + j) hj'
      have hidx : n + 1 + geOff + (l₁.length + j) = n + 1 + (geOff + l₁.length) + j := by omega
      have hfin : (⟨n + 1 + geOff + (l₁.length + j), by simp only [List.length_append] at hj'; omega⟩ : Fin N) =
          ⟨n + 1 + (geOff + l₁.length) + j, by omega⟩ := Fin.ext hidx
      rw [hget, hfin] at h'
      exact h'

lemma strictifySubformula_side_iff {N n : ℕ} (hn : n ≤ N) (φ : QFFormula n) (geOff : ℕ)
    (hN : n + 1 + geOff + (collectGeAtoms φ).length ≤ N) (y : Fin N → ℝ) :
    (strictifySubformula N hn φ geOff).2.1.eval y ↔
      ∀ (j : ℕ) (hj : j < (collectGeAtoms φ).length),
        y ⟨n + 1 + geOff + j, by omega⟩ =
          if ((collectGeAtoms φ)[j]'hj).eval (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) = 0
          then -1 else 1 := by
  induction φ generalizing geOff with
  | atom a =>
    cases a with
    | eqZero f => simp [strictifySubformula, collectGeAtoms, QFFormula.eval]
    | geZero f =>
      simp only [strictifySubformula, collectGeAtoms, List.length_singleton] at hN ⊢
      rw [sideAtom_eval (by omega) (liftPoly N hn f) y, liftPoly_eval]
      constructor
      · intro h j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have hfin : (⟨n + 1 + geOff + 0, by omega⟩ : Fin N) = ⟨n + 1 + geOff, by omega⟩ :=
          Fin.ext (by simp)
        rw [hfin]
        exact h
      · intro h
        have h0 := h 0 Nat.zero_lt_one
        have hfin : (⟨n + 1 + geOff + 0, by omega⟩ : Fin N) = ⟨n + 1 + geOff, by omega⟩ :=
          Fin.ext (by simp)
        rw [hfin] at h0
        exact h0
  | const b => simp [strictifySubformula, collectGeAtoms, QFFormula.eval]
  | not ψ ih =>
    simp only [strictifySubformula, collectGeAtoms] at hN ⊢
    exact ih geOff hN
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp only [strictifySubformula, collectGeAtoms] at hN ⊢
    rw [QFFormula.eval, strictifySubformula_count]
    rw [List.length_append] at hN
    rw [ih₁ geOff (by omega), ih₂ (geOff + (collectGeAtoms ψ₁).length) (by omega)]
    exact strictifySubformula_side_combine hn y (collectGeAtoms ψ₁) (collectGeAtoms ψ₂) geOff hN
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp only [strictifySubformula, collectGeAtoms] at hN ⊢
    rw [QFFormula.eval, strictifySubformula_count]
    rw [List.length_append] at hN
    rw [ih₁ geOff (by omega), ih₂ (geOff + (collectGeAtoms ψ₁).length) (by omega)]
    exact strictifySubformula_side_combine hn y (collectGeAtoms ψ₁) (collectGeAtoms ψ₂) geOff hN

lemma strictifySubformula_eval_iff {N n : ℕ} (hn : n ≤ N) (φ : QFFormula n) (geOff : ℕ)
    (hN : n + 1 + geOff + (collectGeAtoms φ).length ≤ N) (y : Fin N → ℝ)
    (hside : (strictifySubformula N hn φ geOff).2.1.eval y) :
    (strictifySubformula N hn φ geOff).1.eval y ↔
      φ.eval (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) := by
  induction φ generalizing geOff with
  | atom a =>
    cases a with
    | eqZero f =>
      simp [strictifySubformula, QFFormula.eval, QFAtom.eval, liftPoly_eval]
    | geZero f =>
      simp only [strictifySubformula, collectGeAtoms, List.length_singleton] at hN hside ⊢
      have hv : n + 1 + geOff < N := by omega
      have hy := (sideAtom_eval hv (liftPoly N hn f) y).mp hside
      rw [liftPoly_eval] at hy
      simp only [QFFormula.eval, QFAtom.eval, strictGePoly_eval hv hn f y]
      set val := f.eval (fun i : Fin n => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
      rw [hy]
      by_cases h0 : val = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        constructor <;> intro h <;> linarith
  | const b =>
    simp [strictifySubformula, QFFormula.eval]
  | not ψ ih =>
    simp only [strictifySubformula, collectGeAtoms] at hN hside ⊢
    simp only [QFFormula.eval, ih geOff hN hside]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [strictifySubformula, collectGeAtoms, List.length_append,
      QFFormula.eval] at hN hside ⊢
    rw [ih₁ geOff (by omega) hside.1,
      ih₂ (geOff + (strictifySubformula N hn ψ₁ geOff).2.2)
        (by rw [strictifySubformula_count]; omega) hside.2]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [strictifySubformula, collectGeAtoms, List.length_append,
      QFFormula.eval] at hN hside ⊢
    rw [ih₁ geOff (by omega) hside.1,
      ih₂ (geOff + (strictifySubformula N hn ψ₁ geOff).2.2)
        (by rw [strictifySubformula_count]; omega) hside.2]

/-! ## 3. Main Reduction `strictifyPLLETR` -/

/-- Fixed 1-pair, 1-variable accepted `PLLETRInstance` with strict `1 ≥ 0` row. -/
def fixedTruePLLETR : PLLETRInstance where
  m := 1
  pairs := fun _ => unitPair
  n := 1
  formula := .atom (.geZero (constOnePoly 1))

/-- Fixed 1-pair, 1-variable unsatisfiable `PLLETRInstance` with non-empty `geZero` row. -/
def fixedFalsePLLETR : PLLETRInstance where
  m := 1
  pairs := fun _ => unitPair
  n := 1
  formula := .and (.const false) (.atom (.geZero (constOnePoly 1)))

/-- Main strictification case when `X.m ≠ 0`. -/
def strictifyPLLETRMain (X : PLLETRInstance) : PLLETRInstance :=
  let kGe := (collectGeAtoms X.formula).length
  let N' := X.n + kGe + 1
  let hn : X.n ≤ N' := by omega
  let res := strictifySubformula N' hn X.formula 0
  { m := X.m + 1
    pairs := consPair unitPair X.pairs
    n := N'
    formula :=
      .and (domFormula N' (List.ofFn X.pairs) X.n)
        (.and (.atom (.eqZero (varMinusOne N' X.n)))
          (.and res.2.1 (.and res.1 (.atom (.geZero (constOnePoly N')))))) }

/-- Strictify a `PLLETRInstance` so that every satisfiable instance has a witness
with all `geZero` atoms strictly nonzero. -/
def strictifyPLLETR (X : PLLETRInstance) : PLLETRInstance :=
  if _hm : X.m = 0 then
    if hn : X.n = 0 then
      if evalZeroVarFormula (hn ▸ X.formula) then fixedTruePLLETR else fixedFalsePLLETR
    else
      fixedFalsePLLETR
  else
    strictifyPLLETRMain X

lemma strictifyPLLETR_ge_one (X : PLLETRInstance) :
    let X' := strictifyPLLETR X
    1 ≤ X'.m ∧ 1 ≤ X'.n ∧ 1 ≤ (collectGeAtoms X'.formula).length := by
  unfold strictifyPLLETR
  split_ifs with hm hn hzero
  · simp [fixedTruePLLETR, collectGeAtoms]
  · simp [fixedFalsePLLETR, collectGeAtoms]
  · simp [fixedFalsePLLETR, collectGeAtoms]
  · refine ⟨by simp [strictifyPLLETRMain], by simp [strictifyPLLETRMain], ?_⟩
    simp only [strictifyPLLETRMain, collectGeAtoms, collectGeAtoms_domFormula,
      collectGeAtoms_strictifySubformula_side, List.length_append, List.length_nil,
      List.length_singleton]
    omega

lemma collectGeAtoms_strictifyPLLETRMain (X : PLLETRInstance) :
    collectGeAtoms (strictifyPLLETRMain X).formula =
      ((collectGeAtoms X.formula).zipIdx 0).map
        (fun p => strictGePoly (strictifyPLLETRMain X).n (X.n + 1 + p.2)
          (by dsimp only [strictifyPLLETRMain]; omega) p.1) ++
        [constOnePoly (strictifyPLLETRMain X).n] := by
  dsimp only [strictifyPLLETRMain]
  simp only [collectGeAtoms, collectGeAtoms_domFormula,
    collectGeAtoms_strictifySubformula_side, collectGeAtoms_strictifySubformula_fst,
    List.nil_append]
  rfl

private lemma inDomain_consPair_iff {m : ℕ} (pairs : Fin m → IntVec2) (r : ℝ) :
    (∃ (e : Fin (m + 1)) (s : Bool), r = (if s then (1 : ℝ) else -1) * (consPair unitPair pairs e).len) ↔
      (r = 1 ∨ r = -1) ∨ ∃ (e : Fin m) (s : Bool), r = (if s then (1 : ℝ) else -1) * (pairs e).len := by
  constructor
  · rintro ⟨e, s, hr⟩
    cases e using Fin.cases with
    | zero =>
      left
      have h0 : consPair unitPair pairs 0 = unitPair := consPair_zero unitPair pairs
      rw [h0, unitPair_len] at hr
      cases s <;> simp at hr <;> [right; left] <;> exact hr
    | succ e =>
      right
      refine ⟨e, s, ?_⟩
      have hs : consPair unitPair pairs e.succ = pairs e := consPair_succ unitPair pairs e
      rw [← hs]
      exact hr
  · rintro ((rfl | rfl) | ⟨e, s, hr⟩)
    · refine ⟨⟨0, Nat.succ_pos m⟩, true, ?_⟩
      have h0 : consPair unitPair pairs ⟨0, Nat.succ_pos m⟩ = unitPair := consPair_zero unitPair pairs
      rw [h0, unitPair_len]; norm_num
    · refine ⟨⟨0, Nat.succ_pos m⟩, false, ?_⟩
      have h0 : consPair unitPair pairs ⟨0, Nat.succ_pos m⟩ = unitPair := consPair_zero unitPair pairs
      rw [h0, unitPair_len]; norm_num
    · refine ⟨⟨e.1 + 1, by omega⟩, s, ?_⟩
      rw [consPair_succ]
      exact hr

lemma strictifyPLLETR_accepted_nonzero (X : PLLETRInstance) (hacc : PLLETR.Accepted X) :
    let X' := strictifyPLLETR X
    ∃ y : Fin X'.n → ℝ,
      (∀ r, X'.inDomain (y r)) ∧
      X'.formula.eval y ∧
      ∀ j : Fin (collectGeAtoms X'.formula).length,
        ((collectGeAtoms X'.formula)[j.1]'j.2).eval y ≠ 0 := by
  by_cases hm : X.m = 0
  · by_cases hn : X.n = 0
    · have hzero : evalZeroVarFormula (hn ▸ X.formula) = true := by
        rcases hacc with ⟨x, _, hx⟩
        rw [evalZeroVarFormula_iff (hn ▸ X.formula) Fin.elim0]
        cases X with | mk m pairs n formula =>
        dsimp only at hn hx ⊢
        subst hn
        have : x = Fin.elim0 := funext fun i => i.elim0
        rwa [← this]
      have hX' : strictifyPLLETR X = fixedTruePLLETR := by
        unfold strictifyPLLETR
        rw [dif_pos hm, dif_pos hn, if_pos hzero]
      rw [hX']
      refine ⟨fun _ => 1, fun _ => ⟨⟨0, Nat.zero_lt_one⟩, true, by simp [fixedTruePLLETR]⟩, ?_, ?_⟩
      · simp [fixedTruePLLETR, QFFormula.eval, QFAtom.eval]
      · intro j
        simp [fixedTruePLLETR, collectGeAtoms]
    · exfalso
      rcases hacc with ⟨x, hdom, _⟩
      rcases hdom ⟨0, Nat.pos_of_ne_zero hn⟩ with ⟨e, _⟩
      exact absurd e.2 (by omega)
  · rcases hacc with ⟨x, hx_dom, hx_eval⟩
    have hX' : strictifyPLLETR X = strictifyPLLETRMain X := by
      unfold strictifyPLLETR
      rw [dif_neg hm]
    rw [hX']
    let kGe := (collectGeAtoms X.formula).length
    have hN'_eq : (strictifyPLLETRMain X).n = X.n + kGe + 1 := rfl
    have hn : X.n ≤ (strictifyPLLETRMain X).n := by omega
    let y : Fin (strictifyPLLETRMain X).n → ℝ := fun r =>
      if h1 : r.1 < X.n then
        x ⟨r.1, h1⟩
      else if h2 : r.1 = X.n then
        1
      else
        if ((collectGeAtoms X.formula)[r.1 - (X.n + 1)]'(by omega)).eval x = 0 then -1 else 1
    have hy_restr : (fun i : Fin X.n => y ⟨i.1, lt_of_lt_of_le i.2 hn⟩) = x := by
      funext i
      dsimp only [y]
      rw [dif_pos i.2]
    have hy_dom : ∀ r : Fin (strictifyPLLETRMain X).n, (strictifyPLLETRMain X).inDomain (y r) := by
      intro r
      unfold PLLETRInstance.inDomain strictifyPLLETRMain
      dsimp only
      rw [inDomain_consPair_iff]
      dsimp only [y]
      split_ifs with h1 h2 h3
      · right; exact hx_dom ⟨r.1, h1⟩
      · left; left; rfl
      · left; right; rfl
      · left; left; rfl
    have hdomF : (domFormula (strictifyPLLETRMain X).n (List.ofFn X.pairs) X.n).eval y := by
      rw [domFormula_eval hn (List.ofFn X.pairs) y]
      intro i
      rcases hx_dom i with ⟨e, s, he⟩
      refine ⟨X.pairs e, List.mem_ofFn.mpr ⟨e, rfl⟩, ?_⟩
      have hye : y ⟨i.1, lt_of_lt_of_le i.2 hn⟩ = x i := by
        dsimp only [y]; rw [dif_pos i.2]
      rw [hye, he, mul_pow]
      have hs : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
      rw [hs, one_mul, IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hvarN : (varMinusOne (strictifyPLLETRMain X).n X.n).eval y = 0 := by
      rw [varMinusOne_eval (by omega)]
      have hyn : y ⟨X.n, by omega⟩ = 1 := by
        dsimp only [y]
        rw [dif_neg (Nat.lt_irrefl X.n), dif_pos rfl]
      rw [hyn, sub_self]
    have hside : (strictifySubformula (strictifyPLLETRMain X).n hn X.formula 0).2.1.eval y := by
      rw [strictifySubformula_side_iff hn X.formula 0 (by omega) y]
      intro j hj
      rw [hy_restr]
      have hy_val : y ⟨X.n + 1 + 0 + j, by omega⟩ =
          if ((collectGeAtoms X.formula)[j]'hj).eval x = 0 then -1 else 1 := by
        dsimp only [y]
        have h1 : ¬ (X.n + 1 + 0 + j < X.n) := by omega
        have h2 : ¬ (X.n + 1 + 0 + j = X.n) := by omega
        rw [dif_neg h1, dif_neg h2]
        have heq : (collectGeAtoms X.formula)[X.n + 1 + 0 + j - (X.n + 1)]'(by omega) =
            (collectGeAtoms X.formula)[j]'hj := by
          congr 1; omega
        rw [heq]
      exact hy_val
    have hmainF : (strictifySubformula (strictifyPLLETRMain X).n hn X.formula 0).1.eval y := by
      rw [strictifySubformula_eval_iff hn X.formula 0 (by omega) y hside, hy_restr]
      exact hx_eval
    have hnonzero : ∀ j : Fin (collectGeAtoms (strictifyPLLETRMain X).formula).length,
        ((collectGeAtoms (strictifyPLLETRMain X).formula)[j.1]'j.2).eval y ≠ 0 := by
      intro j
      have hcol := collectGeAtoms_strictifyPLLETRMain X
      have hj_lt : j.1 < (((collectGeAtoms X.formula).zipIdx 0).map
          (fun p => strictGePoly (strictifyPLLETRMain X).n (X.n + 1 + p.2)
            (by dsimp only [strictifyPLLETRMain]; omega) p.1) ++ [constOnePoly (strictifyPLLETRMain X).n]).length := by
        rw [← hcol]; exact j.2
      have hget : (collectGeAtoms (strictifyPLLETRMain X).formula)[j.1]'j.2 =
          (((collectGeAtoms X.formula).zipIdx 0).map
            (fun p => strictGePoly (strictifyPLLETRMain X).n (X.n + 1 + p.2)
              (by dsimp only [strictifyPLLETRMain]; omega) p.1) ++ [constOnePoly (strictifyPLLETRMain X).n])[j.1]'hj_lt := by
        simp only [hcol]
      rw [hget]
      by_cases hjk : j.1 < kGe
      · have hjz : j.1 < (((collectGeAtoms X.formula).zipIdx 0).map
            (fun p => strictGePoly (strictifyPLLETRMain X).n (X.n + 1 + p.2)
              (by dsimp only [strictifyPLLETRMain]; omega) p.1)).length := by
          simp [kGe, hjk]
        rw [List.getElem_append_left hjz, List.getElem_map, List.getElem_zipIdx, zero_add]
        have hv : X.n + 1 + j.1 < (strictifyPLLETRMain X).n := by omega
        rw [strictGePoly_eval hv _ _ y]
        have hrestr' : (fun i : Fin X.n => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (by dsimp only [strictifyPLLETRMain]; omega)⟩) = x := by
          funext i; dsimp only [y]; rw [dif_pos i.2]
        rw [hrestr']
        have hynj : y ⟨X.n + 1 + j.1, hv⟩ =
            if ((collectGeAtoms X.formula)[j.1]'hjk).eval x = 0 then -1 else 1 := by
          dsimp only [y]
          have h1 : ¬ (X.n + 1 + j.1 < X.n) := by omega
          have h2 : ¬ (X.n + 1 + j.1 = X.n) := by omega
          rw [dif_neg h1, dif_neg h2]
          have heq : (collectGeAtoms X.formula)[X.n + 1 + j.1 - (X.n + 1)]'(by omega) =
              (collectGeAtoms X.formula)[j.1]'hjk := by
            congr 1; omega
          rw [heq]
        rw [hynj]
        by_cases h0 : ((collectGeAtoms X.formula)[j.1]'hjk).eval x = 0
        · simp [h0]
        · simp [h0]
      · have hj_ge : (((collectGeAtoms X.formula).zipIdx 0).map
            (fun p => strictGePoly (strictifyPLLETRMain X).n (X.n + 1 + p.2)
              (by dsimp only [strictifyPLLETRMain]; omega) p.1)).length ≤ j.1 := by
          simp only [List.length_map, List.length_zipIdx]
          exact Nat.le_of_not_lt hjk
        have hj_eq : j.1 = (((collectGeAtoms X.formula).zipIdx 0).map
            (fun p => strictGePoly (strictifyPLLETRMain X).n (X.n + 1 + p.2)
              (by dsimp only [strictifyPLLETRMain]; omega) p.1)).length := by
          simp only [List.length_append, List.length_map, List.length_zipIdx, List.length_singleton] at hj_lt hj_ge ⊢
          omega
        simp only [hj_eq]
        simp
    refine ⟨y, hy_dom, ?_, hnonzero⟩
    simp only [strictifyPLLETRMain, QFFormula.eval, QFAtom.eval, constOnePoly_eval]
    exact ⟨hdomF, hvarN, hside, hmainF, zero_le_one⟩

/-- **Theorem (Strictification Equivalence)**: `strictifyPLLETR X` is accepted if and only
if `X` is accepted. -/
theorem strictifyPLLETR_accepted_iff (X : PLLETRInstance) :
    PLLETR.Accepted (strictifyPLLETR X) ↔ PLLETR.Accepted X := by
  constructor
  · intro hacc'
    by_cases hm : X.m = 0
    · by_cases hn : X.n = 0
      · by_cases hzero : evalZeroVarFormula (hn ▸ X.formula) = true
        · cases X with | mk m pairs n formula =>
          dsimp only at hm hn hzero ⊢
          subst hn
          refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          exact (evalZeroVarFormula_iff formula Fin.elim0).mp hzero
        · exfalso
          have hX' : strictifyPLLETR X = fixedFalsePLLETR := by
            unfold strictifyPLLETR
            rw [dif_pos hm, dif_pos hn, if_neg hzero]
          rw [hX'] at hacc'
          rcases hacc' with ⟨y, _, hy⟩
          simp [fixedFalsePLLETR, QFFormula.eval] at hy
      · exfalso
        have hX' : strictifyPLLETR X = fixedFalsePLLETR := by
          unfold strictifyPLLETR
          rw [dif_pos hm, dif_neg hn]
        rw [hX'] at hacc'
        rcases hacc' with ⟨y, _, hy⟩
        simp [fixedFalsePLLETR, QFFormula.eval] at hy
    · have hX' : strictifyPLLETR X = strictifyPLLETRMain X := by
        unfold strictifyPLLETR
        rw [dif_neg hm]
      rw [hX'] at hacc'
      have hn : X.n ≤ (strictifyPLLETRMain X).n := by dsimp only [strictifyPLLETRMain]; omega
      rcases hacc' with ⟨y, _, hy⟩
      change (QFFormula.and (domFormula (strictifyPLLETRMain X).n (List.ofFn X.pairs) X.n)
        (.and (.atom (.eqZero (varMinusOne (strictifyPLLETRMain X).n X.n)))
          (.and (strictifySubformula (strictifyPLLETRMain X).n hn X.formula 0).2.1
            (.and (strictifySubformula (strictifyPLLETRMain X).n hn X.formula 0).1
              (.atom (.geZero (constOnePoly (strictifyPLLETRMain X).n))))))).eval y at hy
      simp only [QFFormula.eval, QFAtom.eval] at hy
      rcases hy with ⟨hdomF, _, hside, hmainF, _⟩
      let x : Fin X.n → ℝ := fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
      refine ⟨x, fun i => ?_, ?_⟩
      · rw [domFormula_eval hn (List.ofFn X.pairs) y] at hdomF
        rcases hdomF i with ⟨u, hu, hsq⟩
        rcases List.mem_ofFn.mp hu with ⟨e, rfl⟩
        have hlen_sq : (X.pairs e).len ^ 2 = ((X.pairs e).normSq : ℝ) := by
          rw [IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
        have heq : x i ^ 2 = (X.pairs e).len ^ 2 := by
          dsimp only [x]
          rw [← hlen_sq] at hsq
          exact hsq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
        · exact ⟨e, true, by simpa using hpos⟩
        · exact ⟨e, false, by simpa using hneg⟩
      · have hN : X.n + 1 + 0 + (collectGeAtoms X.formula).length ≤ (strictifyPLLETRMain X).n := by
          dsimp only [strictifyPLLETRMain]; omega
        exact (strictifySubformula_eval_iff hn X.formula 0 hN y hside).mp hmainF
  · intro hacc
    rcases strictifyPLLETR_accepted_nonzero X hacc with ⟨y, hy_dom, hy_eval, _⟩
    exact ⟨y, hy_dom, hy_eval⟩

/-! ## 4. Strict Row Positivity & Strict Marks in `PairedReturnWord` -/

private noncomputable def WeakRowStrictWitness (N : ℕ) (w : Fin N → Bool)
    (S : WeakRowSystem) : Prop :=
  ∃ hni : S.circuit.numInputs = N,
    S.circuit.evalWire (fun i => w ⟨i.1, Nat.lt_of_lt_of_eq i.2 hni⟩) S.accWire.1 S.accWire.2 = true ∧
    ∀ j : ℕ, ∀ hj : j < S.k, 0 < S.evalRow (fun i => w ⟨i.1, Nat.lt_of_lt_of_eq i.2 hni⟩) ⟨j, hj⟩

private lemma evalRow_lit_pos (X' : PLLETRInstance) (hm' : 1 ≤ X'.m)
    (cb2 cb6 : CircuitBuilder (witnessLen X')) (extFinal : cb2.Extends cb6)
    (wAcc : ℕ) (ltAcc : wAcc < cb6.numWires)
    (rows : List (List (RawRowTerm X'.m (uniformBitWidth X'))))
    (hk : 1 ≤ rows.length)
    (rowsLt : ∀ r ∈ rows, ∀ t ∈ r, (∀ b, t.coeffW b < cb2.numWires) ∧ (∀ e, t.alphaW e < cb2.numWires))
    (rowNonemptyProof : ∀ j : Fin rows.length,
      1 ≤ ((rows[j.1]'j.2).attach.map fun x =>
        ({ coeffWires := fun b => ⟨x.1.coeffW b, Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem j.2) x.1 x.2).1 b) extFinal.1⟩
           alphaWires := fun e => ⟨x.1.alphaW e, Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem j.2) x.1 x.2).2 e) extFinal.1⟩ } :
           RowTermSpec cb6.numWires X'.m (uniformBitWidth X'))).length)
    (w : Fin (witnessLen X') → Bool)
    (j : ℕ) (hj : j < rows.length)
    (hpos : 0 < evalRawRow cb2 X'.pairs w (rows[j]'hj) (rowsLt _ (List.getElem_mem hj))) :
    0 < WeakRowSystem.evalRow
      { m := X'.m, hm := hm', vecs := X'.pairs, circuit := cb6.toBoolCircuit,
        accWire := ⟨wAcc, ltAcc⟩, coeffWidth := uniformBitWidth X',
        k := rows.length, hk := hk,
        rowTerms := fun j => (rows[j.1]'j.2).attach.map fun x =>
          { coeffWires := fun b => ⟨x.1.coeffW b, Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem j.2) x.1 x.2).1 b) extFinal.1⟩
            alphaWires := fun e => ⟨x.1.alphaW e, Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem j.2) x.1 x.2).2 e) extFinal.1⟩ },
        rowNonempty := rowNonemptyProof }
      (fun i => w ⟨i.1, Nat.lt_of_lt_of_eq i.2 cb6.toBoolCircuit_numInputs⟩) ⟨j, hj⟩ := by
  have hfun : (fun i : Fin cb6.toBoolCircuit.numInputs =>
      w ⟨i.1, Nat.lt_of_lt_of_eq i.2 cb6.toBoolCircuit_numInputs⟩) = w := by
    funext ⟨i, hi⟩; rfl
  rw [hfun]
  unfold WeakRowSystem.evalRow
  dsimp only
  rw [List.map_map]
  have hEq : evalRawRow cb6 X'.pairs w (rows[j]'hj)
      (fun t ht => ⟨fun b => Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem hj) t ht).1 b) extFinal.1,
                    fun e => Nat.lt_of_lt_of_le ((rowsLt _ (List.getElem_mem hj) t ht).2 e) extFinal.1⟩) =
      evalRawRow cb2 X'.pairs w (rows[j]'hj) (rowsLt _ (List.getElem_mem hj)) :=
    evalRawRow_extends extFinal X'.pairs w _ _ _
  rw [← hEq] at hpos
  exact hpos

private lemma toWeakRowSystemMain_strict_of_nonzero (X' : PLLETRInstance)
    (hm' : 1 ≤ X'.m) (hge' : 1 ≤ (collectGeAtoms X'.formula).length)
    (y : Fin X'.n → ℝ) (hy_dom : ∀ r, X'.inDomain (y r)) (hy_eval : X'.formula.eval y)
    (hy_nz : ∀ j : Fin (collectGeAtoms X'.formula).length,
      ((collectGeAtoms X'.formula)[j.1]'j.2).eval y ≠ 0) :
    let S := toWeakRowSystemMain X' hm'
    ∃ w : Fin S.circuit.numInputs → Bool,
      S.circuit.evalWire w S.accWire.1 S.accWire.2 = true ∧
      ∀ j : Fin S.k, 0 < S.evalRow w j := by
  let k : Fin X'.n → Fin X'.m := fun i => (hy_dom i).choose
  let σ : Fin X'.n → Bool := fun i => (hy_dom i).choose_spec.choose
  have hy_eq : ∀ i, y i = (if σ i then (1 : ℝ) else -1) * (X'.pairs (k i)).len :=
    fun i => (hy_dom i).choose_spec.choose_spec
  let t : Fin (collectGeAtoms X'.formula).length → Bool :=
    fun j => decide (0 ≤ ((collectGeAtoms X'.formula)[j.1]'j.2).eval y)
  let w := encodeWitness X' k σ t
  have hv : validSelSpec X' w = true := validSelSpec_encodeWitness X' k σ t
  have hk_eq : decodeK X' hm' w = k := by
    funext i
    exact (decodeK_spec X' hm' w hv i (k i)).mp (by simp [w, selBit_encodeWitness])
  have hσ_eq : sgnBit X' w = σ := funext fun i => sgnBit_encodeWitness X' k σ t i
  have ht_eq : geBit X' w = t := funext fun j => geBit_encodeWitness X' k σ t j
  have hy_w : (fun i => (if sgnBit X' w i then (1 : ℝ) else -1) *
      (X'.pairs (decodeK X' hm' w i)).len) = y := by
    funext i; rw [hk_eq, hσ_eq, hy_eq i]
  have hmatch : ∀ (j : Fin (collectGeAtoms X'.formula).length),
      geBit X' w ⟨0 + j.1, by omega⟩ = true ↔
      0 ≤ ((collectGeAtoms X'.formula)[j.1]'j.2).eval
        (fun i => (if sgnBit X' w i then (1 : ℝ) else -1) *
          (X'.pairs (decodeK X' hm' w i)).len) := by
    intro j
    rw [hy_w, ht_eq]
    have hj : (⟨0 + j.1, by omega⟩ : Fin (collectGeAtoms X'.formula).length) = j := by
      ext; simp
    rw [hj]; dsimp only [t]; exact decide_eq_true_iff
  rcases zeroExclVal_of_true_bits X' hm' w X'.formula 0 (by omega) hmatch with
    ⟨hexcl, hrows_ge⟩
  have hval : proposedFormulaVal X' hm' w X'.formula 0 (by omega) = true :=
    (proposedFormulaVal_iff X' hm' w X'.formula 0 (by omega) hexcl hrows_ge).mpr
      (by rwa [hy_w])
  suffices h : WeakRowStrictWitness (witnessLen X') w (toWeakRowSystemMain X' hm') by
    rcases h with ⟨hni, hacc, hrows⟩
    exact ⟨fun i => w ⟨i.1, Nat.lt_of_lt_of_eq i.2 hni⟩, hacc, fun j => hrows j.1 j.2⟩
  change WeakRowStrictWitness (witnessLen X') w (toWeakRowSystemMainSpec X' hm').1
  dsimp only [toWeakRowSystemMainSpec]
  rw [apply_dite (fun x : { S : WeakRowSystem // S.Accepted ↔ PLLETR.Accepted X' } =>
    WeakRowStrictWitness (witnessLen X') w x.1)]
  split_ifs with hk
  · refine ⟨CircuitBuilder.toBoolCircuit_numInputs _, ?_, ?_⟩
    · dsimp only
      let r1 := buildValidSel X' (CircuitBuilder.empty (witnessLen X'))
      let r2 := buildFormula X' hm' r1.cb' X'.formula 0 (by omega) (fun _ h => h)
      let r3 := r2.cb'.mkAnd r1.wire r2.exclW (Nat.lt_of_lt_of_le r1.lt r2.ext.1) r2.exclLt
        (spec₁ := validSelSpec X') (spec₂ := fun w => r2.cb'.eval w r2.exclW r2.exclLt)
        (fun w => by rw [r2.ext.2 w r1.wire r1.lt, r1.correct w]) (fun _ => rfl)
      let r4 := r3.cb'.mkAnd r3.wire r2.valW r3.lt (Nat.lt_of_lt_of_le r2.valLt r3.ext.1)
        (spec₁ := fun w => validSelSpec X' w && r2.cb'.eval w r2.exclW r2.exclLt)
        (spec₂ := fun w => r2.cb'.eval w r2.valW r2.valLt)
        r3.correct (fun w => r3.ext.2 w r2.valW r2.valLt)
      generalize hr5 : r4.cb'.mkConstVec (uniformBitWidth X') 0 = r5
      let r6 := r5.cb'.mkConst false
      let eAccFinal := r5.ext.trans r6.ext
      change r6.cb'.eval w r4.wire (Nat.lt_of_lt_of_le r4.lt eAccFinal.1) = true
      rw [eAccFinal.2 w r4.wire r4.lt, r4.correct w, Bool.and_eq_true, Bool.and_eq_true,
        r2.exclCor w hv, r2.valCor w hv]
      exact ⟨⟨hv, hexcl⟩, hval⟩
    · dsimp only
      intro j hj
      let r1 := buildValidSel X' (CircuitBuilder.empty (witnessLen X'))
      let r2 := buildFormula X' hm' r1.cb' X'.formula 0 (by omega) (fun _ h => h)
      let r3 := r2.cb'.mkAnd r1.wire r2.exclW (Nat.lt_of_lt_of_le r1.lt r2.ext.1) r2.exclLt
        (spec₁ := validSelSpec X') (spec₂ := fun w => r2.cb'.eval w r2.exclW r2.exclLt)
        (fun w => by rw [r2.ext.2 w r1.wire r1.lt, r1.correct w]) (fun _ => rfl)
      let r4 := r3.cb'.mkAnd r3.wire r2.valW r3.lt (Nat.lt_of_lt_of_le r2.valLt r3.ext.1)
        (spec₁ := fun w => validSelSpec X' w && r2.cb'.eval w r2.exclW r2.exclLt)
        (spec₂ := fun w => r2.cb'.eval w r2.valW r2.valLt)
        r3.correct (fun w => r3.ext.2 w r2.valW r2.valLt)
      generalize hr5 : r4.cb'.mkConstVec (uniformBitWidth X') 0 = r5
      let r6 := r5.cb'.mkConst false
      let eAccFinal := r5.ext.trans r6.ext
      let eFormFinal := (r3.ext.trans r4.ext).trans eAccFinal
      refine evalRow_lit_pos X' hm' r2.cb' r6.cb' eFormFinal r4.wire
        (Nat.lt_of_lt_of_le r4.lt eAccFinal.1) r2.rows hk r2.rowsLt
        (fun j => by
          have h := r2.rowsNonempty (r2.rows[j.1]'j.2) (List.getElem_mem j.2)
          rw [List.length_map, List.length_attach]; exact h)
        w j hj ?_
      have hcor := r2.rowsCor w hv ⟨j, hj⟩
      rw [hcor, hy_w]
      have hj_ge : j < (collectGeAtoms X'.formula).length := by
        rw [← r2.rowsLen]; exact hj
      let j' : Fin (collectGeAtoms X'.formula).length := ⟨j, hj_ge⟩
      have hj0 : (⟨0 + j, by omega⟩ : Fin (collectGeAtoms X'.formula).length) = j' := by
        ext; simp [j']
      rw [hj0, ht_eq]
      set val := ((collectGeAtoms X'.formula)[j'.1]'j'.2).eval y
      have hnz : val ≠ 0 := hy_nz j'
      change 0 < (if decide (0 ≤ val) then (1 : ℝ) else -1) * val
      by_cases hpos : 0 ≤ val
      · simp only [decide_eq_true hpos, ↓reduceIte, one_mul]
        exact lt_of_le_of_ne hpos (Ne.symm hnz)
      · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
        linarith [lt_of_not_ge hpos]
  · exfalso
    apply hk
    rw [(buildFormula X' hm' (buildValidSel X' (CircuitBuilder.empty (witnessLen X'))).cb'
      X'.formula 0 (by omega) (fun _ h => h)).rowsLen]
    exact hge'

/-- **Strict Row Positivity**: Whenever `PLLETR.Accepted X`, `toWeakRowSystem (strictifyPLLETR X)`
admits an accepting witness `w` on which **every** row evaluates strictly positively (`0 < S.evalRow w j`). -/
theorem strictifyPLLETR_weakRow_strict (X : PLLETRInstance) (hacc : PLLETR.Accepted X) :
    let S := toWeakRowSystem (strictifyPLLETR X)
    ∃ w : Fin S.circuit.numInputs → Bool,
      S.circuit.evalWire w S.accWire.1 S.accWire.2 = true ∧
      ∀ j : Fin S.k, 0 < S.evalRow w j := by
  rcases strictifyPLLETR_ge_one X with ⟨hm', hn', hge'⟩
  rcases strictifyPLLETR_accepted_nonzero X hacc with ⟨y, hy_dom, hy_eval, hy_nz⟩
  have hn0 : (strictifyPLLETR X).n ≠ 0 := by omega
  have hto : toWeakRowSystem (strictifyPLLETR X) = toWeakRowSystemMain (strictifyPLLETR X) hm' := by
    unfold toWeakRowSystem
    rw [dif_neg hn0, dif_pos hm']
  change ∃ w : Fin (toWeakRowSystem (strictifyPLLETR X)).circuit.numInputs → Bool,
    (toWeakRowSystem (strictifyPLLETR X)).circuit.evalWire w
      (toWeakRowSystem (strictifyPLLETR X)).accWire.1
      (toWeakRowSystem (strictifyPLLETR X)).accWire.2 = true ∧
    ∀ j : Fin (toWeakRowSystem (strictifyPLLETR X)).k,
      0 < (toWeakRowSystem (strictifyPLLETR X)).evalRow w j
  rw [hto]
  exact toWeakRowSystemMain_strict_of_nonzero (strictifyPLLETR X) hm' hge' y hy_dom hy_eval hy_nz

private lemma pairedWord_strict_of_weakRow_strict (S : WeakRowSystem)
    (wS : Fin S.circuit.numInputs → Bool)
    (haccS : S.circuit.evalWire wS S.accWire.1 S.accWire.2 = true)
    (hrowsS : ∀ j : Fin S.k, 0 < S.evalRow wS j) :
    let W := compileWeakRowSystem S
    ∃ b : Fin W.n → Bool,
      W.AcceptsChoice W.height b ∧
      (∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0) ∧
      (W.fwdState W.height b W.n le_rfl).1.re < 0 := by
  let M := chooseM S
  have hM : 4 ≤ M := chooseM_ge_four S
  let W := compileWeakRowSystem S
  let compiled := compileSchedCircuit S M S.circuit (fullSched S)
  let C_ext := compiled.1
  let cItems := compiled.2
  let n_aux := circuitCodeAuxCount C_ext
  let n₀ := (buildOrigLevels S M 1 C_ext.numWires cItems).length
  let Λ_nat := 10 ^ 7 * (2 * (n_aux + n₀) + 2)
  let T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
  let origLevels := buildOrigLevels S M T_off C_ext.numWires cItems
  have hlen : origLevels.length = n₀ :=
    buildOrigLevels_length_indep S M T_off 1 C_ext.numWires cItems
  have hT_pos : (0 : ℝ) < (T_off : ℝ) := by
    have hct := countTerms_fullSched_pos S
    have h2 : 0 < 2 ^ (bitWidth S M + 2) := by positivity
    have hL : 0 < Λ_nat := by dsimp only [Λ_nat]; omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h2 hct) hL
  let assign : Fin n₀ → WireAssign C_ext.numWires :=
    fun i => (origLevels[i.1]'(by omega)).assign
  let accExt : Fin C_ext.numWires :=
    ⟨S.accWire.1, by
      rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
      exact hext.lt_numWires S.accWire.2⟩
  rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
  let w : Fin C_ext.numInputs → Bool := fun j => wS ⟨j.1, by rw [← hext.hInputs]; exact j.2⟩
  have haccExt : C_ext.evalWire w accExt.1 accExt.2 = true := by
    have h1 := hext.evalIdx_eq_of_eq w S.accWire.2
    rw [C_ext.evalIdx_of_lt w accExt.2, S.circuit.evalIdx_of_lt _ S.accWire.2] at h1
    have hw_eq : (fun j : Fin S.circuit.numInputs => w ⟨j.1, by rw [hext.hInputs]; exact j.2⟩) = wS := by
      funext j; rfl
    rw [hw_eq] at h1
    rw [h1]; exact haccS
  let b_orig : Fin n₀ → Bool := fun i =>
    match assign i with
    | .wire idx => C_ext.evalWire w idx.1 idx.2
    | _ => false
  have hcode := (rotation_code_circuit C_ext accExt assign hM).2.2.2.2.2 b_orig
  have hcond : (∀ i : Fin n₀, assign i = .fixedZero → b_orig i = false) ∧
      (∃ w' : Fin C_ext.numInputs → Bool, C_ext.evalWire w' accExt.1 accExt.2 = true ∧
        ∀ (i : Fin n₀) (idx : Fin C_ext.numWires),
          assign i = .wire idx → b_orig i = C_ext.evalWire w' idx.1 idx.2) := by
    refine ⟨fun i hi => by simp [b_orig, hi], ⟨w, haccExt, fun i idx hi => by simp [b_orig, hi]⟩⟩
  rcases hcode.mpr hcond with ⟨b_aux, hprod⟩
  let b : Fin W.n → Bool := combineBits b_aux b_orig
  have hagree : AgreesWithWire origLevels n_aux
      (fun i => if h : i < W.n then b ⟨i, h⟩ else false) (C_ext.evalIdx w) := by
    intro i hi
    have hi0 : i < n₀ := by omega
    have hiW : n_aux + i < W.n := by change n_aux + i < n_aux + n₀; omega
    simp only [hiW, ↓reduceDIte]
    have hb_eq : b ⟨n_aux + i, hiW⟩ = b_orig ⟨i, hi0⟩ := by
      have hnot : ¬ (n_aux + i < n_aux) := by omega
      change (if h : n_aux + i < n_aux then b_aux ⟨n_aux + i, h⟩
        else b_orig ⟨n_aux + i - n_aux, by omega⟩) = b_orig ⟨i, hi0⟩
      rw [dif_neg hnot]
      exact congrArg b_orig (Fin.ext (Nat.add_sub_cancel_left n_aux i))
    rw [hb_eq]
    cases ha : origLevels[i].assign with
    | unassigned => trivial
    | fixedZero => dsimp only; simp [b_orig, assign, ha]
    | wire idx => dsimp only; simp [b_orig, assign, ha, C_ext.evalIdx_of_lt w idx.2]
  rcases execMotions_origLevels S hM W.height b w hagree with ⟨hext', hmk, _, _, hfin_re⟩
  have hw_eq' : (fun j : Fin S.circuit.numInputs => w ⟨j.1, by rw [hext'.hInputs]; exact j.2⟩) = wS := by
    funext j; rfl
  have hmk_lt : ∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0 := by
    intro i hi
    rcases (hmk i hi).2.2 with ⟨j, _, hre⟩
    change ((compileWordAt S M hM).fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0
    rw [hre, hw_eq']
    exact div_neg_of_neg_of_pos (by linarith [hrowsS j]) hT_pos
  have hfin_lt : (W.fwdState W.height b W.n le_rfl).1.re < 0 := by
    change ((compileWordAt S M hM).fwdState W.height b (compileWordAt S M hM).n le_rfl).1.re < 0
    rw [hfin_re, hw_eq']
    have hlast : (S.k - 1) < S.k := Nat.sub_lt S.hk Nat.zero_lt_one
    exact div_neg_of_neg_of_pos (by linarith [hrowsS ⟨S.k - 1, hlast⟩]) hT_pos
  have hterm : (W.terminalState W.height b).2 = 1 := by
    rw [PairedReturnWord.terminalState_snd]
    exact hprod
  exact ⟨b, ⟨fun i hi => le_of_lt (hmk_lt i hi), le_of_lt hfin_lt, hterm⟩, hmk_lt, hfin_lt⟩

/-- **Strict Wall Clearances in `PairedReturnWord`**: Compiling the strictified `PLL-ETR`
instance yields a `PairedReturnWord` that preserves acceptance and, on every accepted
instance, admits a witness choice `b` with **strictly negative** horizontal coordinates (`< 0`)
at every marked level and at the terminal forward state. -/
theorem compileStrictPLLETR_strict_marks (X : PLLETRInstance) :
    let W := compileWeakRowSystem (toWeakRowSystem (strictifyPLLETR X))
    (W.Accepted W.height ↔ PLLETR.Accepted X) ∧
    (PLLETR.Accepted X →
      ∃ b : Fin W.n → Bool,
        W.AcceptsChoice W.height b ∧
        (∀ i ∈ W.marked, (W.fwdState W.height b i.1 (Nat.le_of_lt i.2)).1.re < 0) ∧
        (W.fwdState W.height b W.n le_rfl).1.re < 0) := by
  let S := toWeakRowSystem (strictifyPLLETR X)
  let W := compileWeakRowSystem S
  refine ⟨?_, ?_⟩
  · exact (pairedWord_accepted_iff S).trans
      ((normalForm_accepted_iff (strictifyPLLETR X)).trans (strictifyPLLETR_accepted_iff X))
  · intro hacc
    rcases strictifyPLLETR_weakRow_strict X hacc with ⟨wS, haccS, hrowsS⟩
    exact pairedWord_strict_of_weakRow_strict S wS haccS hrowsS

/-! ## 5. Polynomial Size Bound -/

private lemma natBitLen_normSq_le (u : IntVec2) :
    natBitLen u.normSq ≤ 2 * intVec2BitLen u + 3 := by
  have h1 := natBitLen_mul_le' u.a.natAbs u.a.natAbs
  have h2 := natBitLen_mul_le' u.b.natAbs u.b.natAbs
  have h3 := natBitLen_add_le' (u.a.natAbs * u.a.natAbs) (u.b.natAbs * u.b.natAbs)
  unfold IntVec2.normSq intVec2BitLen intBitLen
  simp only [pow_two]
  omega

private lemma sum_ite_eq_const_le (N i c : ℕ) :
    (∑ r : Fin N, if r.1 = i then c else 0) ≤ c := by
  by_cases hi : i < N
  · have heq : (∑ r : Fin N, if r.1 = i then c else 0) = c := by
      calc (∑ r : Fin N, if r.1 = i then c else 0)
          = ∑ r : Fin N, (if r = ⟨i, hi⟩ then c else 0) := by
            apply Finset.sum_congr rfl
            intro r _
            by_cases h : r.1 = i
            · have hr : r = ⟨i, hi⟩ := Fin.ext h
              rw [if_pos h, if_pos hr]
            · have hr : r ≠ ⟨i, hi⟩ := fun heq => h (congrArg Fin.val heq)
              rw [if_neg h, if_neg hr]
        _ = c := by simp
    exact le_of_eq heq
  · have hz : ∀ r : Fin N, (if r.1 = i then c else 0) = 0 := by
      intro r
      have hne : r.1 ≠ i := fun h => hi (h ▸ r.2)
      simp [hne]
    simp [hz]

private lemma sparsePolySize_varMinusOne (N i : ℕ) :
    sparsePolySize (varMinusOne N i) ≤ 2 * N + 9 := by
  unfold varMinusOne sparsePolySize sparseMonomialSize
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum1 := sum_ite_eq_const_le N i 1
  have hsum2 : (∑ _ : Fin N, (0 : ℕ)) = 0 := by simp
  have hc1 : intBitLen 1 = 2 := by unfold intBitLen natBitLen; norm_num
  have hc2 : intBitLen (-1) = 2 := by unfold intBitLen natBitLen; norm_num
  rw [hsum2, hc1, hc2]
  omega

private lemma sparsePolySize_varPlusOne (N i : ℕ) :
    sparsePolySize (varPlusOne N i) ≤ 2 * N + 9 := by
  unfold varPlusOne sparsePolySize sparseMonomialSize
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum1 := sum_ite_eq_const_le N i 1
  have hsum2 : (∑ _ : Fin N, (0 : ℕ)) = 0 := by simp
  have hc1 : intBitLen 1 = 2 := by unfold intBitLen natBitLen; norm_num
  rw [hsum2, hc1]
  omega

private lemma sparsePolySize_varSqMinusNat (N i : ℕ) (u : IntVec2) :
    sparsePolySize (varSqMinusNat N i u.normSq) ≤ 2 * N + 2 * intVec2BitLen u + 12 := by
  unfold varSqMinusNat sparsePolySize sparseMonomialSize
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum1 := sum_ite_eq_const_le N i 2
  have hsum2 : (∑ _ : Fin N, (0 : ℕ)) = 0 := by simp
  have hc1 : intBitLen 1 = 2 := by unfold intBitLen natBitLen; norm_num
  have hc2 : intBitLen (-(u.normSq : ℤ)) ≤ 2 * intVec2BitLen u + 4 := by
    unfold intBitLen
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have := natBitLen_normSq_le u
    omega
  rw [hsum2, hc1]
  omega

private lemma qfFormulaSize_domVarFormula (N i : ℕ) (pairs : List IntVec2) :
    qfFormulaSize (domVarFormula N pairs i) ≤
      1 + pairs.length * (2 * N + 14) + 2 * (pairs.map intVec2BitLen).sum := by
  have hgen : ∀ (l : List IntVec2) (b : QFFormula N),
      qfFormulaSize (l.foldl (fun acc u => .or acc (.atom (.eqZero (varSqMinusNat N i u.normSq)))) b) ≤
        qfFormulaSize b + l.length * (2 * N + 14) + 2 * (l.map intVec2BitLen).sum := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons u us ih =>
      intro b
      simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
      have h1 := ih (.or b (.atom (.eqZero (varSqMinusNat N i u.normSq))))
      have h2 := sparsePolySize_varSqMinusNat N i u
      have h3 : qfFormulaSize (.or b (.atom (.eqZero (varSqMinusNat N i u.normSq)))) =
          1 + qfFormulaSize b + (1 + sparsePolySize (varSqMinusNat N i u.normSq)) := rfl
      have hmul : (us.length + 1) * (2 * N + 14) = us.length * (2 * N + 14) + (2 * N + 14) := by ring
      omega
  exact hgen pairs (.const false)

private lemma qfFormulaSize_domFormula (N n : ℕ) (pairs : List IntVec2) :
    qfFormulaSize (domFormula N pairs n) ≤
      1 + n * (2 + pairs.length * (2 * N + 14) + 2 * (pairs.map intVec2BitLen).sum) := by
  have hgen : ∀ (l : List ℕ) (b : QFFormula N),
      qfFormulaSize (l.foldl (fun acc i => .and acc (domVarFormula N pairs i)) b) ≤
        qfFormulaSize b + l.length * (2 + pairs.length * (2 * N + 14) + 2 * (pairs.map intVec2BitLen).sum) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons i is ih =>
      intro b
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (.and b (domVarFormula N pairs i))
      have h2 := qfFormulaSize_domVarFormula N i pairs
      have h3 : qfFormulaSize (.and b (domVarFormula N pairs i)) =
          1 + qfFormulaSize b + qfFormulaSize (domVarFormula N pairs i) := rfl
      have hmul : (is.length + 1) * (2 + pairs.length * (2 * N + 14) + 2 * (pairs.map intVec2BitLen).sum) =
          is.length * (2 + pairs.length * (2 * N + 14) + 2 * (pairs.map intVec2BitLen).sum) +
          (2 + pairs.length * (2 * N + 14) + 2 * (pairs.map intVec2BitLen).sum) := by ring
      omega
  have h := hgen (List.range n) (.const true)
  simpa [domFormula, qfFormulaSize] using h

private lemma sparseMonomialSize_liftMon (N : ℕ) {n : ℕ} (hn : n ≤ N) (mon : SparseMonomial n) :
    sparseMonomialSize (liftMon N hn mon) ≤ sparseMonomialSize mon + N := by
  unfold sparseMonomialSize liftMon liftExps
  dsimp only
  have hsum : (∑ r : Fin N, if h : r.1 < n then mon.exps ⟨r.1, h⟩ else 0) =
      ∑ i : Fin n, mon.exps i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.1 < n)]
    have hz : (∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.1 < n),
        if h : r.1 < n then mon.exps ⟨r.1, h⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hnot : ¬ r.1 < n := (Finset.mem_filter.mp hr).2
      simp [hnot]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun (i : Fin n) _ => ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp)
  rw [hsum]
  omega

private lemma sparsePolySize_liftPoly (N : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) :
    sparsePolySize (liftPoly N hn f) ≤ (N + 1) * sparsePolySize f := by
  unfold liftPoly sparsePolySize
  induction f with
  | nil => simp
  | cons mon ms ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have hm := sparseMonomialSize_liftMon N hn mon
    have h1 : 1 ≤ sparseMonomialSize mon := by unfold sparseMonomialSize; omega
    nlinarith

private lemma sparsePolySize_strictGePoly (N v : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) :
    sparsePolySize (strictGePoly N v hn f) ≤ 2 * (N + 2) * sparsePolySize f + 2 * N + 11 := by
  unfold strictGePoly
  have hflat : ∀ (l : List (SparseMonomial N)),
      ((l.flatMap (mulVarPlusOneMon N v)).map sparseMonomialSize).sum ≤
        2 * (l.map sparseMonomialSize).sum + 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons mon ms ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      have hmon : ((mulVarPlusOneMon N v mon).map sparseMonomialSize).sum ≤
          2 * sparseMonomialSize mon + 1 := by
        simp only [mulVarPlusOneMon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, sparseMonomialSize]
        have hsum : (∑ r : Fin N, if r.1 = v then mon.exps r + 1 else mon.exps r) ≤
            (∑ r : Fin N, mon.exps r) + 1 := by
          have hle : ∀ r : Fin N,
              (if r.1 = v then mon.exps r + 1 else mon.exps r) ≤
                mon.exps r + (if r.1 = v then 1 else 0) := by
            intro r; split_ifs <;> omega
          calc (∑ r : Fin N, if r.1 = v then mon.exps r + 1 else mon.exps r)
              ≤ ∑ r : Fin N, (mon.exps r + (if r.1 = v then 1 else 0)) :=
                Finset.sum_le_sum (fun r _ => hle r)
            _ = (∑ r : Fin N, mon.exps r) + (∑ r : Fin N, if r.1 = v then 1 else 0) :=
                Finset.sum_add_distrib
            _ ≤ (∑ r : Fin N, mon.exps r) + 1 := by
                have h1 := sum_ite_eq_const_le N v 1
                omega
        omega
      omega
  have h1 := hflat (liftPoly N hn f)
  have h2 := sparsePolySize_liftPoly N hn f
  have h2' : ((liftPoly N hn f).map sparseMonomialSize).sum ≤ (N + 1) * sparsePolySize f := by
    calc ((liftPoly N hn f).map sparseMonomialSize).sum
        ≤ 1 + ((liftPoly N hn f).map sparseMonomialSize).sum := Nat.le_add_left _ _
      _ = sparsePolySize (liftPoly N hn f) := rfl
      _ ≤ (N + 1) * sparsePolySize f := h2
  have hlen : (liftPoly N hn f).length = f.length := by simp [liftPoly]
  have hfirst : (((liftPoly N hn f).flatMap (mulVarPlusOneMon N v)).map sparseMonomialSize).sum ≤
      2 * ((N + 1) * sparsePolySize f) + 2 * f.length := by
    rw [hlen] at h1; omega
  have hsecond : ([⟨1, fun _ => 0⟩, ⟨-1, fun r => if r.1 = v then 1 else 0⟩].map
      (sparseMonomialSize : SparseMonomial N → ℕ)).sum ≤ 2 * N + 8 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sparseMonomialSize]
    have hsum1 : (∑ _ : Fin N, (0 : ℕ)) = 0 := by simp
    have hsum2 := sum_ite_eq_const_le N v 1
    have hc1 : intBitLen 1 = 2 := by unfold intBitLen natBitLen; norm_num
    have hc2 : intBitLen (-1) = 2 := by unfold intBitLen natBitLen; norm_num
    rw [hsum1, hc1, hc2]
    omega
  have hflen : f.length ≤ sparsePolySize f := by
    unfold sparsePolySize
    have h3 : f.length ≤ (f.map sparseMonomialSize).sum := by
      clear h1 h2 h2' hfirst hsecond hlen
      induction f with
      | nil => simp
      | cons mon ms ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hm : 1 ≤ sparseMonomialSize mon := by unfold sparseMonomialSize; omega
        omega
    omega
  have hring : 2 * ((N + 1) * sparsePolySize f) + 2 * sparsePolySize f =
      2 * (N + 2) * sparsePolySize f := by ring
  calc sparsePolySize (strictGePoly N v hn f)
      = 1 + ((((liftPoly N hn f).flatMap (mulVarPlusOneMon N v)).map sparseMonomialSize).sum +
          ([⟨1, fun _ => 0⟩, ⟨-1, fun r => if r.1 = v then 1 else 0⟩].map
            (sparseMonomialSize : SparseMonomial N → ℕ)).sum) := by
          unfold strictGePoly sparsePolySize
          rw [List.map_append, List.sum_append]
    _ ≤ 1 + ((2 * ((N + 1) * sparsePolySize f) + 2 * f.length) + (2 * N + 8)) := by omega
    _ ≤ 2 * (N + 2) * sparsePolySize f + 2 * N + 11 := by omega

private lemma qfFormulaSize_strictifySubformula (N : ℕ) {n : ℕ} (hn : n ≤ N) (φ : QFFormula n)
    (geOff : ℕ) :
    qfFormulaSize (strictifySubformula N hn φ geOff).1 +
      qfFormulaSize (strictifySubformula N hn φ geOff).2.1 ≤
      (10 * N + 50) * qfFormulaSize φ := by
  induction φ generalizing geOff with
  | atom a =>
    cases a with
    | eqZero f =>
      simp only [strictifySubformula, qfFormulaSize]
      have h1 := sparsePolySize_liftPoly N hn f
      have hf : 1 ≤ sparsePolySize f := by unfold sparsePolySize; omega
      nlinarith
    | geZero f =>
      simp only [strictifySubformula, qfFormulaSize, sideAtom]
      have h1 := sparsePolySize_strictGePoly N (n + 1 + geOff) hn f
      have h2 := sparsePolySize_liftPoly N hn f
      have h3 := sparsePolySize_varPlusOne N (n + 1 + geOff)
      have h4 := sparsePolySize_varMinusOne N (n + 1 + geOff)
      have hf : 1 ≤ sparsePolySize f := by unfold sparsePolySize; omega
      nlinarith
  | const b =>
    simp [strictifySubformula, qfFormulaSize]
  | not ψ ih =>
    simp only [strictifySubformula, qfFormulaSize]
    have h := ih geOff
    have hring : (10 * N + 50) * (1 + qfFormulaSize ψ) =
        (10 * N + 50) + (10 * N + 50) * qfFormulaSize ψ := by ring
    omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [strictifySubformula, qfFormulaSize]
    have h1 := ih₁ geOff
    have h2 := ih₂ (geOff + (strictifySubformula N hn ψ₁ geOff).2.2)
    have hring : (10 * N + 50) * (1 + qfFormulaSize ψ₁ + qfFormulaSize ψ₂) =
        (10 * N + 50) + (10 * N + 50) * qfFormulaSize ψ₁ + (10 * N + 50) * qfFormulaSize ψ₂ := by ring
    omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [strictifySubformula, qfFormulaSize]
    have h1 := ih₁ geOff
    have h2 := ih₂ (geOff + (strictifySubformula N hn ψ₁ geOff).2.2)
    have hring : (10 * N + 50) * (1 + qfFormulaSize ψ₁ + qfFormulaSize ψ₂) =
        (10 * N + 50) + (10 * N + 50) * qfFormulaSize ψ₁ + (10 * N + 50) * qfFormulaSize ψ₂ := by ring
    omega

private lemma geCount_le_qfFormulaSize {n : ℕ} (φ : QFFormula n) :
    (collectGeAtoms φ).length ≤ qfFormulaSize φ := by
  induction φ with
  | atom a => cases a <;> simp [collectGeAtoms, qfFormulaSize]
  | const b => simp [collectGeAtoms, qfFormulaSize]
  | not ψ ih => simp [collectGeAtoms, qfFormulaSize]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [collectGeAtoms, qfFormulaSize]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [collectGeAtoms, qfFormulaSize]; omega

/-- **Polynomial Size Bound**: `Sized.bitSize (strictifyPLLETR X)` is bounded by a cubic
polynomial in `Sized.bitSize X + 1`. -/
theorem strictifyPLLETR_size_bound :
    ∃ C d : ℕ, ∀ X : PLLETRInstance,
      Sized.bitSize (strictifyPLLETR X) ≤ C * (Sized.bitSize X + 1) ^ d := by
  refine ⟨200, 3, fun X => ?_⟩
  set S := Sized.bitSize X
  have hS_def : S = 1 + X.m + X.n + (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) + qfFormulaSize X.formula := rfl
  have h1_cube : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow 3 (S + 1) (Nat.succ_pos S)
  have hmon1 : sparseMonomialSize (⟨1, fun _ => 0⟩ : SparseMonomial 1) = 4 := by
    unfold sparseMonomialSize intBitLen natBitLen
    simp
  have hfixedTrue : Sized.bitSize fixedTruePLLETR ≤ 20 := by
    simp only [Sized.bitSize, fixedTruePLLETR, unitPair, intVec2BitLen, intBitLen, natBitLen,
      qfFormulaSize, constOnePoly, sparsePolySize, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hmon1]
    norm_num
  have hfixedFalse : Sized.bitSize fixedFalsePLLETR ≤ 25 := by
    simp only [Sized.bitSize, fixedFalsePLLETR, unitPair, intVec2BitLen, intBitLen, natBitLen,
      qfFormulaSize, constOnePoly, sparsePolySize, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hmon1]
    norm_num
  by_cases hm : X.m = 0
  · by_cases hn : X.n = 0
    · by_cases hzero : evalZeroVarFormula (hn ▸ X.formula) = true
      · have hX' : strictifyPLLETR X = fixedTruePLLETR := by
          unfold strictifyPLLETR; rw [dif_pos hm, dif_pos hn, if_pos hzero]
        rw [hX']
        omega
      · have hX' : strictifyPLLETR X = fixedFalsePLLETR := by
          unfold strictifyPLLETR; rw [dif_pos hm, dif_pos hn, if_neg hzero]
        rw [hX']
        omega
    · have hX' : strictifyPLLETR X = fixedFalsePLLETR := by
        unfold strictifyPLLETR; rw [dif_pos hm, dif_neg hn]
      rw [hX']
      omega
  · have hX' : strictifyPLLETR X = strictifyPLLETRMain X := by
      unfold strictifyPLLETR; rw [dif_neg hm]
    rw [hX']
    let kGe := (collectGeAtoms X.formula).length
    let N' := X.n + kGe + 1
    let hn : X.n ≤ N' := by omega
    dsimp only [Sized.bitSize, strictifyPLLETRMain]
    have hkGe : kGe ≤ qfFormulaSize X.formula := geCount_le_qfFormulaSize X.formula
    have hN'_le : N' ≤ 2 * S + 1 := by omega
    have hvecs_sum : (∑ e : Fin (X.m + 1), intVec2BitLen (consPair unitPair X.pairs e)) =
        intVec2BitLen unitPair + ∑ e : Fin X.m, intVec2BitLen (X.pairs e) := by
      rw [Fin.sum_univ_succ]
      have h0 : consPair unitPair X.pairs 0 = unitPair := consPair_zero unitPair X.pairs
      have hs : ∀ e : Fin X.m, consPair unitPair X.pairs e.succ = X.pairs e :=
        fun e => consPair_succ unitPair X.pairs e
      simp only [h0, hs]
    have hunit_bl : intVec2BitLen unitPair = 4 := by
      unfold unitPair intVec2BitLen intBitLen natBitLen; norm_num
    have hlist_sum : ((List.ofFn X.pairs).map intVec2BitLen).sum =
        ∑ e : Fin X.m, intVec2BitLen (X.pairs e) := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    have hdom : qfFormulaSize (domFormula N' (List.ofFn X.pairs) X.n) ≤
        1 + X.n * (2 + X.m * (2 * N' + 14) + 2 * S) := by
      have h := qfFormulaSize_domFormula N' X.n (List.ofFn X.pairs)
      rw [List.length_ofFn, hlist_sum] at h
      have hsum_le : ∑ e : Fin X.m, intVec2BitLen (X.pairs e) ≤ S := by omega
      nlinarith
    have hdom_cube : qfFormulaSize (domFormula N' (List.ofFn X.pairs) X.n) ≤ 21 * (S + 1) ^ 3 := by
      have hm_le : X.m ≤ S + 1 := by omega
      have hn_le : X.n ≤ S + 1 := by omega
      have h1 : 2 + X.m * (2 * N' + 14) + 2 * S ≤ 20 * (S + 1) ^ 2 := by nlinarith
      nlinarith
    have hsub := qfFormulaSize_strictifySubformula N' hn X.formula 0
    have hsub_le : qfFormulaSize (strictifySubformula N' hn X.formula 0).1 +
        qfFormulaSize (strictifySubformula N' hn X.formula 0).2.1 ≤ 70 * (S + 1) ^ 2 := by
      have hf : qfFormulaSize X.formula ≤ S := by omega
      nlinarith
    have hvar : sparsePolySize (varMinusOne N' X.n) ≤ 2 * N' + 9 := sparsePolySize_varMinusOne N' X.n
    have hconst1 : sparsePolySize (constOnePoly N') = N' + 4 := by
      unfold constOnePoly sparsePolySize sparseMonomialSize
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsum : (∑ _ : Fin N', (0 : ℕ)) = 0 := by simp
      have hc : intBitLen 1 = 2 := by unfold intBitLen natBitLen; norm_num
      rw [hsum, hc]
      omega
    have hS_sq : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := by
      have h1 : 1 ≤ S + 1 := by omega
      nlinarith
    have hS1 : S + 1 ≤ (S + 1) ^ 3 := by
      have h1 : 1 ≤ S + 1 := by omega
      nlinarith
    simp only [qfFormulaSize]
    nlinarith

/-! ## 6. `PolyTM` Computability under `encodePLLETRStd` -/

section PolyTMImpl

private lemma encodePLLETRStd_split (X : PLLETRInstance) :
    encodePLLETRStd X =
      encNat X.m ++ (encList encIntVec2 (List.ofFn X.pairs) ++
        (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))) := by
  unfold encodePLLETRStd encFinFun
  rw [← encUQFFormula_uQFFormulaOf, List.append_assoc, List.append_assoc]

private lemma std_m_polyTM : PolyTM encodePLLETRStd encNat (fun X => X.m) := by
  let eRest := fun X : PLLETRInstance =>
    encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let ePair : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eRest p.2
  have h1 : PolyTM encodePLLETRStd ePair (fun X => (X.m, X)) :=
    PolyTM.reindex encodePLLETRStd_split
  have h2 := PolyTM.comp' h1 (splitEncNat.fst_concat (eb := eRest))
  exact PolyTM.of_eq (fun _ => rfl) h2

private lemma std_pairs_polyTM :
    PolyTM encodePLLETRStd (encList encIntVec2) (fun X => List.ofFn X.pairs) := by
  let eT1 := fun X : PLLETRInstance =>
    encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  have h1 : PolyTM encodePLLETRStd eT1 id := by
    have h0 : PolyTM encodePLLETRStd eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETRStd_split
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eP2 (fun X => (List.ofFn X.pairs, X)) := PolyTM.reindex (fun _ => rfl)
  have h3 := PolyTM.comp' (PolyTM.comp' h1 h2) ((splitEncList splitEncIntVec2).fst_concat (eb := eT2))
  exact PolyTM.of_eq (fun _ => rfl) h3

private lemma std_nU_polyTM : PolyTM encodePLLETRStd encUnary (fun X => X.n) := by
  let eT1 := fun X : PLLETRInstance =>
    encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encUnary p.1 ++ encUQFFormula p.2
  have h1 : PolyTM encodePLLETRStd eT1 id := by
    have h0 : PolyTM encodePLLETRStd eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETRStd_split
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp'
      (PolyTM.reindex (eb := eP2) (f := fun X : PLLETRInstance => (List.ofFn X.pairs, X)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encUnary (fun X => X.n) := by
    have h3' := PolyTM.comp'
      (PolyTM.reindex (eb := eP3) (f := fun X : PLLETRInstance => (X.n, uQFFormulaOf X.formula)) (fun _ => rfl))
      (splitEncUnary.fst_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

private lemma std_n_polyTM : PolyTM encodePLLETRStd encNat (fun X => X.n) :=
  PolyTM.toNat_of std_nU_polyTM

private lemma std_uFormula_polyTM :
    PolyTM encodePLLETRStd encUQFFormula (fun X => uQFFormulaOf X.formula) := by
  let eT1 := fun X : PLLETRInstance =>
    encList encIntVec2 (List.ofFn X.pairs) ++ (encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula))
  let eT2 := fun X : PLLETRInstance => encUnary X.n ++ encUQFFormula (uQFFormulaOf X.formula)
  let eP1 : ℕ × PLLETRInstance → List Bool := fun p => encNat p.1 ++ eT1 p.2
  let eP2 : List IntVec2 × PLLETRInstance → List Bool := fun p => encList encIntVec2 p.1 ++ eT2 p.2
  let eP3 : ℕ × UQFFormula → List Bool := fun p => encUnary p.1 ++ encUQFFormula p.2
  have h1 : PolyTM encodePLLETRStd eT1 id := by
    have h0 : PolyTM encodePLLETRStd eP1 (fun X => (X.m, X)) := PolyTM.reindex encodePLLETRStd_split
    have h1' := PolyTM.comp' h0 (splitEncNat.snd_concat (eb := eT1))
    exact PolyTM.of_eq (fun _ => rfl) h1'
  have h2 : PolyTM eT1 eT2 id := by
    have h2' := PolyTM.comp'
      (PolyTM.reindex (eb := eP2) (f := fun X : PLLETRInstance => (List.ofFn X.pairs, X)) (fun _ => rfl))
      ((splitEncList splitEncIntVec2).snd_concat (eb := eT2))
    exact PolyTM.of_eq (fun _ => rfl) h2'
  have h3 : PolyTM eT2 encUQFFormula (fun X => uQFFormulaOf X.formula) := by
    have h3' := PolyTM.comp'
      (PolyTM.reindex (eb := eP3) (f := fun X : PLLETRInstance => (X.n, uQFFormulaOf X.formula)) (fun _ => rfl))
      (splitEncUnary.snd_concat (eb := encUQFFormula))
    exact PolyTM.of_eq (fun _ => rfl) h3'
  have h4 := PolyTM.comp' (PolyTM.comp' h1 h2) h3
  exact PolyTM.of_eq (fun _ => rfl) h4

private lemma std_rpn_polyTM :
    PolyTM encodePLLETRStd (encList encUQFToken) (fun X => uQFToRPN (uQFFormulaOf X.formula)) :=
  PolyTM.comp' std_uFormula_polyTM uQFToRPN_polyTM

private lemma std_geCount_polyTM :
    PolyTM encodePLLETRStd encNat (fun X => (collectGeAtoms X.formula).length) :=
  PolyTM.of_eq (fun X => uGeCount_eq X.formula) (PolyTM.comp' std_rpn_polyTM uGeCount_polyTM)

private lemma encList_bool_eq_encPair (l : List Bool) :
    encList encBool l = encPair l [] := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [encList, encBool, encPair, ih]

private lemma rawToEncListBool : PolyTM _root_.id (encList encBool) _root_.id := by
  have hp := PolyTM.pair (PolyTM.id _root_.id) (PolyTM.const _root_.id (fun _ : Unit => ([] : List Bool)) ())
  obtain ⟨m⟩ := hp
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun l => ?_⟩⟩
  simpa [encList_bool_eq_encPair] using m.outputsFun l

private lemma encListBoolToRaw : PolyTM (encList encBool) _root_.id _root_.id := by
  have hf := PolyTM.fst (eb := _root_.id) (ec := fun _ : Unit => ([] : List Bool))
  obtain ⟨m⟩ := hf
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun l => ?_⟩⟩
  simpa [encList_bool_eq_encPair] using m.outputsFun (l, ())

private def encUQFFormulaBits (φ : UQFFormula) : List Bool :=
  encList encBool (encUQFFormula φ)

private lemma splitEncUQFFormulaBits : HasPolySplitter encUQFFormulaBits :=
  HasPolySplitter.of_map encUQFFormula (fun _ => rfl) (splitEncList splitEncBool)

private lemma encUQFFormulaBits_to_raw :
    PolyTM encUQFFormulaBits encUQFFormula _root_.id := by
  obtain ⟨m⟩ := encListBoolToRaw
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun φ => m.outputsFun (encUQFFormula φ)⟩⟩

private lemma encUQFFormulaBits_len (φ : UQFFormula) :
    (encUQFFormulaBits φ).length = 2 * (encUQFFormula φ).length + 1 := by
  unfold encUQFFormulaBits
  rw [encList_bool_eq_encPair, encPair_length]
  simp

private lemma unarySucc_polyTM : PolyTM encUnary encUnary Nat.succ := by
  have h1 := PolyTM.cons_bits (ea := encUnary) (f := encUnary) true
    (PolyTM.reindex (ea := encUnary) (eb := _root_.id) (f := encUnary) (fun _ => rfl))
  obtain ⟨m⟩ := h1
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun k => ?_⟩⟩
  simpa [encUnary, List.replicate_succ] using m.outputsFun k

private lemma uEqZeroBits_polyTM : PolyTM encUPoly encUQFFormulaBits UQFFormula.eqZero := by
  have hraw : PolyTM encUPoly _root_.id (fun f => encUQFFormula (.eqZero f)) :=
    PolyTM.cons_bits false (PolyTM.cons_bits false (PolyTM.cons_bits false
      (PolyTM.reindex (ea := encUPoly) (eb := _root_.id) (f := encUPoly) (fun _ => rfl))))
  obtain ⟨m⟩ := PolyTM.comp hraw rawToEncListBool
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun f => m.outputsFun f⟩⟩

private lemma uGeZeroBits_polyTM : PolyTM encUPoly encUQFFormulaBits UQFFormula.geZero := by
  have hraw : PolyTM encUPoly _root_.id (fun f => encUQFFormula (.geZero f)) :=
    PolyTM.cons_bits false (PolyTM.cons_bits false (PolyTM.cons_bits true
      (PolyTM.reindex (ea := encUPoly) (eb := _root_.id) (f := encUPoly) (fun _ => rfl))))
  obtain ⟨m⟩ := PolyTM.comp hraw rawToEncListBool
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun f => m.outputsFun f⟩⟩

private lemma uConstBits_polyTM : PolyTM encBool encUQFFormulaBits UQFFormula.const := by
  have hraw : PolyTM encBool _root_.id (fun b => encUQFFormula (.const b)) :=
    PolyTM.cons_bits false (PolyTM.cons_bits true
      (PolyTM.reindex (ea := encBool) (eb := _root_.id) (f := encBool) (fun _ => rfl)))
  obtain ⟨m⟩ := PolyTM.comp hraw rawToEncListBool
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun b => m.outputsFun b⟩⟩

private lemma uNotBits_polyTM : PolyTM encUQFFormulaBits encUQFFormulaBits UQFFormula.not := by
  have hraw : PolyTM encUQFFormulaBits _root_.id (fun ψ => encUQFFormula (.not ψ)) :=
    PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits false
      (PolyTM.comp encUQFFormulaBits_to_raw
        (PolyTM.reindex (ea := encUQFFormula) (eb := _root_.id) (f := encUQFFormula) (fun _ => rfl)))))
  obtain ⟨m⟩ := PolyTM.comp hraw rawToEncListBool
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun ψ => m.outputsFun ψ⟩⟩

private lemma uAndBits_polyTM :
    PolyTM (encProd encUQFFormulaBits encUQFFormulaBits) encUQFFormulaBits
      (fun p => UQFFormula.and p.1 p.2) := by
  have h1 := PolyTM.comp (PolyTM.fst (eb := encUQFFormulaBits) (ec := encUQFFormulaBits))
    (PolyTM.comp encUQFFormulaBits_to_raw
      (PolyTM.reindex (ea := encUQFFormula) (eb := _root_.id) (f := encUQFFormula) (fun _ => rfl)))
  have h2 := PolyTM.comp (PolyTM.snd (eb := encUQFFormulaBits) (ec := encUQFFormulaBits))
    (PolyTM.comp encUQFFormulaBits_to_raw
      (PolyTM.reindex (ea := encUQFFormula) (eb := _root_.id) (f := encUQFFormula) (fun _ => rfl)))
  have hraw := PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true
    (PolyTM.append_bits h1 h2)))
  obtain ⟨m⟩ := PolyTM.comp hraw rawToEncListBool
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

private lemma uOrBits_polyTM :
    PolyTM (encProd encUQFFormulaBits encUQFFormulaBits) encUQFFormulaBits
      (fun p => UQFFormula.or p.1 p.2) := by
  have h1 := PolyTM.comp (PolyTM.fst (eb := encUQFFormulaBits) (ec := encUQFFormulaBits))
    (PolyTM.comp encUQFFormulaBits_to_raw
      (PolyTM.reindex (ea := encUQFFormula) (eb := _root_.id) (f := encUQFFormula) (fun _ => rfl)))
  have h2 := PolyTM.comp (PolyTM.snd (eb := encUQFFormulaBits) (ec := encUQFFormulaBits))
    (PolyTM.comp encUQFFormulaBits_to_raw
      (PolyTM.reindex (ea := encUQFFormula) (eb := _root_.id) (f := encUQFFormula) (fun _ => rfl)))
  have hraw := PolyTM.cons_bits true (PolyTM.cons_bits true (PolyTM.append_bits h1 h2))
  obtain ⟨m⟩ := PolyTM.comp hraw rawToEncListBool
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

private def uZeroExps (N : ℕ) : List ℕ := List.replicate N 0
private def uVarExps (N i v : ℕ) : List ℕ :=
  (List.range N).map (fun j => if j == i then v else 0)
private def uVarMinusOne (N i : ℕ) : UPoly := [(1, uVarExps N i 1), (-1, uZeroExps N)]
private def uVarPlusOne (N i : ℕ) : UPoly := [(1, uVarExps N i 1), (1, uZeroExps N)]
private def uVarSqMinusNat (N i d : ℕ) : UPoly := [(1, uVarExps N i 2), (-(d : ℤ), uZeroExps N)]
private def uConstOneUPoly (N : ℕ) : UPoly := [(1, uZeroExps N)]
private def uLiftMon (N : ℕ) (mon : UMon) : UMon :=
  (mon.1, mon.2 ++ List.replicate (N - mon.2.length) 0)
private def uLiftPoly (N : ℕ) (f : UPoly) : UPoly := f.map (uLiftMon N)
private def uIncAt (v : ℕ) (exps : List ℕ) : List ℕ :=
  exps.zipIdx.map (fun q => if q.2 == v then q.1 + 1 else q.1)
private def uMulVarPlusOneUMon (v : ℕ) (mon : UMon) : List UMon :=
  [(mon.1, uIncAt v mon.2), mon]
private def uStrictGeUPoly (N v : ℕ) (f : UPoly) : UPoly :=
  ((uLiftPoly N f).flatMap (uMulVarPlusOneUMon v)) ++ [(1, uZeroExps N), (-1, uVarExps N v 1)]
private def uSideAtom (N v : ℕ) (f' : UPoly) : UQFFormula :=
  .or (.and (.eqZero f') (.eqZero (uVarPlusOne N v)))
      (.and (.not (.eqZero f')) (.eqZero (uVarMinusOne N v)))
private def uDomVarFormula (N : ℕ) (pairs : List IntVec2) (i : ℕ) : UQFFormula :=
  pairs.foldl (fun acc u => .or acc (.eqZero (uVarSqMinusNat N i u.normSq))) (.const false)
private def uDomFormula (N : ℕ) (pairs : List IntVec2) (n : ℕ) : UQFFormula :=
  (List.range n).foldl (fun acc i => .and acc (uDomVarFormula N pairs i)) (.const true)

private lemma uZeroExps_eq (N : ℕ) : uZeroExps N = List.ofFn (fun _ : Fin N => 0) := by
  unfold uZeroExps; apply List.ext_getElem <;> simp

private lemma uVarExps_eq (N i v : ℕ) :
    uVarExps N i v = List.ofFn (fun r : Fin N => if r.1 = i then v else 0) := by
  unfold uVarExps; apply List.ext_getElem <;> simp

private lemma uVarMinusOne_eq (N i : ℕ) :
    uVarMinusOne N i = uPolyOf (varMinusOne N i) := by
  simp [uVarMinusOne, varMinusOne, uPolyOf, uMonOf, uVarExps_eq, uZeroExps_eq]

private lemma uVarPlusOne_eq (N i : ℕ) :
    uVarPlusOne N i = uPolyOf (varPlusOne N i) := by
  simp [uVarPlusOne, varPlusOne, uPolyOf, uMonOf, uVarExps_eq, uZeroExps_eq]

private lemma uVarSqMinusNat_eq (N i d : ℕ) :
    uVarSqMinusNat N i d = uPolyOf (varSqMinusNat N i d) := by
  simp [uVarSqMinusNat, varSqMinusNat, uPolyOf, uMonOf, uVarExps_eq, uZeroExps_eq]

private lemma uConstOneUPoly_eq (N : ℕ) :
    uConstOneUPoly N = uPolyOf (constOnePoly N) := by
  simp [uConstOneUPoly, constOnePoly, uPolyOf, uMonOf, uZeroExps_eq]

private lemma uLiftMon_eq (N : ℕ) {n : ℕ} (hn : n ≤ N) (mon : SparseMonomial n) :
    uLiftMon N (uMonOf mon) = uMonOf (liftMon N hn mon) := by
  unfold uLiftMon uMonOf liftMon liftExps
  congr 1
  apply List.ext_getElem
  · simp [hn]
  · intro i hi1 hi2
    simp only [List.length_append, List.length_ofFn, List.length_replicate] at hi1
    simp only [List.length_ofFn] at hi2
    by_cases hin : i < n
    · simp [List.getElem_append_left, hin]
    · rw [List.getElem_append_right (by simpa using hin)]; simp [hin]

private lemma uLiftPoly_eq (N : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) :
    uLiftPoly N (uPolyOf f) = uPolyOf (liftPoly N hn f) := by
  unfold uLiftPoly uPolyOf liftPoly
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro mon _
  exact uLiftMon_eq N hn mon

private lemma uIncAt_eq (N v : ℕ) (e : Fin N → ℕ) :
    uIncAt v (List.ofFn e) = List.ofFn (fun r : Fin N => if r.1 = v then e r + 1 else e r) := by
  unfold uIncAt
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_zipIdx, List.length_ofFn] at hi1
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add]
    by_cases hiv : i = v <;> simp [hiv]

private lemma uMulVarPlusOneUMon_eq (N v : ℕ) (mon : SparseMonomial N) :
    uMulVarPlusOneUMon v (uMonOf mon) = (mulVarPlusOneMon N v mon).map uMonOf := by
  simp [uMulVarPlusOneUMon, mulVarPlusOneMon, uMonOf, uIncAt_eq]

private lemma uStrictGeUPoly_eq (N v : ℕ) {n : ℕ} (hn : n ≤ N) (f : SparsePoly n) :
    uStrictGeUPoly N v (uPolyOf f) = uPolyOf (strictGePoly N v hn f) := by
  unfold uStrictGeUPoly strictGePoly
  rw [uLiftPoly_eq N hn f]
  unfold uPolyOf
  rw [List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  · induction (liftPoly N hn f) with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.flatMap_cons] at ih ⊢
      rw [uMulVarPlusOneUMon_eq N v m, ih]
  · simp [uMonOf, uZeroExps_eq, uVarExps_eq]

private lemma uSideAtom_eq (N v : ℕ) (f' : SparsePoly N) :
    uSideAtom N v (uPolyOf f') = uQFFormulaOf (sideAtom N v f') := by
  simp [uSideAtom, sideAtom, uQFFormulaOf, uVarPlusOne_eq, uVarMinusOne_eq]

private lemma uDomVarFormula_eq (N : ℕ) (pairs : List IntVec2) (i : ℕ) :
    uDomVarFormula N pairs i = uQFFormulaOf (domVarFormula N pairs i) := by
  unfold uDomVarFormula domVarFormula
  have haux : ∀ (ps : List IntVec2) (acc : QFFormula N),
      ps.foldl (fun a u => .or a (.eqZero (uVarSqMinusNat N i u.normSq))) (uQFFormulaOf acc) =
        uQFFormulaOf (ps.foldl (fun a u => .or a (.atom (.eqZero (varSqMinusNat N i u.normSq)))) acc) := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons u us ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [uVarSqMinusNat_eq N i u.normSq]
      exact ih (.or acc (.atom (.eqZero (varSqMinusNat N i u.normSq))))
  exact haux pairs (.const false)

private lemma uDomFormula_eq (N : ℕ) (pairs : List IntVec2) (n : ℕ) :
    uDomFormula N pairs n = uQFFormulaOf (domFormula N pairs n) := by
  unfold uDomFormula domFormula
  have haux : ∀ (is : List ℕ) (acc : QFFormula N),
      is.foldl (fun a i => .and a (uDomVarFormula N pairs i)) (uQFFormulaOf acc) =
        uQFFormulaOf (is.foldl (fun a i => .and a (domVarFormula N pairs i)) acc) := by
    intro is
    induction is with
    | nil => intro acc; rfl
    | cons i rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [uDomVarFormula_eq N pairs i]
      exact ih (.and acc (domVarFormula N pairs i))
  exact haux (List.range n) (.const true)

private lemma uZeroExps_polyTM : PolyTM encUnary (encList encUnary) uZeroExps := by
  refine PolyTM.listReplicate_on (PolyTM.toNat_of (PolyTM.id encUnary))
    (PolyTM.const encUnary encUnary 0) Polynomial.X (fun N => ?_)
  simp [encUnary]

private lemma uVarExps_polyTM :
    PolyTM (encProd encUnary (encProd encNat encUnary)) (encList encUnary)
      (fun p => uVarExps p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUnary (encProd encNat encUnary)
  have hrange : PolyTM eIn (encList encNat) (fun p => List.range p.1) := by
    refine PolyTM.listRange (PolyTM.toNat_of PolyTM.fst) Polynomial.X (fun p => ?_)
    have h1 : p.1 ≤ (encUnary p.1).length := by simp [encUnary]
    have h2 : (encUnary p.1).length ≤ (eIn p).length :=
      left_le_encProd_length encUnary (encProd encNat encUnary) p
    simp only [Polynomial.eval_X]; omega
  have hbody : PolyTM (encProd eIn encNat) encUnary (fun q => if q.2 == q.1.2.1 then q.1.2.2 else 0) := by
    have hcond : PolyTM (encProd eIn encNat) encBool (fun q => q.2 == q.1.2.1) :=
      PolyTM.comp₂ PolyTM.snd (PolyTM.fst_of (PolyTM.snd_of PolyTM.fst)) PolyTM.natBeq
    have ht : PolyTM (encProd eIn encNat) encUnary (fun q => q.1.2.2) :=
      PolyTM.snd_of (PolyTM.snd_of (PolyTM.fst (eb := eIn) (ec := encNat)))
    have hf : PolyTM (encProd eIn encNat) encUnary (fun _ => 0) := PolyTM.const _ _ 0
    exact PolyTM.ite hcond ht hf
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (PolyTM.pair (PolyTM.id eIn) hrange)
      (PolyTM.listMap (f := fun a j => if j == a.2.1 then a.2.2 else 0) splitEncNat hbody))

private lemma uVarMinusOne_polyTM :
    PolyTM (encProd encUnary encNat) encUPoly (fun p => uVarMinusOne p.1 p.2) := by
  let eIn := encProd encUnary encNat
  have he1 : PolyTM eIn (encList encUnary) (fun p => uVarExps p.1 p.2 1) :=
    PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd (PolyTM.const eIn encUnary 1))) uVarExps_polyTM
  have he0 : PolyTM eIn (encList encUnary) (fun p => uZeroExps p.1) :=
    PolyTM.comp PolyTM.fst uZeroExps_polyTM
  have hm1 := PolyTM.concat (PolyTM.const eIn encInt 1) he1
  have hm2 := PolyTM.concat (PolyTM.const eIn encInt (-1)) he0
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil eIn encUMon) (PolyTM.listCons encUMon))
      (PolyTM.listCons encUMon))

private lemma uVarPlusOne_polyTM :
    PolyTM (encProd encUnary encNat) encUPoly (fun p => uVarPlusOne p.1 p.2) := by
  let eIn := encProd encUnary encNat
  have he1 : PolyTM eIn (encList encUnary) (fun p => uVarExps p.1 p.2 1) :=
    PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair PolyTM.snd (PolyTM.const eIn encUnary 1))) uVarExps_polyTM
  have he0 : PolyTM eIn (encList encUnary) (fun p => uZeroExps p.1) :=
    PolyTM.comp PolyTM.fst uZeroExps_polyTM
  have hm1 := PolyTM.concat (PolyTM.const eIn encInt 1) he1
  have hm2 := PolyTM.concat (PolyTM.const eIn encInt 1) he0
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil eIn encUMon) (PolyTM.listCons encUMon))
      (PolyTM.listCons encUMon))

private lemma uVarSqMinusNat_polyTM :
    PolyTM (encProd encUnary (encProd encNat encNat)) encUPoly (fun p => uVarSqMinusNat p.1 p.2.1 p.2.2) := by
  let eIn := encProd encUnary (encProd encNat encNat)
  have he2 : PolyTM eIn (encList encUnary) (fun p => uVarExps p.1 p.2.1 2) :=
    PolyTM.comp (PolyTM.pair PolyTM.fst (PolyTM.pair (PolyTM.fst_of PolyTM.snd) (PolyTM.const eIn encUnary 2))) uVarExps_polyTM
  have he0 : PolyTM eIn (encList encUnary) (fun p => uZeroExps p.1) :=
    PolyTM.comp PolyTM.fst uZeroExps_polyTM
  have hc : PolyTM eIn encInt (fun p => -(p.2.2 : ℤ)) :=
    PolyTM.comp (PolyTM.comp (PolyTM.snd_of PolyTM.snd) PolyTM.intOfNat) PolyTM.intNeg
  have hm1 := PolyTM.concat (PolyTM.const eIn encInt 1) he2
  have hm2 := PolyTM.concat hc he0
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil eIn encUMon) (PolyTM.listCons encUMon))
      (PolyTM.listCons encUMon))

private lemma uConstOneUPoly_polyTM : PolyTM encUnary encUPoly uConstOneUPoly := by
  have hm := PolyTM.concat (PolyTM.const encUnary encInt 1) uZeroExps_polyTM
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hm (PolyTM.listNil encUnary encUMon) (PolyTM.listCons encUMon))

private lemma uLiftMon_polyTM :
    PolyTM (encProd encUnary encUMon) encUMon (fun p => uLiftMon p.1 p.2) := by
  let eIn := encProd encUnary encUMon
  have hmon1 : PolyTM eIn encInt (fun p => p.2.1) :=
    PolyTM.comp PolyTM.snd (PolyTM.fst_cat splitEncInt)
  have hmon2 : PolyTM eIn (encList encUnary) (fun p => p.2.2) :=
    PolyTM.comp PolyTM.snd (PolyTM.snd_cat splitEncInt)
  have hlen : PolyTM eIn encNat (fun p => p.2.2.length) :=
    PolyTM.comp hmon2 (PolyTM.listLen splitEncUnary)
  have hdiff : PolyTM eIn encNat (fun p => p.1 - p.2.2.length) :=
    PolyTM.comp₂ (PolyTM.toNat_of PolyTM.fst) hlen PolyTM.natSub
  have hrep : PolyTM eIn (encList encUnary) (fun p => List.replicate (p.1 - p.2.2.length) 0) := by
    refine PolyTM.listReplicate_on hdiff (PolyTM.const eIn encUnary 0) Polynomial.X (fun p => ?_)
    have h1 : p.1 ≤ (encUnary p.1).length := by simp [encUnary]
    have h2 : (encUnary p.1).length ≤ (eIn p).length :=
      left_le_encProd_length encUnary encUMon p
    simp only [Polynomial.eval_X]; omega
  have hexps := PolyTM.comp₂ hmon2 hrep (PolyTM.listAppend encUnary)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hmon1 hexps)

private lemma uLiftPoly_polyTM :
    PolyTM (encProd encUnary encUPoly) encUPoly (fun p => uLiftPoly p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.listMap (f := uLiftMon) splitEncUMon uLiftMon_polyTM)

private lemma uIncAt_polyTM :
    PolyTM (encProd encNat (encList encUnary)) (encList encUnary) (fun p => uIncAt p.1 p.2) := by
  have hzip : PolyTM (encProd encNat (encList encUnary)) (encProd encNat (encList (encCat encUnary encNat)))
      (fun p => (p.1, p.2.zipIdx)) :=
    PolyTM.prodMap (PolyTM.id encNat) (PolyTM.listZipIdx splitEncUnary)
  let eA := encProd encNat (encCat encUnary encNat)
  have hbody : PolyTM eA encUnary (fun q => if q.2.2 == q.1 then q.2.1 + 1 else q.2.1) := by
    have hcond : PolyTM eA encBool (fun q => q.2.2 == q.1) :=
      PolyTM.comp₂ (PolyTM.comp PolyTM.snd (PolyTM.snd_cat splitEncUnary)) PolyTM.fst PolyTM.natBeq
    have hq21 : PolyTM eA encUnary (fun q => q.2.1) :=
      PolyTM.comp PolyTM.snd (PolyTM.fst_cat splitEncUnary)
    have hsucc : PolyTM eA encUnary (fun q => q.2.1 + 1) :=
      PolyTM.comp hq21 unarySucc_polyTM
    exact PolyTM.ite hcond hsucc hq21
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp hzip (PolyTM.listMap (f := fun v q => if q.2 == v then q.1 + 1 else q.1)
      (splitEncUnary.append splitEncNat) hbody))

private lemma uMulVarPlusOneUMon_polyTM :
    PolyTM (encProd encNat encUMon) (encList encUMon) (fun p => uMulVarPlusOneUMon p.1 p.2) := by
  let eIn := encProd encNat encUMon
  have hc : PolyTM eIn encInt (fun p => p.2.1) :=
    PolyTM.comp PolyTM.snd (PolyTM.fst_cat splitEncInt)
  have he : PolyTM eIn (encList encUnary) (fun p => p.2.2) :=
    PolyTM.comp PolyTM.snd (PolyTM.snd_cat splitEncInt)
  have he' : PolyTM eIn (encList encUnary) (fun p => uIncAt p.1 p.2.2) :=
    PolyTM.comp (PolyTM.pair PolyTM.fst he) uIncAt_polyTM
  have hm1 := PolyTM.concat hc he'
  have hm2 : PolyTM eIn encUMon (fun p => p.2) := PolyTM.snd
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ hm1 (PolyTM.comp₂ hm2 (PolyTM.listNil eIn encUMon) (PolyTM.listCons encUMon))
      (PolyTM.listCons encUMon))

private lemma uStrictGeUPoly_polyTM :
    PolyTM (encProd (encProd encUnary encNat) encUPoly) encUPoly
      (fun p => uStrictGeUPoly p.1.1 p.1.2 p.2) := by
  let eIn := encProd (encProd encUnary encNat) encUPoly
  have hlift : PolyTM eIn (encList encUMon) (fun p => uLiftPoly p.1.1 p.2) :=
    PolyTM.comp (PolyTM.pair (PolyTM.fst_of (PolyTM.fst (eb := encProd encUnary encNat) (ec := encUPoly)))
      (PolyTM.snd (eb := encProd encUnary encNat) (ec := encUPoly))) uLiftPoly_polyTM
  have hv : PolyTM eIn encNat (fun p => p.1.2) :=
    PolyTM.snd_of (PolyTM.fst (eb := encProd encUnary encNat) (ec := encUPoly))
  have hfm_raw : PolyTM (encProd encNat (encList encUMon)) (encList encUMon)
      (fun p => p.2.flatMap (uMulVarPlusOneUMon p.1)) :=
    PolyTM.listFlatMap (f := uMulVarPlusOneUMon) splitEncUMon uMulVarPlusOneUMon_polyTM
  have hpair_hv : PolyTM eIn (encProd encNat (encList encUMon)) (fun p => (p.1.2, uLiftPoly p.1.1 p.2)) :=
    PolyTM.pair hv hlift
  have hfm : PolyTM eIn encUPoly (fun p => (uLiftPoly p.1.1 p.2).flatMap (uMulVarPlusOneUMon p.1.2)) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp (g := fun q : ℕ × List UMon => q.2.flatMap (uMulVarPlusOneUMon q.1)) hpair_hv hfm_raw)
  have h1 := PolyTM.concat (PolyTM.const eIn encInt 1) (PolyTM.comp (PolyTM.fst_of PolyTM.fst) uZeroExps_polyTM)
  have h2 := PolyTM.concat (PolyTM.const eIn encInt (-1))
      (PolyTM.comp (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
        (PolyTM.pair (PolyTM.snd_of PolyTM.fst) (PolyTM.const eIn encUnary 1))) uVarExps_polyTM)
  have htail := PolyTM.comp₂ h1 (PolyTM.comp₂ h2 (PolyTM.listNil eIn encUMon) (PolyTM.listCons encUMon))
      (PolyTM.listCons encUMon)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hfm htail (PolyTM.listAppend encUMon))

private lemma uSideAtom_polyTM :
    PolyTM (encProd (encProd encUnary encNat) encUPoly) encUQFFormulaBits
      (fun p => uSideAtom p.1.1 p.1.2 p.2) := by
  let eIn := encProd (encProd encUnary encNat) encUPoly
  have heq : PolyTM eIn encUQFFormulaBits (fun p => .eqZero p.2) :=
    PolyTM.comp PolyTM.snd uEqZeroBits_polyTM
  have hp1 : PolyTM eIn encUQFFormulaBits (fun p => .eqZero (uVarPlusOne p.1.1 p.1.2)) :=
    PolyTM.comp (PolyTM.comp PolyTM.fst uVarPlusOne_polyTM) uEqZeroBits_polyTM
  have hm1 : PolyTM eIn encUQFFormulaBits (fun p => .eqZero (uVarMinusOne p.1.1 p.1.2)) :=
    PolyTM.comp (PolyTM.comp PolyTM.fst uVarMinusOne_polyTM) uEqZeroBits_polyTM
  have hl := PolyTM.comp₂ heq hp1 uAndBits_polyTM
  have hr := PolyTM.comp₂ (PolyTM.comp heq uNotBits_polyTM) hm1 uAndBits_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ hl hr uOrBits_polyTM)

private lemma encElem_le_encList {α : Type} (e : α → List Bool) {a : α} {l : List α}
    (h : a ∈ l) : (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    simp only [encList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

private lemma uDomVarFormula_polyTM :
    PolyTM (encProd encUnary (encProd (encList encIntVec2) encNat)) encUQFFormulaBits
      (fun p => uDomVarFormula p.1 p.2.1 p.2.2) := by
  let eG := encProd encUnary (encProd (encList encIntVec2) encNat)
  let eA := encProd encUnary encNat
  let leaf : (ℕ × ℕ) × IntVec2 → UQFFormula :=
    fun q => .eqZero (uVarSqMinusNat q.1.1 q.1.2 q.2.normSq)
  have hleaf : PolyTM (encProd eA encIntVec2) encUQFFormulaBits leaf := by
    have hns : PolyTM (encProd eA encIntVec2) encNat (fun q => q.2.normSq) :=
      PolyTM.comp PolyTM.snd intVec2_normSq_polyTM
    have harg : PolyTM (encProd eA encIntVec2) (encProd encUnary (encProd encNat encNat))
        (fun q => (q.1.1, (q.1.2, q.2.normSq))) :=
      PolyTM.pair (PolyTM.fst_of PolyTM.fst) (PolyTM.pair (PolyTM.snd_of PolyTM.fst) hns)
    exact PolyTM.comp (PolyTM.comp harg uVarSqMinusNat_polyTM) uEqZeroBits_polyTM
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hleaf
  have hstep : PolyTM (encProd eA (encProd encUQFFormulaBits encIntVec2)) encUQFFormulaBits
      (fun q => .or q.2.1 (leaf (q.1, q.2.2))) := by
    have hpair : PolyTM (encProd eA (encProd encUQFFormulaBits encIntVec2)) (encProd eA encIntVec2)
        (fun q => (q.1, q.2.2)) :=
      PolyTM.pair (PolyTM.fst (eb := eA) (ec := encProd encUQFFormulaBits encIntVec2))
        (PolyTM.snd_of (PolyTM.snd (eb := eA) (ec := encProd encUQFFormulaBits encIntVec2)))
    have hr : PolyTM (encProd eA (encProd encUQFFormulaBits encIntVec2)) encUQFFormulaBits
        (fun q => leaf (q.1, q.2.2)) := PolyTM.comp (g := leaf) hpair hleaf
    exact PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) hr uOrBits_polyTM
  let B : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) *
    (Q.comp (Polynomial.C 7 * Polynomial.X + Polynomial.C 4) + Polynomial.C 4) + Polynomial.C 10
  have hfold := PolyTM.listFoldl_on (eg := eG) (ea := eA) (es := encUQFFormulaBits)
    splitEncIntVec2
    (PolyTM.pair PolyTM.fst (PolyTM.snd_of PolyTM.snd))
    (PolyTM.comp (PolyTM.const eG encBool false) uConstBits_polyTM)
    (PolyTM.fst_of PolyTM.snd)
    hstep B (fun p k _ => by
      set L := (eG p).length
      have hN : (encUnary p.1).length ≤ L := left_le_encProd_length encUnary _ p
      have hi : (encNat p.2.2).length ≤ L :=
        le_trans (right_le_encProd_length (encList encIntVec2) encNat p.2)
          (right_le_encProd_length encUnary _ p)
      have hps : (encList encIntVec2 p.2.1).length ≤ L :=
        le_trans (left_le_encProd_length (encList encIntVec2) encNat p.2)
          (right_le_encProd_length encUnary _ p)
      have hM : ∀ u ∈ p.2.1, (encUQFFormula (leaf ((p.1, p.2.2), u))).length ≤
          Q.eval (7 * L + 4) := by
        intro u hu
        have hu_le : (encIntVec2 u).length ≤ L := le_trans (encElem_le_encList encIntVec2 hu) hps
        have harg_le : (encProd eA encIntVec2 ((p.1, p.2.2), u)).length ≤ 7 * L + 4 := by
          simp only [eA, encProd_length]; omega
        have hq := le_trans (hQ ((p.1, p.2.2), u)) (poly_eval_mono Q harg_le)
        rw [encUQFFormulaBits_len] at hq
        omega
      have hfold_len : ∀ (xs : List IntVec2) (acc : UQFFormula),
          (∀ u ∈ xs, u ∈ p.2.1) →
          (encUQFFormula (xs.foldl (fun a u => .or a (leaf ((p.1, p.2.2), u))) acc)).length ≤
            (encUQFFormula acc).length + xs.length * (Q.eval (7 * L + 4) + 2) := by
        intro xs
        induction xs with
        | nil => intro acc _; simp
        | cons u us ih =>
          intro acc hmem
          simp only [List.foldl_cons, List.length_cons]
          have h1 := ih (.or acc (leaf ((p.1, p.2.2), u))) (fun x hx => hmem x (List.mem_cons_of_mem u hx))
          have h2 : (encUQFFormula (.or acc (leaf ((p.1, p.2.2), u)))).length =
              2 + (encUQFFormula acc).length + (encUQFFormula (leaf ((p.1, p.2.2), u))).length := by
            simp [encUQFFormula]; omega
          have h3 := hM u (hmem u List.mem_cons_self)
          have hmul : (us.length + 1) * (Q.eval (7 * L + 4) + 2) =
              us.length * (Q.eval (7 * L + 4) + 2) + (Q.eval (7 * L + 4) + 2) := by ring
          omega
      have h1 := hfold_len (p.2.1.take k) (.const false) (fun u hu => List.mem_of_mem_take hu)
      have htake_le : (p.2.1.take k).length ≤ L := by
        have h1' : (p.2.1.take k).length ≤ p.2.1.length := by simp
        have h2' := encList_length_ge encIntVec2 p.2.1
        omega
      have hc_len : (encUQFFormula (.const false)).length = 3 := rfl
      have hmul : (p.2.1.take k).length * (Q.eval (7 * L + 4) + 2) ≤
          L * (Q.eval (7 * L + 4) + 2) := Nat.mul_le_mul_right _ htake_le
      have hB : B.eval L = 2 * (L + 1) * (Q.eval (7 * L + 4) + 4) + 10 := by
        simp [B, Polynomial.eval_comp]
      change (encUQFFormulaBits ((p.2.1.take k).foldl (fun a u => .or a (leaf ((p.1, p.2.2), u))) (.const false))).length ≤ B.eval L
      rw [encUQFFormulaBits_len, hB]
      nlinarith)
  exact PolyTM.of_eq (fun _ => rfl) hfold

private lemma uDomFormula_polyTM :
    PolyTM (encProd encUnary (encProd (encList encIntVec2) encUnary)) encUQFFormulaBits
      (fun p => uDomFormula p.1 p.2.1 p.2.2) := by
  let eG := encProd encUnary (encProd (encList encIntVec2) encUnary)
  let eA := encProd encUnary (encList encIntVec2)
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly uDomVarFormula_polyTM
  have hstep : PolyTM (encProd eA (encProd encUQFFormulaBits encNat)) encUQFFormulaBits
      (fun q => .and q.2.1 (uDomVarFormula q.1.1 q.1.2 q.2.2)) := by
    have hdv : PolyTM (encProd eA (encProd encUQFFormulaBits encNat)) encUQFFormulaBits
        (fun q => uDomVarFormula q.1.1 q.1.2 q.2.2) :=
      PolyTM.comp
        (PolyTM.pair (PolyTM.fst_of PolyTM.fst)
          (PolyTM.pair (PolyTM.snd_of PolyTM.fst)
            (PolyTM.snd_of (PolyTM.snd (eb := eA) (ec := encProd encUQFFormulaBits encNat)))))
        uDomVarFormula_polyTM
    exact PolyTM.comp₂ (PolyTM.fst_of PolyTM.snd) hdv uAndBits_polyTM
  have hn_le : ∀ p : ℕ × List IntVec2 × ℕ, p.2.2 ≤ (Polynomial.X).eval (eG p).length := by
    intro p
    have h1 : p.2.2 ≤ (encUnary p.2.2).length := by simp [encUnary]
    have h2 : (encUnary p.2.2).length ≤ (eG p).length :=
      le_trans (right_le_encProd_length (encList encIntVec2) encUnary p.2)
        (right_le_encProd_length encUnary _ p)
    simpa using le_trans h1 h2
  let B : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) *
    (Q.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 6) + Polynomial.C 5) + Polynomial.C 10
  have hloop := PolyTM.natLoop_on (eg := eG) (ea := eA) (es := encUQFFormulaBits)
    (PolyTM.pair PolyTM.fst (PolyTM.fst_of PolyTM.snd))
    (PolyTM.comp (PolyTM.const eG encBool true) uConstBits_polyTM)
    (PolyTM.toNat_of (PolyTM.snd_of PolyTM.snd))
    Polynomial.X hn_le hstep B (fun p k hk => by
      set L := (eG p).length
      have hN : (encUnary p.1).length ≤ L := left_le_encProd_length encUnary _ p
      have hps : (encList encIntVec2 p.2.1).length ≤ L :=
        le_trans (left_le_encProd_length (encList encIntVec2) encUnary p.2)
          (right_le_encProd_length encUnary _ p)
      have hn : p.2.2 ≤ L := by simpa using hn_le p
      have hM : ∀ i ≤ p.2.2, (encUQFFormula (uDomVarFormula p.1 p.2.1 i)).length ≤
          Q.eval (6 * L + 6) := by
        intro i hi
        have hi_len : (encNat i).length ≤ 2 * L + 3 := by
          have := encNat_length_le_linear i; omega
        have harg_le : (encProd encUnary (encProd (encList encIntVec2) encNat) (p.1, (p.2.1, i))).length ≤
            6 * L + 6 := by
          simp only [encProd_length]; omega
        have hq := le_trans (hQ (p.1, (p.2.1, i))) (poly_eval_mono Q harg_le)
        dsimp only at hq
        rw [encUQFFormulaBits_len] at hq
        omega
      have hfold_len : ∀ (xs : List ℕ) (acc : UQFFormula),
          (∀ i ∈ xs, i ≤ p.2.2) →
          (encUQFFormula (xs.foldl (fun a i => .and a (uDomVarFormula p.1 p.2.1 i)) acc)).length ≤
            (encUQFFormula acc).length + xs.length * (Q.eval (6 * L + 6) + 3) := by
        intro xs
        induction xs with
        | nil => intro acc _; simp
        | cons i is ih =>
          intro acc hmem
          simp only [List.foldl_cons, List.length_cons]
          have h1 := ih (.and acc (uDomVarFormula p.1 p.2.1 i)) (fun x hx => hmem x (List.mem_cons_of_mem i hx))
          have h2 : (encUQFFormula (.and acc (uDomVarFormula p.1 p.2.1 i))).length =
              3 + (encUQFFormula acc).length + (encUQFFormula (uDomVarFormula p.1 p.2.1 i)).length := by
            simp [encUQFFormula]; omega
          have h3 := hM i (hmem i List.mem_cons_self)
          have hmul : (is.length + 1) * (Q.eval (6 * L + 6) + 3) =
              is.length * (Q.eval (6 * L + 6) + 3) + (Q.eval (6 * L + 6) + 3) := by ring
          omega
      have h1 := hfold_len (List.range k) (.const true) (fun i hi => by
        have := List.mem_range.mp hi; omega)
      rw [List.length_range] at h1
      have hc_len : (encUQFFormula (.const true)).length = 3 := rfl
      have hmul : k * (Q.eval (6 * L + 6) + 3) ≤ L * (Q.eval (6 * L + 6) + 3) :=
        Nat.mul_le_mul_right _ (le_trans hk hn)
      have hB : B.eval L = 2 * (L + 1) * (Q.eval (6 * L + 6) + 5) + 10 := by
        simp [B, Polynomial.eval_comp]
      change (encUQFFormulaBits ((List.range k).foldl (fun a i => .and a (uDomVarFormula p.1 p.2.1 i)) (.const true))).length ≤ B.eval L
      rw [encUQFFormulaBits_len, hB]
      nlinarith)
  exact PolyTM.of_eq (fun _ => rfl) hloop

private def uStrictifyStep (env : ℕ × ℕ) (st : ℕ × List (UQFFormula × UQFFormula))
    (tok : UQFToken) : ℕ × List (UQFFormula × UQFFormula) :=
  let N' := env.1
  let n := env.2
  let geOff := st.1
  let stk := st.2
  let d : UQFFormula × UQFFormula := (.const true, .const true)
  if tok.1 == 0 then
    (geOff, (.eqZero (uLiftPoly N' tok.2), .const true) :: stk)
  else if tok.1 == 1 then
    let v := n + 1 + geOff
    let f' := uLiftPoly N' tok.2
    (geOff + 1, (.geZero (uStrictGeUPoly N' v tok.2), uSideAtom N' v f') :: stk)
  else if tok.1 == 2 then
    (geOff, (.const false, .const true) :: stk)
  else if tok.1 == 3 then
    (geOff, (.const true, .const true) :: stk)
  else if tok.1 == 4 then
    let p := stk.headD d
    (geOff, (.not p.1, p.2) :: stk.tail)
  else if tok.1 == 5 then
    let p2 := stk.headD d
    let r1 := stk.tail
    let p1 := r1.headD d
    (geOff, (.and p1.1 p2.1, .and p1.2 p2.2) :: r1.tail)
  else
    let p2 := stk.headD d
    let r1 := stk.tail
    let p1 := r1.headD d
    (geOff, (.or p1.1 p2.1, .and p1.2 p2.2) :: r1.tail)

private lemma uStrictify_eq (N : ℕ) {n : ℕ} (hn : n ≤ N) (φ : QFFormula n) :
    ∀ (geOff : ℕ) (stk : List (UQFFormula × UQFFormula)),
      (uQFToRPN (uQFFormulaOf φ)).foldl (uStrictifyStep (N, n)) (geOff, stk) =
        (geOff + (strictifySubformula N hn φ geOff).2.2,
          (uQFFormulaOf (strictifySubformula N hn φ geOff).1,
           uQFFormulaOf (strictifySubformula N hn φ geOff).2.1) :: stk) := by
  induction φ with
  | atom a =>
    intro geOff stk
    cases a with
    | eqZero f =>
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, uStrictifyStep,
        beq_self_eq_true, ↓reduceIte, strictifySubformula, Nat.add_zero, uLiftPoly_eq N hn f]
    | geZero f =>
      simp only [uQFFormulaOf, uQFToRPN, List.foldl_cons, List.foldl_nil, uStrictifyStep,
        Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, strictifySubformula,
        uStrictGeUPoly_eq N (n + 1 + geOff) hn f, uLiftPoly_eq N hn f,
        uSideAtom_eq N (n + 1 + geOff) (liftPoly N hn f)]
  | const b =>
    intro geOff stk
    cases b <;> simp [uQFFormulaOf, uQFToRPN, uStrictifyStep, strictifySubformula]
  | not ψ ih =>
    intro geOff stk
    simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, ih geOff stk, List.foldl_cons,
      List.foldl_nil, uStrictifyStep, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, List.headD_cons, List.tail_cons, strictifySubformula]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro geOff stk
    simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, ih₁ geOff stk,
      ih₂ (geOff + (strictifySubformula N hn ψ₁ geOff).2.2) _, List.foldl_cons, List.foldl_nil,
      uStrictifyStep, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      List.headD_cons, List.tail_cons, strictifySubformula, Nat.add_assoc]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro geOff stk
    simp only [uQFFormulaOf, uQFToRPN, List.foldl_append, ih₁ geOff stk,
      ih₂ (geOff + (strictifySubformula N hn ψ₁ geOff).2.2) _, List.foldl_cons, List.foldl_nil,
      uStrictifyStep, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, strictifySubformula, Nat.add_assoc]

private lemma uStrictifyStep_polyTM :
    let eEnv := encProd encUnary encNat
    let ePair := encProd encUQFFormulaBits encUQFFormulaBits
    let eSt := encProd encNat (encList ePair)
    PolyTM (encProd eEnv (encProd eSt encUQFToken)) eSt
      (fun q => uStrictifyStep q.1 q.2.1 q.2.2) := by
  intro eEnv ePair eSt
  let eQ := encProd eEnv (encProd eSt encUQFToken)
  have hPairSplit : HasPolySplitter ePair := HasPolySplitter.prod splitEncUQFFormulaBits
  have hN' : PolyTM eQ encUnary (fun q => q.1.1) :=
    PolyTM.fst_of (PolyTM.fst (eb := eEnv) (ec := encProd eSt encUQFToken))
  have hn : PolyTM eQ encNat (fun q => q.1.2) :=
    PolyTM.snd_of (PolyTM.fst (eb := eEnv) (ec := encProd eSt encUQFToken))
  have hGeOff : PolyTM eQ encNat (fun q => q.2.1.1) :=
    PolyTM.fst_of (PolyTM.fst_of (PolyTM.snd (eb := eEnv) (ec := encProd eSt encUQFToken)))
  have hStk : PolyTM eQ (encList ePair) (fun q => q.2.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of (PolyTM.snd (eb := eEnv) (ec := encProd eSt encUQFToken)))
  have hTok : PolyTM eQ encUQFToken (fun q => q.2.2) :=
    PolyTM.snd_of (PolyTM.snd (eb := eEnv) (ec := encProd eSt encUQFToken))
  have hTag : PolyTM eQ encNat (fun q => q.2.2.1) := PolyTM.comp hTok (PolyTM.fst_cat splitEncNat)
  have hPol : PolyTM eQ encUPoly (fun q => q.2.2.2) := PolyTM.comp hTok (PolyTM.snd_cat splitEncNat)
  have hTrue : PolyTM eQ encUQFFormulaBits (fun _ => .const true) :=
    PolyTM.comp (PolyTM.const eQ encBool true) uConstBits_polyTM
  have hFalse : PolyTM eQ encUQFFormulaBits (fun _ => .const false) :=
    PolyTM.comp (PolyTM.const eQ encBool false) uConstBits_polyTM
  have hLift : PolyTM eQ encUPoly (fun q => uLiftPoly q.1.1 q.2.2.2) :=
    PolyTM.comp (PolyTM.pair hN' hPol) uLiftPoly_polyTM
  have hV : PolyTM eQ encNat (fun q => q.1.2 + 1 + q.2.1.1) :=
    PolyTM.comp₂ (PolyTM.comp hn PolyTM.natSucc) hGeOff PolyTM.natAdd
  have hB0 : PolyTM eQ eSt (fun q => (q.2.1.1, (.eqZero (uLiftPoly q.1.1 q.2.2.2), .const true) :: q.2.1.2)) :=
    PolyTM.pair hGeOff
      (PolyTM.comp₂ (PolyTM.pair (PolyTM.comp hLift uEqZeroBits_polyTM) hTrue) hStk (PolyTM.listCons ePair))
  have hGePol : PolyTM eQ encUPoly (fun q => uStrictGeUPoly q.1.1 (q.1.2 + 1 + q.2.1.1) q.2.2.2) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hN' hV) hPol) uStrictGeUPoly_polyTM
  have hSide : PolyTM eQ encUQFFormulaBits (fun q => uSideAtom q.1.1 (q.1.2 + 1 + q.2.1.1) (uLiftPoly q.1.1 q.2.2.2)) :=
    PolyTM.comp (PolyTM.pair (PolyTM.pair hN' hV) hLift) uSideAtom_polyTM
  have hB1 : PolyTM eQ eSt (fun q =>
      (q.2.1.1 + 1, (.geZero (uStrictGeUPoly q.1.1 (q.1.2 + 1 + q.2.1.1) q.2.2.2),
        uSideAtom q.1.1 (q.1.2 + 1 + q.2.1.1) (uLiftPoly q.1.1 q.2.2.2)) :: q.2.1.2)) :=
    PolyTM.pair (PolyTM.comp hGeOff PolyTM.natSucc)
      (PolyTM.comp₂ (PolyTM.pair (PolyTM.comp hGePol uGeZeroBits_polyTM) hSide) hStk (PolyTM.listCons ePair))
  have hB2 : PolyTM eQ eSt (fun q => (q.2.1.1, (.const false, .const true) :: q.2.1.2)) :=
    PolyTM.pair hGeOff (PolyTM.comp₂ (PolyTM.pair hFalse hTrue) hStk (PolyTM.listCons ePair))
  have hB3 : PolyTM eQ eSt (fun q => (q.2.1.1, (.const true, .const true) :: q.2.1.2)) :=
    PolyTM.pair hGeOff (PolyTM.comp₂ (PolyTM.pair hTrue hTrue) hStk (PolyTM.listCons ePair))
  let d : UQFFormula × UQFFormula := (.const true, .const true)
  have hHead : PolyTM eQ ePair (fun q => q.2.1.2.headD d) :=
    PolyTM.comp hStk (PolyTM.listHeadD hPairSplit d)
  have hTail : PolyTM eQ (encList ePair) (fun q => q.2.1.2.tail) :=
    PolyTM.comp hStk (PolyTM.listTail hPairSplit)
  have hHead2 : PolyTM eQ ePair (fun q => q.2.1.2.tail.headD d) :=
    PolyTM.comp hTail (PolyTM.listHeadD hPairSplit d)
  have hTail2 : PolyTM eQ (encList ePair) (fun q => q.2.1.2.tail.tail) :=
    PolyTM.comp hTail (PolyTM.listTail hPairSplit)
  have hB4 : PolyTM eQ eSt (fun q =>
      (q.2.1.1, (.not (q.2.1.2.headD d).1, (q.2.1.2.headD d).2) :: q.2.1.2.tail)) :=
    PolyTM.pair hGeOff (PolyTM.comp₂
      (PolyTM.pair (PolyTM.comp (PolyTM.fst_of hHead) uNotBits_polyTM) (PolyTM.snd_of hHead))
      hTail (PolyTM.listCons ePair))
  have hB5 : PolyTM eQ eSt (fun q =>
      (q.2.1.1, (.and (q.2.1.2.tail.headD d).1 (q.2.1.2.headD d).1,
                 .and (q.2.1.2.tail.headD d).2 (q.2.1.2.headD d).2) :: q.2.1.2.tail.tail)) :=
    PolyTM.pair hGeOff (PolyTM.comp₂
      (PolyTM.pair
        (PolyTM.comp₂ (PolyTM.fst_of hHead2) (PolyTM.fst_of hHead) uAndBits_polyTM)
        (PolyTM.comp₂ (PolyTM.snd_of hHead2) (PolyTM.snd_of hHead) uAndBits_polyTM))
      hTail2 (PolyTM.listCons ePair))
  have hB6 : PolyTM eQ eSt (fun q =>
      (q.2.1.1, (.or (q.2.1.2.tail.headD d).1 (q.2.1.2.headD d).1,
                 .and (q.2.1.2.tail.headD d).2 (q.2.1.2.headD d).2) :: q.2.1.2.tail.tail)) :=
    PolyTM.pair hGeOff (PolyTM.comp₂
      (PolyTM.pair
        (PolyTM.comp₂ (PolyTM.fst_of hHead2) (PolyTM.fst_of hHead) uOrBits_polyTM)
        (PolyTM.comp₂ (PolyTM.snd_of hHead2) (PolyTM.snd_of hHead) uAndBits_polyTM))
      hTail2 (PolyTM.listCons ePair))
  have h5 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 5) PolyTM.natBeq) hB5 hB6
  have h4 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 4) PolyTM.natBeq) hB4 h5
  have h3 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 3) PolyTM.natBeq) hB3 h4
  have h2 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 2) PolyTM.natBeq) hB2 h3
  have h1 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 1) PolyTM.natBeq) hB1 h2
  have h0 := PolyTM.ite (PolyTM.comp₂ hTag (PolyTM.const eQ encNat 0) PolyTM.natBeq) hB0 h1
  exact PolyTM.of_eq (fun q => by rcases q with ⟨⟨N', n⟩, ⟨⟨geOff, stk⟩, ⟨tag, f⟩⟩⟩; rfl) h0

private lemma encUPoly_mem_rpn_le {n : ℕ} (φ : QFFormula n) (tok : UQFToken)
    (htok : tok ∈ uQFToRPN (uQFFormulaOf φ)) :
    (encUPoly tok.2).length ≤ (encQFFormula φ).length := by
  induction φ with
  | atom a =>
    cases a with
    | eqZero f =>
      simp only [uQFFormulaOf, uQFToRPN, List.mem_singleton] at htok
      subst htok
      simp [encQFFormula, encQFAtom, encUPoly_uPolyOf]
      omega
    | geZero f =>
      simp only [uQFFormulaOf, uQFToRPN, List.mem_singleton] at htok
      subst htok
      simp [encQFFormula, encQFAtom, encUPoly_uPolyOf]
      omega
  | const b =>
    simp only [uQFFormulaOf, uQFToRPN, List.mem_singleton] at htok
    subst htok
    simp [encQFFormula, encUPoly, encList]
  | not ψ ih =>
    simp only [uQFFormulaOf, uQFToRPN, List.mem_append, List.mem_singleton] at htok
    rcases htok with h1 | rfl
    · have := ih h1; simp only [encQFFormula, List.length_cons]; omega
    · simp [encUPoly, encList, encQFFormula]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [uQFFormulaOf, uQFToRPN, List.mem_append, List.mem_singleton] at htok
    rcases htok with (h1 | h2) | rfl
    · have := ih₁ h1; simp only [encQFFormula, List.length_cons, List.length_append]; omega
    · have := ih₂ h2; simp only [encQFFormula, List.length_cons, List.length_append]; omega
    · simp [encUPoly, encList, encQFFormula]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [uQFFormulaOf, uQFToRPN, List.mem_append, List.mem_singleton] at htok
    rcases htok with (h1 | h2) | rfl
    · have := ih₁ h1; simp only [encQFFormula, List.length_cons, List.length_append]; omega
    · have := ih₂ h2; simp only [encQFFormula, List.length_cons, List.length_append]; omega
    · simp [encUPoly, encList, encQFFormula]

private lemma rpn_length_le_encQFFormula {n : ℕ} (φ : QFFormula n) :
    (uQFToRPN (uQFFormulaOf φ)).length ≤ (encQFFormula φ).length := by
  induction φ with
  | atom a => cases a <;> simp [uQFFormulaOf, uQFToRPN, encQFFormula]
  | const b => cases b <;> simp [uQFFormulaOf, uQFToRPN, encQFFormula]
  | not ψ ih => simp [uQFFormulaOf, uQFToRPN, encQFFormula]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, uQFToRPN, encQFFormula]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [uQFFormulaOf, uQFToRPN, encQFFormula]; omega

private lemma std_n_le_len (X : PLLETRInstance) : X.n ≤ (encodePLLETRStd X).length := by
  unfold encodePLLETRStd; simp only [List.length_append, encUnary, List.length_replicate]; omega

private lemma std_qfformula_le_len (X : PLLETRInstance) :
    (encQFFormula X.formula).length ≤ (encodePLLETRStd X).length := by
  unfold encodePLLETRStd; simp only [List.length_append]; omega

private lemma geCount_le_encQFFormula {n : ℕ} (φ : QFFormula n) :
    (collectGeAtoms φ).length ≤ (encQFFormula φ).length := by
  induction φ with
  | atom a => cases a <;> simp [collectGeAtoms, encQFFormula]
  | const b => simp [collectGeAtoms, encQFFormula]
  | not ψ ih => simp only [collectGeAtoms, encQFFormula, List.length_cons]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [collectGeAtoms, encQFFormula, List.length_cons, List.length_append]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [collectGeAtoms, encQFFormula, List.length_cons, List.length_append]; omega

private lemma std_geCount_le_len (X : PLLETRInstance) :
    (collectGeAtoms X.formula).length ≤ (encodePLLETRStd X).length := by
  have h1 := geCount_le_encQFFormula X.formula
  have h2 := std_qfformula_le_len X
  omega

private lemma std_N'_polyTM :
    PolyTM encodePLLETRStd encUnary (fun X => X.n + (collectGeAtoms X.formula).length + 1) := by
  have hN'_nat : PolyTM encodePLLETRStd encNat (fun X => X.n + (collectGeAtoms X.formula).length + 1) :=
    PolyTM.comp (PolyTM.comp₂ std_n_polyTM std_geCount_polyTM PolyTM.natAdd) PolyTM.natSucc
  refine PolyTM.natToUnary hN'_nat (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) (fun X => ?_)
  have hn := std_n_le_len X
  have hg := std_geCount_le_len X
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private def uPairRawLen (p : UQFFormula × UQFFormula) : ℕ :=
  (encUQFFormula p.1).length + (encUQFFormula p.2).length + 5

private def uStkRawSum (stk : List (UQFFormula × UQFFormula)) : ℕ :=
  (stk.map uPairRawLen).sum

private lemma encList_pair_len_le (stk : List (UQFFormula × UQFFormula)) :
    (encList (encProd encUQFFormulaBits encUQFFormulaBits) stk).length ≤ 5 * uStkRawSum stk + 1 := by
  induction stk with
  | nil => simp [encList, uStkRawSum]
  | cons p r ih =>
    simp only [encList, List.length_cons, List.length_append, uStkRawSum, List.map_cons,
      List.sum_cons, uPairRawLen, encProd_length, encUQFFormulaBits_len] at ih ⊢
    omega

private lemma uStrictify_mainPair_polyTM :
    PolyTM encodePLLETRStd (encProd encUQFFormulaBits encUQFFormulaBits) (fun X =>
      let N' := X.n + (collectGeAtoms X.formula).length + 1
      let hn : X.n ≤ N' := by omega
      let res := strictifySubformula N' hn X.formula 0
      (uQFFormulaOf res.1, uQFFormulaOf res.2.1)) := by
  let eEnv := encProd encUnary encNat
  let ePair := encProd encUQFFormulaBits encUQFFormulaBits
  let eSt := encProd encNat (encList ePair)
  let fEnv : PLLETRInstance → ℕ × ℕ := fun X => (X.n + (collectGeAtoms X.formula).length + 1, X.n)
  have hfEnv : PolyTM encodePLLETRStd eEnv fEnv := PolyTM.pair std_N'_polyTM std_n_polyTM
  have hleaf0 : PolyTM (encProd encUnary encUPoly) encUQFFormulaBits (fun p => .eqZero (uLiftPoly p.1 p.2)) :=
    PolyTM.comp uLiftPoly_polyTM uEqZeroBits_polyTM
  have hleaf1A : PolyTM (encProd (encProd encUnary encNat) encUPoly) encUQFFormulaBits
      (fun p => .geZero (uStrictGeUPoly p.1.1 p.1.2 p.2)) :=
    PolyTM.comp uStrictGeUPoly_polyTM uGeZeroBits_polyTM
  have hleaf1B : PolyTM (encProd (encProd encUnary encNat) encUPoly) encUQFFormulaBits
      (fun p => uSideAtom p.1.1 p.1.2 (uLiftPoly p.1.1 p.2)) :=
    PolyTM.comp
      (PolyTM.pair (PolyTM.fst (eb := encProd encUnary encNat) (ec := encUPoly))
        (PolyTM.comp (PolyTM.pair (PolyTM.fst_of (PolyTM.fst (eb := encProd encUnary encNat) (ec := encUPoly)))
          (PolyTM.snd (eb := encProd encUnary encNat) (ec := encUPoly))) uLiftPoly_polyTM))
      uSideAtom_polyTM
  obtain ⟨Q0, hQ0⟩ := PolyTM.output_poly hleaf0
  obtain ⟨Q1A, hQ1A⟩ := PolyTM.output_poly hleaf1A
  obtain ⟨Q1B, hQ1B⟩ := PolyTM.output_poly hleaf1B
  let Qm : Polynomial ℕ := Q0.comp (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) +
    Q1A.comp (Polynomial.C 18 * Polynomial.X + Polynomial.C 22) +
    Q1B.comp (Polynomial.C 18 * Polynomial.X + Polynomial.C 22) + Polynomial.C 30
  let B : Polynomial ℕ := Polynomial.C 10 * (Polynomial.X + Polynomial.C 1) * Qm + Polynomial.C 10
  have hfold := PolyTM.listFoldl_on (eg := encodePLLETRStd) (ea := eEnv) (es := eSt)
    splitEncUQFToken hfEnv
    (PolyTM.const encodePLLETRStd eSt (0, []))
    std_rpn_polyTM
    uStrictifyStep_polyTM B (fun X k hk => by
      set L := (encodePLLETRStd X).length
      set N' := X.n + (collectGeAtoms X.formula).length + 1
      have hn_le : X.n ≤ L := std_n_le_len X
      have hg_le : (collectGeAtoms X.formula).length ≤ L := std_geCount_le_len X
      have hN'_le : N' ≤ 2 * L + 1 := by omega
      have hN'_enc : (encUnary N').length ≤ 2 * L + 2 := by simp [encUnary]; omega
      have hrpn_len : (uQFToRPN (uQFFormulaOf X.formula)).length ≤ L :=
        le_trans (rpn_length_le_encQFFormula X.formula) (std_qfformula_le_len X)
      have hM_step : ∀ (geOff : ℕ) (stk : List (UQFFormula × UQFFormula)) (tok : UQFToken),
          geOff ≤ L → tok ∈ uQFToRPN (uQFFormulaOf X.formula) →
          (uStrictifyStep (N', X.n) (geOff, stk) tok).1 ≤ geOff + 1 ∧
          uStkRawSum (uStrictifyStep (N', X.n) (geOff, stk) tok).2 ≤
            uStkRawSum stk + Qm.eval L := by
        intro geOff stk tok hge htok
        have hpol_le : (encUPoly tok.2).length ≤ L :=
          le_trans (encUPoly_mem_rpn_le X.formula tok htok) (std_qfformula_le_len X)
        have harg0 : (encProd encUnary encUPoly (N', tok.2)).length ≤ 5 * L + 5 := by
          simp only [encProd_length]; omega
        have hv_le : X.n + 1 + geOff ≤ 2 * L + 1 := by omega
        have hv_enc : (encNat (X.n + 1 + geOff)).length ≤ 4 * L + 5 := by
          have := encNat_length_le_linear (X.n + 1 + geOff); omega
        have harg1 : (encProd (encProd encUnary encNat) encUPoly ((N', X.n + 1 + geOff), tok.2)).length ≤
            18 * L + 22 := by
          simp only [encProd_length]; omega
        have hq0 := le_trans (hQ0 (N', tok.2)) (poly_eval_mono Q0 harg0)
        have hq1a := le_trans (hQ1A ((N', X.n + 1 + geOff), tok.2)) (poly_eval_mono Q1A harg1)
        have hq1b := le_trans (hQ1B ((N', X.n + 1 + geOff), tok.2)) (poly_eval_mono Q1B harg1)
        dsimp only at hq0 hq1a hq1b
        rw [encUQFFormulaBits_len] at hq0 hq1a hq1b
        have hQm_eval : Qm.eval L = Q0.eval (5 * L + 5) + Q1A.eval (18 * L + 22) +
            Q1B.eval (18 * L + 22) + 30 := by
          simp [Qm, Polynomial.eval_comp]
        unfold uStrictifyStep
        dsimp only
        split_ifs
        · refine ⟨by omega, ?_⟩
          simp only [uStkRawSum, List.map_cons, List.sum_cons, uPairRawLen, encUQFFormula,
            List.length_cons, List.length_nil] at hq0 ⊢
          rw [hQm_eval]; omega
        · refine ⟨by omega, ?_⟩
          simp only [uStkRawSum, List.map_cons, List.sum_cons, uPairRawLen] at hq1a hq1b ⊢
          rw [hQm_eval]; omega
        · refine ⟨by omega, ?_⟩
          simp only [uStkRawSum, List.map_cons, List.sum_cons, uPairRawLen, encUQFFormula,
            List.length_cons, List.length_nil]
          rw [hQm_eval]; omega
        · refine ⟨by omega, ?_⟩
          simp only [uStkRawSum, List.map_cons, List.sum_cons, uPairRawLen, encUQFFormula,
            List.length_cons, List.length_nil]
          rw [hQm_eval]; omega
        · refine ⟨by omega, ?_⟩
          cases stk with
          | nil =>
            simp only [List.headD_nil, List.tail_nil, uStkRawSum, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, uPairRawLen, encUQFFormula, List.length_cons,
              List.length_nil]
            rw [hQm_eval]; omega
          | cons p r =>
            simp only [List.headD_cons, List.tail_cons, uStkRawSum, List.map_cons, List.sum_cons,
              uPairRawLen, encUQFFormula, List.length_cons]
            rw [hQm_eval]; omega
        · refine ⟨by omega, ?_⟩
          cases stk with
          | nil =>
            simp only [List.headD_nil, List.tail_nil, uStkRawSum, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, uPairRawLen, encUQFFormula, List.length_cons,
              List.length_append, List.length_nil]
            rw [hQm_eval]; omega
          | cons p2 r =>
            cases r with
            | nil =>
              simp only [List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil, uStkRawSum,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uPairRawLen, encUQFFormula,
                List.length_cons, List.length_append, List.length_nil]
              rw [hQm_eval]; omega
            | cons p1 r' =>
              simp only [List.headD_cons, List.tail_cons, uStkRawSum, List.map_cons, List.sum_cons,
                uPairRawLen, encUQFFormula, List.length_cons, List.length_append]
              rw [hQm_eval]; omega
        · refine ⟨by omega, ?_⟩
          cases stk with
          | nil =>
            simp only [List.headD_nil, List.tail_nil, uStkRawSum, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, uPairRawLen, encUQFFormula, List.length_cons,
              List.length_append, List.length_nil]
            rw [hQm_eval]; omega
          | cons p2 r =>
            cases r with
            | nil =>
              simp only [List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil, uStkRawSum,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uPairRawLen, encUQFFormula,
                List.length_cons, List.length_append, List.length_nil]
              rw [hQm_eval]; omega
            | cons p1 r' =>
              simp only [List.headD_cons, List.tail_cons, uStkRawSum, List.map_cons, List.sum_cons,
                uPairRawLen, encUQFFormula, List.length_cons, List.length_append]
              rw [hQm_eval]; omega
      have hfold_gen : ∀ (xs : List UQFToken) (geOff : ℕ) (stk : List (UQFFormula × UQFFormula)),
          geOff + xs.length ≤ L →
          (∀ tok ∈ xs, tok ∈ uQFToRPN (uQFFormulaOf X.formula)) →
          (xs.foldl (uStrictifyStep (N', X.n)) (geOff, stk)).1 ≤ geOff + xs.length ∧
          uStkRawSum (xs.foldl (uStrictifyStep (N', X.n)) (geOff, stk)).2 ≤
            uStkRawSum stk + xs.length * Qm.eval L := by
        intro xs
        induction xs with
        | nil => intro geOff stk _ _; simp
        | cons tok ts ih =>
          intro geOff stk hlen hmem
          simp only [List.foldl_cons, List.length_cons] at hlen ⊢
          obtain ⟨hs1, hs2⟩ := hM_step geOff stk tok (by omega) (hmem tok List.mem_cons_self)
          obtain ⟨hr1, hr2⟩ := ih (uStrictifyStep (N', X.n) (geOff, stk) tok).1
            (uStrictifyStep (N', X.n) (geOff, stk) tok).2 (by omega)
            (fun y hy => hmem y (List.mem_cons_of_mem tok hy))
          change (ts.foldl (uStrictifyStep (N', X.n)) (uStrictifyStep (N', X.n) (geOff, stk) tok)).1 ≤ _ at hr1
          change uStkRawSum (ts.foldl (uStrictifyStep (N', X.n)) (uStrictifyStep (N', X.n) (geOff, stk) tok)).2 ≤ _ at hr2
          have hmul : (ts.length + 1) * Qm.eval L = ts.length * Qm.eval L + Qm.eval L := by ring
          omega
      have htake_len : ((uQFToRPN (uQFFormulaOf X.formula)).take k).length ≤ L := by
        have h1 : ((uQFToRPN (uQFFormulaOf X.formula)).take k).length ≤
            (uQFToRPN (uQFFormulaOf X.formula)).length := by simp
        omega
      obtain ⟨hg_end, hstk_end⟩ := hfold_gen ((uQFToRPN (uQFFormulaOf X.formula)).take k) 0 []
        (by omega) (fun tok htok => List.mem_of_mem_take htok)
      dsimp only [N'] at hg_end hstk_end
      dsimp only [fEnv, eSt, ePair, encProd]
      rw [show (fun s b => uStrictifyStep (X.n + (collectGeAtoms X.formula).length + 1, X.n) s b) =
        uStrictifyStep (X.n + (collectGeAtoms X.formula).length + 1, X.n) from rfl]
      rw [encPair_length]
      have hg_enc : (encNat (((uQFToRPN (uQFFormulaOf X.formula)).take k).foldl
          (uStrictifyStep (X.n + (collectGeAtoms X.formula).length + 1, X.n)) (0, [])).1).length ≤ 2 * L + 3 := by
        have := encNat_length_le_linear (((uQFToRPN (uQFFormulaOf X.formula)).take k).foldl
          (uStrictifyStep (X.n + (collectGeAtoms X.formula).length + 1, X.n)) (0, [])).1
        omega
      have hstk_enc := encList_pair_len_le (((uQFToRPN (uQFFormulaOf X.formula)).take k).foldl
        (uStrictifyStep (X.n + (collectGeAtoms X.formula).length + 1, X.n)) (0, [])).2
      have hstk0 : uStkRawSum [] = 0 := rfl
      have hmul : ((uQFToRPN (uQFFormulaOf X.formula)).take k).length * Qm.eval L ≤ L * Qm.eval L :=
        Nat.mul_le_mul_right _ htake_len
      have hL_qm : 4 * L ≤ 5 * (L * Qm.eval L) := by
        have hQm_pos : 1 ≤ Qm.eval L := by simp [Qm]
        nlinarith
      have hB : B.eval L = 10 * (L * Qm.eval L) + 10 * Qm.eval L + 10 := by
        simp [B]; ring
      rw [hB]
      omega)
  have hPairSplit : HasPolySplitter ePair := HasPolySplitter.prod splitEncUQFFormulaBits
  let d : UQFFormula × UQFFormula := (.const true, .const true)
  have hres := PolyTM.comp (PolyTM.snd_of hfold) (PolyTM.listHeadD hPairSplit d)
  refine PolyTM.of_eq (fun X => ?_) hres
  dsimp only [Function.comp_apply, fEnv]
  have hn : X.n ≤ X.n + (collectGeAtoms X.formula).length + 1 := by omega
  rw [uStrictify_eq (X.n + (collectGeAtoms X.formula).length + 1) hn X.formula 0 []]
  rfl

private lemma uStrictifyMainFormula_polyTM :
    PolyTM encodePLLETRStd encUQFFormula (fun X => uQFFormulaOf (strictifyPLLETRMain X).formula) := by
  have hDom : PolyTM encodePLLETRStd encUQFFormulaBits (fun X =>
      uDomFormula (X.n + (collectGeAtoms X.formula).length + 1) (List.ofFn X.pairs) X.n) :=
    PolyTM.comp (PolyTM.pair std_N'_polyTM (PolyTM.pair std_pairs_polyTM std_nU_polyTM)) uDomFormula_polyTM
  have hVarN : PolyTM encodePLLETRStd encUQFFormulaBits (fun X =>
      .eqZero (uVarMinusOne (X.n + (collectGeAtoms X.formula).length + 1) X.n)) :=
    PolyTM.comp (PolyTM.comp (PolyTM.pair std_N'_polyTM std_n_polyTM) uVarMinusOne_polyTM) uEqZeroBits_polyTM
  have hC1 : PolyTM encodePLLETRStd encUQFFormulaBits (fun X =>
      .geZero (uConstOneUPoly (X.n + (collectGeAtoms X.formula).length + 1))) :=
    PolyTM.comp (PolyTM.comp std_N'_polyTM uConstOneUPoly_polyTM) uGeZeroBits_polyTM
  have hMain : PolyTM encodePLLETRStd encUQFFormulaBits (fun X =>
      let N' := X.n + (collectGeAtoms X.formula).length + 1
      let hn : X.n ≤ N' := by omega
      let res := strictifySubformula N' hn X.formula 0
      uQFFormulaOf res.1) :=
    PolyTM.fst_of uStrictify_mainPair_polyTM
  have hSide : PolyTM encodePLLETRStd encUQFFormulaBits (fun X =>
      let N' := X.n + (collectGeAtoms X.formula).length + 1
      let hn : X.n ≤ N' := by omega
      let res := strictifySubformula N' hn X.formula 0
      uQFFormulaOf res.2.1) :=
    PolyTM.snd_of uStrictify_mainPair_polyTM
  have hAnd4 := PolyTM.comp₂ hMain hC1 uAndBits_polyTM
  have hAnd3 := PolyTM.comp₂ hSide hAnd4 uAndBits_polyTM
  have hAnd2 := PolyTM.comp₂ hVarN hAnd3 uAndBits_polyTM
  have hAnd1 := PolyTM.comp₂ hDom hAnd2 uAndBits_polyTM
  refine PolyTM.of_eq (fun X => ?_) (PolyTM.comp hAnd1 encUQFFormulaBits_to_raw)
  dsimp only [Function.comp_apply, strictifyPLLETRMain, uQFFormulaOf]
  rw [uDomFormula_eq, uVarMinusOne_eq, uConstOneUPoly_eq]
  rfl

/-- **Polynomial-Time `TM2` Computability**: `strictifyPLLETR` is computable in polynomial time
under the standard encoding `encodePLLETRStd`. -/
theorem strictifyPLLETR_polyTM_std :
    PolyTM encodePLLETRStd encodePLLETRStd strictifyPLLETR := by
  have hm0 : PolyTM encodePLLETRStd encBool (fun X => X.m == 0) :=
    PolyTM.comp₂ std_m_polyTM (PolyTM.const encodePLLETRStd encNat 0) PolyTM.natBeq
  have hn0 : PolyTM encodePLLETRStd encBool (fun X => X.n == 0) :=
    PolyTM.comp₂ std_n_polyTM (PolyTM.const encodePLLETRStd encNat 0) PolyTM.natBeq
  have heval0 : PolyTM encodePLLETRStd encBool (fun X => uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula))) :=
    PolyTM.comp std_rpn_polyTM uEvalZeroVar_polyTM
  have hm' : PolyTM encodePLLETRStd encNat (fun X => (strictifyPLLETR X).m) := by
    refine PolyTM.of_eq (fun X => ?_) (PolyTM.ite hm0
      (PolyTM.const encodePLLETRStd encNat 1) (PolyTM.comp std_m_polyTM PolyTM.natSucc))
    unfold strictifyPLLETR
    by_cases hm : X.m = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hn : X.n = 0
      · simp only [hn, ↓reduceDIte]
        by_cases he : evalZeroVarFormula (hn ▸ X.formula) = true
        · simp [he, fixedTruePLLETR]
        · simp [he, fixedFalsePLLETR]
      · simp [hn, fixedFalsePLLETR]
    · simp [hm, strictifyPLLETRMain]
  have hpairs' : PolyTM encodePLLETRStd (encList encIntVec2) (fun X => List.ofFn (strictifyPLLETR X).pairs) := by
    have hcons : PolyTM encodePLLETRStd (encList encIntVec2) (fun X => unitPair :: List.ofFn X.pairs) :=
      PolyTM.comp₂ (PolyTM.const encodePLLETRStd encIntVec2 unitPair) std_pairs_polyTM (PolyTM.listCons encIntVec2)
    refine PolyTM.of_eq (fun X => ?_) (PolyTM.ite hm0
      (PolyTM.const encodePLLETRStd (encList encIntVec2) [unitPair]) hcons)
    unfold strictifyPLLETR
    by_cases hm : X.m = 0
    · rw [dif_pos hm]; simp only [hm, beq_self_eq_true, ↓reduceIte]
      by_cases hn : X.n = 0
      · rw [dif_pos hn]
        by_cases he : evalZeroVarFormula (hn ▸ X.formula) = true
        · rw [if_pos he]; simp [fixedTruePLLETR, List.ofFn_succ]
        · rw [if_neg he]; simp [fixedFalsePLLETR, List.ofFn_succ]
      · rw [dif_neg hn]; simp [fixedFalsePLLETR, List.ofFn_succ]
    · rw [dif_neg hm]; simp only [hm, beq_iff_eq, ↓reduceIte, strictifyPLLETRMain]
      rw [List.ofFn_succ]
      exact congrArg₂ List.cons (consPair_zero unitPair X.pairs).symm
        (congrArg List.ofFn (funext fun e => (consPair_succ unitPair X.pairs e).symm))
  have hn'U : PolyTM encodePLLETRStd encUnary (fun X => (strictifyPLLETR X).n) := by
    refine PolyTM.of_eq (fun X => ?_) (PolyTM.ite hm0
      (PolyTM.const encodePLLETRStd encUnary 1) std_N'_polyTM)
    unfold strictifyPLLETR
    by_cases hm : X.m = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hn : X.n = 0
      · simp only [hn, ↓reduceDIte]
        by_cases he : evalZeroVarFormula (hn ▸ X.formula) = true
        · simp [he, fixedTruePLLETR]
        · simp [he, fixedFalsePLLETR]
      · simp [hn, fixedFalsePLLETR]
    · simp [hm, strictifyPLLETRMain]
  have hform' : PolyTM encodePLLETRStd encUQFFormula (fun X => uQFFormulaOf (strictifyPLLETR X).formula) := by
    have hZeroVarBranch := PolyTM.ite heval0
      (PolyTM.const encodePLLETRStd encUQFFormula (uQFFormulaOf fixedTruePLLETR.formula))
      (PolyTM.const encodePLLETRStd encUQFFormula (uQFFormulaOf fixedFalsePLLETR.formula))
    have hm0Branch := PolyTM.ite hn0 hZeroVarBranch
      (PolyTM.const encodePLLETRStd encUQFFormula (uQFFormulaOf fixedFalsePLLETR.formula))
    refine PolyTM.of_eq (fun X => ?_) (PolyTM.ite hm0 hm0Branch uStrictifyMainFormula_polyTM)
    unfold strictifyPLLETR
    by_cases hm : X.m = 0
    · rw [dif_pos hm]; simp only [hm, beq_self_eq_true, ↓reduceIte]
      by_cases hn : X.n = 0
      · rw [dif_pos hn]; simp only [hn, beq_self_eq_true, ↓reduceIte]
        have hcast : uQFFormulaOf X.formula = uQFFormulaOf (hn ▸ X.formula) := by
          cases X with | mk m pairs n formula =>
          dsimp only at hn; subst hn; rfl
        have heq : uEvalZeroVar (uQFToRPN (uQFFormulaOf X.formula)) =
            evalZeroVarFormula (hn ▸ X.formula) := by
          rw [hcast, uEvalZeroVar_eq]
        rw [heq]
        cases evalZeroVarFormula (hn ▸ X.formula) <;> simp
      · rw [dif_neg hn]; simp [hn]
    · rw [dif_neg hm]; simp [hm]
  have hCat := PolyTM.concat hm' (PolyTM.concat hpairs' (PolyTM.concat hn'U hform'))
  obtain ⟨m⟩ := hCat
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun X => ?_⟩⟩
  have hm_out := m.outputsFun X
  dsimp only [encCat] at hm_out
  rw [encodePLLETRStd_split (strictifyPLLETR X)]
  exact hm_out

end PolyTMImpl

end ConnLean
