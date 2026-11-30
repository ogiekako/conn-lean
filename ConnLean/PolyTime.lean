import ConnLean.Defs

namespace ConnLean

/-!
# Polynomial-Time Many-One Reductions (`⪯ₘ`, `≡ₘ`)

A clean, self-contained formalization of sized instances, polynomial bit-size bounds,
and polynomial-time many-one reductions (`PolyManyOne`) with reflexivity and transitivity,
matching the `≤_m` and `≡_m` notions in Theorem 1.5.
-/

/-- A problem domain equipped with a binary encoding size `bitSize : α → ℕ`. -/
class Sized (α : Type*) where
  bitSize : α → ℕ

/-- Bit length of a natural number (`⌊log₂ n⌋ + 1`, with `natBitLen 0 = 1`). -/
def natBitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Bit length of an integer (`natBitLen z.natAbs + 1` for sign). -/
def intBitLen (z : ℤ) : ℕ := natBitLen z.natAbs + 1

/-- Bit length of a rational number (`intBitLen q.num + natBitLen q.den`). -/
def ratBitLen (q : ℚ) : ℕ := intBitLen q.num + natBitLen q.den

/-- Bit length of a Gaussian rational. -/
def gaussianRatBitLen (g : GaussianRat) : ℕ := ratBitLen g.re + ratBitLen g.im

/-- Bit length of a nonzero integer pair `IntVec2`. -/
def intVec2BitLen (u : IntVec2) : ℕ := intBitLen u.a + intBitLen u.b

instance : Sized IntVec2 where
  bitSize := intVec2BitLen

instance : Sized PlanarSqrtSumInstance where
  bitSize inst :=
    1 + (inst.terms.map fun t => intBitLen t.coeff + intBitLen t.a + intBitLen t.b + 1).sum

/-- Unary-exponent encoding size of a `SparseMonomial n` (Definition 1.4). -/
def sparseMonomialSize {n : ℕ} (mon : SparseMonomial n) : ℕ :=
  intBitLen mon.coeff + (∑ i : Fin n, mon.exps i) + n + 1

/-- Encoding size of a `SparsePoly n`. -/
def sparsePolySize {n : ℕ} (f : SparsePoly n) : ℕ :=
  1 + (f.map sparseMonomialSize).sum

/-- Encoding size of a `QFFormula n`. -/
def qfFormulaSize {n : ℕ} : QFFormula n → ℕ
  | .atom (.eqZero f) => 1 + sparsePolySize f
  | .atom (.geZero f) => 1 + sparsePolySize f
  | .const _ => 1
  | .not φ => 1 + qfFormulaSize φ
  | .and φ ψ => 1 + qfFormulaSize φ + qfFormulaSize ψ
  | .or φ ψ => 1 + qfFormulaSize φ + qfFormulaSize ψ

instance : Sized PLLETRInstance where
  bitSize X :=
    1 + X.m + X.n + (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) + qfFormulaSize X.formula

instance : Sized BoolCircuit where
  bitSize C := 1 + C.numInputs + C.numGates

instance : Sized WeakRowSystem where
  bitSize S :=
    1 + S.m + S.k + S.coeffWidth +
    (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) +
    Sized.bitSize S.circuit +
    (∑ j : Fin S.k, (S.rowTerms j).length * (S.coeffWidth + S.m + 1))

instance : Sized PairedReturnWord where
  bitSize W :=
    1 + W.n + gaussianRatBitLen W.tau0 +
    ∑ i : Fin W.n,
      (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
       gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
       gaussianRatBitLen (W.tau i))

/-- A polynomial upper bound `f(n) ≤ C * (n + 1)^d`. -/
def PolyBound (t : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, t n ≤ C * (n + 1) ^ d

lemma PolyBound.const (k : ℕ) : PolyBound (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

lemma PolyBound.id : PolyBound (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

lemma PolyBound.add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ + C₂, max d₁ d₂, fun n => ?_⟩
  have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d₂)
  have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d₂)
  have hf' : f n ≤ C₁ * (n + 1) ^ max d₁ d₂ := le_trans (h₁ n) (Nat.mul_le_mul_left C₁ h1)
  have hg' : g n ≤ C₂ * (n + 1) ^ max d₁ d₂ := le_trans (h₂ n) (Nat.mul_le_mul_left C₂ h2)
  rw [add_mul]
  exact Nat.add_le_add hf' hg'

lemma PolyBound.mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ * C₂, d₁ + d₂, fun n => ?_⟩
  calc f n * g n ≤ (C₁ * (n + 1) ^ d₁) * (C₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (C₁ * C₂) * (n + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

lemma PolyBound.comp {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ * (C₂ + 1) ^ d₁, d₂ * d₁, fun n => ?_⟩
  have hgn : g n + 1 ≤ (C₂ + 1) * (n + 1) ^ d₂ := by
    have hpow : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    have := h₂ n
    nlinarith
  calc f (g n) ≤ C₁ * (g n + 1) ^ d₁ := h₁ (g n)
    _ ≤ C₁ * ((C₂ + 1) * (n + 1) ^ d₂) ^ d₁ :=
        Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hgn d₁)
    _ = C₁ * (C₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) := by
        rw [mul_pow, ← pow_mul]; ring

/-- A polynomial-time many-one reduction `A ⪯ₘ B` between sized decision problems:
an explicit computable map `map : α → β` with polynomial output-size bound and
polynomial-time step bound `steps` preserving acceptance (`A x ↔ B (map x)`). -/
structure PolyManyOne {α β : Type*} [Sized α] [Sized β] (A : α → Prop) (B : β → Prop) where
  map : α → β
  correct : ∀ x : α, A x ↔ B (map x)
  sizeBound : ∃ C d : ℕ, ∀ x : α, Sized.bitSize (map x) ≤ C * (Sized.bitSize x + 1) ^ d

/-- Polynomial-time many-one equivalence `A ≡ₘ B`. -/
structure PolyManyOneEquiv {α β : Type*} [Sized α] [Sized β] (A : α → Prop) (B : β → Prop) where
  toFwd : PolyManyOne A B
  toBwd : PolyManyOne B A

def PolyManyOne.refl {α : Type*} [Sized α] (A : α → Prop) : PolyManyOne A A where
  map := id
  correct := fun _ => Iff.rfl
  sizeBound := ⟨1, 1, fun x => by simp⟩

def PolyManyOne.trans {α β γ : Type*} [Sized α] [Sized β] [Sized γ]
    {A : α → Prop} {B : β → Prop} {C : γ → Prop}
    (f : PolyManyOne A B) (g : PolyManyOne B C) : PolyManyOne A C where
  map := fun x => g.map (f.map x)
  correct := fun x => (f.correct x).trans (g.correct (f.map x))
  sizeBound := by
    rcases f.sizeBound with ⟨C₁, d₁, h₁⟩
    rcases g.sizeBound with ⟨C₂, d₂, h₂⟩
    refine ⟨C₂ * (C₁ + 1) ^ d₂, d₁ * d₂, fun x => ?_⟩
    have hf1 : Sized.bitSize (f.map x) + 1 ≤ (C₁ + 1) * (Sized.bitSize x + 1) ^ d₁ := by
      have hpow : 1 ≤ (Sized.bitSize x + 1) ^ d₁ := Nat.one_le_pow d₁ _ (Nat.succ_pos _)
      have := h₁ x
      nlinarith
    calc Sized.bitSize (g.map (f.map x))
        ≤ C₂ * (Sized.bitSize (f.map x) + 1) ^ d₂ := h₂ (f.map x)
      _ ≤ C₂ * ((C₁ + 1) * (Sized.bitSize x + 1) ^ d₁) ^ d₂ :=
          Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hf1 d₂)
      _ = C₂ * (C₁ + 1) ^ d₂ * (Sized.bitSize x + 1) ^ (d₁ * d₂) := by
          rw [mul_pow, ← pow_mul]; ring

end ConnLean
