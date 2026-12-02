import ConnLean.TM2LowerAlg
import ConnLean.Section6Encoding

/-!
# The standard encodings are prefix-free, hence injective

An encoding `e : α → List Bool` is *prefix-free* (`PrefixFree e`) when `e a ++ r = e b ++ r'`
forces `a = b` (and then `r = r'`).  Prefix-free encodings are injective, which is what a
`FinEncoding` needs (its `decode` must invert `encode`).

We show that every encoding of an input of `CONN`, `PLL-ETR`, `PlanarSqrtSum` and `SAT` used by
the reductions is prefix-free.
-/

namespace ConnLean.Millennium

open ConnLean

/-- `e a ++ r = e b ++ r'` forces `a = b`. -/
def PrefixFree {α : Type*} (e : α → List Bool) : Prop :=
  ∀ a b r r', e a ++ r = e b ++ r' → a = b

namespace PrefixFree

variable {α β : Type*}

lemma split {e : α → List Bool} (h : PrefixFree e) {a b : α} {r r' : List Bool}
    (hab : e a ++ r = e b ++ r') : a = b ∧ r = r' := by
  obtain rfl := h a b r r' hab
  exact ⟨rfl, List.append_cancel_left hab⟩

lemma injective {e : α → List Bool} (h : PrefixFree e) : Function.Injective e :=
  fun a b hab => h a b [] [] (by rw [hab])

/-- Transport along an injective map. -/
lemma comp {e : β → List Bool} (h : PrefixFree e) {f : α → β} (hf : Function.Injective f) :
    PrefixFree (fun a => e (f a)) :=
  fun _ _ r r' hab => hf (h _ _ r r' hab)

/-- Concatenation of two prefix-free encodings of jointly injective data. -/
lemma append {γ : Type*} {e₁ : β → List Bool} {e₂ : γ → List Bool}
    (h₁ : PrefixFree e₁) (h₂ : PrefixFree e₂) (f : α → β) (g : α → γ)
    (hfg : ∀ a b, f a = f b → g a = g b → a = b) :
    PrefixFree (fun a => e₁ (f a) ++ e₂ (g a)) := by
  intro a b r r' hab
  simp only [List.append_assoc] at hab
  obtain ⟨h1, hab⟩ := h₁.split hab
  exact hfg a b h1 (h₂ _ _ r r' hab)

end PrefixFree

/-! ## Primitives -/

lemma prefixFree_encBool : PrefixFree encBool := by
  intro a b r r' h
  exact (by simpa [encBool] using h : a = b ∧ r = r').1

/-- The tagged list `[true,b₁,true,b₂,…,false]` of a bit-string. -/
lemma prefixFree_tagged :
    PrefixFree (fun l : List Bool => l.flatMap (fun b => [true, b]) ++ [false]) := by
  intro a
  induction a with
  | nil =>
    intro b r r' h
    cases b with
    | nil => rfl
    | cons y t => simp at h
  | cons x t ih =>
    intro b r r' h
    cases b with
    | nil => simp at h
    | cons y s =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih s r r' (by simpa [List.append_assoc] using h)]

lemma natBitsLSB_injective : Function.Injective natBitsLSB := fun a b h => by
  rw [← lsbVal_natBitsLSB a, ← lsbVal_natBitsLSB b, h]

lemma prefixFree_encNat : PrefixFree encNat :=
  prefixFree_tagged.comp natBitsLSB_injective

lemma prefixFree_encInt : PrefixFree encInt := by
  have h : PrefixFree (fun z : ℤ => encBool (decide (z < 0)) ++ encNat z.natAbs) :=
    PrefixFree.append prefixFree_encBool prefixFree_encNat _ _ (fun a b h1 h2 => by
      simp only [decide_eq_decide] at h1
      omega)
  exact h

lemma prefixFree_encRat : PrefixFree encRat :=
  PrefixFree.append prefixFree_encInt prefixFree_encNat Rat.num Rat.den
    (fun _ _ h1 h2 => Rat.ext h1 h2)

lemma prefixFree_encUnary : PrefixFree encUnary := by
  intro a
  induction a with
  | zero =>
    intro b r r' h
    cases b with
    | zero => rfl
    | succ k => simp [encUnary, List.replicate_succ] at h
  | succ k ih =>
    intro b r r' h
    cases b with
    | zero => simp [encUnary, List.replicate_succ] at h
    | succ j =>
      simp only [encUnary, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      rw [ih j r r' h]

lemma prefixFree_encList {α : Type*} {e : α → List Bool} (he : PrefixFree e) :
    PrefixFree (encList e) := by
  intro a
  induction a with
  | nil =>
    intro b r r' h
    cases b with
    | nil => rfl
    | cons y t => simp [encList] at h
  | cons x t ih =>
    intro b r r' h
    cases b with
    | nil => simp [encList] at h
    | cons y s =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h₁⟩ := he.split h
      rw [ih s r r' h₁]

lemma encList_comp {α β : Type*} (e : β → List Bool) (f : α → β) (l : List α) :
    encList (fun a => e (f a)) l = encList e (l.map f) := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [encList, ih]

lemma prefixFree_encFinFun {α : Type*} {n : ℕ} {e : α → List Bool} (he : PrefixFree e) :
    PrefixFree (encFinFun (n := n) e) :=
  (prefixFree_encList he).comp List.ofFn_injective

lemma prefixFree_encIntVec2 : PrefixFree encIntVec2 :=
  PrefixFree.append prefixFree_encInt prefixFree_encInt IntVec2.a IntVec2.b
    (fun u v h1 h2 => by cases u; cases v; simp_all)

lemma prefixFree_encSparseMonomial {n : ℕ} : PrefixFree (encSparseMonomial (n := n)) :=
  PrefixFree.append prefixFree_encInt (prefixFree_encFinFun prefixFree_encUnary)
    SparseMonomial.coeff SparseMonomial.exps
    (fun u v h1 h2 => by cases u; cases v; simp_all)

lemma prefixFree_encSparsePoly {n : ℕ} : PrefixFree (encSparsePoly (n := n)) :=
  prefixFree_encList prefixFree_encSparseMonomial

lemma prefixFree_encQFAtom {n : ℕ} : PrefixFree (encQFAtom (n := n)) := by
  intro a b r r' h
  cases a <;> cases b <;>
    simp only [encQFAtom, List.cons_append, List.cons.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and] at h <;>
    rw [prefixFree_encSparsePoly _ _ _ _ h]

lemma prefixFree_encQFFormula {n : ℕ} : PrefixFree (encQFFormula (n := n)) := by
  intro a
  induction a with
  | atom x =>
    intro b r r' h
    cases b <;> simp [encQFFormula] at h
    rw [prefixFree_encQFAtom _ _ _ _ h]
  | const x =>
    intro b r r' h
    cases b <;> simp [encQFFormula] at h
    rw [h.1]
  | not φ ih =>
    intro b r r' h
    cases b <;> simp [encQFFormula] at h
    rw [ih _ _ _ h]
  | and φ ψ ih₁ ih₂ =>
    intro b r r' h
    cases b <;> simp only [encQFFormula, List.cons_append, List.cons.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, and_false, true_and, List.append_assoc] at h
    obtain rfl := ih₁ _ _ _ h
    rw [ih₂ _ _ _ (List.append_cancel_left h)]
  | or φ ψ ih₁ ih₂ =>
    intro b r r' h
    cases b <;> simp only [encQFFormula, List.cons_append, List.cons.injEq, Bool.true_eq_false, false_and, and_false, true_and, List.append_assoc] at h
    obtain rfl := ih₁ _ _ _ h
    rw [ih₂ _ _ _ (List.append_cancel_left h)]

/-! ## The four problems -/

lemma prefixFree_ratPair : PrefixFree (fun v : ℚ × ℚ => encRat v.1 ++ encRat v.2) :=
  PrefixFree.append prefixFree_encRat prefixFree_encRat Prod.fst Prod.snd
    (fun _ _ h1 h2 => Prod.ext h1 h2)

lemma prefixFree_encRatSimplePolygon : PrefixFree encRatSimplePolygon := by
  intro P Q r r' h
  obtain ⟨m, vP, sP⟩ := P
  obtain ⟨m', vQ, sQ⟩ := Q
  simp only [encRatSimplePolygon, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encNat.split h
  rw [encList_comp (fun v : ℚ × ℚ => encRat v.1 ++ encRat v.2)
      (fun i : Fin (m + 3) => vP (i.1 : ZMod (m + 3))),
    encList_comp (fun v : ℚ × ℚ => encRat v.1 ++ encRat v.2)
      (fun i : Fin (m + 3) => vQ (i.1 : ZMod (m + 3)))] at h1
  have hmap := prefixFree_encList prefixFree_ratPair _ _ _ _ h1
  have hv : vP = vQ := by
    funext x
    have hx : x = ((⟨x.val, ZMod.val_lt x⟩ : Fin (m + 3)).1 : ZMod (m + 3)) :=
      (ZMod.natCast_zmod_val x).symm
    rw [← List.ofFn_eq_map, ← List.ofFn_eq_map] at hmap
    have := congrFun (List.ofFn_injective hmap) ⟨x.val, ZMod.val_lt x⟩
    rw [hx]
    exact this
  subst hv
  rfl

lemma prefixFree_encodeConn : PrefixFree encodeConn := by
  intro X Y r r' h
  obtain ⟨n, hn, pX⟩ := X
  obtain ⟨n', hn', pY⟩ := Y
  simp only [encodeConn, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encNat.split h
  rw [prefixFree_encFinFun prefixFree_encRatSimplePolygon _ _ _ _ h1]

lemma prefixFree_encodePLLETRStd : PrefixFree encodePLLETRStd := by
  intro X Y r r' h
  obtain ⟨m, pX, n, fX⟩ := X
  obtain ⟨m', pY, n', fY⟩ := Y
  simp only [encodePLLETRStd, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encNat.split h
  obtain ⟨rfl, h2⟩ := (prefixFree_encFinFun prefixFree_encIntVec2).split h1
  obtain ⟨rfl, h3⟩ := prefixFree_encUnary.split h2
  rw [prefixFree_encQFFormula _ _ _ _ h3]

lemma prefixFree_encPlanarSqrtSumTerm : PrefixFree encPlanarSqrtSumTerm := by
  intro s t r r' h
  obtain ⟨c, a, b, hs⟩ := s
  obtain ⟨c', a', b', ht⟩ := t
  simp only [encPlanarSqrtSumTerm, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encInt.split h
  obtain ⟨rfl, h2⟩ := prefixFree_encInt.split h1
  obtain ⟨rfl, h3⟩ := prefixFree_encInt.split h2
  rfl

lemma prefixFree_encodePlanarSqrtSum : PrefixFree encodePlanarSqrtSum := by
  intro s t r r' h
  obtain ⟨ls⟩ := s
  obtain ⟨lt⟩ := t
  rw [show ls = lt from prefixFree_encList prefixFree_encPlanarSqrtSumTerm _ _ _ _ h]

lemma prefixFree_encCNFLiteral {n : ℕ} : PrefixFree (encCNFLiteral (n := n)) := by
  intro s t r r' h
  obtain ⟨v, p⟩ := s
  obtain ⟨v', p'⟩ := t
  simp only [encCNFLiteral, List.append_assoc] at h
  obtain ⟨hv, h1⟩ := prefixFree_encNat.split h
  obtain rfl := Fin.ext hv
  rw [prefixFree_encBool _ _ _ _ h1]

lemma prefixFree_encodeCNF : PrefixFree encodeCNF := by
  intro φ ψ r r' h
  obtain ⟨n, cφ⟩ := φ
  obtain ⟨n', cψ⟩ := ψ
  simp only [encodeCNF, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := prefixFree_encUnary.split h
  rw [prefixFree_encList (prefixFree_encList prefixFree_encCNFLiteral) _ _ _ _ h1]

end ConnLean.Millennium
