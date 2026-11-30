import ConnLean.TM2Std
import ConnLean.Triangulate

/-!
# Polynomial-Time `TM2` Computability of `normalizeConn`

Proves `normalizeConn_polyTM : PolyTM encodeConn encodeNormalizedConn normalizeConn`
purely on top of `ConnLean.TM2Std` and `ConnLean.TM2Core`.
-/

namespace ConnLean

/-! ## Section 0: Small Shared Helpers for Encodings & Lists -/

lemma ratNum_polyTM : PolyTM encRat encInt Rat.num := by
  have h := splitEncInt.fst_concat (eb := encNat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => by simpa [encRat] using m.outputsFun (q.num, q.den)⟩⟩

lemma ratDen_polyTM : PolyTM encRat encNat Rat.den := by
  have h := splitEncInt.snd_concat (eb := encNat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => by simpa [encRat] using m.outputsFun (q.num, q.den)⟩⟩

lemma gIntRe_polyTM : PolyTM encGaussianInt encInt GaussianInt.re := by
  have h := splitEncInt.fst_concat (eb := encInt)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => by simpa [encGaussianInt] using m.outputsFun (g.re, g.im)⟩⟩

lemma gIntIm_polyTM : PolyTM encGaussianInt encInt GaussianInt.im := by
  have h := splitEncInt.snd_concat (eb := encInt)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => by simpa [encGaussianInt] using m.outputsFun (g.re, g.im)⟩⟩

lemma gIntMk_polyTM : PolyTM (encProd encInt encInt) encGaussianInt (fun p => ⟨p.1, p.2⟩) := by
  have h := PolyTM.concat (PolyTM.fst (eb := encInt) (ec := encInt))
    (PolyTM.snd (eb := encInt) (ec := encInt))
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => by simpa [encGaussianInt] using m.outputsFun p⟩⟩

lemma encList_length_le_of_bound {α : Type} (e : α → List Bool) (l : List α) (M : ℕ)
    (hM : ∀ x ∈ l, (e x).length ≤ M) :
    (encList e l).length ≤ 1 + l.length * (M + 1) := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [encList, List.length_cons, List.length_append]
    have h1 := hM a List.mem_cons_self
    have h2 := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    have hmul : (t.length + 1) * (M + 1) = t.length * (M + 1) + (M + 1) := by ring
    omega

lemma encA_le_encList {α : Type} (e : α → List Bool) {a : α} {l : List α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    simp only [encList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

lemma encList_append_len {α : Type} (e : α → List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length + 1 = (encList e l₁).length + (encList e l₂).length := by
  induction l₁ with
  | nil => simp [encList, Nat.add_comm]
  | cons a t ih =>
    simp only [List.cons_append, encList, List.length_cons, List.length_append] at ih ⊢
    omega

lemma encList_rev_len {α : Type} (e : α → List Bool) (l : List α) :
    (encList e l.reverse).length = (encList e l).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons]
    have h := encList_append_len e t.reverse [a]
    simp only [encList, List.length_cons, List.length_append, List.length_nil] at h ⊢
    omega

lemma encList_map_eq {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (hf : ∀ a, ea a = eb (f a)) (l : List α) :
    encList ea l = encList eb (l.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [encList, List.map_cons, hf, ih]

lemma encList_map_congr {α β γ : Type} (eb : β → List Bool) (ec : γ → List Bool)
    (f : α → β) (g : α → γ) (h : ∀ a, eb (f a) = ec (g a)) (l : List α) :
    encList eb (l.map f) = encList ec (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, encList, h, ih]

lemma encList_ofFn_eq {n : ℕ} {α : Type} (e : α → List Bool) (f : Fin n → α) :
    encFinFun e f = encList e ((List.finRange n).map f) := by
  simp [encFinFun, List.ofFn_eq_map]

lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma natBitLen_mul_le_tri (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
  have hab_lt : a * b < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha_lt hb_lt
  have hlog := (Nat.log_lt_iff_lt_pow (by omega) hab).mpr hab_lt
  omega

/-! ## Section 1: Raw Input & Output Types for `normalizeConn` -/

abbrev RawRatPt := ℚ × ℚ
def encRawRatPt (p : RawRatPt) : List Bool := encRat p.1 ++ encRat p.2

lemma splitEncRawRatPt : HasPolySplitter encRawRatPt :=
  splitEncRat.append splitEncRat

abbrev RawRatPoly := ℕ × List RawRatPt
def encRawRatPoly (P : RawRatPoly) : List Bool := encNat P.1 ++ encList encRawRatPt P.2

lemma splitEncRawRatPoly : HasPolySplitter encRawRatPoly :=
  splitEncNat.append (splitEncList splitEncRawRatPt)

abbrev RawConn := ℕ × List RawRatPoly
def encRawConn (r : RawConn) : List Bool := encNat r.1 ++ encList encRawRatPoly r.2

abbrev RawIntEdge := GaussianInt × GaussianInt
def encRawIntEdge (e : RawIntEdge) : List Bool := encGaussianInt e.1 ++ encGaussianInt e.2

lemma splitEncRawIntEdge : HasPolySplitter encRawIntEdge :=
  splitEncGaussianInt.append splitEncGaussianInt

abbrev RawIntTri := GaussianInt × (GaussianInt × GaussianInt)
def encRawIntTri (t : RawIntTri) : List Bool :=
  encGaussianInt t.1 ++ (encGaussianInt t.2.1 ++ encGaussianInt t.2.2)

lemma splitEncRawIntTri : HasPolySplitter encRawIntTri :=
  splitEncGaussianInt.append (splitEncGaussianInt.append splitEncGaussianInt)

abbrev RawNormPoly := List RawIntEdge × List RawIntTri
def encRawNormPoly (P : RawNormPoly) : List Bool :=
  encList encRawIntEdge P.1 ++ encList encRawIntTri P.2

lemma splitEncRawNormPoly : HasPolySplitter encRawNormPoly :=
  (splitEncList splitEncRawIntEdge).append (splitEncList splitEncRawIntTri)

abbrev RawNormConn := ℕ × List RawNormPoly
def encRawNormConn (r : RawNormConn) : List Bool := encNat r.1 ++ encList encRawNormPoly r.2

/-! ## Section 2: Common Denominator & Scaling -/

def rawPolyDenom (vs : List RawRatPt) : ℕ :=
  vs.foldl (fun acc p => acc * (p.1.den * p.2.den)) 1

def rawCommonDenom (polys : List RawRatPoly) : ℕ :=
  polys.foldl (fun acc P => acc * rawPolyDenom P.2) 1

lemma natBitLen_rawPolyDenom_le (vs : List RawRatPt) :
    natBitLen (rawPolyDenom vs) ≤ 1 + (encList encRawRatPt vs).length := by
  have hgen : ∀ (l : List RawRatPt) (acc : ℕ),
      natBitLen (l.foldl (fun a p => a * (p.1.den * p.2.den)) acc) ≤
        natBitLen acc + (encList encRawRatPt l).length := by
    intro l
    induction l with
    | nil => intro acc; simp [encList]
    | cons p t ih =>
      intro acc
      simp only [List.foldl_cons, encList, List.length_cons, List.length_append]
      have h1 := ih (acc * (p.1.den * p.2.den))
      have h2 := natBitLen_mul_le_tri acc (p.1.den * p.2.den)
      have h3 := natBitLen_mul_le_tri p.1.den p.2.den
      have h4 : natBitLen p.1.den ≤ (encRat p.1).length := by
        unfold encRat; rw [List.length_append]
        have := natBitLen_le_encNat_length p.1.den; omega
      have h5 : natBitLen p.2.den ≤ (encRat p.2).length := by
        unfold encRat; rw [List.length_append]
        have := natBitLen_le_encNat_length p.2.den; omega
      have h6 : (encRawRatPt p).length = (encRat p.1).length + (encRat p.2).length := by
        simp [encRawRatPt]
      omega
  simpa [rawPolyDenom, natBitLen] using hgen vs 1

lemma rawPolyDenom_polyTM : PolyTM (encList encRawRatPt) encNat rawPolyDenom := by
  let eU : Unit → List Bool := fun _ => []
  let E := encProd eU (encProd encNat encRawRatPt)
  let step : Unit × ℕ × RawRatPt → ℕ := fun t => t.2.1 * (t.2.2.1.den * t.2.2.2.den)
  have hp1 : PolyTM encRawRatPt encRat Prod.fst := splitEncRat.fst_concat
  have hp2 : PolyTM encRawRatPt encRat Prod.snd := splitEncRat.snd_concat
  have hden : PolyTM encRawRatPt encNat (fun p => p.1.den * p.2.den) :=
    PolyTM.comp₂ (PolyTM.comp hp1 ratDen_polyTM) (PolyTM.comp hp2 ratDen_polyTM) PolyTM.natMul
  have hsnd : PolyTM E (encProd encNat encRawRatPt) Prod.snd := PolyTM.snd
  have hstep : PolyTM E encNat step :=
    PolyTM.comp₂ (PolyTM.fst_of hsnd) (PolyTM.comp (PolyTM.snd_of hsnd) hden) PolyTM.natMul
  have hfold := PolyTM.listFoldl splitEncRawRatPt hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    (fun u s₀ l k _ => by
      have hgen : ∀ (xs : List RawRatPt) (acc : ℕ),
          natBitLen (xs.foldl (fun a p => a * (p.1.den * p.2.den)) acc) ≤
            natBitLen acc + (encList encRawRatPt xs).length := by
        intro xs
        induction xs with
        | nil => intro acc; simp [encList]
        | cons p t ih =>
          intro acc
          simp only [List.foldl_cons, encList, List.length_cons, List.length_append]
          have h1 := ih (acc * (p.1.den * p.2.den))
          have h2 := natBitLen_mul_le_tri acc (p.1.den * p.2.den)
          have h3 := natBitLen_mul_le_tri p.1.den p.2.den
          have h4 : natBitLen p.1.den ≤ (encRat p.1).length := by
            unfold encRat; rw [List.length_append]
            have := natBitLen_le_encNat_length p.1.den; omega
          have h5 : natBitLen p.2.den ≤ (encRat p.2).length := by
            unfold encRat; rw [List.length_append]
            have := natBitLen_le_encNat_length p.2.den; omega
          have h6 : (encRawRatPt p).length = (encRat p.1).length + (encRat p.2).length := by
            simp [encRawRatPt]
          omega
      have htake : (encList encRawRatPt (l.take k)).length ≤ (encList encRawRatPt l).length := by
        have := encList_append_len encRawRatPt (l.take k) (l.drop k)
        rw [List.take_append_drop] at this
        have := encList_length_ge encRawRatPt (l.drop k)
        omega
      have h1 := hgen (l.take k) s₀
      have h2 := encNat_length_le ((l.take k).foldl (fun a p => a * (p.1.den * p.2.den)) s₀)
      have hs0 : natBitLen s₀ ≤ (encProd eU (encProd encNat (encList encRawRatPt)) (u, s₀, l)).length :=
        le_trans (natBitLen_le_encNat_length s₀)
          (le_trans (left_le_encProd_length encNat (encList encRawRatPt) (s₀, l))
            (right_le_encProd_length _ _ (u, s₀, l)))
      have hl : (encList encRawRatPt l).length ≤
          (encProd eU (encProd encNat (encList encRawRatPt)) (u, s₀, l)).length :=
        le_trans (right_le_encProd_length encNat (encList encRawRatPt) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      dsimp only [step]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hprep : PolyTM (encList encRawRatPt)
      (encProd eU (encProd encNat (encList encRawRatPt)))
      (fun vs => ((), (1, vs))) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.pair (PolyTM.const _ encNat 1) (PolyTM.id _))
  have hcomp := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) hcomp

lemma rawCommonDenom_polyTM : PolyTM (encList encRawRatPoly) encNat rawCommonDenom := by
  let eU : Unit → List Bool := fun _ => []
  let E := encProd eU (encProd encNat encRawRatPoly)
  let step : Unit × ℕ × RawRatPoly → ℕ := fun t => t.2.1 * rawPolyDenom t.2.2.2
  have hvs : PolyTM encRawRatPoly (encList encRawRatPt) Prod.snd := splitEncNat.snd_concat
  have hsnd : PolyTM E (encProd encNat encRawRatPoly) Prod.snd := PolyTM.snd
  have hstep : PolyTM E encNat step :=
    PolyTM.comp₂ (PolyTM.fst_of hsnd)
      (PolyTM.comp (PolyTM.comp (PolyTM.snd_of hsnd) hvs) rawPolyDenom_polyTM) PolyTM.natMul
  have hfold := PolyTM.listFoldl splitEncRawRatPoly hstep
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 4)
    (fun u s₀ l k _ => by
      have hgen : ∀ (xs : List RawRatPoly) (acc : ℕ),
          natBitLen (xs.foldl (fun a P => a * rawPolyDenom P.2) acc) ≤
            natBitLen acc + 2 * (encList encRawRatPoly xs).length := by
        intro xs
        induction xs with
        | nil => intro acc; simp [encList]
        | cons P t ih =>
          intro acc
          simp only [List.foldl_cons, encList, List.length_cons, List.length_append]
          have h1 := ih (acc * rawPolyDenom P.2)
          have h2 := natBitLen_mul_le_tri acc (rawPolyDenom P.2)
          have h3 := natBitLen_rawPolyDenom_le P.2
          have h4 : (encList encRawRatPt P.2).length ≤ (encRawRatPoly P).length := by
            unfold encRawRatPoly; rw [List.length_append]; omega
          omega
      have htake : (encList encRawRatPoly (l.take k)).length ≤ (encList encRawRatPoly l).length := by
        have := encList_append_len encRawRatPoly (l.take k) (l.drop k)
        rw [List.take_append_drop] at this
        have := encList_length_ge encRawRatPoly (l.drop k)
        omega
      have h1 := hgen (l.take k) s₀
      have h2 := encNat_length_le ((l.take k).foldl (fun a P => a * rawPolyDenom P.2) s₀)
      have hs0 : natBitLen s₀ ≤ (encProd eU (encProd encNat (encList encRawRatPoly)) (u, s₀, l)).length :=
        le_trans (natBitLen_le_encNat_length s₀)
          (le_trans (left_le_encProd_length encNat (encList encRawRatPoly) (s₀, l))
            (right_le_encProd_length _ _ (u, s₀, l)))
      have hl : (encList encRawRatPoly l).length ≤
          (encProd eU (encProd encNat (encList encRawRatPoly)) (u, s₀, l)).length :=
        le_trans (right_le_encProd_length encNat (encList encRawRatPoly) (s₀, l))
          (right_le_encProd_length _ _ (u, s₀, l))
      dsimp only [step]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hprep : PolyTM (encList encRawRatPoly)
      (encProd eU (encProd encNat (encList encRawRatPoly)))
      (fun ps => ((), (1, ps))) :=
    PolyTM.pair (PolyTM.const _ eU ()) (PolyTM.pair (PolyTM.const _ encNat 1) (PolyTM.id _))
  have hcomp := PolyTM.comp hprep hfold
  exact PolyTM.of_eq (fun _ => rfl) hcomp

lemma scaleRatToInt_polyTM : PolyTM (encProd encNat encRat) encInt (fun p => scaleRatToInt p.1 p.2) := by
  unfold scaleRatToInt
  have hnum : PolyTM (encProd encNat encRat) encInt (fun p => p.2.num) :=
    PolyTM.comp PolyTM.snd ratNum_polyTM
  have hq : PolyTM (encProd encNat encRat) encInt (fun p => ((p.1 / p.2.den : ℕ) : ℤ)) :=
    PolyTM.comp (PolyTM.comp₂ PolyTM.fst (PolyTM.comp PolyTM.snd ratDen_polyTM) PolyTM.natDiv)
      PolyTM.intOfNat
  exact PolyTM.comp₂ hnum hq PolyTM.intMul

lemma scalePtToGaussian_polyTM :
    PolyTM (encProd encNat encRawRatPt) encGaussianInt (fun p => scalePtToGaussian p.1 p.2) := by
  have hp1 : PolyTM (encProd encNat encRawRatPt) encRat (fun p => p.2.1) :=
    PolyTM.comp PolyTM.snd splitEncRat.fst_concat
  have hp2 : PolyTM (encProd encNat encRawRatPt) encRat (fun p => p.2.2) :=
    PolyTM.comp PolyTM.snd splitEncRat.snd_concat
  have hx := PolyTM.comp₂ PolyTM.fst hp1 scaleRatToInt_polyTM
  have hy := PolyTM.comp₂ PolyTM.fst hp2 scaleRatToInt_polyTM
  exact PolyTM.comp₂ hx hy gIntMk_polyTM

/-! ## Section 3: Geometric Primitives on `List GaussianInt` -/

lemma intCross_polyTM :
    PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => intCross p.1 p.2) := by
  unfold intCross
  have hu1 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.1.re) :=
    PolyTM.comp PolyTM.fst gIntRe_polyTM
  have hu2 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.1.im) :=
    PolyTM.comp PolyTM.fst gIntIm_polyTM
  have hv1 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.2.re) :=
    PolyTM.comp PolyTM.snd gIntRe_polyTM
  have hv2 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.2.im) :=
    PolyTM.comp PolyTM.snd gIntIm_polyTM
  exact PolyTM.comp₂ (PolyTM.comp₂ hu1 hv2 PolyTM.intMul) (PolyTM.comp₂ hu2 hv1 PolyTM.intMul) PolyTM.intSub

lemma lexLtInt_polyTM :
    PolyTM (encProd encGaussianInt encGaussianInt) encBool (fun p => lexLtInt p.1 p.2) := by
  have ha1 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.1.re) :=
    PolyTM.comp PolyTM.fst gIntRe_polyTM
  have ha2 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.1.im) :=
    PolyTM.comp PolyTM.fst gIntIm_polyTM
  have hb1 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.2.re) :=
    PolyTM.comp PolyTM.snd gIntRe_polyTM
  have hb2 : PolyTM (encProd encGaussianInt encGaussianInt) encInt (fun p => p.2.im) :=
    PolyTM.comp PolyTM.snd gIntIm_polyTM
  have h := PolyTM.comp₂ (PolyTM.comp₂ ha1 hb1 PolyTM.intBlt)
    (PolyTM.comp₂ (PolyTM.comp₂ ha1 hb1 PolyTM.intBeq) (PolyTM.comp₂ ha2 hb2 PolyTM.intBlt) PolyTM.band)
    PolyTM.bor
  refine PolyTM.of_eq (fun p => ?_) h
  unfold lexLtInt
  by_cases h1 : p.1.re < p.2.re
  · simp [h1]
  · by_cases h2 : p.1.re = p.2.re
    · by_cases h3 : p.1.im < p.2.im <;> simp [h2, h3]
    · simp [h1, h2]

lemma inClosedTriInt_polyTM :
    PolyTM (encProd (encProd encGaussianInt encGaussianInt) (encProd encGaussianInt encGaussianInt))
      encBool (fun p => inClosedTriInt p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := encProd (encProd encGaussianInt encGaussianInt) (encProd encGaussianInt encGaussianInt)
  have ha : PolyTM E encGaussianInt (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hb : PolyTM E encGaussianInt (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encGaussianInt (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hp : PolyTM E encGaussianInt (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hD := PolyTM.comp₂ (PolyTM.comp₂ hb ha PolyTM.gIntSub) (PolyTM.comp₂ hc ha PolyTM.gIntSub) intCross_polyTM
  have hc0 := PolyTM.comp₂ (PolyTM.comp₂ hc hb PolyTM.gIntSub) (PolyTM.comp₂ hp hb PolyTM.gIntSub) intCross_polyTM
  have hc1 := PolyTM.comp₂ (PolyTM.comp₂ ha hc PolyTM.gIntSub) (PolyTM.comp₂ hp hc PolyTM.gIntSub) intCross_polyTM
  have hc2 := PolyTM.comp₂ (PolyTM.comp₂ hb ha PolyTM.gIntSub) (PolyTM.comp₂ hp ha PolyTM.gIntSub) intCross_polyTM
  have h0 : PolyTM E encInt (fun _ => (0 : ℤ)) := PolyTM.const E encInt 0
  have hDpos := PolyTM.comp₂ h0 hD PolyTM.intBlt
  have hpos := PolyTM.comp₂ (PolyTM.comp₂ h0 hc0 PolyTM.intBle)
    (PolyTM.comp₂ (PolyTM.comp₂ h0 hc1 PolyTM.intBle) (PolyTM.comp₂ h0 hc2 PolyTM.intBle) PolyTM.band) PolyTM.band
  have hneg := PolyTM.comp₂ (PolyTM.comp₂ hc0 h0 PolyTM.intBle)
    (PolyTM.comp₂ (PolyTM.comp₂ hc1 h0 PolyTM.intBle) (PolyTM.comp₂ hc2 h0 PolyTM.intBle) PolyTM.band) PolyTM.band
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hDpos hpos hneg)
  unfold inClosedTriInt
  by_cases h : 0 < intCross (p.1.2 - p.1.1) (p.2.1 - p.1.1) <;> simp [h]

lemma triApexScoreInt_polyTM :
    PolyTM (encProd (encProd encGaussianInt encGaussianInt) (encProd encGaussianInt encGaussianInt))
      encInt (fun p => triApexScoreInt p.1.1 p.1.2 p.2.1 p.2.2) := by
  let E := encProd (encProd encGaussianInt encGaussianInt) (encProd encGaussianInt encGaussianInt)
  have ha : PolyTM E encGaussianInt (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hb : PolyTM E encGaussianInt (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hc : PolyTM E encGaussianInt (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have hp : PolyTM E encGaussianInt (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hD := PolyTM.comp₂ (PolyTM.comp₂ hb ha PolyTM.gIntSub) (PolyTM.comp₂ hc ha PolyTM.gIntSub) intCross_polyTM
  have hc1 := PolyTM.comp₂ (PolyTM.comp₂ ha hc PolyTM.gIntSub) (PolyTM.comp₂ hp hc PolyTM.gIntSub) intCross_polyTM
  have hDpos := PolyTM.comp₂ (PolyTM.const E encInt 0) hD PolyTM.intBlt
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hDpos hc1 (PolyTM.comp hc1 PolyTM.intNeg))
  unfold triApexScoreInt
  by_cases h : 0 < intCross (p.1.2 - p.1.1) (p.2.1 - p.1.1) <;> simp [h]

def rawLexMinIdx (vs : List GaussianInt) : ℕ :=
  (List.range vs.length).foldl
    (fun best i => if lexLtInt (vs.getD i ⟨0, 0⟩) (vs.getD best ⟨0, 0⟩) then i else best) 0

lemma rawLexMinIdx_polyTM : PolyTM (encList encGaussianInt) encNat rawLexMinIdx := by
  let step : List GaussianInt × ℕ × ℕ → ℕ := fun t =>
    if lexLtInt (t.1.getD t.2.2 ⟨0, 0⟩) (t.1.getD t.2.1 ⟨0, 0⟩) then t.2.2 else t.2.1
  let E := encProd (encList encGaussianInt) (encProd encNat encNat)
  have hvs : PolyTM E (encList encGaussianInt) Prod.fst := PolyTM.fst
  have hbest : PolyTM E encNat (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
  have hi : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
  have hvi := PolyTM.comp₂ hvs hi (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hvbest := PolyTM.comp₂ hvs hbest (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hstep : PolyTM E encNat step :=
    PolyTM.ite (PolyTM.comp₂ hvi hvbest lexLtInt_polyTM) hi hbest
  have hfold := PolyTM.listFoldl splitEncNat hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
    (fun vs s₀ l k _ => by
      have hgen : ∀ (xs : List ℕ) (acc : ℕ),
          (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
          (encNat acc).length ≤ max (encNat s₀).length (encList encNat l).length →
          (encNat (xs.foldl (fun b i => step (vs, b, i)) acc)).length ≤
            max (encNat s₀).length (encList encNat l).length := by
        intro xs
        induction xs with
        | nil => intro acc _ hacc; exact hacc
        | cons x t ih =>
          intro acc hxs hacc
          simp only [List.foldl_cons]
          apply ih _ (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          dsimp only [step]
          split_ifs
          · exact le_trans (hxs x List.mem_cons_self) (le_max_right _ _)
          · exact hacc
      have h1 := hgen (l.take k) s₀
        (fun x hx => encA_le_encList encNat (List.mem_of_mem_take hx)) (le_max_left _ _)
      have hs0 : (encNat s₀).length ≤ (encProd (encList encGaussianInt) (encProd encNat (encList encNat)) (vs, s₀, l)).length :=
        le_trans (left_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length _ _ (vs, s₀, l))
      have hl : (encList encNat l).length ≤ (encProd (encList encGaussianInt) (encProd encNat (encList encNat)) (vs, s₀, l)).length :=
        le_trans (right_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length _ _ (vs, s₀, l))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hrange : PolyTM (encList encGaussianInt) (encList encNat) (fun vs => List.range vs.length) :=
    PolyTM.listRange (PolyTM.listLen splitEncGaussianInt) Polynomial.X
      (fun vs => by simpa using le_trans (Nat.le_succ _) (encList_length_ge encGaussianInt vs))
  have hprep : PolyTM (encList encGaussianInt)
      (encProd (encList encGaussianInt) (encProd encNat (encList encNat)))
      (fun vs => (vs, (0, List.range vs.length))) :=
    PolyTM.pair (PolyTM.id _) (PolyTM.pair (PolyTM.const _ encNat 0) hrange)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp hprep hfold)

def rawIsCCW (vs : List GaussianInt) : Bool :=
  let n := vs.length
  let k := rawLexMinIdx vs
  let vk := vs.getD k ⟨0, 0⟩
  let vnext := vs.getD ((k + 1) % n) ⟨0, 0⟩
  let vprev := vs.getD ((k + n - 1) % n) ⟨0, 0⟩
  decide (0 < intCross (vnext - vk) (vprev - vk))

lemma rawIsCCW_polyTM : PolyTM (encList encGaussianInt) encBool rawIsCCW := by
  have hn := PolyTM.listLen splitEncGaussianInt
  have hk := rawLexMinIdx_polyTM
  have hnextIdx := PolyTM.comp₂ (PolyTM.comp hk PolyTM.natSucc) hn PolyTM.natMod
  have hprevIdx := PolyTM.comp₂ (PolyTM.comp (PolyTM.comp₂ hk hn PolyTM.natAdd) PolyTM.natPred) hn PolyTM.natMod
  have hvk := PolyTM.comp₂ (PolyTM.id _) hk (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hvnext := PolyTM.comp₂ (PolyTM.id _) hnextIdx (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hvprev := PolyTM.comp₂ (PolyTM.id _) hprevIdx (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hcr := PolyTM.comp₂ (PolyTM.comp₂ hvnext hvk PolyTM.gIntSub) (PolyTM.comp₂ hvprev hvk PolyTM.gIntSub) intCross_polyTM
  refine PolyTM.of_eq (fun vs => ?_) (PolyTM.comp₂ (PolyTM.const _ encInt 0) hcr PolyTM.intBlt)
  simp [rawIsCCW, Nat.pred_eq_sub_one]

def rawOrientVerts (vs : List GaussianInt) : List GaussianInt :=
  if rawIsCCW vs then vs
  else (List.range vs.length).map (fun i => vs.getD ((vs.length - i) % vs.length) ⟨0, 0⟩)

lemma rawOrientVerts_polyTM : PolyTM (encList encGaussianInt) (encList encGaussianInt) rawOrientVerts := by
  have hrange : PolyTM (encList encGaussianInt) (encList encNat) (fun vs => List.range vs.length) :=
    PolyTM.listRange (PolyTM.listLen splitEncGaussianInt) Polynomial.X
      (fun vs => by simpa using le_trans (Nat.le_succ _) (encList_length_ge encGaussianInt vs))
  have hlen : PolyTM (encProd (encList encGaussianInt) encNat) encNat (fun p => p.1.length) :=
    PolyTM.comp PolyTM.fst (PolyTM.listLen splitEncGaussianInt)
  have hidx := PolyTM.comp₂ (PolyTM.comp₂ hlen PolyTM.snd PolyTM.natSub) hlen PolyTM.natMod
  have hf : PolyTM (encProd (encList encGaussianInt) encNat) encGaussianInt
      (fun p => p.1.getD ((p.1.length - p.2) % p.1.length) ⟨0, 0⟩) :=
    PolyTM.comp₂ PolyTM.fst hidx (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hrev := PolyTM.comp₂ (PolyTM.id _) hrange (PolyTM.listMap (f := fun vs i => vs.getD ((vs.length - i) % vs.length) ⟨0, 0⟩) splitEncNat hf)
  exact PolyTM.ite rawIsCCW_polyTM (PolyTM.id _) hrev

def rawMkPolyEdges (vs : List GaussianInt) : List RawIntEdge :=
  (List.range vs.length).map (fun i => (vs.getD i ⟨0, 0⟩, vs.getD ((i + 1) % vs.length) ⟨0, 0⟩))

lemma rawMkPolyEdges_polyTM : PolyTM (encList encGaussianInt) (encList encRawIntEdge) rawMkPolyEdges := by
  have hrange : PolyTM (encList encGaussianInt) (encList encNat) (fun vs => List.range vs.length) :=
    PolyTM.listRange (PolyTM.listLen splitEncGaussianInt) Polynomial.X
      (fun vs => by simpa using le_trans (Nat.le_succ _) (encList_length_ge encGaussianInt vs))
  have hlen : PolyTM (encProd (encList encGaussianInt) encNat) encNat (fun p => p.1.length) :=
    PolyTM.comp PolyTM.fst (PolyTM.listLen splitEncGaussianInt)
  have hv1 := PolyTM.comp₂ PolyTM.fst PolyTM.snd (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hv2 := PolyTM.comp₂ PolyTM.fst
    (PolyTM.comp₂ (PolyTM.comp PolyTM.snd PolyTM.natSucc) hlen PolyTM.natMod)
    (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hf : PolyTM (encProd (encList encGaussianInt) encNat) encRawIntEdge
      (fun p => (p.1.getD p.2 ⟨0, 0⟩, p.1.getD ((p.2 + 1) % p.1.length) ⟨0, 0⟩)) :=
    PolyTM.concat hv1 hv2
  exact PolyTM.comp₂ (PolyTM.id _) hrange
    (PolyTM.listMap (f := fun vs i => (vs.getD i ⟨0, 0⟩, vs.getD ((i + 1) % vs.length) ⟨0, 0⟩)) splitEncNat hf)

/-! ## Section 4: Diagonal Finding & Stack-Based Triangulation -/

def rawFindDiagonal (vs : List GaussianInt) : ℕ × ℕ :=
  let n := vs.length
  let k := rawLexMinIdx vs
  let km1 := (k + n - 1) % n
  let kp1 := (k + 1) % n
  let a := vs.getD km1 ⟨0, 0⟩
  let b := vs.getD k ⟨0, 0⟩
  let c := vs.getD kp1 ⟨0, 0⟩
  let cands := (List.range n).filter (fun j =>
    !(j == km1) && !(j == k) && !(j == kp1) && inClosedTriInt a b c (vs.getD j ⟨0, 0⟩))
  match cands with
  | [] => (km1, 2)
  | j0 :: rest =>
    let best := rest.foldl (fun cur j =>
      if decide (triApexScoreInt a b c (vs.getD cur ⟨0, 0⟩) < triApexScoreInt a b c (vs.getD j ⟨0, 0⟩))
      then j else cur) j0
    (k, (best + n - k) % n)

lemma rawFindDiagonal_polyTM : PolyTM (encList encGaussianInt) (encProd encNat encNat) rawFindDiagonal := by
  have hn := PolyTM.listLen splitEncGaussianInt
  have hk := rawLexMinIdx_polyTM
  have hkm1 := PolyTM.comp₂ (PolyTM.comp (PolyTM.comp₂ hk hn PolyTM.natAdd) PolyTM.natPred) hn PolyTM.natMod
  have hkp1 := PolyTM.comp₂ (PolyTM.comp hk PolyTM.natSucc) hn PolyTM.natMod
  have ha := PolyTM.comp₂ (PolyTM.id _) hkm1 (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hb := PolyTM.comp₂ (PolyTM.id _) hk (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hc := PolyTM.comp₂ (PolyTM.id _) hkp1 (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hrange : PolyTM (encList encGaussianInt) (encList encNat) (fun vs => List.range vs.length) :=
    PolyTM.listRange hn Polynomial.X
      (fun vs => by simpa using le_trans (Nat.le_succ _) (encList_length_ge encGaussianInt vs))
  let pred : List GaussianInt → ℕ → Bool := fun vs j =>
    let n := vs.length
    let k := rawLexMinIdx vs
    let km1 := (k + n - 1) % n
    let kp1 := (k + 1) % n
    !(j == km1) && !(j == k) && !(j == kp1) &&
      inClosedTriInt (vs.getD km1 ⟨0, 0⟩) (vs.getD k ⟨0, 0⟩) (vs.getD kp1 ⟨0, 0⟩) (vs.getD j ⟨0, 0⟩)
  have hpred : PolyTM (encProd (encList encGaussianInt) encNat) encBool (fun p => pred p.1 p.2) := by
    have pvs : PolyTM (encProd (encList encGaussianInt) encNat) (encList encGaussianInt) Prod.fst := PolyTM.fst
    have pj : PolyTM (encProd (encList encGaussianInt) encNat) encNat Prod.snd := PolyTM.snd
    have pkm1 := PolyTM.comp pvs hkm1
    have pk := PolyTM.comp pvs hk
    have pkp1 := PolyTM.comp pvs hkp1
    have pa := PolyTM.comp pvs ha
    have pb := PolyTM.comp pvs hb
    have pc := PolyTM.comp pvs hc
    have pvj := PolyTM.comp₂ pvs pj (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
    have hne1 := PolyTM.comp (PolyTM.comp₂ pj pkm1 PolyTM.natBeq) PolyTM.bnot
    have hne2 := PolyTM.comp (PolyTM.comp₂ pj pk PolyTM.natBeq) PolyTM.bnot
    have hne3 := PolyTM.comp (PolyTM.comp₂ pj pkp1 PolyTM.natBeq) PolyTM.bnot
    have hin := PolyTM.comp (PolyTM.pair (PolyTM.pair pa pb) (PolyTM.pair pc pvj)) inClosedTriInt_polyTM
    refine PolyTM.of_eq (fun p => ?_)
      (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ hne1 hne2 PolyTM.band) hne3 PolyTM.band) hin PolyTM.band)
    simp [pred, Nat.pred_eq_sub_one]
  have hcands := PolyTM.comp₂ (PolyTM.id _) hrange (PolyTM.listFilter splitEncNat hpred)
  let fstep : List GaussianInt × ℕ × ℕ → ℕ := fun t =>
    let vs := t.1
    let n := vs.length
    let k := rawLexMinIdx vs
    let km1 := (k + n - 1) % n
    let kp1 := (k + 1) % n
    let a := vs.getD km1 ⟨0, 0⟩
    let b := vs.getD k ⟨0, 0⟩
    let c := vs.getD kp1 ⟨0, 0⟩
    if decide (triApexScoreInt a b c (vs.getD t.2.1 ⟨0, 0⟩) < triApexScoreInt a b c (vs.getD t.2.2 ⟨0, 0⟩))
    then t.2.2 else t.2.1
  have hfstep : PolyTM (encProd (encList encGaussianInt) (encProd encNat encNat)) encNat fstep := by
    let E := encProd (encList encGaussianInt) (encProd encNat encNat)
    have pvs : PolyTM E (encList encGaussianInt) Prod.fst := PolyTM.fst
    have pcur : PolyTM E encNat (fun t => t.2.1) := PolyTM.fst_of PolyTM.snd
    have pj : PolyTM E encNat (fun t => t.2.2) := PolyTM.snd_of PolyTM.snd
    have pa := PolyTM.comp pvs ha
    have pb := PolyTM.comp pvs hb
    have pc := PolyTM.comp pvs hc
    have pvcur := PolyTM.comp₂ pvs pcur (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
    have pvj := PolyTM.comp₂ pvs pj (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
    have hs1 := PolyTM.comp (PolyTM.pair (PolyTM.pair pa pb) (PolyTM.pair pc pvcur)) triApexScoreInt_polyTM
    have hs2 := PolyTM.comp (PolyTM.pair (PolyTM.pair pa pb) (PolyTM.pair pc pvj)) triApexScoreInt_polyTM
    refine PolyTM.of_eq (fun t => ?_) (PolyTM.ite (PolyTM.comp₂ hs1 hs2 PolyTM.intBlt) pj pcur)
    simp [fstep, Nat.pred_eq_sub_one]
  have hfold := PolyTM.listFoldl splitEncNat hfstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
    (fun vs s₀ l k _ => by
      have hgen : ∀ (xs : List ℕ) (acc : ℕ),
          (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
          (encNat acc).length ≤ max (encNat s₀).length (encList encNat l).length →
          (encNat (xs.foldl (fun cur j => fstep (vs, cur, j)) acc)).length ≤
            max (encNat s₀).length (encList encNat l).length := by
        intro xs
        induction xs with
        | nil => intro acc _ hacc; exact hacc
        | cons x t ih =>
          intro acc hxs hacc
          simp only [List.foldl_cons]
          apply ih _ (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          dsimp only [fstep]
          split_ifs
          · exact le_trans (hxs x List.mem_cons_self) (le_max_right _ _)
          · exact hacc
      have h1 := hgen (l.take k) s₀
        (fun x hx => encA_le_encList encNat (List.mem_of_mem_take hx)) (le_max_left _ _)
      have hs0 : (encNat s₀).length ≤ (encProd (encList encGaussianInt) (encProd encNat (encList encNat)) (vs, s₀, l)).length :=
        le_trans (left_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length _ _ (vs, s₀, l))
      have hl : (encList encNat l).length ≤ (encProd (encList encGaussianInt) (encProd encNat (encList encNat)) (vs, s₀, l)).length :=
        le_trans (right_le_encProd_length encNat (encList encNat) (s₀, l))
          (right_le_encProd_length _ _ (vs, s₀, l))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hj0 := PolyTM.comp hcands (PolyTM.listHeadD splitEncNat 0)
  have hrest := PolyTM.comp hcands (PolyTM.listTail splitEncNat)
  have hbest := PolyTM.comp (PolyTM.pair (PolyTM.id _) (PolyTM.pair hj0 hrest)) hfold
  have hstep2 := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ hbest hn PolyTM.natAdd) hk PolyTM.natSub) hn PolyTM.natMod
  have hres := PolyTM.ite (PolyTM.comp hcands (PolyTM.listIsEmpty encNat))
    (PolyTM.pair hkm1 (PolyTM.const _ encNat 2))
    (PolyTM.pair hk hstep2)
  refine PolyTM.of_eq (fun vs => ?_) hres
  unfold rawFindDiagonal
  dsimp only [Function.comp_apply, id_eq]
  simp only [Nat.pred_eq_sub_one]
  have hpred_eq : pred vs = fun j =>
      !(j == (rawLexMinIdx vs + vs.length - 1) % vs.length) &&
      !(j == rawLexMinIdx vs) &&
      !(j == (rawLexMinIdx vs + 1) % vs.length) &&
      inClosedTriInt (vs.getD ((rawLexMinIdx vs + vs.length - 1) % vs.length) ⟨0, 0⟩)
        (vs.getD (rawLexMinIdx vs) ⟨0, 0⟩)
        (vs.getD ((rawLexMinIdx vs + 1) % vs.length) ⟨0, 0⟩)
        (vs.getD j ⟨0, 0⟩) := rfl
  rw [hpred_eq]
  cases h : (List.range vs.length).filter (fun j =>
      !(j == (rawLexMinIdx vs + vs.length - 1) % vs.length) &&
      !(j == rawLexMinIdx vs) &&
      !(j == (rawLexMinIdx vs + 1) % vs.length) &&
      inClosedTriInt (vs.getD ((rawLexMinIdx vs + vs.length - 1) % vs.length) ⟨0, 0⟩)
        (vs.getD (rawLexMinIdx vs) ⟨0, 0⟩)
        (vs.getD ((rawLexMinIdx vs + 1) % vs.length) ⟨0, 0⟩)
        (vs.getD j ⟨0, 0⟩)) with
  | nil => simp
  | cons j0 rest => simp [fstep]

def rawSubPolyLen (vs : List GaussianInt) (a k : ℕ) : ℕ :=
  let n := vs.length
  let va := vs.getD a ⟨0, 0⟩
  let vak := vs.getD ((a + k) % n) ⟨0, 0⟩
  let va1 := vs.getD ((a + 1) % n) ⟨0, 0⟩
  let vakm1 := vs.getD ((a + (k - 1)) % n) ⟨0, 0⟩
  let lo := if decide (intCross (vak - va) (va1 - va) = 0) then 1 else 0
  let hi := if decide (intCross (vakm1 - vak) (va - vak) = 0) then k - 1 else k
  hi - lo + 1

def rawSubPolyLo (vs : List GaussianInt) (a k : ℕ) : ℕ :=
  let n := vs.length
  let va := vs.getD a ⟨0, 0⟩
  let vak := vs.getD ((a + k) % n) ⟨0, 0⟩
  let va1 := vs.getD ((a + 1) % n) ⟨0, 0⟩
  if decide (intCross (vak - va) (va1 - va) = 0) then 1 else 0

def rawSubPoly (vs : List GaussianInt) (a k : ℕ) : List GaussianInt :=
  let n := vs.length
  let lo := rawSubPolyLo vs a k
  let len := rawSubPolyLen vs a k
  (List.range (len - 3 + 3)).map (fun i => vs.getD ((a + lo + i) % n) ⟨0, 0⟩)

lemma rawSubPolyLen_le (vs : List GaussianInt) (a k : ℕ) :
    rawSubPolyLen vs a k ≤ k + 1 := by
  unfold rawSubPolyLen
  dsimp only
  split_ifs <;> omega

lemma rawSubPolyLo_polyTM :
    PolyTM (encProd (encList encGaussianInt) (encProd encNat encNat)) encNat
      (fun p => rawSubPolyLo p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encGaussianInt) (encProd encNat encNat)
  have pvs : PolyTM E (encList encGaussianInt) Prod.fst := PolyTM.fst
  have pa : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have pk : PolyTM E encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have pn := PolyTM.comp pvs (PolyTM.listLen splitEncGaussianInt)
  have hva := PolyTM.comp₂ pvs pa (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hvak := PolyTM.comp₂ pvs (PolyTM.comp₂ (PolyTM.comp₂ pa pk PolyTM.natAdd) pn PolyTM.natMod)
    (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hva1 := PolyTM.comp₂ pvs (PolyTM.comp₂ (PolyTM.comp pa PolyTM.natSucc) pn PolyTM.natMod)
    (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hcr := PolyTM.comp₂ (PolyTM.comp₂ hvak hva PolyTM.gIntSub) (PolyTM.comp₂ hva1 hva PolyTM.gIntSub) intCross_polyTM
  have hcond := PolyTM.comp₂ hcr (PolyTM.const E encInt 0) PolyTM.intBeq
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.ite hcond (PolyTM.const E encNat 1) (PolyTM.const E encNat 0))
  simp [rawSubPolyLo]

lemma rawSubPolyLen_polyTM :
    PolyTM (encProd (encList encGaussianInt) (encProd encNat encNat)) encNat
      (fun p => rawSubPolyLen p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encGaussianInt) (encProd encNat encNat)
  have pvs : PolyTM E (encList encGaussianInt) Prod.fst := PolyTM.fst
  have pa : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have pk : PolyTM E encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have pn := PolyTM.comp pvs (PolyTM.listLen splitEncGaussianInt)
  have hva := PolyTM.comp₂ pvs pa (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hvak := PolyTM.comp₂ pvs (PolyTM.comp₂ (PolyTM.comp₂ pa pk PolyTM.natAdd) pn PolyTM.natMod)
    (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hvakm1 := PolyTM.comp₂ pvs
    (PolyTM.comp₂ (PolyTM.comp₂ pa (PolyTM.comp pk PolyTM.natPred) PolyTM.natAdd) pn PolyTM.natMod)
    (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hcr2 := PolyTM.comp₂ (PolyTM.comp₂ hvakm1 hvak PolyTM.gIntSub)
    (PolyTM.comp₂ hva hvak PolyTM.gIntSub) intCross_polyTM
  have hcond2 := PolyTM.comp₂ hcr2 (PolyTM.const E encInt 0) PolyTM.intBeq
  have hhi := PolyTM.ite hcond2 (PolyTM.comp pk PolyTM.natPred) pk
  refine PolyTM.of_eq (fun p => ?_) (PolyTM.comp (PolyTM.comp₂ hhi rawSubPolyLo_polyTM PolyTM.natSub) PolyTM.natSucc)
  simp [rawSubPolyLen, rawSubPolyLo, Nat.pred_eq_sub_one]

/-- Bounded-`k` version of `rawSubPoly` (when `k ≤ vs.length`). -/
def rawSubPolyBounded (vs : List GaussianInt) (a k : ℕ) : List GaussianInt :=
  let n := vs.length
  let k' := min k n
  let lo := rawSubPolyLo vs a k'
  let len := rawSubPolyLen vs a k'
  (List.range (len - 3 + 3)).map (fun i => vs.getD ((a + lo + i) % n) ⟨0, 0⟩)

lemma rawSubPolyBounded_eq {vs : List GaussianInt} {a k : ℕ} (hk : k ≤ vs.length) :
    rawSubPolyBounded vs a k = rawSubPoly vs a k := by
  simp [rawSubPolyBounded, rawSubPoly, Nat.min_eq_left hk]

lemma rawSubPolyBounded_polyTM :
    PolyTM (encProd (encList encGaussianInt) (encProd encNat encNat)) (encList encGaussianInt)
      (fun p => rawSubPolyBounded p.1 p.2.1 p.2.2) := by
  let E := encProd (encList encGaussianInt) (encProd encNat encNat)
  have pvs : PolyTM E (encList encGaussianInt) Prod.fst := PolyTM.fst
  have pa : PolyTM E encNat (fun p => p.2.1) := PolyTM.fst_of PolyTM.snd
  have pk : PolyTM E encNat (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have pn := PolyTM.comp pvs (PolyTM.listLen splitEncGaussianInt)
  have pk' : PolyTM E encNat (fun p => min p.2.2 p.1.length) :=
    PolyTM.of_eq (fun p => by by_cases h : p.2.2 ≤ p.1.length <;> simp [h, Nat.min_def])
      (PolyTM.ite (PolyTM.comp₂ pk pn PolyTM.natBle) pk pn)
  have parg := PolyTM.pair pvs (PolyTM.pair pa pk')
  have hlo := PolyTM.comp parg rawSubPolyLo_polyTM
  have hlen := PolyTM.comp parg rawSubPolyLen_polyTM
  have hsubLen : PolyTM E encNat (fun p => rawSubPolyLen p.1 p.2.1 (min p.2.2 p.1.length) - 3 + 3) :=
    PolyTM.comp₂ (PolyTM.comp₂ hlen (PolyTM.const E encNat 3) PolyTM.natSub) (PolyTM.const E encNat 3) PolyTM.natAdd
  have hrange : PolyTM E (encList encNat)
      (fun p => List.range (rawSubPolyLen p.1 p.2.1 (min p.2.2 p.1.length) - 3 + 3)) :=
    PolyTM.listRange hsubLen (Polynomial.X + Polynomial.C 4) (fun p => by
      have h1 := rawSubPolyLen_le p.1 p.2.1 (min p.2.2 p.1.length)
      have h2 : min p.2.2 p.1.length ≤ p.1.length := Nat.min_le_right _ _
      have h3 := encList_length_ge encGaussianInt p.1
      have h4 := left_le_encProd_length (encList encGaussianInt) (encProd encNat encNat) p
      dsimp only [E]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega)
  have hctx := PolyTM.pair pvs (PolyTM.comp₂ pa hlo PolyTM.natAdd)
  let E2 := encProd (encProd (encList encGaussianInt) encNat) encNat
  have hvs2 : PolyTM E2 (encList encGaussianInt) (fun q => q.1.1) := PolyTM.fst_of PolyTM.fst
  have halo2 : PolyTM E2 encNat (fun q => q.1.2) := PolyTM.snd_of PolyTM.fst
  have hi2 : PolyTM E2 encNat Prod.snd := PolyTM.snd
  have hn2 := PolyTM.comp hvs2 (PolyTM.listLen splitEncGaussianInt)
  have hget : PolyTM E2 encGaussianInt (fun q => q.1.1.getD ((q.1.2 + q.2) % q.1.1.length) ⟨0, 0⟩) :=
    PolyTM.comp₂ hvs2 (PolyTM.comp₂ (PolyTM.comp₂ halo2 hi2 PolyTM.natAdd) hn2 PolyTM.natMod)
      (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hres := PolyTM.comp₂ hctx hrange
    (PolyTM.listMap (f := fun ctx i => ctx.1.getD ((ctx.2 + i) % ctx.1.length) ⟨0, 0⟩) splitEncNat hget)
  exact PolyTM.of_eq (fun _ => rfl) hres

/-- One step of DFS stack-based triangulation. -/
def triStackStep (st : List (List GaussianInt) × List RawIntTri) :
    List (List GaussianInt) × List RawIntTri :=
  match st.1 with
  | [] => st
  | cur :: rest =>
    if cur.length == 3 then
      let a := cur.getD 0 ⟨0, 0⟩
      let b := cur.getD 1 ⟨0, 0⟩
      let c := cur.getD 2 ⟨0, 0⟩
      let cr := intCross (b - a) (c - a)
      if cr == 0 then (rest, st.2)
      else
        let tri : RawIntTri := if decide (0 < cr) then (a, (b, c)) else (a, (c, b))
        (rest, tri :: st.2)
    else if decide (4 ≤ cur.length) then
      let res := rawFindDiagonal cur
      let a := res.1
      let k := res.2
      let p1 := rawSubPolyBounded cur a k
      let p2 := rawSubPolyBounded cur ((a + k) % cur.length) (cur.length - k)
      if decide (p1.length - 3 < cur.length - 3) && decide (p2.length - 3 < cur.length - 3) then
        (p1 :: p2 :: rest, st.2)
      else
        (rest, st.2)
    else
      (rest, st.2)

/-- Potential `Φ(p) = 2 * (p.length - 3) + 1` for stack termination & size bounds. -/
def polyPot (p : List GaussianInt) : ℕ := 2 * (p.length - 3) + 1

def stackPot (stk : List (List GaussianInt)) : ℕ := (stk.map polyPot).sum

lemma rawSubPolyBounded_mem {vs : List GaussianInt} {a k : ℕ} (hvs : 0 < vs.length)
    {x : GaussianInt} (hx : x ∈ rawSubPolyBounded vs a k) : x ∈ vs := by
  unfold rawSubPolyBounded at hx
  rw [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have hlt : (a + rawSubPolyLo vs a (min k vs.length) + i) % vs.length < vs.length :=
    Nat.mod_lt _ hvs
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

lemma rawSubPolyBounded_pot_lt {cur : List GaussianInt} (h4 : 4 ≤ cur.length) (a k : ℕ)
    (hguard : (rawSubPolyBounded cur a k).length - 3 < cur.length - 3 ∧
              (rawSubPolyBounded cur ((a + k) % cur.length) (cur.length - k)).length - 3 < cur.length - 3) :
    polyPot (rawSubPolyBounded cur a k) +
    polyPot (rawSubPolyBounded cur ((a + k) % cur.length) (cur.length - k)) + 1 ≤ polyPot cur := by
  set p1 := rawSubPolyBounded cur a k
  set p2 := rawSubPolyBounded cur ((a + k) % cur.length) (cur.length - k)
  have hl1 : p1.length = rawSubPolyLen cur a (min k cur.length) - 3 + 3 := by
    simp [p1, rawSubPolyBounded]
  have hl2 : p2.length = rawSubPolyLen cur ((a + k) % cur.length) (min (cur.length - k) cur.length) - 3 + 3 := by
    simp [p2, rawSubPolyBounded]
  have hb1 : rawSubPolyLen cur a (min k cur.length) ≤ min k cur.length + 1 := rawSubPolyLen_le _ _ _
  have hb2 : rawSubPolyLen cur ((a + k) % cur.length) (min (cur.length - k) cur.length) ≤
      min (cur.length - k) cur.length + 1 := rawSubPolyLen_le _ _ _
  have hsum : min k cur.length + min (cur.length - k) cur.length ≤ cur.length := by
    by_cases hk : k ≤ cur.length
    · rw [Nat.min_eq_left hk, Nat.min_eq_left (by omega)]; omega
    · rw [Nat.min_eq_right (by omega), show cur.length - k = 0 by omega]; simp
  unfold polyPot
  omega

lemma triStackStep_inv (orig : List GaussianInt) :
    ∀ (k : ℕ) (stk : List (List GaussianInt)) (acc : List RawIntTri),
      (∀ p ∈ stk, ∀ x ∈ p, x ∈ orig) →
      (∀ t ∈ acc, t.1 ∈ orig ∧ t.2.1 ∈ orig ∧ t.2.2 ∈ orig) →
      let st := triStackStep^[k] (stk, acc)
      stackPot st.1 + st.2.length ≤ stackPot stk + acc.length ∧
      (stackPot stk ≤ k → st.1 = []) ∧
      (∀ p ∈ st.1, ∀ x ∈ p, x ∈ orig) ∧
      (∀ t ∈ st.2, t.1 ∈ orig ∧ t.2.1 ∈ orig ∧ t.2.2 ∈ orig) := by
  intro k
  induction k with
  | zero =>
    intro stk acc hstk hacc
    simp only [Function.iterate_zero_apply]
    refine ⟨le_rfl, fun h0 => ?_, hstk, hacc⟩
    cases stk with
    | nil => rfl
    | cons p t => simp [stackPot, polyPot] at h0
  | succ k ih =>
    intro stk acc hstk hacc
    rw [Function.iterate_succ_apply]
    cases stk with
    | nil =>
      have hs : triStackStep ([], acc) = ([], acc) := rfl
      rw [hs]
      obtain ⟨h1, h2, h3, h4⟩ := ih [] acc hstk hacc
      exact ⟨h1, fun _ => h2 (Nat.zero_le _), h3, h4⟩
    | cons cur rest =>
      have hcur_mem : ∀ x ∈ cur, x ∈ orig := hstk cur List.mem_cons_self
      have hrest_mem : ∀ p ∈ rest, ∀ x ∈ p, x ∈ orig := fun p hp => hstk p (List.mem_cons_of_mem cur hp)
      have hpot_cons : stackPot (cur :: rest) = polyPot cur + stackPot rest := rfl
      by_cases h3 : cur.length = 3
      · have hs : triStackStep (cur :: rest, acc) =
            let a := cur.getD 0 ⟨0, 0⟩
            let b := cur.getD 1 ⟨0, 0⟩
            let c := cur.getD 2 ⟨0, 0⟩
            let cr := intCross (b - a) (c - a)
            if cr == 0 then (rest, acc)
            else (rest, (if decide (0 < cr) then (a, (b, c)) else (a, (c, b))) :: acc) := by
          simp [triStackStep, h3]
        rw [hs]
        dsimp only
        have ha : cur.getD 0 ⟨0, 0⟩ ∈ orig := hcur_mem _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hb : cur.getD 1 ⟨0, 0⟩ ∈ orig := hcur_mem _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hc : cur.getD 2 ⟨0, 0⟩ ∈ orig := hcur_mem _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        split_ifs with hcr0 hpos
        · obtain ⟨h1, h2, h3', h4'⟩ := ih rest acc hrest_mem hacc
          have hpp : 1 ≤ polyPot cur := by unfold polyPot; omega
          exact ⟨by omega, fun hk => h2 (by omega), h3', h4'⟩
        · have hacc' : ∀ t ∈ (cur.getD 0 ⟨0, 0⟩, (cur.getD 1 ⟨0, 0⟩, cur.getD 2 ⟨0, 0⟩)) :: acc,
              t.1 ∈ orig ∧ t.2.1 ∈ orig ∧ t.2.2 ∈ orig := by
            intro t ht; rcases List.mem_cons.mp ht with rfl | ht; exact ⟨ha, hb, hc⟩; exact hacc t ht
          obtain ⟨h1, h2, h3', h4'⟩ := ih rest _ hrest_mem hacc'
          have hpp : 1 ≤ polyPot cur := by unfold polyPot; omega
          simp only [List.length_cons] at h1
          exact ⟨by omega, fun hk => h2 (by omega), h3', h4'⟩
        · have hacc' : ∀ t ∈ (cur.getD 0 ⟨0, 0⟩, (cur.getD 2 ⟨0, 0⟩, cur.getD 1 ⟨0, 0⟩)) :: acc,
              t.1 ∈ orig ∧ t.2.1 ∈ orig ∧ t.2.2 ∈ orig := by
            intro t ht; rcases List.mem_cons.mp ht with rfl | ht; exact ⟨ha, hc, hb⟩; exact hacc t ht
          obtain ⟨h1, h2, h3', h4'⟩ := ih rest _ hrest_mem hacc'
          have hpp : 1 ≤ polyPot cur := by unfold polyPot; omega
          simp only [List.length_cons] at h1
          exact ⟨by omega, fun hk => h2 (by omega), h3', h4'⟩
      · by_cases h4 : 4 ≤ cur.length
        · have h3b : (cur.length == 3) = false := beq_false_of_ne h3
          have hs : triStackStep (cur :: rest, acc) =
              let res := rawFindDiagonal cur
              let p1 := rawSubPolyBounded cur res.1 res.2
              let p2 := rawSubPolyBounded cur ((res.1 + res.2) % cur.length) (cur.length - res.2)
              if decide (p1.length - 3 < cur.length - 3) && decide (p2.length - 3 < cur.length - 3) then
                (p1 :: p2 :: rest, acc)
              else (rest, acc) := by
            simp [triStackStep, h3b, h4]
          rw [hs]
          dsimp only
          set res := rawFindDiagonal cur
          set p1 := rawSubPolyBounded cur res.1 res.2
          set p2 := rawSubPolyBounded cur ((res.1 + res.2) % cur.length) (cur.length - res.2)
          split_ifs with hguard
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            have hpot_dec : polyPot p1 + polyPot p2 + 1 ≤ polyPot cur :=
              rawSubPolyBounded_pot_lt h4 res.1 res.2 hguard
            have hstk' : ∀ p ∈ p1 :: p2 :: rest, ∀ x ∈ p, x ∈ orig := by
              intro p hp x hx
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hcur_mem x (rawSubPolyBounded_mem (by omega) hx)
              · rcases List.mem_cons.mp hp with rfl | hp
                · exact hcur_mem x (rawSubPolyBounded_mem (by omega) hx)
                · exact hrest_mem p hp x hx
            obtain ⟨h1, h2, h3', h4'⟩ := ih (p1 :: p2 :: rest) acc hstk' hacc
            have hpot_new : stackPot (p1 :: p2 :: rest) = polyPot p1 + polyPot p2 + stackPot rest := by
              simp [stackPot]; omega
            rw [hpot_new] at h1 h2
            rw [hpot_cons]
            exact ⟨by omega, fun hk => h2 (by omega), h3', h4'⟩
          · obtain ⟨h1, h2, h3', h4'⟩ := ih rest acc hrest_mem hacc
            have hpp : 1 ≤ polyPot cur := by unfold polyPot; omega
            exact ⟨by omega, fun hk => h2 (by omega), h3', h4'⟩
        · have h3b : (cur.length == 3) = false := beq_false_of_ne h3
          have hs : triStackStep (cur :: rest, acc) = (rest, acc) := by
            simp [triStackStep, h3b, h4]
          rw [hs]
          obtain ⟨h1, h2, h3', h4'⟩ := ih rest acc hrest_mem hacc
          have hpp : 1 ≤ polyPot cur := by unfold polyPot; omega
          exact ⟨by omega, fun hk => h2 (by omega), h3', h4'⟩

lemma triStackStep_polyTM :
    PolyTM (encProd (encList (encList encGaussianInt)) (encList encRawIntTri))
      (encProd (encList (encList encGaussianInt)) (encList encRawIntTri)) triStackStep := by
  let E := encProd (encList (encList encGaussianInt)) (encList encRawIntTri)
  let ePoly := encList encGaussianInt
  have hSplitPoly : HasPolySplitter ePoly := splitEncList splitEncGaussianInt
  have hc : PolyTM E encBool (fun st => st.1.isEmpty) :=
    PolyTM.comp PolyTM.fst (PolyTM.listIsEmpty ePoly)
  have hcur : PolyTM E ePoly (fun st => st.1.headD []) :=
    PolyTM.comp PolyTM.fst (PolyTM.listHeadD hSplitPoly [])
  have hrest : PolyTM E (encList ePoly) (fun st => st.1.tail) :=
    PolyTM.comp PolyTM.fst (PolyTM.listTail hSplitPoly)
  have hacc : PolyTM E (encList encRawIntTri) Prod.snd := PolyTM.snd
  have hlen := PolyTM.comp hcur (PolyTM.listLen splitEncGaussianInt)
  -- Branch 1: cur.length == 3
  have ha := PolyTM.comp₂ hcur (PolyTM.const E encNat 0) (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hb := PolyTM.comp₂ hcur (PolyTM.const E encNat 1) (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hc_pt := PolyTM.comp₂ hcur (PolyTM.const E encNat 2) (PolyTM.listGetD splitEncGaussianInt ⟨0, 0⟩)
  have hcr := PolyTM.comp₂ (PolyTM.comp₂ hb ha PolyTM.gIntSub) (PolyTM.comp₂ hc_pt ha PolyTM.gIntSub) intCross_polyTM
  have htri1 : PolyTM E encRawIntTri (fun st =>
      let cur := st.1.headD []
      (cur.getD 0 ⟨0, 0⟩, (cur.getD 1 ⟨0, 0⟩, cur.getD 2 ⟨0, 0⟩))) :=
    PolyTM.concat ha (PolyTM.concat hb hc_pt)
  have htri2 : PolyTM E encRawIntTri (fun st =>
      let cur := st.1.headD []
      (cur.getD 0 ⟨0, 0⟩, (cur.getD 2 ⟨0, 0⟩, cur.getD 1 ⟨0, 0⟩))) :=
    PolyTM.concat ha (PolyTM.concat hc_pt hb)
  have htri := PolyTM.ite (PolyTM.comp₂ (PolyTM.const E encInt 0) hcr PolyTM.intBlt) htri1 htri2
  have hbr3 := PolyTM.ite (PolyTM.comp₂ hcr (PolyTM.const E encInt 0) PolyTM.intBeq)
    (PolyTM.pair hrest hacc)
    (PolyTM.pair hrest (PolyTM.comp₂ htri hacc (PolyTM.listCons encRawIntTri)))
  -- Branch 2: 4 ≤ cur.length
  have hdiag := PolyTM.comp hcur rawFindDiagonal_polyTM
  have hda := PolyTM.fst_of hdiag
  have hdk := PolyTM.snd_of hdiag
  have hp1 := PolyTM.comp (PolyTM.pair hcur (PolyTM.pair hda hdk)) rawSubPolyBounded_polyTM
  have hda2 := PolyTM.comp₂ (PolyTM.comp₂ hda hdk PolyTM.natAdd) hlen PolyTM.natMod
  have hdk2 := PolyTM.comp₂ hlen hdk PolyTM.natSub
  have hp2 := PolyTM.comp (PolyTM.pair hcur (PolyTM.pair hda2 hdk2)) rawSubPolyBounded_polyTM
  have hp1len := PolyTM.comp hp1 (PolyTM.listLen splitEncGaussianInt)
  have hp2len := PolyTM.comp hp2 (PolyTM.listLen splitEncGaussianInt)
  have hsub3 : PolyTM encNat encNat (fun n => n - 3) :=
    PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat 3) PolyTM.natSub
  have hguard := PolyTM.comp₂
    (PolyTM.comp₂ (PolyTM.comp hp1len hsub3) (PolyTM.comp hlen hsub3) PolyTM.natBlt)
    (PolyTM.comp₂ (PolyTM.comp hp2len hsub3) (PolyTM.comp hlen hsub3) PolyTM.natBlt)
    PolyTM.band
  have hbr4 := PolyTM.ite hguard
    (PolyTM.pair (PolyTM.comp₂ hp1 (PolyTM.comp₂ hp2 hrest (PolyTM.listCons ePoly)) (PolyTM.listCons ePoly)) hacc)
    (PolyTM.pair hrest hacc)
  have hnonempty := PolyTM.ite (PolyTM.comp₂ hlen (PolyTM.const E encNat 3) PolyTM.natBeq) hbr3
    (PolyTM.ite (PolyTM.comp₂ (PolyTM.const E encNat 4) hlen PolyTM.natBle) hbr4
      (PolyTM.pair hrest hacc))
  refine PolyTM.of_eq (fun st => ?_) (PolyTM.ite hc (PolyTM.id E) hnonempty)
  rcases st with ⟨stk, acc⟩
  cases stk with
  | nil => rfl
  | cons cur rest =>
    dsimp only [Function.comp_apply, id_eq, triStackStep]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    by_cases h3 : cur.length = 3
    · simp only [h3, beq_self_eq_true, ↓reduceIte]
      by_cases hcr0 : intCross (cur.getD 1 ⟨0, 0⟩ - cur.getD 0 ⟨0, 0⟩)
          (cur.getD 2 ⟨0, 0⟩ - cur.getD 0 ⟨0, 0⟩) = 0
      · simp
      · simp only [beq_iff_eq, hcr0, ↓reduceIte]
        by_cases hpos : 0 < intCross (cur.getD 1 ⟨0, 0⟩ - cur.getD 0 ⟨0, 0⟩)
            (cur.getD 2 ⟨0, 0⟩ - cur.getD 0 ⟨0, 0⟩) <;> simp
    · simp only [beq_iff_eq, h3, ↓reduceIte]
      by_cases h4 : 4 ≤ cur.length
      · simp only [h4, decide_true, ↓reduceIte]
        by_cases hg : (rawSubPolyBounded cur (rawFindDiagonal cur).1 (rawFindDiagonal cur).2).length - 3 < cur.length - 3 ∧
            (rawSubPolyBounded cur (((rawFindDiagonal cur).1 + (rawFindDiagonal cur).2) % cur.length)
              (cur.length - (rawFindDiagonal cur).2)).length - 3 < cur.length - 3
        · simp [hg]
        · simp [hg]
      · simp [h4]

def rawTriangulate (vs : List GaussianInt) : List RawIntTri :=
  (triStackStep^[2 * vs.length + 1] ([vs], [])).2.reverse

lemma rawTriangulate_polyTM : PolyTM (encList encGaussianInt) (encList encRawIntTri) rawTriangulate := by
  let S := List (List GaussianInt) × List RawIntTri
  let ePoly := encList encGaussianInt
  let eS : S → List Bool := encProd (encList ePoly) (encList encRawIntTri)
  let init : List GaussianInt → S := fun vs => ([vs], [])
  have hinit : PolyTM ePoly eS init :=
    PolyTM.pair (PolyTM.comp₂ (PolyTM.id ePoly) (PolyTM.listNil ePoly ePoly) (PolyTM.listCons ePoly))
      (PolyTM.listNil ePoly encRawIntTri)
  have hbound : PolyTM ePoly encNat (fun vs => 2 * vs.length + 1) :=
    PolyTM.comp (PolyTM.comp (PolyTM.listLen splitEncGaussianInt) PolyTM.natMul2) PolyTM.natSucc
  have hIter : PolyTM ePoly eS (fun vs => triStackStep^[2 * vs.length + 1] (init vs)) := by
    refine PolyTM.iter hinit triStackStep_polyTM hbound
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
      (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 60 * Polynomial.X + Polynomial.C 20)
      (fun vs => by
        have := encList_length_ge encGaussianInt vs
        dsimp only [ePoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
      (fun vs k _ => ?_)
    set N := (encList encGaussianInt vs).length
    have hNlen : vs.length + 1 ≤ N := encList_length_ge encGaussianInt vs
    by_cases hvs0 : vs.length = 0
    · have hnil : vs = [] := List.eq_nil_of_length_eq_zero hvs0
      subst hnil
      have hst : ∀ m, triStackStep^[m] ([[]], []) = ([[]], []) ∨ triStackStep^[m] ([[]], []) = ([], []) := by
        intro m; cases m with
        | zero => exact Or.inl rfl
        | succ m =>
          right
          rw [Function.iterate_succ_apply]
          have h1 : triStackStep ([[]], []) = ([], []) := rfl
          rw [h1]
          induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply]; exact ih
      rcases hst k with h | h <;> (
        dsimp only [eS, init]
        rw [h, encProd_length]
        simp only [ePoly, encList, List.length_cons, List.length_nil, List.length_append,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega)
    · have hpos : 0 < vs.length := by omega
      obtain ⟨hpot, _, hmemStk, hmemAcc⟩ := triStackStep_inv vs k [vs] []
        (fun p hp x hx => by simp at hp; subst hp; exact hx)
        (fun _ ht => by simp at ht)
      set st := triStackStep^[k] ([vs], [])
      have hpot0 : stackPot [vs] = polyPot vs := by simp [stackPot]
      have hpot_le : stackPot st.1 + st.2.length ≤ 2 * N := by
        have : polyPot vs ≤ 2 * N := by unfold polyPot; omega
        simp only [hpot0, List.length_nil, add_zero] at hpot
        omega
      have hstk_len : (encList ePoly st.1).length ≤ 1 + (3 * stackPot st.1) * (N + 2) := by
        have hgen : ∀ (stk : List (List GaussianInt)),
            (∀ p ∈ stk, ∀ x ∈ p, x ∈ vs) →
            (encList ePoly stk).length ≤ 1 + (3 * stackPot stk) * (N + 2) := by
          intro stk
          induction stk with
          | nil => intro _; simp [encList]
          | cons p t ih =>
            intro hmem
            simp only [encList, List.length_cons, List.length_append, stackPot, List.map_cons, List.sum_cons]
            have h1 := ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))
            have hp_len : (ePoly p).length ≤ 1 + p.length * (N + 1) :=
              encList_length_le_of_bound encGaussianInt p N
                (fun x hx => encA_le_encList encGaussianInt (hmem p List.mem_cons_self x hx))
            have hp_pot : p.length ≤ 3 * polyPot p := by unfold polyPot; omega
            have hmul : p.length * (N + 1) ≤ (3 * polyPot p) * (N + 1) :=
              Nat.mul_le_mul_right (N + 1) hp_pot
            have hpot_ge : 1 ≤ polyPot p := by unfold polyPot; omega
            dsimp only [stackPot] at h1
            nlinarith
        exact hgen st.1 hmemStk
      have hacc_len : (encList encRawIntTri st.2).length ≤ 1 + st.2.length * (3 * N + 1) :=
        encList_length_le_of_bound encRawIntTri st.2 (3 * N) (fun t ht => by
          obtain ⟨h1, h2, h3⟩ := hmemAcc t ht
          have e1 := encA_le_encList encGaussianInt h1
          have e2 := encA_le_encList encGaussianInt h2
          have e3 := encA_le_encList encGaussianInt h3
          simp only [encRawIntTri, List.length_append]
          omega)
      dsimp only [eS, init]
      rw [encProd_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
  exact PolyTM.comp (PolyTM.snd_of hIter) (PolyTM.listReverse splitEncRawIntTri)

/-! ## Section 5: Complete Raw Normalization & Equivalence to `normalizeConn` -/

def rawNormalizePiece (D : ℕ) (P : RawRatPoly) : RawNormPoly :=
  let vs := P.2.map (scalePtToGaussian D)
  let ovs := rawOrientVerts vs
  (rawMkPolyEdges ovs, rawTriangulate ovs)

def rawNormalizeConn (r : RawConn) : RawNormConn :=
  let D := rawCommonDenom r.2
  (r.1, r.2.map (rawNormalizePiece D))

lemma rawNormalizePiece_polyTM :
    PolyTM (encProd encNat encRawRatPoly) encRawNormPoly (fun p => rawNormalizePiece p.1 p.2) := by
  have hD : PolyTM (encProd encNat encRawRatPoly) encNat Prod.fst := PolyTM.fst
  have hvs0 : PolyTM (encProd encNat encRawRatPoly) (encList encRawRatPt) (fun p => p.2.2) :=
    PolyTM.comp PolyTM.snd splitEncNat.snd_concat
  have hvs := PolyTM.comp₂ hD hvs0 (PolyTM.listMap (f := scalePtToGaussian) splitEncRawRatPt scalePtToGaussian_polyTM)
  have hovs := PolyTM.comp hvs rawOrientVerts_polyTM
  have hedges := PolyTM.comp hovs rawMkPolyEdges_polyTM
  have htris := PolyTM.comp hovs rawTriangulate_polyTM
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.concat hedges htris)

lemma rawNormalizeConn_polyTM : PolyTM encRawConn encRawNormConn rawNormalizeConn := by
  have hn : PolyTM encRawConn encNat Prod.fst := splitEncNat.fst_concat
  have hps : PolyTM encRawConn (encList encRawRatPoly) Prod.snd := splitEncNat.snd_concat
  have hD := PolyTM.comp hps rawCommonDenom_polyTM
  have hmapped := PolyTM.comp₂ hD hps (PolyTM.listMap (f := rawNormalizePiece) splitEncRawRatPoly rawNormalizePiece_polyTM)
  exact PolyTM.concat hn hmapped

/-! ## Section 6: Exact Equivalence Between `rawNormalizeConn` and `normalizeConn` -/

private def connToRaw (inst : ConnInstance) : RawConn :=
  (inst.n, (List.finRange inst.n).map fun i =>
    let P := inst.pieces i
    (P.m, (List.finRange (P.m + 3)).map fun j => P.verts (j.1 : ZMod (P.m + 3))))

private lemma encodeConn_eq_encRawConn (inst : ConnInstance) :
    encodeConn inst = encRawConn (connToRaw inst) := by
  unfold encodeConn encRawConn connToRaw
  rw [encList_ofFn_eq]
  congr 1
  rw [encList_map_eq encRatSimplePolygon encRawRatPoly
    (fun P => (P.m, (List.finRange (P.m + 3)).map fun j => P.verts (j.1 : ZMod (P.m + 3))))]
  · rw [List.map_map]; rfl
  · intro P
    unfold encRatSimplePolygon encRawRatPoly
    congr 1
    exact encList_map_eq _ encRawRatPt (fun j : Fin (P.m + 3) => P.verts (j.1 : ZMod (P.m + 3)))
      (fun _ => rfl) (List.finRange (P.m + 3))

private lemma foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℕ) (acc : ℕ) :
    l.foldl (fun a x => a * f x) acc = acc * (l.map f).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

private lemma rawPolyDenom_eq (P : RatSimplePolygon) :
    rawPolyDenom ((List.finRange (P.m + 3)).map fun j => P.verts (j.1 : ZMod (P.m + 3))) = polyDenom P := by
  unfold rawPolyDenom polyDenom
  rw [foldl_mul_eq_prod, one_mul, List.map_map, ← Fin.prod_univ_def]
  rfl

private lemma rawCommonDenom_eq (inst : ConnInstance) :
    rawCommonDenom (connToRaw inst).2 = commonDenom inst := by
  unfold rawCommonDenom commonDenom connToRaw
  rw [foldl_mul_eq_prod, one_mul, List.map_map, ← Fin.prod_univ_def]
  apply Finset.prod_congr rfl
  intro i _
  exact rawPolyDenom_eq (inst.pieces i)

private def zmodToList {m : ℕ} (v : ZMod (m + 3) → GaussianInt) : List GaussianInt :=
  (List.finRange (m + 3)).map fun j => v (j.1 : ZMod (m + 3))

private lemma zmodToList_length {m : ℕ} (v : ZMod (m + 3) → GaussianInt) :
    (zmodToList v).length = m + 3 := by
  simp [zmodToList]

private lemma zmodToList_getD {m : ℕ} (v : ZMod (m + 3) → GaussianInt) {i : ℕ} (hi : i < m + 3) :
    (zmodToList v).getD i ⟨0, 0⟩ = v (i : ZMod (m + 3)) := by
  have hlt : i < (zmodToList v).length := by simp [zmodToList, hi]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [zmodToList]

private lemma zmod_add_val {n : ℕ} [NeZero n] (a : ZMod n) (k : ℕ) :
    (a + (k : ZMod n)).val = (a.val + k) % n := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

private lemma zmod_sub_val {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = (a.val + n - b.val) % n := by
  have hb : b.val < n := b.val_lt
  have h2 : ((a.val + n - b.val) % n : ZMod n) = a - b := by
    have : ((a.val + n - b.val : ℕ) : ZMod n) = (a.val : ZMod n) - (b.val : ZMod n) := by
      have hsub : a.val + n - b.val + b.val = a.val + n := by omega
      have hcast := congrArg (fun t : ℕ => (t : ZMod n)) hsub
      push_cast at hcast
      rw [ZMod.natCast_self, add_zero] at hcast
      linear_combination hcast
    rw [ZMod.natCast_mod, this, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← h2, ZMod.val_natCast, Nat.mod_mod]

private lemma rawLexMinIdx_eq (m : ℕ) (v : ZMod (m + 3) → GaussianInt) :
    rawLexMinIdx (zmodToList v) = (lexMinIdx m v).val := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  unfold rawLexMinIdx lexMinIdx
  rw [zmodToList_length, ← finRange_map_val, List.foldl_map]
  have hgen : ∀ (l : List (Fin (m + 3))) (init : ZMod (m + 3)),
      l.foldl (fun best (i : Fin (m + 3)) =>
        if lexLtInt ((zmodToList v).getD i.1 ⟨0, 0⟩) ((zmodToList v).getD best ⟨0, 0⟩) then i.1 else best)
        init.val =
      (l.foldl (fun best (i : Fin (m + 3)) =>
        let idx : ZMod (m + 3) := (i.1 : ZMod (m + 3))
        if lexLtInt (v idx) (v best) then idx else best) init).val := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [zmodToList_getD v x.2, zmodToList_getD v init.val_lt, ZMod.natCast_zmod_val]
      split_ifs
      · have hx : ((x.1 : ZMod (m + 3))).val = x.1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]
        conv_lhs => rw [← hx]
        exact ih (x.1 : ZMod (m + 3))
      · exact ih init
  simpa using hgen (List.finRange (m + 3)) 0

private lemma rawIsCCW_eq (m : ℕ) (v : ZMod (m + 3) → GaussianInt) :
    rawIsCCW (zmodToList v) = isCCWInt m v := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  unfold rawIsCCW isCCWInt
  dsimp only
  rw [zmodToList_length, rawLexMinIdx_eq]
  set k := lexMinIdx m v
  have h1 : (k.val + 1) % (m + 3) = (k + 1).val := by
    have := zmod_add_val k 1; simpa using this.symm
  have h2 : (k.val + (m + 3) - 1) % (m + 3) = (k - 1).val := by
    have h1val : (1 : ZMod (m + 3)).val = 1 := by
      haveI : Fact (1 < m + 3) := ⟨by omega⟩; exact ZMod.val_one (m + 3)
    have := zmod_sub_val k 1; rw [h1val] at this; exact this.symm
  rw [h1, h2, zmodToList_getD v k.val_lt, zmodToList_getD v (k + 1).val_lt,
    zmodToList_getD v (k - 1).val_lt,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma rawOrientVerts_eq (D : ℕ) (P : RatSimplePolygon) :
    rawOrientVerts ((List.finRange (P.m + 3)).map fun j => scalePtToGaussian D (P.verts (j.1 : ZMod (P.m + 3)))) =
      zmodToList (orientedScaledVerts D P) := by
  haveI : NeZero (P.m + 3) := ⟨Nat.succ_ne_zero _⟩
  have hsc : ((List.finRange (P.m + 3)).map fun j => scalePtToGaussian D (P.verts (j.1 : ZMod (P.m + 3)))) =
      zmodToList (scaledVerts D P) := rfl
  rw [hsc]
  unfold rawOrientVerts orientedScaledVerts
  dsimp only
  rw [rawIsCCW_eq]
  split_ifs with hccw
  · rfl
  · rw [zmodToList_length]
    rw [← finRange_map_val, List.map_map]
    unfold zmodToList
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    have hneg : ((P.m + 3 - j.1) % (P.m + 3) : ZMod (P.m + 3)) = -(j.1 : ZMod (P.m + 3)) := by
      have := zmod_sub_val (0 : ZMod (P.m + 3)) (j.1 : ZMod (P.m + 3))
      have hjv : ((j.1 : ZMod (P.m + 3))).val = j.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
      rw [ZMod.val_zero, zero_add, hjv, zero_sub] at this
      rw [← this, ZMod.natCast_zmod_val]
    have hget := zmodToList_getD (scaledVerts D P) (Nat.mod_lt (P.m + 3 - j.1) (by omega))
    unfold zmodToList at hget
    rw [hget, hneg]

private lemma rawFindDiagonal_eq (m : ℕ) (v : ZMod (m + 4) → GaussianInt) :
    let r := findDiagonal m v
    rawFindDiagonal (zmodToList (m := m + 1) v) = (r.1.val, r.2) := by
  haveI : NeZero (m + 4) := ⟨Nat.succ_ne_zero _⟩
  haveI : Fact (1 < m + 4) := ⟨by omega⟩
  dsimp only
  unfold rawFindDiagonal findDiagonal
  dsimp only
  rw [zmodToList_length, rawLexMinIdx_eq]
  set k := lexMinIdx (m + 1) v
  have h1val : (1 : ZMod (m + 4)).val = 1 := ZMod.val_one (m + 4)
  have hkm1 : (k.val + (m + 4) - 1) % (m + 4) = (k - 1).val := by
    have := zmod_sub_val k 1; rw [h1val] at this; exact this.symm
  have hkp1 : (k.val + 1) % (m + 4) = (k + 1).val := by
    have := zmod_add_val k 1; simpa using this.symm
  rw [hkm1, hkp1, zmodToList_getD (m := m + 1) v (k - 1).val_lt,
    zmodToList_getD (m := m + 1) v k.val_lt,
    zmodToList_getD (m := m + 1) v (k + 1).val_lt,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  set a := v (k - 1)
  set b := v k
  set c := v (k + 1)
  have hcands :
      (List.range (m + 4)).filter (fun j =>
        !(j == (k - 1).val) && !(j == k.val) && !(j == (k + 1).val) &&
          inClosedTriInt a b c ((zmodToList (m := m + 1) v).getD j ⟨0, 0⟩)) =
      ((List.finRange (m + 4)).filterMap fun i =>
        let j : ZMod (m + 4) := (i.1 : ZMod (m + 4))
        if j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 ∧ inClosedTriInt a b c (v j) then some j else none).map ZMod.val := by
    rw [← finRange_map_val, List.filter_map]
    have hgen : ∀ l : List (Fin (m + 4)),
        (l.filter (fun i : Fin (m + 4) =>
          !(i.1 == (k - 1).val) && !(i.1 == k.val) && !(i.1 == (k + 1).val) &&
            inClosedTriInt a b c ((zmodToList (m := m + 1) v).getD i.1 ⟨0, 0⟩))).map Fin.val =
        (l.filterMap fun i : Fin (m + 4) =>
          let j : ZMod (m + 4) := (i.1 : ZMod (m + 4))
          if j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 ∧ inClosedTriInt a b c (v j) then some j else none).map ZMod.val := by
      intro l
      induction l with
      | nil => rfl
      | cons i t ih =>
        simp only [List.filter_cons, List.filterMap_cons]
        rw [zmodToList_getD (m := m + 1) v i.2]
        have hiv : ((i.1 : ZMod (m + 4))).val = i.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
        have heq1 : (i.1 == (k - 1).val) = decide ((i.1 : ZMod (m + 4)) = k - 1) := by
          by_cases h : (i.1 : ZMod (m + 4)) = k - 1
          · rw [← h, hiv]; simp
          · have hne : i.1 ≠ (k - 1).val := fun hv => h (by rw [← ZMod.natCast_zmod_val (k - 1), ← hv])
            simp [h, hne]
        have heq2 : (i.1 == k.val) = decide ((i.1 : ZMod (m + 4)) = k) := by
          by_cases h : (i.1 : ZMod (m + 4)) = k
          · rw [← h, hiv]; simp
          · have hne : i.1 ≠ k.val := fun hv => h (by rw [← ZMod.natCast_zmod_val k, ← hv])
            simp [h, hne]
        have heq3 : (i.1 == (k + 1).val) = decide ((i.1 : ZMod (m + 4)) = k + 1) := by
          by_cases h : (i.1 : ZMod (m + 4)) = k + 1
          · rw [← h, hiv]; simp
          · have hne : i.1 ≠ (k + 1).val := fun hv => h (by rw [← ZMod.natCast_zmod_val (k + 1), ← hv])
            simp [h, hne]
        rw [heq1, heq2, heq3]
        by_cases hcond : (i.1 : ZMod (m + 4)) ≠ k - 1 ∧ (i.1 : ZMod (m + 4)) ≠ k ∧
            (i.1 : ZMod (m + 4)) ≠ k + 1 ∧ inClosedTriInt a b c (v (i.1 : ZMod (m + 4))) = true
        · rcases hcond with ⟨h1, h2, h3, h4⟩
          simp only [h1, h2, h3, h4, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte,
            List.map_cons, hiv, ih, ne_eq, not_false_eq_true, and_self]
        · have hbf : (!decide ((i.1 : ZMod (m + 4)) = k - 1) && !decide ((i.1 : ZMod (m + 4)) = k) &&
              !decide ((i.1 : ZMod (m + 4)) = k + 1) && inClosedTriInt a b c (v (i.1 : ZMod (m + 4)))) = false := by
            by_contra hne
            have ht := Bool.eq_true_of_not_eq_false hne
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
            exact hcond ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcond, ih]
    exact hgen (List.finRange (m + 4))
  rw [hcands]
  cases hcm : ((List.finRange (m + 4)).filterMap fun i =>
      let j : ZMod (m + 4) := (i.1 : ZMod (m + 4))
      if j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 ∧ inClosedTriInt a b c (v j) then some j else none) with
  | nil => simp
  | cons j0 rest =>
    simp only [List.map_cons, List.foldl_map]
    have hfold : ∀ (l : List (ZMod (m + 4))) (cur : ZMod (m + 4)),
        l.foldl (fun c' (j : ZMod (m + 4)) =>
          if decide (triApexScoreInt a b c ((zmodToList (m := m + 1) v).getD c' ⟨0, 0⟩) <
              triApexScoreInt a b c ((zmodToList (m := m + 1) v).getD j.val ⟨0, 0⟩))
          then j.val else c') cur.val =
        (l.foldl (fun c' j =>
          if triApexScoreInt a b c (v c') < triApexScoreInt a b c (v j) then j else c') cur).val := by
      intro l
      induction l with
      | nil => intro cur; rfl
      | cons j t ih =>
        intro cur
        simp only [List.foldl_cons]
        rw [zmodToList_getD (m := m + 1) v cur.val_lt, zmodToList_getD (m := m + 1) v j.val_lt,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        by_cases hlt : triApexScoreInt a b c (v cur) < triApexScoreInt a b c (v j)
        · simp only [hlt, decide_true, ↓reduceIte, ih]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    rw [hfold, ← zmod_sub_val]

private lemma rawSubPoly_eq {m : ℕ} (v : ZMod (m + 3) → GaussianInt) (a : ZMod (m + 3)) (k : ℕ)
    (hk : k ≤ m + 3) :
    rawSubPolyBounded (zmodToList v) a.val k =
      zmodToList (m := subPolyLen v a k - 3) (subPolyVerts v a k) := by
  haveI : NeZero (m + 3) := ⟨Nat.succ_ne_zero _⟩
  rw [rawSubPolyBounded_eq (by rw [zmodToList_length]; exact hk)]
  have hlo : rawSubPolyLo (zmodToList v) a.val k = subPolyLo v a k := by
    unfold rawSubPolyLo subPolyLo dropStartFlag
    dsimp only
    rw [zmodToList_length, ← zmod_add_val a k, ← zmod_add_val a 1, Nat.cast_one]
    rw [zmodToList_getD v a.val_lt, zmodToList_getD v (a + (k : ZMod (m + 3))).val_lt,
      zmodToList_getD v (a + 1).val_lt,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hlen : rawSubPolyLen (zmodToList v) a.val k = subPolyLen v a k := by
    unfold rawSubPolyLen subPolyLen subPolyHi subPolyLo dropStartFlag dropEndFlag
    dsimp only
    rw [zmodToList_length, ← zmod_add_val a k, ← zmod_add_val a 1, ← zmod_add_val a (k - 1), Nat.cast_one]
    rw [zmodToList_getD v a.val_lt, zmodToList_getD v (a + (k : ZMod (m + 3))).val_lt,
      zmodToList_getD v (a + 1).val_lt,
      zmodToList_getD v (a + ((k - 1 : ℕ) : ZMod (m + 3))).val_lt,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold rawSubPoly
  dsimp only
  rw [zmodToList_length, hlo, hlen, ← finRange_map_val, List.map_map]
  unfold zmodToList
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, subPolyVerts]
  have hi : ((i.1 : ZMod (subPolyLen v a k - 3 + 3))).val = i.1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
  have hget := zmodToList_getD v (a + ((subPolyLo v a k + i.1 : ℕ) : ZMod (m + 3))).val_lt
  unfold zmodToList at hget
  rw [hi, show a.val + subPolyLo v a k + i.1 = a.val + (subPolyLo v a k + i.1) by omega,
    ← zmod_add_val a (subPolyLo v a k + i.1), hget, ZMod.natCast_zmod_val]

private def intTriToRaw (Δ : IntTriangle) : RawIntTri := (Δ.v 0, (Δ.v 1, Δ.v 2))

private lemma encIntTriangle_eq_raw (Δ : IntTriangle) :
    encIntTriangle Δ = encRawIntTri (intTriToRaw Δ) := by
  simp [encIntTriangle, encRawIntTri, intTriToRaw, List.append_assoc]

private lemma triStack_simulates (m : ℕ) :
    ∀ (v : ZMod (m + 3) → GaussianInt) (rest : List (List GaussianInt)) (acc : List RawIntTri),
      ∃ t, t ≤ polyPot (zmodToList v) ∧
        triStackStep^[t] (zmodToList v :: rest, acc) =
          (rest, (triangulateVerts m v).reverse.map intTriToRaw ++ acc) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v rest acc
    cases m with
    | zero =>
      refine ⟨1, by unfold polyPot; omega, ?_⟩
      simp only [Function.iterate_one, triStackStep, zmodToList_length, Nat.zero_add, beq_self_eq_true, ↓reduceIte]
      rw [zmodToList_getD (m := 0) v (by omega), zmodToList_getD (m := 0) v (by omega),
        zmodToList_getD (m := 0) v (by omega)]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      unfold triangulateVerts
      by_cases hcr : intCross (v 1 - v 0) (v 2 - v 0) = 0
      · simp [hcr]
      · simp only [hcr, beq_iff_eq, ↓reduceIte, ne_eq, not_false_eq_true]
        unfold mkIntTriangle intTriToRaw
        by_cases hpos : 0 < intCross (v 1 - v 0) (v 2 - v 0) <;> simp [hpos]
    | succ m =>
      have hlen : (zmodToList (m := m + 1) v).length = m + 4 := zmodToList_length v
      have h3b : ((zmodToList (m := m + 1) v).length == 3) = false := by rw [hlen]; simp
      have h4 : 4 ≤ (zmodToList (m := m + 1) v).length := by rw [hlen]; omega
      have hdiag := rawFindDiagonal_eq m v
      dsimp only at hdiag
      set res := findDiagonal m v
      have hres2_le : res.2 ≤ m + 4 := by
        change (findDiagonal m v).2 ≤ m + 4
        unfold findDiagonal
        dsimp only
        split
        · dsimp only; omega
        · dsimp only; exact le_of_lt (ZMod.val_lt _)
      have hp1 := rawSubPoly_eq (m := m + 1) v res.1 res.2 hres2_le
      have hp2 := rawSubPoly_eq (m := m + 1) v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2) (by omega)
      have hak : (res.1.val + res.2) % (m + 4) = (res.1 + (res.2 : ZMod (m + 4))).val := by
        haveI : NeZero (m + 4) := ⟨Nat.succ_ne_zero _⟩
        exact (zmod_add_val res.1 res.2).symm
      rw [← hak] at hp2
      set len1 := subPolyLen v res.1 res.2
      set len2 := subPolyLen v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2)
      have hstep1 : triStackStep (zmodToList (m := m + 1) v :: rest, acc) =
          if len1 - 3 < m + 1 ∧ len2 - 3 < m + 1 then
            (zmodToList (m := len1 - 3) (subPolyVerts v res.1 res.2) ::
             zmodToList (m := len2 - 3) (subPolyVerts v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2)) ::
             rest, acc)
          else (rest, acc) := by
        unfold triStackStep
        dsimp only
        rw [h3b, if_neg Bool.false_ne_true, if_pos (decide_eq_true h4), hdiag, hlen, hp1, hp2,
          zmodToList_length, zmodToList_length]
        have h1 : subPolyLen v res.1 res.2 - 3 + 3 - 3 = len1 - 3 := by dsimp only [len1]; omega
        have h2 : subPolyLen v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2) - 3 + 3 - 3 = len2 - 3 := by
          dsimp only [len2]; omega
        have h3 : (m + 4) - 3 = m + 1 := by omega
        simp only [h1, h2, h3, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hguard : len1 - 3 < m + 1 ∧ len2 - 3 < m + 1
      · obtain ⟨t1, ht1, hrun1⟩ := ih (len1 - 3) hguard.1 (subPolyVerts v res.1 res.2)
          (zmodToList (m := len2 - 3) (subPolyVerts v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2)) :: rest) acc
        obtain ⟨t2, ht2, hrun2⟩ := ih (len2 - 3) hguard.2
          (subPolyVerts v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2)) rest
          ((triangulateVerts (len1 - 3) (subPolyVerts v res.1 res.2)).reverse.map intTriToRaw ++ acc)
        have hpot_dec := rawSubPolyBounded_pot_lt (cur := zmodToList (m := m + 1) v) h4 res.1.val res.2
          (by rw [hp1, hlen, hak, ← hak, hp2, zmodToList_length, zmodToList_length]; omega)
        rw [hp1, hlen, hp2] at hpot_dec
        refine ⟨1 + t1 + t2, by omega, ?_⟩
        rw [show 1 + t1 + t2 = t2 + (t1 + 1) by omega, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one, hstep1, if_pos hguard, hrun1, hrun2]
        have htv : triangulateVerts (m + 1) v =
            triangulateVerts (len1 - 3) (subPolyVerts v res.1 res.2) ++
            triangulateVerts (len2 - 3) (subPolyVerts v (res.1 + (res.2 : ZMod (m + 4))) (m + 4 - res.2)) := by
          rw [triangulateVerts]; dsimp only; rw [dif_pos hguard]
        rw [htv, List.reverse_append, List.map_append, List.append_assoc]
      · refine ⟨1, by unfold polyPot; omega, ?_⟩
        rw [Function.iterate_one, hstep1, if_neg hguard]
        have htv : triangulateVerts (m + 1) v = [] := by
          rw [triangulateVerts]; dsimp only; rw [dif_neg hguard]
        rw [htv]; simp

private lemma rawTriangulate_eq (m : ℕ) (v : ZMod (m + 3) → GaussianInt) :
    rawTriangulate (zmodToList v) = (triangulateVerts m v).map intTriToRaw := by
  unfold rawTriangulate
  obtain ⟨t, ht, hrun⟩ := triStack_simulates m v [] []
  have hle : t ≤ 2 * (zmodToList v).length + 1 := by
    unfold polyPot at ht; omega
  have hfix : ∀ (d : ℕ) (acc : List RawIntTri), triStackStep^[d] ([], acc) = ([], acc) := by
    intro d; induction d with
    | zero => intro acc; rfl
    | succ d ih => intro acc; rw [Function.iterate_succ_apply]; exact ih acc
  rw [show 2 * (zmodToList v).length + 1 = (2 * (zmodToList v).length + 1 - t) + t by omega,
    Function.iterate_add_apply, hrun, hfix]
  simp [List.map_reverse]

private lemma encNormalizedPolygon_eq_raw (inst : ConnInstance) (i : Fin inst.n) :
    encNormalizedPolygon (normalizePiece inst i) =
      encRawNormPoly (rawNormalizePiece (commonDenom inst)
        ((inst.pieces i).m, (List.finRange ((inst.pieces i).m + 3)).map fun j =>
          (inst.pieces i).verts (j.1 : ZMod ((inst.pieces i).m + 3)))) := by
  unfold encNormalizedPolygon encRawNormPoly normalizePiece rawNormalizePiece
  set P := inst.pieces i
  set D := commonDenom inst
  have hovs : rawOrientVerts (((List.finRange (P.m + 3)).map fun j =>
        P.verts (j.1 : ZMod (P.m + 3))).map (scalePtToGaussian D)) =
      zmodToList (orientedScaledVerts D P) := by
    rw [List.map_map]; exact rawOrientVerts_eq D P
  dsimp only
  rw [hovs]
  congr 1
  · rw [encList_map_eq encIntEdge encRawIntEdge (fun e => (e.a, e.b)) (fun _ => rfl)]
    congr 1
    unfold mkPolyEdges rawMkPolyEdges
    rw [zmodToList_length, ← finRange_map_val, List.map_map, List.map_map]
    apply List.map_congr_left
    intro j _
    haveI : NeZero (P.m + 3) := ⟨Nat.succ_ne_zero _⟩
    simp only [Function.comp_apply]
    have h1 : (j.1 + 1) % (P.m + 3) = ((j.1 : ZMod (P.m + 3)) + 1).val := by
      have := zmod_add_val (j.1 : ZMod (P.m + 3)) 1
      have hjv : ((j.1 : ZMod (P.m + 3))).val = j.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
      simpa [hjv] using this.symm
    rw [h1, zmodToList_getD _ j.2, zmodToList_getD _ ((j.1 : ZMod (P.m + 3)) + 1).val_lt,
      ZMod.natCast_zmod_val]
  · rw [encList_map_eq encIntTriangle encRawIntTri intTriToRaw encIntTriangle_eq_raw,
      rawTriangulate_eq]

private lemma encodeNormalizedConn_eq_encRawNormConn (inst : ConnInstance) :
    encodeNormalizedConn (normalizeConn inst) = encRawNormConn (rawNormalizeConn (connToRaw inst)) := by
  unfold encodeNormalizedConn encRawNormConn normalizeConn rawNormalizeConn
  rw [rawCommonDenom_eq, encList_ofFn_eq]
  congr 1
  unfold connToRaw
  dsimp only
  rw [List.map_map]
  exact encList_map_congr encNormalizedPolygon encRawNormPoly
    (normalizePiece inst) _ (fun i => encNormalizedPolygon_eq_raw inst i) (List.finRange inst.n)

theorem normalizeConn_polyTM : PolyTM encodeConn encodeNormalizedConn normalizeConn := by
  obtain ⟨m⟩ := rawNormalizeConn_polyTM
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun inst => ?_⟩⟩
  rw [encodeConn_eq_encRawConn, encodeNormalizedConn_eq_encRawNormConn]
  exact m.outputsFun (connToRaw inst)

end ConnLean
