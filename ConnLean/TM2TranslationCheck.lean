import ConnLean.TranslationCertDefs

/-!
# The translation-only verifier runs in polynomial time

`transVerify_polyTM` shows that the verifier `transVerify` of `TranslationCertDefs.lean` is computed
by a polynomial-time `TM2` machine.  The proof is compositional: it only uses the combinators of
`TM2Core.lean`, `TM2Std.lean` and the parsing lemmas of `NPTMClosure.lean` / `TM2WeakRowNP.lean`.

The loops of `transCheckRaw` run over `List.range r.1`, where `r.1` is encoded in binary; for an
arbitrary raw instance this is not polynomially bounded by the input length.  We therefore prove
polynomial-time computability of `transCheckRaw (polys.length, polys)`, which agrees with
`transCheckRaw (normConnToRaw inst)` on every normalized instance, since there
`(normConnToRaw inst).1 = inst.n = (normConnToRaw inst).2.length`.
-/

namespace ConnLean

namespace TransTM

open Polynomial

/-! ## Projections of the raw geometric encodings -/

lemma gRe : PolyTM encGaussianInt encInt GaussianInt.re := by
  obtain ⟨m⟩ := splitEncInt.fst_concat (eb := encInt)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => m.outputsFun (g.re, g.im)⟩⟩

lemma gIm : PolyTM encGaussianInt encInt GaussianInt.im := by
  obtain ⟨m⟩ := splitEncInt.snd_concat (eb := encInt)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun g => m.outputsFun (g.re, g.im)⟩⟩

lemma gMk : PolyTM (encProd encInt encInt) encGaussianInt (fun p => GaussianInt.mk p.1 p.2) := by
  obtain ⟨m⟩ := PolyTM.concat (PolyTM.fst (eb := encInt) (ec := encInt))
    (PolyTM.snd (eb := encInt) (ec := encInt))
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun p => m.outputsFun p⟩⟩

lemma eFst : PolyTM encRawIntEdge encGaussianInt Prod.fst := by
  obtain ⟨m⟩ := splitEncGaussianInt.fst_concat (eb := encGaussianInt)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun e => m.outputsFun e⟩⟩

lemma eSnd : PolyTM encRawIntEdge encGaussianInt Prod.snd := by
  obtain ⟨m⟩ := splitEncGaussianInt.snd_concat (eb := encGaussianInt)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun e => m.outputsFun e⟩⟩

lemma tV0 : PolyTM encRawIntTri encGaussianInt Prod.fst := by
  obtain ⟨m⟩ := splitEncGaussianInt.fst_concat
    (eb := fun q : GaussianInt × GaussianInt => encGaussianInt q.1 ++ encGaussianInt q.2)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma tRest : PolyTM encRawIntTri encRawIntEdge Prod.snd := by
  obtain ⟨m⟩ := splitEncGaussianInt.snd_concat
    (eb := fun q : GaussianInt × GaussianInt => encGaussianInt q.1 ++ encGaussianInt q.2)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma tpFst : PolyTM encRawTriPair (fun q : ℕ × ℕ => encNat q.1 ++ encNat q.2) Prod.fst := by
  obtain ⟨m⟩ := (splitEncNat.append splitEncNat).fst_concat
    (eb := fun q : ℕ × ℕ => encNat q.1 ++ encNat q.2)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma tpSnd : PolyTM encRawTriPair (fun q : ℕ × ℕ => encNat q.1 ++ encNat q.2) Prod.snd := by
  obtain ⟨m⟩ := (splitEncNat.append splitEncNat).snd_concat
    (eb := fun q : ℕ × ℕ => encNat q.1 ++ encNat q.2)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma nnFst : PolyTM (fun q : ℕ × ℕ => encNat q.1 ++ encNat q.2) encNat Prod.fst :=
  splitEncNat.fst_concat (eb := encNat)

lemma nnSnd : PolyTM (fun q : ℕ × ℕ => encNat q.1 ++ encNat q.2) encNat Prod.snd :=
  splitEncNat.snd_concat (eb := encNat)

lemma polyEdges : PolyTM encRawNormPoly (encList encRawIntEdge) Prod.fst := by
  obtain ⟨m⟩ := (splitEncList splitEncRawIntEdge).fst_concat (eb := encList encRawIntTri)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

lemma polyTris : PolyTM encRawNormPoly (encList encRawIntTri) Prod.snd := by
  obtain ⟨m⟩ := (splitEncList splitEncRawIntEdge).snd_concat (eb := encList encRawIntTri)
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun t => m.outputsFun t⟩⟩

/-! ## Lifted arithmetic over an arbitrary input encoding -/

section Lift

variable {α : Type} {ea : α → List Bool}

lemma iadd {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encInt (fun a => f a + g a) := PolyTM.comp₂ hf hg PolyTM.intAdd

lemma isub {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encInt (fun a => f a - g a) := PolyTM.comp₂ hf hg PolyTM.intSub

lemma imul {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encInt (fun a => f a * g a) := PolyTM.comp₂ hf hg PolyTM.intMul

lemma ineg {f : α → ℤ} (hf : PolyTM ea encInt f) :
    PolyTM ea encInt (fun a => -f a) := PolyTM.comp hf PolyTM.intNeg

lemma ile {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encBool (fun a => decide (f a ≤ g a)) := PolyTM.comp₂ hf hg PolyTM.intBle

lemma ilt {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encBool (fun a => decide (f a < g a)) := PolyTM.comp₂ hf hg PolyTM.intBlt

lemma ieq {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encBool (fun a => decide (f a = g a)) :=
  PolyTM.of_eq (fun a => by by_cases h : f a = g a <;> simp [h]) (PolyTM.comp₂ hf hg PolyTM.intBeq)

lemma iconst (c : ℤ) : PolyTM ea encInt (fun _ => c) := PolyTM.const ea encInt c

lemma nconst (c : ℕ) : PolyTM ea encNat (fun _ => c) := PolyTM.const ea encNat c

lemma nadd {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun a => f a + g a) := PolyTM.comp₂ hf hg PolyTM.natAdd

lemma nsub {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun a => f a - g a) := PolyTM.comp₂ hf hg PolyTM.natSub

lemma nmul {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun a => f a * g a) := PolyTM.comp₂ hf hg PolyTM.natMul

lemma nmod {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encNat (fun a => f a % g a) := PolyTM.comp₂ hf hg PolyTM.natMod

lemma nlt {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun a => decide (f a < g a)) := PolyTM.comp₂ hf hg PolyTM.natBlt

lemma nle {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun a => decide (f a ≤ g a)) := PolyTM.comp₂ hf hg PolyTM.natBle

lemma nbeq {f g : α → ℕ} (hf : PolyTM ea encNat f) (hg : PolyTM ea encNat g) :
    PolyTM ea encBool (fun a => f a == g a) := PolyTM.comp₂ hf hg PolyTM.natBeq

lemma bAnd {f g : α → Bool} (hf : PolyTM ea encBool f) (hg : PolyTM ea encBool g) :
    PolyTM ea encBool (fun a => f a && g a) := PolyTM.comp₂ hf hg PolyTM.band

lemma bOr {f g : α → Bool} (hf : PolyTM ea encBool f) (hg : PolyTM ea encBool g) :
    PolyTM ea encBool (fun a => f a || g a) := PolyTM.comp₂ hf hg PolyTM.bor

lemma bNot {f : α → Bool} (hf : PolyTM ea encBool f) :
    PolyTM ea encBool (fun a => !f a) := PolyTM.comp hf PolyTM.bnot

lemma re' {u : α → GaussianInt} (hu : PolyTM ea encGaussianInt u) :
    PolyTM ea encInt (fun a => (u a).re) := PolyTM.comp hu gRe

lemma im' {u : α → GaussianInt} (hu : PolyTM ea encGaussianInt u) :
    PolyTM ea encInt (fun a => (u a).im) := PolyTM.comp hu gIm

lemma mk' {f g : α → ℤ} (hf : PolyTM ea encInt f) (hg : PolyTM ea encInt g) :
    PolyTM ea encGaussianInt (fun a => GaussianInt.mk (f a) (g a)) := PolyTM.comp₂ hf hg gMk

lemma gsub {u v : α → GaussianInt} (hu : PolyTM ea encGaussianInt u)
    (hv : PolyTM ea encGaussianInt v) :
    PolyTM ea encGaussianInt (fun a => u a - v a) := PolyTM.comp₂ hu hv PolyTM.gIntSub

lemma getI {ws : α → List ℤ} {k : α → ℕ} (hws : PolyTM ea (encList encInt) ws)
    (hk : PolyTM ea encNat k) :
    PolyTM ea encInt (fun a => (ws a).getD (k a) 0) :=
  PolyTM.comp₂ hws hk (PolyTM.listGetD splitEncInt 0)

lemma wNat' {ws : α → List ℤ} {k : α → ℕ} (hws : PolyTM ea (encList encInt) ws)
    (hk : PolyTM ea encNat k) :
    PolyTM ea encNat (fun a => wNat (ws a) (k a)) :=
  PolyTM.comp (getI hws hk) PolyTM.intNatAbs

/-! ## The geometric primitives -/

lemma dot' {u : α → GaussianInt} {q : α → ℤ × ℤ} (hu : PolyTM ea encGaussianInt u)
    (hq : PolyTM ea (encProd encInt encInt) q) :
    PolyTM ea encInt (fun a => dotI (u a) (q a)) :=
  PolyTM.of_eq (fun _ => rfl)
    (iadd (imul (re' hu) (PolyTM.fst_of hq)) (imul (im' hu) (PolyTM.snd_of hq)))

lemma scale' {D : α → ℤ} {t : α → ℤ × ℤ} {p : α → GaussianInt} (hD : PolyTM ea encInt D)
    (ht : PolyTM ea (encProd encInt encInt) t) (hp : PolyTM ea encGaussianInt p) :
    PolyTM ea (encProd encInt encInt) (fun a => scalePt (D a) (t a) (p a)) :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.pair (iadd (imul hD (re' hp)) (PolyTM.fst_of ht))
      (iadd (imul hD (im' hp)) (PolyTM.snd_of ht)))

lemma perp' {u : α → GaussianInt} (hu : PolyTM ea encGaussianInt u) :
    PolyTM ea encGaussianInt (fun a => perpI (u a)) :=
  PolyTM.of_eq (fun _ => rfl) (mk' (ineg (im' hu)) (re' hu))

lemma nrm' {u : α → GaussianInt} (hu : PolyTM ea encGaussianInt u) :
    PolyTM ea encGaussianInt (fun a => nrmI (u a)) :=
  PolyTM.of_eq (fun _ => rfl) (mk' (im' hu) (ineg (re' hu)))

lemma antipar' {u v : α → GaussianInt} (hu : PolyTM ea encGaussianInt u)
    (hv : PolyTM ea encGaussianInt v) :
    PolyTM ea encBool (fun a => isAntiparallel (u a) (v a)) :=
  PolyTM.of_eq (fun a => by simp [isAntiparallel])
    (bAnd (ieq (isub (imul (re' hu) (im' hv)) (imul (im' hu) (re' hv))) (iconst 0))
      (ilt (iadd (imul (re' hu) (re' hv)) (imul (im' hu) (im' hv))) (iconst 0)))

lemma triV' {t : α → RawIntTri} {k : α → ℕ} (ht : PolyTM ea encRawIntTri t)
    (hk : PolyTM ea encNat k) :
    PolyTM ea encGaussianInt (fun a => triV (t a) (k a)) := by
  have h0 : PolyTM ea encGaussianInt (fun a => (t a).1) := PolyTM.comp ht tV0
  have h1 : PolyTM ea encGaussianInt (fun a => (t a).2.1) := PolyTM.comp (PolyTM.comp ht tRest) eFst
  have h2 : PolyTM ea encGaussianInt (fun a => (t a).2.2) := PolyTM.comp (PolyTM.comp ht tRest) eSnd
  refine PolyTM.of_eq (fun a => ?_)
    (PolyTM.ite (nbeq hk (nconst 0)) h0 (PolyTM.ite (nbeq hk (nconst 1)) h1 h2))
  unfold triV
  by_cases e0 : k a = 0
  · simp [e0]
  · by_cases e1 : k a = 1
    · simp [e1]
    · simp [e0, e1]

lemma contact' {D Z : α → ℤ} {eP eC : α → RawIntEdge} {Ti Tj : α → ℤ × ℤ}
    (hD : PolyTM ea encInt D) (hZ : PolyTM ea encInt Z)
    (heP : PolyTM ea encRawIntEdge eP) (hTi : PolyTM ea (encProd encInt encInt) Ti)
    (heC : PolyTM ea encRawIntEdge eC) (hTj : PolyTM ea (encProd encInt encInt) Tj) :
    PolyTM ea encBool (fun a => contactInt (D a) (Z a) (eP a) (Ti a) (eC a) (Tj a)) := by
  have hP1 := PolyTM.comp heP eFst
  have hP2 := PolyTM.comp heP eSnd
  have hC1 := PolyTM.comp heC eFst
  have hC2 := PolyTM.comp heC eSnd
  have hu : PolyTM ea encGaussianInt (fun a => (eP a).2 - (eP a).1) := gsub hP2 hP1
  have hv : PolyTM ea encGaussianInt (fun a => (eC a).2 - (eC a).1) := gsub hC2 hC1
  have hpu := perp' hu
  have sPi1 : PolyTM ea (encProd encInt encInt) (fun a => scalePt (D a) (Ti a) (eP a).1) :=
    scale' hD hTi hP1
  have sPi2 : PolyTM ea (encProd encInt encInt) (fun a => scalePt (D a) (Ti a) (eP a).2) :=
    scale' hD hTi hP2
  have sCj1 : PolyTM ea (encProd encInt encInt) (fun a => scalePt (D a) (Tj a) (eC a).1) :=
    scale' hD hTj hC1
  have sCj2 : PolyTM ea (encProd encInt encInt) (fun a => scalePt (D a) (Tj a) (eC a).2) :=
    scale' hD hTj hC2
  exact PolyTM.of_eq (fun _ => rfl)
    (bAnd (antipar' hu hv)
      (bAnd (ieq (dot' hpu sPi1) (dot' hpu sCj1))
        (bAnd (ile (iadd (dot' hu sPi1) hZ) (dot' hu sCj1))
          (ile (iadd (dot' hu sCj2) hZ) (dot' hu sPi2)))))

lemma sep' {D : α → ℤ} {t₁ t₂ : α → RawIntTri} {T₁ T₂ : α → ℤ × ℤ} {k : α → ℕ}
    (hD : PolyTM ea encInt D) (ht₁ : PolyTM ea encRawIntTri t₁)
    (hT₁ : PolyTM ea (encProd encInt encInt) T₁) (hk : PolyTM ea encNat k)
    (ht₂ : PolyTM ea encRawIntTri t₂) (hT₂ : PolyTM ea (encProd encInt encInt) T₂) :
    PolyTM ea encBool (fun a => sepInt (D a) (t₁ a) (T₁ a) (k a) (t₂ a) (T₂ a)) := by
  have hk1 : PolyTM ea encNat (fun a => (k a + 1) % 3) := nmod (nadd hk (nconst 1)) (nconst 3)
  have hn := nrm' (gsub (triV' ht₁ hk1) (triV' ht₁ hk))
  have hc := dot' hn (scale' hD hT₁ (triV' ht₁ hk))
  have hq : ∀ i : ℕ, PolyTM ea encInt
      (fun a => dotI (nrmI (triV (t₁ a) ((k a + 1) % 3) - triV (t₁ a) (k a)))
        (scalePt (D a) (T₂ a) (triV (t₂ a) i))) :=
    fun i => dot' hn (scale' hD hT₂ (triV' ht₂ (nconst i)))
  exact PolyTM.of_eq (fun _ => rfl)
    (bAnd (ile hc (hq 0)) (bAnd (ile hc (hq 1)) (ile hc (hq 2))))

lemma intTrans' {n : α → ℕ} {ws : α → List ℤ} {i : α → ℕ} (hn : PolyTM ea encNat n)
    (hws : PolyTM ea (encList encInt) ws) (hi : PolyTM ea encNat i) :
    PolyTM ea (encProd encInt encInt) (fun a => intTrans (wXs (n a) (ws a)) (i a)) := by
  have hb : PolyTM ea encNat (fun a => 4 * n a + 2 * (i a - 1)) :=
    nadd (nmul (nconst 4) hn) (nmul (nconst 2) (nsub hi (nconst 1)))
  have hx : PolyTM ea encInt (fun a => (ws a).getD (4 * n a + 2 * (i a - 1)) 0) := getI hws hb
  have hy : PolyTM ea encInt (fun a => (ws a).getD (4 * n a + (2 * (i a - 1) + 1)) 0) :=
    getI hws (nadd (nmul (nconst 4) hn) (nadd (nmul (nconst 2) (nsub hi (nconst 1))) (nconst 1)))
  refine PolyTM.of_eq (fun a => ?_)
    (PolyTM.ite (nbeq hi (nconst 0)) (PolyTM.pair (iconst 0) (iconst 0)) (PolyTM.pair hx hy))
  unfold intTrans wXs
  by_cases e : i a = 0
  · simp [e]
  · simp [e]

end Lift

/-! ## The two loop bodies -/

/-- Encoding of the pair `(polys, ws)` (raw pieces and certificate). -/
abbrev encPW : List RawNormPoly × List ℤ → List Bool :=
  encProd (encList encRawNormPoly) (encList encInt)

lemma checkJ :
    PolyTM (encProd encPW encNat) encBool (fun q => transCheckJ (q.1.1.length, q.1.1) q.1.2 q.2) := by
  have hpolys : PolyTM (encProd encPW encNat) (encList encRawNormPoly) (fun q => q.1.1) :=
    PolyTM.fst_of PolyTM.fst
  have hws : PolyTM (encProd encPW encNat) (encList encInt) (fun q => q.1.2) :=
    PolyTM.snd_of PolyTM.fst
  have hj : PolyTM (encProd encPW encNat) encNat (fun q => q.2) := PolyTM.snd
  have hn : PolyTM (encProd encPW encNat) encNat (fun q => q.1.1.length) :=
    PolyTM.comp hpolys (PolyTM.listLen splitEncRawNormPoly)
  have hi := wNat' hws hj
  have edsI : PolyTM (encProd encPW encNat) (encList encRawIntEdge)
      (fun q => (q.1.1.getD (wNat q.1.2 q.2) ([], [])).1) :=
    PolyTM.comp (PolyTM.comp₂ hpolys hi (PolyTM.listGetD splitEncRawNormPoly ([], []))) polyEdges
  have edsJ : PolyTM (encProd encPW encNat) (encList encRawIntEdge)
      (fun q => (q.1.1.getD q.2 ([], [])).1) :=
    PolyTM.comp (PolyTM.comp₂ hpolys hj (PolyTM.listGetD splitEncRawNormPoly ([], []))) polyEdges
  have hpe := wNat' hws (nadd (nmul (nconst 2) hn) hj)
  have hce := wNat' hws (nadd (nmul (nconst 3) hn) hj)
  have hdI := wNat' hws (nadd hn hi)
  have hdJ := wNat' hws (nadd hn hj)
  have hD := getI hws (nsub (nmul (nconst 6) hn) (nconst 1))
  have hZ := getI hws (nsub (nmul (nconst 6) hn) (nconst 2))
  have heP := PolyTM.comp₂ edsI hpe
    (PolyTM.listGetD splitEncRawIntEdge ((⟨0, 0⟩, ⟨0, 0⟩) : RawIntEdge))
  have heC := PolyTM.comp₂ edsJ hce
    (PolyTM.listGetD splitEncRawIntEdge ((⟨0, 0⟩, ⟨0, 0⟩) : RawIntEdge))
  have hlI := PolyTM.comp edsI (PolyTM.listLen splitEncRawIntEdge)
  have hlJ := PolyTM.comp edsJ (PolyTM.listLen splitEncRawIntEdge)
  exact PolyTM.of_eq (fun _ => rfl)
    (bAnd (nlt hi hn) (bAnd (nlt hdI hdJ) (bAnd (nlt hpe hlI) (bAnd (nlt hce hlJ)
      (contact' hD hZ heP (intTrans' hn hws hi) heC (intTrans' hn hws hj))))))

lemma checkPair :
    PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encBool
      (fun q => transCheckPair (q.1.1.1.length, q.1.1.1) q.1.1.2 q.1.2 q.2) := by
  have hpolys : PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat)
      (encList encRawNormPoly) (fun q => q.1.1.1) :=
    PolyTM.fst_of (PolyTM.fst_of PolyTM.fst)
  have hws : PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat)
      (encList encInt) (fun q => q.1.1.2) :=
    PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have htps : PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat)
      (encList encRawTriPair) (fun q => q.1.2) :=
    PolyTM.snd_of PolyTM.fst
  have hs : PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encNat
      (fun q => q.2) := PolyTM.snd
  have hn : PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encNat
      (fun q => q.1.1.1.length) :=
    PolyTM.comp hpolys (PolyTM.listLen splitEncRawNormPoly)
  have htp := PolyTM.comp₂ htps hs
    (PolyTM.listGetD splitEncRawTriPair (((0, 0), (0, 0)) : RawTriPair))
  have hi := PolyTM.comp (PolyTM.comp htp tpFst) nnFst
  have hti := PolyTM.comp (PolyTM.comp htp tpFst) nnSnd
  have hj := PolyTM.comp (PolyTM.comp htp tpSnd) nnFst
  have htj := PolyTM.comp (PolyTM.comp htp tpSnd) nnSnd
  have hΔ : ∀ {x y : (((List RawNormPoly × List ℤ) × List RawTriPair) × ℕ) → ℕ},
      PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encNat x →
      PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encNat y →
      PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encRawIntTri
        (fun q => (q.1.1.1.getD (x q) ([], [])).2.getD (y q)
          ((⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩)) : RawIntTri)) := fun hx hy =>
    PolyTM.comp₂
      (PolyTM.comp (PolyTM.comp₂ hpolys hx (PolyTM.listGetD splitEncRawNormPoly ([], []))) polyTris)
      hy (PolyTM.listGetD splitEncRawIntTri ((⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩)) : RawIntTri))
  have hΔi := hΔ hi hti
  have hΔj := hΔ hj htj
  have hv := wNat' hws (nadd (nmul (nconst 6) hn) hs)
  have hD := getI hws (nsub (nmul (nconst 6) hn) (nconst 1))
  have hTi := intTrans' hn hws hi
  have hTj := intTrans' hn hws hj
  have hk := nmod hv (nconst 3)
  refine PolyTM.of_eq (fun q => ?_)
    (PolyTM.ite (nle (nconst 3) hv) (sep' hD hΔj hTj hk hΔi hTi) (sep' hD hΔi hTi hk hΔj hTj))
  unfold transCheckPair
  simp only [decide_eq_true_eq]
  rfl

/-! ## The raw verifier -/

lemma all_eq_filter_isEmpty {β : Type} (l : List β) (g : β → Bool) :
    l.all g = (l.filter (fun x => !g x)).isEmpty := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : g a <;> simp [h, ih]

lemma checkMain :
    PolyTM encPW encBool (fun p => transCheckRaw (p.1.length, p.1) p.2) := by
  have hpolys : PolyTM encPW (encList encRawNormPoly) (fun p => p.1) := PolyTM.fst
  have hws : PolyTM encPW (encList encInt) (fun p => p.2) := PolyTM.snd
  have hn : PolyTM encPW encNat (fun p => p.1.length) :=
    PolyTM.comp hpolys (PolyTM.listLen splitEncRawNormPoly)
  have hn_le : ∀ p : List RawNormPoly × List ℤ, p.1.length ≤ (encPW p).length := fun p => by
    have h1 := encList_length_ge encRawNormPoly p.1
    have h2 := left_le_encProd_length (encList encRawNormPoly) (encList encInt) p
    show p.1.length ≤ (encProd (encList encRawNormPoly) (encList encInt) p).length
    omega
  have hrange : PolyTM encPW (encList encNat) (fun p => List.range p.1.length) :=
    PolyTM.listRange hn Polynomial.X (fun p => by simpa using hn_le p)
  -- the loop over the tree edges
  have hpredJ : PolyTM (encProd encPW encNat) encBool
      (fun q => !(q.2 == 0 || transCheckJ (q.1.1.length, q.1.1) q.1.2 q.2)) :=
    bNot (bOr (nbeq PolyTM.snd (nconst 0)) checkJ)
  have hfiltJ := PolyTM.comp (PolyTM.pair (PolyTM.id encPW) hrange)
    (PolyTM.listFilter splitEncNat
      (pred := fun p j => !(j == 0 || transCheckJ (p.1.length, p.1) p.2 j)) hpredJ)
  have hallJ := PolyTM.comp hfiltJ (PolyTM.listIsEmpty encNat)
  -- the loop over the triangle pairs
  have htps : PolyTM encPW (encList encRawTriPair)
      (fun p => rawTriPairs p.1 (List.range p.1.length)) := by
    have h := PolyTM.comp (PolyTM.pair hpolys hrange) rawTriPairs_polyTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hm : PolyTM encPW encNat (fun p => (rawTriPairs p.1 (List.range p.1.length)).length) :=
    PolyTM.comp htps (PolyTM.listLen splitEncRawTriPair)
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly htps
  have hmRange : PolyTM encPW (encList encNat)
      (fun p => List.range (rawTriPairs p.1 (List.range p.1.length)).length) :=
    PolyTM.listRange hm Q (fun p => by
      have h1 := encList_length_ge encRawTriPair (rawTriPairs p.1 (List.range p.1.length))
      have h2 := hQ p
      omega)
  have hpredP : PolyTM (encProd (encProd encPW (encList encRawTriPair)) encNat) encBool
      (fun q => !transCheckPair (q.1.1.1.length, q.1.1.1) q.1.1.2 q.1.2 q.2) :=
    bNot checkPair
  have henvP : PolyTM encPW (encProd (encProd encPW (encList encRawTriPair)) (encList encNat))
      (fun p => ((p, rawTriPairs p.1 (List.range p.1.length)),
        List.range (rawTriPairs p.1 (List.range p.1.length)).length)) :=
    PolyTM.pair (PolyTM.pair (PolyTM.id encPW) htps) hmRange
  have hfP := PolyTM.listFilter splitEncNat (ea := encProd encPW (encList encRawTriPair))
      (pred := fun p s => !transCheckPair (p.1.1.length, p.1.1) p.1.2 p.2 s) hpredP
  have hfiltP := PolyTM.comp henvP hfP
  have hallP := PolyTM.comp hfiltP (PolyTM.listIsEmpty encNat)
  -- the scalar conditions
  have hD := getI hws (nsub (nmul (nconst 6) hn) (nconst 1))
  have hZ := getI hws (nsub (nmul (nconst 6) hn) (nconst 2))
  have hw0 := wNat' hws hn
  have hbig := bAnd (ilt (iconst 0) hD) (bAnd (ilt (iconst 0) hZ) (bAnd (ile hZ hD)
      (bAnd (PolyTM.comp₂ hw0 (nconst 0) PolyTM.natBeq) (bAnd hallJ hallP))))
  refine PolyTM.of_eq (fun p => ?_) hbig
  have e : ∀ w : ℕ, (w == 0) = decide (w = 0) := fun w => by by_cases h : w = 0 <;> simp [h]
  simp only [transCheckRaw, all_eq_filter_isEmpty, Function.comp_apply, id, e]

end TransTM

open TransTM in
/-- The certificate parser reads integers in polynomial time. -/
lemma parseInts_polyTM : PolyTM _root_.id (encList encInt) parseInts := by
  have hf : PolyTM (encProd encUnit encBits) encInt (fun p => WeakRowNP.twosRev p.2) :=
    PolyTM.comp (PolyTM.comp PolyTM.snd
      (PolyTM.reindex (ea := encBits) (eb := encList encBool) (f := _root_.id)
        (fun bs => encBits_eq_encList bs)))
      WeakRowNP.twosRev_polyTM
  have hm := PolyTM.listMap (ea := encUnit) splitEncBits
    (f := fun _ bs => WeakRowNP.twosRev bs) hf
  have h := PolyTM.comp (PolyTM.pair (PolyTM.const _root_.id encUnit ()) parseChunks_polyTM) hm
  exact PolyTM.of_eq (fun _ => rfl) h

/-- The verifier of translation-only `CONN` is computed by a polynomial-time Turing machine. -/
theorem transVerify_polyTM :
    PolyTM (encProd encodeNormalizedConn _root_.id) encBool transVerify := by
  have hpolys : PolyTM encRawNormConn (encList encRawNormPoly) Prod.snd :=
    splitEncNat.snd_concat (eb := encList encRawNormPoly)
  have h := PolyTM.comp (PolyTM.prodMap hpolys parseInts_polyTM) TransTM.checkMain
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
  have hx := m.outputsFun (normConnToRaw x.1, x.2)
  have he : encProd encRawNormConn _root_.id (normConnToRaw x.1, x.2) =
      encProd encodeNormalizedConn _root_.id x := by
    simp only [encProd, encodeNormalizedConn_eq_raw]
  have hlen : (normConnToRaw x.1).2.length = (normConnToRaw x.1).1 := by
    simp [normConnToRaw]
  have hv : ((fun p : List RawNormPoly × List ℤ => transCheckRaw (p.1.length, p.1) p.2) ∘
      Prod.map Prod.snd parseInts) (normConnToRaw x.1, x.2) = transVerify x := by
    simp only [Function.comp_apply, Prod.map, transVerify]
    rw [hlen]
  rw [he, hv] at hx
  exact hx

end ConnLean

#print axioms ConnLean.transVerify_polyTM
