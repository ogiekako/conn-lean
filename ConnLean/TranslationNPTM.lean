import ConnLean.Section6TM
import ConnLean.TM2Triangulate
import ConnLean.TM2TranslationCheck
import ConnLean.TranslationCertSound
import ConnLean.TranslationCertVertex
import ConnLean.TranslationCertEncode

/-!
# The translation-only problem is in `NP`, over polynomial-time Turing machines

`theorem_21_translations_in_np` of `ConnLean/Section6.lean` bounds only the size of the witness.
Here the verifier is a Mathlib `Turing.TM2ComputableInPolyTime` machine.

The witness lists a contact tree, a choice of separating sides, and a rational point of the
translation polytope (integer numerators with a common denominator).  The verifier
`transVerify` (`ConnLean/TranslationCertDefs.lean`) checks the defining inequalities of the
polytope, multiplied by the denominator, in integer arithmetic.

* `transVerify_polyTM` — the verifier runs in polynomial time.
* `transCheckRaw_sound` — an accepted witness yields a connected assembly by translations.
* `transAccepted_intCert`, `intCert_witness` — a vertex of the polytope gives a witness of
  polynomial length.
-/

namespace ConnLean

/-- The normalized translation-only problem is in `NP`. -/
theorem normConn_translations_in_np_tm :
    InNPTM encodeNormalizedConn ConnTranslationAccepted := by
  obtain ⟨Q, hQ⟩ := transAccepted_intCert
  obtain ⟨R, hR⟩ := intCert_witness
  refine ⟨{
    verify := transVerify
    polyTime := transVerify_polyTM
    bound := R.comp (Polynomial.X + Q)
    sound := fun x w h => transCheckRaw_sound x _ h
    complete := fun x hx => ?_ }⟩
  obtain ⟨T, sides, xs, D, hI, hd, hxs, hD⟩ := hQ x hx
  obtain ⟨w, hw, hv⟩ := hR x T sides xs D _ hI hd hxs hD
  refine ⟨w, ?_, hv⟩
  simpa [Polynomial.eval_comp] using hw

/-- Normalization is a polynomial-time Turing-machine reduction for the translation-only
problem. -/
noncomputable def conn_translation_normalize_tm :
    PolyTimeTMReduction encodeConn encodeNormalizedConn
      CONN.TranslationAccepted ConnTranslationAccepted where
  map := normalizeConn
  correct inst := (normalizeConn_translationAccepted_iff inst).symm
  polyTime := Classical.choice normalizeConn_polyTM

/-- **Theorem (translations only), Turing-machine form**: the translation-only connected
assembly problem is in `NP`. -/
theorem translations_in_np_tm : InNPTM encodeConn CONN.TranslationAccepted :=
  InNPTM.of_reduction conn_translation_normalize_tm normConn_translations_in_np_tm

end ConnLean

#print axioms ConnLean.translations_in_np_tm
