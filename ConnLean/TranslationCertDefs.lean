import ConnLean.Section6
import ConnLean.NPTMClosure
import ConnLean.TM2WeakRowNP
import ConnLean.TM2UpperParams

/-!
# A rational-point certificate for translation-only `CONN`

Definitions for the Turing-machine `NP` verifier of the translation-only problem.  A certificate
is a list of integers `ws` laid out as follows (`n` pieces):

* `ws[j]`, `ws[n+j]`, `ws[2n+j]`, `ws[3n+j]` (`j < n`) — parent, depth, parent-edge index and
  child-edge index of the contact tree (absolute values are used);
* `ws[4n+k]` (`k < 2n-1`) — numerators of the point `x ∈ ℚ^{2n-1}` (translations of pieces
  `1, …, n-1`, then the margin `ζ`);
* `ws[6n-1]` — the common denominator `D > 0`;
* `ws[6n+s]` — the side choice of the `s`-th triangle pair: `v ≥ 3` means that the second
  triangle owns the separating side, and the side index is `v % 3`.

The verifier checks the constraints of `mem_translationPolytope_iff` (with all rotations equal to
`1`) multiplied by `D`, which are integer (in)equalities.
-/

namespace ConnLean

/-- `D • p + t` for an integer translation numerator `t`. -/
def scalePt (D : ℤ) (t : ℤ × ℤ) (p : GaussianInt) : ℤ × ℤ := (D * p.re + t.1, D * p.im + t.2)

/-- Integer dot product. -/
def dotI (u : GaussianInt) (q : ℤ × ℤ) : ℤ := u.re * q.1 + u.im * q.2

/-- `i * u`. -/
def perpI (u : GaussianInt) : GaussianInt := ⟨-u.im, u.re⟩

/-- `-i * u`. -/
def nrmI (u : GaussianInt) : GaussianInt := ⟨u.im, -u.re⟩

/-- Vertex `k` of a raw triangle. -/
def triV (t : RawIntTri) (k : ℕ) : GaussianInt :=
  if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2

/-- Side `k` of the triangle `t₁` (translated by `T₁ / D`) separates it from `t₂` (translated by
`T₂ / D`); all quantities are multiplied by `D`. -/
def sepInt (D : ℤ) (t₁ : RawIntTri) (T₁ : ℤ × ℤ) (k : ℕ) (t₂ : RawIntTri) (T₂ : ℤ × ℤ) : Bool :=
  let nrm := nrmI (triV t₁ ((k + 1) % 3) - triV t₁ k)
  let c := dotI nrm (scalePt D T₁ (triV t₁ k))
  decide (c ≤ dotI nrm (scalePt D T₂ (triV t₂ 0))) &&
  (decide (c ≤ dotI nrm (scalePt D T₂ (triV t₂ 1))) &&
   decide (c ≤ dotI nrm (scalePt D T₂ (triV t₂ 2))))

/-- The parent edge `eP` (translated by `Ti / D`) and the child edge `eC` (translated by
`Tj / D`) are antiparallel, collinear, and overlap in a segment of length at least `Z / D` times
`|eP|`; all quantities are multiplied by `D`. -/
def contactInt (D Z : ℤ) (eP : RawIntEdge) (Ti : ℤ × ℤ) (eC : RawIntEdge) (Tj : ℤ × ℤ) : Bool :=
  let u := eP.2 - eP.1
  isAntiparallel u (eC.2 - eC.1) &&
  (decide (dotI (perpI u) (scalePt D Ti eP.1) = dotI (perpI u) (scalePt D Tj eC.1)) &&
  (decide (dotI u (scalePt D Ti eP.1) + Z ≤ dotI u (scalePt D Tj eC.1)) &&
   decide (dotI u (scalePt D Tj eC.2) + Z ≤ dotI u (scalePt D Ti eP.2))))

/-- Translation numerator of piece `i` read from the numerators `xs` of `x` (piece `0` is fixed). -/
def intTrans (xs : ℕ → ℤ) (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0, 0) else (xs (2 * (i - 1)), xs (2 * (i - 1) + 1))

/-- The integer form of the constraints of `mem_translationPolytope_iff` for the point with
numerators `xs` and common denominator `D`, all rotations being `1`. -/
def IntCond (inst : NormalizedConnInstance) (T : ContactTree inst) (sides : ChoiceOfSides inst)
    (xs : ℕ → ℤ) (D : ℤ) : Prop :=
  0 < D ∧ 0 < xs (2 * inst.n - 2) ∧ xs (2 * inst.n - 2) ≤ D ∧
  (∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
    contactInt D (xs (2 * inst.n - 2))
      (intEdgeToRaw (T.psiEdge j)) (intTrans xs (T.parent j).1)
      (intEdgeToRaw (T.chiEdge j)) (intTrans xs j.1) = true) ∧
  (∀ pIdx : Fin inst.triPairs.length,
    let tp := inst.triPairs.get pIdx
    let Δi := intTriToRaw' ((inst.pieces tp.i).triangles.get tp.ti)
    let Δj := intTriToRaw' ((inst.pieces tp.j).triangles.get tp.tj)
    if (sides pIdx).1 then
      sepInt D Δj (intTrans xs tp.j.1) (sides pIdx).2.1 Δi (intTrans xs tp.i.1) = true
    else
      sepInt D Δi (intTrans xs tp.i.1) (sides pIdx).2.1 Δj (intTrans xs tp.j.1) = true)

/-! ## The check on raw data -/

/-- Entry `k` of the certificate as a natural number. -/
def wNat (ws : List ℤ) (k : ℕ) : ℕ := (ws.getD k 0).natAbs

/-- Numerators of `x` in the certificate `ws` of an instance with `n` pieces. -/
def wXs (n : ℕ) (ws : List ℤ) (k : ℕ) : ℤ := ws.getD (4 * n + k) 0

/-- Check of the tree edge `parent j → j` (`j ≠ 0`). -/
def transCheckJ (r : RawNormConn) (ws : List ℤ) (j : ℕ) : Bool :=
  let n := r.1
  let i := wNat ws j
  let edsI := (r.2.getD i ([], [])).1
  let edsJ := (r.2.getD j ([], [])).1
  let pe := wNat ws (2 * n + j)
  let ce := wNat ws (3 * n + j)
  decide (i < n) && (decide (wNat ws (n + i) < wNat ws (n + j)) &&
  (decide (pe < edsI.length) && (decide (ce < edsJ.length) &&
  contactInt (ws.getD (6 * n - 1) 0) (ws.getD (6 * n - 2) 0)
    (edsI.getD pe (⟨0, 0⟩, ⟨0, 0⟩)) (intTrans (wXs n ws) i)
    (edsJ.getD ce (⟨0, 0⟩, ⟨0, 0⟩)) (intTrans (wXs n ws) j))))

/-- Check of the `s`-th triangle pair. -/
def transCheckPair (r : RawNormConn) (ws : List ℤ) (tps : List RawTriPair) (s : ℕ) : Bool :=
  let n := r.1
  let tp := tps.getD s ((0, 0), (0, 0))
  let Δi := (r.2.getD tp.1.1 ([], [])).2.getD tp.1.2 (⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩))
  let Δj := (r.2.getD tp.2.1 ([], [])).2.getD tp.2.2 (⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩))
  let v := wNat ws (6 * n + s)
  let D := ws.getD (6 * n - 1) 0
  if 3 ≤ v then
    sepInt D Δj (intTrans (wXs n ws) tp.2.1) (v % 3) Δi (intTrans (wXs n ws) tp.1.1)
  else
    sepInt D Δi (intTrans (wXs n ws) tp.1.1) (v % 3) Δj (intTrans (wXs n ws) tp.2.1)

/-- The verifier on raw data: `r` is a raw normalized instance and `ws` an integer certificate. -/
def transCheckRaw (r : RawNormConn) (ws : List ℤ) : Bool :=
  let n := r.1
  let D := ws.getD (6 * n - 1) 0
  let Z := ws.getD (6 * n - 2) 0
  let tps := rawTriPairs r.2 (List.range n)
  decide (0 < D) && (decide (0 < Z) && (decide (Z ≤ D) && (decide (wNat ws n = 0) &&
  ((List.range n).all (fun j => j == 0 || transCheckJ r ws j) &&
   (List.range tps.length).all (fun s => transCheckPair r ws tps s)))))

/-- Certificates are read from bit-strings chunk by chunk, each chunk being an integer in two's
complement with the most significant bit first. -/
def parseInts (w : List Bool) : List ℤ := (parseChunks w).map WeakRowNP.twosRev

/-- The verifier of translation-only `CONN` on normalized instances. -/
def transVerify (p : NormalizedConnInstance × List Bool) : Bool :=
  transCheckRaw (normConnToRaw p.1) (parseInts p.2)

end ConnLean
