import ConnLean.TM2Main
import ConnLean.Section6Encoding

/-!
# `PlanarSqrtSum ≤ PosSLP` as a polynomial-time Turing-machine reduction

The reduction map is `signedSqrtSumToPosSLP ∘ planarSqrtSumToSignedSqrtSum`.  The SLP is produced by
`SLPBuilder`; here every builder block is described by a list of *relative* gates
`(tag, dx, dy) : ℕ × ℕ × ℕ` (a gate at index `i` reads the wires `i - dx` and `i - dy`), which makes
the blocks independent of their position, so the whole gate list is a `flatMap`.
-/

namespace ConnLean

/-! ## Relative gates -/

/-- The absolute gate at index `i` described by the relative gate `g = (tag, dx, dy)`. -/
def s2pAbs1 (i : ℕ) (g : ℕ × ℕ × ℕ) : RawSLPGate :=
  if g.1 = 0 then .zero
  else if g.1 = 1 then .one
  else if g.1 = 2 then .add (i - g.2.1) (i - g.2.2)
  else if g.1 = 3 then .sub (i - g.2.1) (i - g.2.2)
  else .mul (i - g.2.1) (i - g.2.2)

/-- The absolute gates of a relative block placed at indices `s, s + 1, …`. -/
def s2pAbs (s : ℕ) : List (ℕ × ℕ × ℕ) → List RawSLPGate
  | [] => []
  | g :: t => s2pAbs1 s g :: s2pAbs (s + 1) t

lemma s2pAbs_length (s : ℕ) (L : List (ℕ × ℕ × ℕ)) : (s2pAbs s L).length = L.length := by
  induction L generalizing s with
  | nil => rfl
  | cons g t ih => simp [s2pAbs, ih]

lemma s2pAbs_append (s : ℕ) (L1 L2 : List (ℕ × ℕ × ℕ)) :
    s2pAbs s (L1 ++ L2) = s2pAbs s L1 ++ s2pAbs (s + L1.length) L2 := by
  induction L1 generalizing s with
  | nil => simp [s2pAbs]
  | cons g t ih =>
    have h : s + 1 + t.length = s + (t.length + 1) := by omega
    simp only [List.cons_append, s2pAbs, ih, List.length_cons, h]

/-- `b'` is `b` followed by the relative block `L`. -/
def S2PExt (b b' : SLPBuilder) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  b'.gates.toList = b.gates.toList ++ s2pAbs b.gates.size L

lemma S2PExt.size {b b' : SLPBuilder} {L : List (ℕ × ℕ × ℕ)} (h : S2PExt b b' L) :
    b'.gates.size = b.gates.size + L.length := by
  have h' := congrArg List.length h
  simpa [s2pAbs_length] using h'

lemma S2PExt.trans {b b' b'' : SLPBuilder} {L1 L2 : List (ℕ × ℕ × ℕ)}
    (h1 : S2PExt b b' L1) (h2 : S2PExt b' b'' L2) : S2PExt b b'' (L1 ++ L2) := by
  have hs := h1.size
  unfold S2PExt at h1 h2 ⊢
  rw [h2, h1, s2pAbs_append, hs, List.append_assoc]

lemma s2pExt_push (b : SLPBuilder) (g : RawSLPGate) (hg : g.valid b.gates.size)
    (r : ℕ × ℕ × ℕ) (hr : s2pAbs1 b.gates.size r = g) :
    S2PExt b (b.push g hg).1 [r] := by
  simp [S2PExt, SLPBuilder.push, s2pAbs, hr]

lemma S2PExt.refl (b : SLPBuilder) : S2PExt b b [] := by simp [S2PExt, s2pAbs]

lemma s2p_pushZero (b : SLPBuilder) :
    S2PExt b (SLPBuilder.pushZero b).builder [(0, 0, 0)] ∧
      (SLPBuilder.pushZero b).wire + 1 = (SLPBuilder.pushZero b).builder.gates.size :=
  ⟨s2pExt_push b .zero trivial (0, 0, 0) (by simp [s2pAbs1]), by rw [slp_pushZero_size]; rfl⟩

lemma s2p_pushOne (b : SLPBuilder) :
    S2PExt b (SLPBuilder.pushOne b).builder [(1, 0, 0)] ∧
      (SLPBuilder.pushOne b).wire + 1 = (SLPBuilder.pushOne b).builder.gates.size :=
  ⟨s2pExt_push b .one trivial (1, 0, 0) (by simp [s2pAbs1]), by rw [slp_pushOne_size]; rfl⟩

lemma s2p_pushAdd (b : SLPBuilder) (i j dx dy : ℕ)
    (hx : i + dx = b.gates.size) (hy : j + dy = b.gates.size)
    (hdx : 0 < dx := by omega) (hdy : 0 < dy := by omega) :
    S2PExt b (SLPBuilder.pushAdd b i j (by omega) (by omega)).builder [(2, dx, dy)] ∧
      (SLPBuilder.pushAdd b i j (by omega) (by omega)).wire + 1 =
        (SLPBuilder.pushAdd b i j (by omega) (by omega)).builder.gates.size :=
  ⟨s2pExt_push b (.add i j) ⟨by omega, by omega⟩ (2, dx, dy) (by
    have h1 : b.gates.size - dx = i := by omega
    have h2 : b.gates.size - dy = j := by omega
    simp [s2pAbs1, h1, h2]), by rw [slp_pushAdd_size]; rfl⟩

lemma s2p_pushSub (b : SLPBuilder) (i j dx dy : ℕ)
    (hx : i + dx = b.gates.size) (hy : j + dy = b.gates.size)
    (hdx : 0 < dx := by omega) (hdy : 0 < dy := by omega) :
    S2PExt b (SLPBuilder.pushSub b i j (by omega) (by omega)).builder [(3, dx, dy)] ∧
      (SLPBuilder.pushSub b i j (by omega) (by omega)).wire + 1 =
        (SLPBuilder.pushSub b i j (by omega) (by omega)).builder.gates.size :=
  ⟨s2pExt_push b (.sub i j) ⟨by omega, by omega⟩ (3, dx, dy) (by
    have h1 : b.gates.size - dx = i := by omega
    have h2 : b.gates.size - dy = j := by omega
    simp [s2pAbs1, h1, h2]), by rw [slp_pushSub_size]; rfl⟩

lemma s2p_pushMul (b : SLPBuilder) (i j dx dy : ℕ)
    (hx : i + dx = b.gates.size) (hy : j + dy = b.gates.size)
    (hdx : 0 < dx := by omega) (hdy : 0 < dy := by omega) :
    S2PExt b (SLPBuilder.pushMul b i j (by omega) (by omega)).builder [(4, dx, dy)] ∧
      (SLPBuilder.pushMul b i j (by omega) (by omega)).wire + 1 =
        (SLPBuilder.pushMul b i j (by omega) (by omega)).builder.gates.size :=
  ⟨s2pExt_push b (.mul i j) ⟨by omega, by omega⟩ (4, dx, dy) (by
    have h1 : b.gates.size - dx = i := by omega
    have h2 : b.gates.size - dy = j := by omega
    simp [s2pAbs1, h1, h2]), by rw [slp_pushMul_size]; rfl⟩

/-! ## The blocks of the construction -/

/-- Relative block of `buildNat`. -/
def s2pNatRel : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | 1 => [(1, 0, 0)]
  | m + 2 => s2pNatRel ((m + 2) / 2) ++
      (if (m + 2) % 2 = 0 then [(2, 1, 1)] else [(2, 1, 1), (1, 0, 0), (2, 2, 1)])
termination_by m => m

lemma s2p_buildNat (b : SLPBuilder) : ∀ m : ℕ,
    S2PExt b (SLPBuilder.buildNat b m).builder (s2pNatRel m) ∧
      (SLPBuilder.buildNat b m).wire + 1 = (SLPBuilder.buildNat b m).builder.gates.size
  | 0 => by
    rw [s2pNatRel]; simp only [SLPBuilder.buildNat]
    exact s2p_pushZero b
  | 1 => by
    rw [s2pNatRel]; simp only [SLPBuilder.buildNat]
    exact s2p_pushOne b
  | m + 2 => by
    obtain ⟨ihE, ihW⟩ := s2p_buildNat b ((m + 2) / 2)
    rw [s2pNatRel]
    unfold SLPBuilder.buildNat
    dsimp only
    let rH := SLPBuilder.buildNat b ((m + 2) / 2)
    have h1 := s2p_pushAdd rH.builder rH.wire rH.wire 1 1 ihW ihW
    split_ifs with hpar
    · exact ⟨ihE.trans h1.1, h1.2⟩
    · have h2 := s2p_pushOne (SLPBuilder.pushAdd rH.builder rH.wire rH.wire rH.hw rH.hw).builder
      have hx : (SLPBuilder.pushAdd rH.builder rH.wire rH.wire rH.hw rH.hw).wire + 2 =
          (SLPBuilder.pushOne
            (SLPBuilder.pushAdd rH.builder rH.wire rH.wire rH.hw rH.hw).builder).builder.gates.size := by
        rw [slp_pushOne_size, slp_pushAdd_size]; rfl
      have h3 := s2p_pushAdd _ _ _ 2 1 hx h2.2
      exact ⟨ihE.trans ((h1.1.trans h2.1).trans h3.1), h3.2⟩
termination_by m => m

/-- Relative block of `buildPow2`. -/
def s2pPow2Rel (k : ℕ) : List (ℕ × ℕ × ℕ) := (1, 0, 0) :: (List.range k).map (fun _ => (2, 1, 1))

lemma s2pPow2Rel_succ (k : ℕ) : s2pPow2Rel (k + 1) = s2pPow2Rel k ++ [(2, 1, 1)] := by
  simp [s2pPow2Rel, List.range_succ]

lemma s2p_buildPow2 (b : SLPBuilder) (k : ℕ) :
    S2PExt b (SLPBuilder.buildPow2 b k).builder (s2pPow2Rel k) ∧
      (SLPBuilder.buildPow2 b k).wire + 1 = (SLPBuilder.buildPow2 b k).builder.gates.size := by
  induction k with
  | zero =>
    simp only [SLPBuilder.buildPow2]
    exact s2p_pushOne b
  | succ k ih =>
    have h1 := s2p_pushAdd (SLPBuilder.buildPow2 b k).builder _ _ 1 1 ih.2 ih.2
    rw [s2pPow2Rel_succ]
    simp only [SLPBuilder.buildPow2]
    exact ⟨ih.1.trans h1.1, h1.2⟩

lemma s2p_buildIterSq (b : SLPBuilder) (w : ℕ) (hwb : w + 1 = b.gates.size) (n : ℕ) :
    S2PExt b (SLPBuilder.buildIterSq b w (by omega) n).builder
        ((List.range n).map (fun _ => (4, 1, 1))) ∧
      (SLPBuilder.buildIterSq b w (by omega) n).wire + 1 =
        (SLPBuilder.buildIterSq b w (by omega) n).builder.gates.size := by
  induction n with
  | zero =>
    simp only [SLPBuilder.buildIterSq]
    exact ⟨by simp [S2PExt, s2pAbs], hwb⟩
  | succ n ih =>
    have h1 := s2p_pushMul (SLPBuilder.buildIterSq b w (by omega) n).builder _ _ 1 1 ih.2 ih.2
    rw [List.range_succ, List.map_append]
    simp only [SLPBuilder.buildIterSq]
    exact ⟨ih.1.trans h1.1, h1.2⟩

/-- Relative block of one `newtonStep`; `L` is the length of the preceding `buildNat` block and
`t` the index of the step. -/
def s2pStepRel (L t : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(4, L + (if t = 0 then 2 else 3), L + (if t = 0 then 2 else 3)), (4, L + 2, L + 2), (4, 3, 1),
    (2, 3, 1), (4, L + (if t = 0 then 2 else 3) + 4, L + 5), (2, 1, 1)]

lemma s2p_newtonStep (b : SLPBuilder) (wD wN wQ L c : ℕ) (hD : wD + 1 = b.gates.size)
    (hN : wN + (L + c) = b.gates.size) (hQ : wQ + (L + 1) = b.gates.size) (hc : 0 < c) :
    S2PExt b (SLPBuilder.newtonStep b wD wN wQ (by omega) (by omega) (by omega)).builder
        [(4, L + c, L + c), (4, L + 2, L + 2), (4, 3, 1), (2, 3, 1), (4, L + c + 4, L + 5),
          (2, 1, 1)] ∧
      (SLPBuilder.newtonStep b wD wN wQ (by omega) (by omega) (by omega)).wN + 3 =
        (SLPBuilder.newtonStep b wD wN wQ (by omega) (by omega) (by omega)).builder.gates.size ∧
      (SLPBuilder.newtonStep b wD wN wQ (by omega) (by omega) (by omega)).wQ + 1 =
        (SLPBuilder.newtonStep b wD wN wQ (by omega) (by omega) (by omega)).builder.gates.size := by
  have e1 : b.gates.size - (L + c) = wN := by omega
  have e2 : b.gates.size + 1 - (L + 2) = wQ := by omega
  have e3 : b.gates.size + 1 + 1 - 3 = wD := by omega
  have e5 : b.gates.size + 1 + 1 + 1 + 1 - (L + c + 4) = wN := by omega
  have e6 : b.gates.size + 1 + 1 + 1 + 1 - (L + 5) = wQ := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [S2PExt, SLPBuilder.newtonStep, SLPBuilder.pushMul, SLPBuilder.pushAdd, SLPBuilder.push,
      s2pAbs, s2pAbs1, e1, e2, e3, e5, e6]
  · simp [SLPBuilder.newtonStep, SLPBuilder.pushMul, SLPBuilder.pushAdd, SLPBuilder.push]
  · simp [SLPBuilder.newtonStep, SLPBuilder.pushMul, SLPBuilder.pushAdd, SLPBuilder.push]

/-- Relative block of `buildNewton`. -/
def s2pNewtonRel (D bExp steps : ℕ) : List (ℕ × ℕ × ℕ) :=
  s2pPow2Rel bExp ++ [(1, 0, 0)] ++
    (List.range steps).flatMap (fun t => s2pNatRel D ++ s2pStepRel (s2pNatRel D).length t)

lemma s2p_buildNewton (b : SLPBuilder) (D bExp steps : ℕ) :
    S2PExt b (SLPBuilder.buildNewton b D bExp steps).builder (s2pNewtonRel D bExp steps) ∧
      (SLPBuilder.buildNewton b D bExp steps).wN + (if steps = 0 then 2 else 3) =
        (SLPBuilder.buildNewton b D bExp steps).builder.gates.size ∧
      (SLPBuilder.buildNewton b D bExp steps).wQ + 1 =
        (SLPBuilder.buildNewton b D bExp steps).builder.gates.size := by
  induction steps with
  | zero =>
    have h1 := s2p_buildPow2 b bExp
    have h2 := s2p_pushOne (SLPBuilder.buildPow2 b bExp).builder
    simp only [SLPBuilder.buildNewton, s2pNewtonRel, List.range_zero, List.flatMap_nil,
      List.append_nil, ↓reduceIte]
    refine ⟨h1.1.trans h2.1, ?_, h2.2⟩
    rw [slp_pushOne_size]
    exact congrArg (· + 1) h1.2
  | succ n ih =>
    obtain ⟨ihE, ihN, ihQ⟩ := ih
    have hD := s2p_buildNat (SLPBuilder.buildNewton b D bExp n).builder D
    have hsz := hD.1.size
    have hc : 0 < (if n = 0 then 2 else 3) := by split_ifs <;> omega
    have hS := s2p_newtonStep (SLPBuilder.buildNat (SLPBuilder.buildNewton b D bExp n).builder D).builder
      (SLPBuilder.buildNat (SLPBuilder.buildNewton b D bExp n).builder D).wire
      (SLPBuilder.buildNewton b D bExp n).wN (SLPBuilder.buildNewton b D bExp n).wQ
      (s2pNatRel D).length (if n = 0 then 2 else 3) hD.2 (by omega) (by omega) hc
    simp only [SLPBuilder.buildNewton]
    refine ⟨?_, ?_, hS.2.2⟩
    · rw [s2pNewtonRel, List.range_succ, List.flatMap_append, ← List.append_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ihE.trans (hD.1.trans hS.1)
    · rw [if_neg (Nat.succ_ne_zero n)]
      exact hS.2.1

/-- Relative block of `combineRat`; `T` is the length of the preceding `buildNewton` block. -/
def s2pCombRel (T : ℕ) (sgn : Bool) : List (ℕ × ℕ × ℕ) :=
  [(4, T + 2, 1), (4, 4, T + 2), ((if sgn then 2 else 3), 2, 1), (4, T + 4, 4)]

lemma s2p_combineRat (b : SLPBuilder) (wN₁ wQ₁ wN₂ wQ₂ T : ℕ) (sgn : Bool)
    (h1 : wN₁ + (T + 2) = b.gates.size) (h2 : wQ₁ + (T + 1) = b.gates.size)
    (h3 : wN₂ + 3 = b.gates.size) (h4 : wQ₂ + 1 = b.gates.size) :
    S2PExt b (SLPBuilder.combineRat b wN₁ wQ₁ wN₂ wQ₂ (by omega) (by omega) (by omega) (by omega)
        sgn).builder (s2pCombRel T sgn) ∧
      (SLPBuilder.combineRat b wN₁ wQ₁ wN₂ wQ₂ (by omega) (by omega) (by omega) (by omega) sgn).wN + 2 =
        (SLPBuilder.combineRat b wN₁ wQ₁ wN₂ wQ₂ (by omega) (by omega) (by omega) (by omega)
          sgn).builder.gates.size ∧
      (SLPBuilder.combineRat b wN₁ wQ₁ wN₂ wQ₂ (by omega) (by omega) (by omega) (by omega) sgn).wQ + 1 =
        (SLPBuilder.combineRat b wN₁ wQ₁ wN₂ wQ₂ (by omega) (by omega) (by omega) (by omega)
          sgn).builder.gates.size := by
  have e1 : b.gates.size - (T + 2) = wN₁ := by omega
  have e2 : b.gates.size - 1 = wQ₂ := by omega
  have e3 : b.gates.size + 1 - 4 = wN₂ := by omega
  have e4 : b.gates.size + 1 - (T + 2) = wQ₁ := by omega
  have e5 : b.gates.size + 1 + 1 + 1 - (T + 4) = wQ₁ := by omega
  have e6 : b.gates.size + 1 + 1 + 1 - 4 = wQ₂ := by omega
  refine ⟨?_, ?_, ?_⟩
  · cases sgn <;>
      simp [S2PExt, SLPBuilder.combineRat, SLPBuilder.pushMul, SLPBuilder.pushAdd,
        SLPBuilder.pushSub, SLPBuilder.push, s2pCombRel, s2pAbs, s2pAbs1, e1, e2, e3, e4, e5, e6]
  · cases sgn <;>
      simp [SLPBuilder.combineRat, SLPBuilder.pushMul, SLPBuilder.pushAdd, SLPBuilder.pushSub,
        SLPBuilder.push]
  · cases sgn <;>
      simp [SLPBuilder.combineRat, SLPBuilder.pushMul, SLPBuilder.pushAdd, SLPBuilder.pushSub,
        SLPBuilder.push]

/-- Relative block of one term of the sum: `buildNewton` followed by `combineRat`. -/
def s2pTermRel (bExp steps : ℕ) (t : ℕ × Bool) : List (ℕ × ℕ × ℕ) :=
  s2pNewtonRel t.1 bExp steps ++ s2pCombRel (s2pNewtonRel t.1 bExp steps).length t.2

lemma s2p_take_ofFn_succ {α : Type} {n : ℕ} (f : Fin n → α) (k : ℕ) (hk : k < n) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn]
  simp [hk]

lemma s2p_buildNewtonSum (b : SLPBuilder) (inst : SignedSqrtSumInstance) (bExp steps : ℕ)
    (hs : 0 < steps) : ∀ (k : ℕ) (hk : k ≤ inst.n),
    S2PExt b (SLPBuilder.buildNewtonSum b inst bExp steps k hk).builder
        ([(0, 0, 0), (1, 0, 0)] ++
          ((List.ofFn (fun i => (inst.D i, inst.sign i))).take k).flatMap (s2pTermRel bExp steps)) ∧
      (SLPBuilder.buildNewtonSum b inst bExp steps k hk).wN + 2 =
        (SLPBuilder.buildNewtonSum b inst bExp steps k hk).builder.gates.size ∧
      (SLPBuilder.buildNewtonSum b inst bExp steps k hk).wQ + 1 =
        (SLPBuilder.buildNewtonSum b inst bExp steps k hk).builder.gates.size
  | 0, _ => by
    have h0 := s2p_pushZero b
    have h1 := s2p_pushOne (SLPBuilder.pushZero b).builder
    simp only [SLPBuilder.buildNewtonSum, List.take_zero, List.flatMap_nil, List.append_nil]
    refine ⟨h0.1.trans h1.1, ?_, h1.2⟩
    rw [slp_pushOne_size]
    exact congrArg (· + 1) h0.2
  | k + 1, hk => by
    obtain ⟨ihE, ihN, ihQ⟩ := s2p_buildNewtonSum b inst bExp steps hs k (Nat.le_of_succ_le hk)
    have hT := s2p_buildNewton
      (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).builder
      (inst.D ⟨k, hk⟩) bExp steps
    have hsz := hT.1.size
    have hTN := hT.2.1
    rw [if_neg (by omega)] at hTN
    have hC := s2p_combineRat
      (SLPBuilder.buildNewton
        (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).builder
        (inst.D ⟨k, hk⟩) bExp steps).builder
      (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).wN
      (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).wQ
      (SLPBuilder.buildNewton
        (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).builder
        (inst.D ⟨k, hk⟩) bExp steps).wN
      (SLPBuilder.buildNewton
        (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).builder
        (inst.D ⟨k, hk⟩) bExp steps).wQ
      (s2pNewtonRel (inst.D ⟨k, hk⟩) bExp steps).length (inst.sign ⟨k, hk⟩)
      (by omega) (by omega) hTN hT.2.2
    rw [s2p_take_ofFn_succ _ k hk, List.flatMap_append, ← List.append_assoc]
    simp only [SLPBuilder.buildNewtonSum, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      s2pTermRel]
    exact ⟨ihE.trans (hT.1.trans hC.1), hC.2.1, hC.2.2⟩

/-! ## The whole gate list -/

lemma S2PExt.cast {b b' : SLPBuilder} {L L' : List (ℕ × ℕ × ℕ)} (h : S2PExt b b' L)
    (e : L' = L) : S2PExt b b' L' := e ▸ h

lemma s2pPow2Rel_length (k : ℕ) : (s2pPow2Rel k).length = k + 1 := by simp [s2pPow2Rel]

/-- The exponent bound, mirroring `bitBound`. -/
def s2pBExp (T : List (ℕ × Bool)) : ℕ := max 1 (T.foldl (fun acc t => max acc (Nat.clog 2 t.1)) 0)

/-- The precision parameter `K`. -/
def s2pK (T : List (ℕ × Bool)) : ℕ := s2pBExp T + Nat.clog 2 (T.length + 1) + 2

/-- The number of Newton steps. -/
def s2pSteps (T : List (ℕ × Bool)) : ℕ := s2pBExp T + (T.length + Nat.clog 2 (s2pK T + 1) + 3)

/-- The relative gate list of `signedSqrtSumToPosSLP`, as a function of the list of `(D, sign)`. -/
def s2pRelAll (T : List (ℕ × Bool)) : List (ℕ × ℕ × ℕ) :=
  if T.length = 0 then [(1, 0, 0)]
  else
    [(0, 0, 0), (1, 0, 0)] ++ T.flatMap (s2pTermRel (s2pBExp T) (s2pSteps T)) ++ s2pPow2Rel (s2pK T) ++
      (List.range T.length).map (fun _ => (4, 1, 1)) ++
      [(2, 1, 1), (4, 1, s2pK T + T.length + 4), (2, 1, s2pK T + T.length + 4)]

/-- Bit encoding of a raw gate (the same bits as `encSLPGate`). -/
def s2pEncRaw : RawSLPGate → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .add i j => true :: false :: false :: (encNat i ++ encNat j)
  | .sub i j => true :: false :: true :: (encNat i ++ encNat j)
  | .mul i j => true :: true :: (encNat i ++ encNat j)

lemma s2p_encSLPGate_toGate (k : ℕ) (g : RawSLPGate) (hv : g.valid k) :
    encSLPGate (SLPBuilder.toGate k g hv) = s2pEncRaw g := by
  cases g <;> rfl

lemma s2p_encodeSLP_toSLP (b : SLPBuilder) (out : ℕ) (hout : out < b.gates.size) :
    encodeSLP (b.toSLP out hout) = encList s2pEncRaw b.gates.toList ++ encNat out := by
  have h1 : encList (fun k : Fin b.gates.size =>
        encSLPGate (SLPBuilder.toGate k.1 (b.gates[k.1]'k.2) (b.hvalid k.1 k.2)))
        (List.finRange b.gates.size) =
      encList s2pEncRaw ((List.finRange b.gates.size).map (fun k : Fin b.gates.size => b.gates[k.1]'k.2)) :=
    encList_map_eq _ _ _ (fun k => s2p_encSLPGate_toGate _ _ _) _
  have h2 : (List.finRange b.gates.size).map (fun k : Fin b.gates.size => b.gates[k.1]'k.2) =
      b.gates.toList := by
    apply List.ext_getElem <;> simp
  rw [h2] at h1
  unfold encodeSLP
  exact congrArg (· ++ encNat out) h1

lemma s2p_encode_of_ext (b : SLPBuilder) (out : ℕ) (hout : out < b.gates.size)
    (L : List (ℕ × ℕ × ℕ)) (hE : S2PExt SLPBuilder.empty b L) (hw : out + 1 = b.gates.size) :
    encodeSLP (b.toSLP out hout) = encList s2pEncRaw (s2pAbs 0 L) ++ encNat (L.length - 1) := by
  have hsz := hE.size
  have h0 : SLPBuilder.empty.gates.size = 0 := rfl
  have hE' : b.gates.toList = s2pAbs 0 L := by
    have := hE
    unfold S2PExt at this
    rw [this, h0]
    simp [SLPBuilder.empty]
  rw [s2p_encodeSLP_toSLP, hE']
  congr 2
  omega

/-- The sum part of `signedSqrtSumToPosSLP`. -/
noncomputable def s2pSum (S : SignedSqrtSumInstance) : SLPBuilder.PairRes SLPBuilder.empty :=
  SLPBuilder.buildNewtonSum SLPBuilder.empty S (bitBound S)
    (bitBound S + (S.n + Nat.clog 2 (bitBound S + Nat.clog 2 (S.n + 1) + 2 + 1) + 3)) S.n le_rfl

lemma s2p_sum (S : SignedSqrtSumInstance) :
    S2PExt SLPBuilder.empty (s2pSum S).builder
        ([(0, 0, 0), (1, 0, 0)] ++ (List.ofFn (fun i => (S.D i, S.sign i))).flatMap
          (s2pTermRel (bitBound S)
            (bitBound S + (S.n + Nat.clog 2 (bitBound S + Nat.clog 2 (S.n + 1) + 2 + 1) + 3)))) ∧
      (s2pSum S).wN + 2 = (s2pSum S).builder.gates.size ∧
      (s2pSum S).wQ + 1 = (s2pSum S).builder.gates.size := by
  have h := s2p_buildNewtonSum SLPBuilder.empty S (bitBound S)
    (bitBound S + (S.n + Nat.clog 2 (bitBound S + Nat.clog 2 (S.n + 1) + 2 + 1) + 3)) (by omega)
    S.n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h

lemma s2p_encode_signed (S : SignedSqrtSumInstance) :
    encodeSLP (signedSqrtSumToPosSLP S) =
      encList s2pEncRaw (s2pAbs 0 (s2pRelAll (List.ofFn (fun i => (S.D i, S.sign i))))) ++
        encNat ((s2pRelAll (List.ofFn (fun i => (S.D i, S.sign i)))).length - 1) := by
  have hlen : (List.ofFn (fun i => (S.D i, S.sign i))).length = S.n := List.length_ofFn
  have hb : s2pBExp (List.ofFn (fun i => (S.D i, S.sign i))) = bitBound S := by
    simp [s2pBExp, bitBound, List.ofFn_eq_map, List.foldl_map]
  unfold signedSqrtSumToPosSLP
  split_ifs with hn
  · rw [s2pRelAll, if_pos (by rw [hlen]; exact hn)]
    exact s2p_encode_of_ext _ _ _ _ (s2p_pushOne SLPBuilder.empty).1 (s2p_pushOne SLPBuilder.empty).2
  · rw [s2pRelAll, if_neg (by rw [hlen]; exact hn)]
    simp only [s2pSteps, s2pK, hlen, hb]
    obtain ⟨hSE, hSN, hSQ⟩ := s2p_sum S
    have h2K := s2p_buildPow2 (s2pSum S).builder (bitBound S + Nat.clog 2 (S.n + 1) + 2)
    have hR := s2p_buildIterSq _ _ h2K.2 S.n
    have h2R := s2p_pushAdd _ _ _ 1 1 hR.2 hR.2
    have a1 := h2K.1.size
    have a2 := hR.1.size
    have a3 := h2R.1.size
    simp only [List.length_map, List.length_range, List.length_cons, List.length_nil,
      s2pPow2Rel_length] at a1 a2 a3
    have hProd := s2p_pushMul _ _ (s2pSum S).wN 1 (bitBound S + Nat.clog 2 (S.n + 1) + 2 + S.n + 4)
      h2R.2 (by omega)
    have a4 := hProd.1.size
    simp only [List.length_cons, List.length_nil] at a4
    have hOut := s2p_pushAdd _ _ (s2pSum S).wQ 1 (bitBound S + Nat.clog 2 (S.n + 1) + 2 + S.n + 4)
      hProd.2 (by omega)
    refine s2p_encode_of_ext _ _ _ _ (S2PExt.cast
      (((hSE.trans h2K.1).trans hR.1).trans (h2R.1.trans (hProd.1.trans hOut.1))) ?_) hOut.2
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## Part 2: the Turing machines -/

lemma s2p_toRaw {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : PolyTM ea eb f) : PolyTM ea _root_.id (fun a => eb (f a)) := by
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun a => by simpa using m.outputsFun a⟩⟩

lemma s2p_ofRaw {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : PolyTM ea _root_.id (fun a => eb (f a))) : PolyTM ea eb f := by
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun a => by simpa using m.outputsFun a⟩⟩

/-- Encoding of relative gates. -/
abbrev s2pEG : ℕ × ℕ × ℕ → List Bool := encProd encNat (encProd encNat encNat)

lemma s2pSplitG : HasPolySplitter s2pEG := HasPolySplitter.prod (HasPolySplitter.prod splitEncNat)

lemma s2pAbs_zipIdx (s : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    s2pAbs s L = (L.zipIdx s).map (fun p => s2pAbs1 p.2 p.1) := by
  induction L generalizing s with
  | nil => rfl
  | cons g t ih => simp [s2pAbs, List.zipIdx_cons, ih]

lemma s2p_encRaw_polyTM :
    PolyTM (encCat s2pEG encNat) s2pEncRaw (fun p => s2pAbs1 p.2 p.1) := by
  let e := encCat s2pEG encNat
  have hg : PolyTM e s2pEG Prod.fst := PolyTM.fst_cat s2pSplitG
  have hi : PolyTM e encNat Prod.snd := PolyTM.snd_cat s2pSplitG
  have htag : PolyTM e encNat (fun p => p.1.1) := PolyTM.fst_of hg
  have hdx : PolyTM e encNat (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of hg)
  have hdy : PolyTM e encNat (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of hg)
  have hA : PolyTM e encNat (fun p => p.2 - p.1.2.1) := PolyTM.comp₂ hi hdx PolyTM.natSub
  have hB : PolyTM e encNat (fun p => p.2 - p.1.2.2) := PolyTM.comp₂ hi hdy PolyTM.natSub
  have hAB : PolyTM e _root_.id (fun p => encNat (p.2 - p.1.2.1) ++ encNat (p.2 - p.1.2.2)) :=
    PolyTM.append_bits (s2p_toRaw hA) (s2p_toRaw hB)
  have hc : ∀ k : ℕ, PolyTM e encBool (fun p => p.1.1 == k) := fun k =>
    PolyTM.comp₂ htag (PolyTM.const e encNat k) PolyTM.natBeq
  have h := PolyTM.ite (hc 0) (PolyTM.const e _root_.id [false, false])
    (PolyTM.ite (hc 1) (PolyTM.const e _root_.id [false, true])
      (PolyTM.ite (hc 2) (PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits false hAB)))
        (PolyTM.ite (hc 3)
          (PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true hAB)))
          (PolyTM.cons_bits true (PolyTM.cons_bits true hAB)))))
  refine s2p_ofRaw (PolyTM.of_eq (fun p => ?_) h)
  simp only [beq_iff_eq, s2pAbs1]
  split_ifs <;> rfl

/-- The final pass: from the relative gate list to the bit string of the SLP. -/
lemma s2p_final_polyTM :
    PolyTM (encList s2pEG) _root_.id
      (fun L => encList s2pEncRaw (s2pAbs 0 L) ++ encNat (L.length - 1)) := by
  have h1 : PolyTM (encList s2pEG) (encList s2pEncRaw) (fun L => s2pAbs 0 L) :=
    PolyTM.of_eq (fun L => (s2pAbs_zipIdx 0 L).symm)
      (PolyTM.comp' (PolyTM.listZipIdx s2pSplitG)
        (PolyTM.listMap0 (HasPolySplitter.append s2pSplitG splitEncNat) s2p_encRaw_polyTM))
  have h2 : PolyTM (encList s2pEG) encNat (fun L => L.length - 1) :=
    PolyTM.comp' (PolyTM.listLen s2pSplitG) PolyTM.natPred
  exact PolyTM.append_bits (s2p_toRaw h1) (s2p_toRaw h2)

/-! ### Building blocks for gate lists -/

/-- Encoding of relative gate lists. -/
abbrev s2pEL : List (ℕ × ℕ × ℕ) → List Bool := encList s2pEG

lemma s2p_g {α : Type} {e : α → List Bool} {f1 f2 f3 : α → ℕ}
    (h1 : PolyTM e encNat f1) (h2 : PolyTM e encNat f2) (h3 : PolyTM e encNat f3) :
    PolyTM e s2pEG (fun a => (f1 a, f2 a, f3 a)) :=
  PolyTM.pair h1 (PolyTM.pair h2 h3)

lemma s2p_c {α : Type} {e : α → List Bool} {g : α → ℕ × ℕ × ℕ} {l : α → List (ℕ × ℕ × ℕ)}
    (hg : PolyTM e s2pEG g) (hl : PolyTM e s2pEL l) : PolyTM e s2pEL (fun a => g a :: l a) :=
  PolyTM.comp₂ hg hl (PolyTM.listCons s2pEG)

lemma s2p_app {α : Type} {e : α → List Bool} {l1 l2 : α → List (ℕ × ℕ × ℕ)}
    (h1 : PolyTM e s2pEL l1) (h2 : PolyTM e s2pEL l2) : PolyTM e s2pEL (fun a => l1 a ++ l2 a) :=
  PolyTM.comp₂ h1 h2 (PolyTM.listAppend s2pEG)

lemma s2p_addc {α : Type} {e : α → List Bool} {f : α → ℕ} (h : PolyTM e encNat f) (c : ℕ) :
    PolyTM e encNat (fun a => f a + c) :=
  PolyTM.comp' h (PolyTM.natAddConst c)

lemma s2p_flatMapOn {γ α β δ : Type} {eg : γ → List Bool} {ea : α → List Bool}
    {encA : β → List Bool} {encB : δ → List Bool} (hA : HasPolySplitter encA)
    {fa : γ → α} {fl : γ → List β} (f : α → β → List δ)
    (hfa : PolyTM eg ea fa) (hfl : PolyTM eg (encList encA) fl)
    (hf : PolyTM (encProd ea encA) (encList encB) (fun p => f p.1 p.2)) :
    PolyTM eg (encList encB) (fun x => (fl x).flatMap (f (fa x))) :=
  PolyTM.comp₂ hfa hfl (PolyTM.listFlatMap hA hf)

lemma s2p_flatMap0 {γ β δ : Type} {eg : γ → List Bool}
    {encA : β → List Bool} {encB : δ → List Bool} (hA : HasPolySplitter encA)
    {fl : γ → List β} {f : β → List δ}
    (hfl : PolyTM eg (encList encA) fl) (hf : PolyTM encA (encList encB) f) :
    PolyTM eg (encList encB) (fun x => (fl x).flatMap f) :=
  s2p_flatMapOn (ea := fun _ : Unit => ([] : List Bool)) hA (fun _ b => f b)
    (PolyTM.const eg _ ()) hfl
    (PolyTM.comp' (PolyTM.snd (eb := fun _ : Unit => ([] : List Bool)) (ec := encA)) hf)

/-! ### `buildNat` -/

/-- The gates appended by `buildNat` for one more bit. -/
def s2pBitRel (b : Bool) : List (ℕ × ℕ × ℕ) :=
  if b then [(2, 1, 1), (1, 0, 0), (2, 2, 1)] else [(2, 1, 1)]

lemma s2p_natBits_ne_nil {m : ℕ} (h : 0 < m) : natBitsLSB m ≠ [] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [natBitsLSB]; simp

lemma s2pNatRel_bits : ∀ m : ℕ, 0 < m →
    s2pNatRel m = (1, 0, 0) :: ((natBitsLSB m).reverse.tail).flatMap s2pBitRel := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    match m, ih, hm with
    | 1, _, _ =>
      have h1 : natBitsLSB 1 = [true] := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, natBitsLSB]; simp [natBitsLSB]
      rw [s2pNatRel, h1]; rfl
    | m + 2, ih, _ =>
      have hh : 0 < (m + 2) / 2 := by omega
      have ihh := ih ((m + 2) / 2) (by omega) hh
      have hne := s2p_natBits_ne_nil hh
      have hb : natBitsLSB (m + 2) = ((m + 2) % 2 == 1) :: natBitsLSB ((m + 2) / 2) := by
        conv_lhs => rw [show m + 2 = (m + 1) + 1 from rfl, natBitsLSB]
      rw [s2pNatRel, ihh, hb, List.reverse_cons,
        List.tail_append_of_ne_nil (by simpa using hne), List.flatMap_append]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, s2pBitRel]
      rcases Nat.mod_two_eq_zero_or_one (m + 2) with h | h <;> simp [h]

lemma s2pNatRel_polyTM : PolyTM encNat s2pEL s2pNatRel := by
  have hraw : PolyTM encNat _root_.id (fun m => (natBitsLSB m).reverse.tail) :=
    PolyTM.tail_bits (PolyTM.reverse_bits PolyTM.natToBits)
  have hBits : PolyTM encNat (encList encBool) (fun m => (natBitsLSB m).reverse.tail) := by
    have hpair := PolyTM.pair hraw (PolyTM.const encNat (fun _ : Unit => ([] : List Bool)) ())
    obtain ⟨m⟩ := hpair
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun p => ?_⟩⟩
    have henc : ∀ bs : List Bool, encPair bs [] = encList encBool bs := by
      intro bs; induction bs with
      | nil => rfl
      | cons b t ih => simp only [encPair, encList, encBool, List.flatMap_cons, List.cons_append,
          List.nil_append, List.append_nil] at ih ⊢; rw [ih]
    simpa [henc] using m.outputsFun p
  have hbit : PolyTM encBool s2pEL s2pBitRel :=
    PolyTM.ite (PolyTM.id encBool) (PolyTM.const encBool s2pEL [(2, 1, 1), (1, 0, 0), (2, 2, 1)])
      (PolyTM.const encBool s2pEL [(2, 1, 1)])
  have hfm : PolyTM encNat s2pEL (fun m => ((natBitsLSB m).reverse.tail).flatMap s2pBitRel) :=
    s2p_flatMap0 splitEncBool hBits hbit
  have hc : PolyTM encNat encBool (fun m => m == 0) :=
    PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat 0) PolyTM.natBeq
  refine PolyTM.of_eq (fun m => ?_) (PolyTM.ite hc (PolyTM.const encNat s2pEL [(0, 0, 0)])
    (s2p_c (PolyTM.const encNat s2pEG (1, 0, 0)) hfm))
  by_cases h : m = 0
  · subst h; simp [s2pNatRel]
  · rw [s2pNatRel_bits m (by omega)]; simp [h]

/-! ### Newton step, `combineRat`, one term -/

lemma s2p_step_polyTM :
    PolyTM (encProd s2pEL encNat) s2pEL (fun q => q.1 ++ s2pStepRel q.1.length q.2) := by
  let e : List (ℕ × ℕ × ℕ) × ℕ → List Bool := encProd s2pEL encNat
  have k : ∀ n : ℕ, PolyTM e encNat (fun _ => n) := fun n => PolyTM.const e encNat n
  have hL : PolyTM e encNat (fun q => q.1.length) :=
    PolyTM.comp' PolyTM.fst (PolyTM.listLen s2pSplitG)
  have hc : PolyTM e encNat (fun q => if q.2 = 0 then 2 else 3) :=
    PolyTM.of_eq (fun q => by simp)
      (PolyTM.ite (PolyTM.comp₂ PolyTM.snd (k 0) PolyTM.natBeq) (k 2) (k 3))
  have hLc : PolyTM e encNat (fun q => q.1.length + (if q.2 = 0 then 2 else 3)) :=
    PolyTM.comp₂ hL hc PolyTM.natAdd
  have hL2 : PolyTM e encNat (fun q => q.1.length + 2) := s2p_addc hL 2
  have hL5 : PolyTM e encNat (fun q => q.1.length + 5) := s2p_addc hL 5
  have hLc4 : PolyTM e encNat (fun q => q.1.length + (if q.2 = 0 then 2 else 3) + 4) :=
    s2p_addc hLc 4
  unfold s2pStepRel
  exact s2p_app PolyTM.fst (s2p_c (s2p_g (k 4) hLc hLc) (s2p_c (s2p_g (k 4) hL2 hL2)
    (s2p_c (s2p_g (k 4) (k 3) (k 1)) (s2p_c (s2p_g (k 2) (k 3) (k 1))
      (s2p_c (s2p_g (k 4) hLc4 hL5) (s2p_c (s2p_g (k 2) (k 1) (k 1))
        (PolyTM.const e s2pEL [])))))))

lemma s2p_comb_polyTM :
    PolyTM (encProd encNat encBool) s2pEL (fun q => s2pCombRel q.1 q.2) := by
  let e : ℕ × Bool → List Bool := encProd encNat encBool
  have k : ∀ n : ℕ, PolyTM e encNat (fun _ => n) := fun n => PolyTM.const e encNat n
  have hT : PolyTM e encNat (fun q => q.1) := PolyTM.fst
  have hT2 : PolyTM e encNat (fun q => q.1 + 2) := s2p_addc hT 2
  have hT4 : PolyTM e encNat (fun q => q.1 + 4) := s2p_addc hT 4
  have hs : PolyTM e encNat (fun q => if q.2 = true then 2 else 3) :=
    PolyTM.ite PolyTM.snd (k 2) (k 3)
  unfold s2pCombRel
  exact s2p_c (s2p_g (k 4) hT2 (k 1)) (s2p_c (s2p_g (k 4) (k 4) hT2)
    (s2p_c (s2p_g hs (k 2) (k 1)) (s2p_c (s2p_g (k 4) hT4 (k 4)) (PolyTM.const e s2pEL []))))

/-- `s2pTermRel` with the common prefix `P` and the list of step indices `rS` as parameters. -/
def s2pTermL (P : List (ℕ × ℕ × ℕ)) (rS : List ℕ) (t : ℕ × Bool) : List (ℕ × ℕ × ℕ) :=
  (P ++ rS.flatMap (fun i => s2pNatRel t.1 ++ s2pStepRel (s2pNatRel t.1).length i)) ++
    s2pCombRel
      (P ++ rS.flatMap (fun i => s2pNatRel t.1 ++ s2pStepRel (s2pNatRel t.1).length i)).length t.2

lemma s2pTermRel_eq (bExp steps : ℕ) (t : ℕ × Bool) :
    s2pTermRel bExp steps t =
      s2pTermL (s2pPow2Rel bExp ++ [(1, 0, 0)]) (List.range steps) t := rfl

lemma s2p_term_polyTM :
    PolyTM (encProd (encProd s2pEL (encList encNat)) (encProd encNat encBool)) s2pEL
      (fun p => s2pTermL p.1.1 p.1.2 p.2) := by
  let e : (List (ℕ × ℕ × ℕ) × List ℕ) × (ℕ × Bool) → List Bool :=
    encProd (encProd s2pEL (encList encNat)) (encProd encNat encBool)
  have hP : PolyTM e s2pEL (fun p => p.1.1) := PolyTM.fst_of PolyTM.fst
  have hrS : PolyTM e (encList encNat) (fun p => p.1.2) := PolyTM.snd_of PolyTM.fst
  have hN : PolyTM e s2pEL (fun p => s2pNatRel p.2.1) :=
    PolyTM.comp' (PolyTM.fst_of PolyTM.snd) s2pNatRel_polyTM
  have hsg : PolyTM e encBool (fun p => p.2.2) := PolyTM.snd_of PolyTM.snd
  have hW : PolyTM e s2pEL (fun p => p.1.1 ++ p.1.2.flatMap
      (fun i => s2pNatRel p.2.1 ++ s2pStepRel (s2pNatRel p.2.1).length i)) :=
    s2p_app hP (s2p_flatMapOn splitEncNat (fun N i => N ++ s2pStepRel N.length i) hN hrS
      s2p_step_polyTM)
  have hWl : PolyTM e encNat (fun p => (p.1.1 ++ p.1.2.flatMap
      (fun i => s2pNatRel p.2.1 ++ s2pStepRel (s2pNatRel p.2.1).length i)).length) :=
    PolyTM.comp' hW (PolyTM.listLen s2pSplitG)
  exact s2p_app hW (PolyTM.comp₂ hWl hsg s2p_comb_polyTM)

lemma s2p_pow2L_polyTM :
    PolyTM (encList encNat) s2pEL (fun r => (1, 0, 0) :: r.map (fun _ => (2, 1, 1))) :=
  s2p_c (PolyTM.const _ s2pEG (1, 0, 0))
    (PolyTM.listMap0 splitEncNat (PolyTM.const encNat s2pEG (2, 1, 1)))

/-! ### The parameters `bExp`, `K`, `steps` -/

/-- Encoding of the list of `(D, sign)`. -/
abbrev s2pET : List (ℕ × Bool) → List Bool := encList (encProd encNat encBool)

lemma s2pSplitT : HasPolySplitter (encProd encNat encBool) := HasPolySplitter.prod splitEncBool

lemma s2p_clog_eq (n : ℕ) : Nat.clog 2 n = if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1 := by
  split_ifs with h
  · exact Nat.clog_of_right_le_one h 2
  · apply le_antisymm
    · have h1 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
      exact Nat.clog_le_of_le_pow (by omega)
    · by_contra hc
      have hc' : Nat.clog 2 n ≤ Nat.log 2 (n - 1) := by omega
      have h1 : n ≤ 2 ^ Nat.log 2 (n - 1) := (Nat.clog_le_iff_le_pow (by norm_num)).mp hc'
      have h2 := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
      omega

lemma s2p_clog_polyTM : PolyTM encNat encNat (Nat.clog 2) := by
  have hc : PolyTM encNat encBool (fun n => decide (n ≤ 1)) :=
    PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.const encNat encNat 1) PolyTM.natBle
  have hl : PolyTM encNat encNat (fun n => Nat.log 2 (Nat.pred n) + 1) :=
    s2p_addc (PolyTM.comp' PolyTM.natPred PolyTM.natLog2) 1
  refine PolyTM.of_eq (fun n => ?_) (PolyTM.ite hc (PolyTM.const encNat encNat 0) hl)
  rw [s2p_clog_eq]
  by_cases h : n ≤ 1 <;> simp [h, Nat.pred_eq_sub_one]

lemma s2p_clog_le (n : ℕ) : Nat.clog 2 n ≤ n + 1 := by
  have h1 := nat_clog_le_natBitLen n
  have h2 := Nat.log_le_self 2 n
  unfold natBitLen at h1; omega

lemma s2p_fold_le : ∀ (l : List (ℕ × Bool)) (init : ℕ),
    l.foldl (fun acc t => max acc (Nat.clog 2 t.1)) init ≤ max init (s2pET l).length := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    have h1 := ih (max init (Nat.clog 2 a.1))
    have h2 : Nat.clog 2 a.1 ≤ (encNat a.1).length :=
      le_trans (nat_clog_le_natBitLen _) (natBitLen_le_encNat_length _)
    have h3 := left_le_encProd_length encNat encBool a
    simp only [List.foldl_cons, s2pET, encList, List.length_cons, List.length_append] at h1 ⊢
    omega

lemma s2pBExp_le (T : List (ℕ × Bool)) : s2pBExp T ≤ (s2pET T).length := by
  have h1 := s2p_fold_le T 0
  have h2 : T.length + 1 ≤ (s2pET T).length := encList_length_ge (encProd encNat encBool) T
  unfold s2pBExp; omega

lemma s2pK_le (T : List (ℕ × Bool)) : s2pK T ≤ 2 * (s2pET T).length + 3 := by
  have h1 := s2pBExp_le T
  have h2 : T.length + 1 ≤ (s2pET T).length := encList_length_ge (encProd encNat encBool) T
  have h3 := s2p_clog_le (T.length + 1)
  unfold s2pK; omega

lemma s2pSteps_le (T : List (ℕ × Bool)) : s2pSteps T ≤ 4 * (s2pET T).length + 7 := by
  have h1 := s2pBExp_le T
  have h2 : T.length + 1 ≤ (s2pET T).length := encList_length_ge (encProd encNat encBool) T
  have h3 := s2p_clog_le (s2pK T + 1)
  have h4 := s2pK_le T
  unfold s2pSteps; omega

lemma s2pBExp_polyTM : PolyTM s2pET encNat s2pBExp := by
  let eU : Unit → List Bool := fun _ => []
  let eQ := encProd eU (encProd encNat (encProd encNat encBool))
  have hs : PolyTM eQ (encProd encNat (encProd encNat encBool)) (fun q => q.2) := PolyTM.snd
  have hacc : PolyTM eQ encNat (fun q => q.2.1) := PolyTM.fst_of hs
  have ht : PolyTM eQ (encProd encNat encBool) (fun q => q.2.2) := PolyTM.snd_of hs
  have hD : PolyTM eQ encNat (fun q => q.2.2.1) := PolyTM.fst_of ht
  have hstep : PolyTM eQ encNat (fun q => max q.2.1 (Nat.clog 2 q.2.2.1)) :=
    PolyTM.comp₂ hacc (PolyTM.comp' hD s2p_clog_polyTM) PolyTM.natMax
  have hfold : PolyTM s2pET encNat
      (fun l => l.foldl (fun acc t => max acc (Nat.clog 2 t.1)) 0) :=
    PolyTM.listFoldl_on (eg := s2pET) (ea := eU) (es := encNat) (encA := encProd encNat encBool)
    s2pSplitT (PolyTM.const _ eU ()) (PolyTM.const _ encNat 0) (PolyTM.id _) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) (fun l k hk => by
      have h1 := s2p_fold_le (l.take k) 0
      have h2 : (s2pET (l.take k)).length ≤ (s2pET l).length :=
        encList_length_take_le (encProd encNat encBool) l k
      have h3 := encNat_length_le_linear
        ((l.take k).foldl (fun acc t => max acc (Nat.clog 2 t.1)) 0)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq]
      omega)
  exact PolyTM.of_eq (fun _ => rfl) (PolyTM.comp₂ (PolyTM.const _ encNat 1) hfold PolyTM.natMax)

lemma s2pK_polyTM : PolyTM s2pET encNat s2pK :=
  PolyTM.of_eq (fun _ => rfl)
    (s2p_addc (PolyTM.comp₂ s2pBExp_polyTM
      (PolyTM.comp' (s2p_addc (PolyTM.listLen s2pSplitT) 1) s2p_clog_polyTM) PolyTM.natAdd) 2)

lemma s2pSteps_polyTM : PolyTM s2pET encNat s2pSteps :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp₂ s2pBExp_polyTM
      (s2p_addc (PolyTM.comp₂ (PolyTM.listLen s2pSplitT)
        (PolyTM.comp' (s2p_addc s2pK_polyTM 1) s2p_clog_polyTM) PolyTM.natAdd) 3) PolyTM.natAdd)

/-! ### The whole relative gate list -/

lemma s2pRelAll_polyTM : PolyTM s2pET s2pEL s2pRelAll := by
  have k : ∀ n : ℕ, PolyTM s2pET encNat (fun _ => n) := fun n => PolyTM.const s2pET encNat n
  have hlen : PolyTM s2pET encNat (fun T => T.length) := PolyTM.listLen s2pSplitT
  have hK := s2pK_polyTM
  have hrB : PolyTM s2pET (encList encNat) (fun T => List.range (s2pBExp T)) :=
    PolyTM.listRange s2pBExp_polyTM Polynomial.X (fun T => by
      have := s2pBExp_le T
      simp only [Polynomial.eval_X]; omega)
  have hrK : PolyTM s2pET (encList encNat) (fun T => List.range (s2pK T)) :=
    PolyTM.listRange hK (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) (fun T => by
      have := s2pK_le T
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hrS : PolyTM s2pET (encList encNat) (fun T => List.range (s2pSteps T)) :=
    PolyTM.listRange s2pSteps_polyTM (Polynomial.C 4 * Polynomial.X + Polynomial.C 7) (fun T => by
      have := s2pSteps_le T
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hrN : PolyTM s2pET (encList encNat) (fun T => List.range T.length) :=
    PolyTM.listRange hlen Polynomial.X (fun T => by
      have : T.length + 1 ≤ (s2pET T).length := encList_length_ge (encProd encNat encBool) T
      simp only [Polynomial.eval_X]; omega)
  have hPB0 : PolyTM s2pET s2pEL
      (fun T => (1, 0, 0) :: (List.range (s2pBExp T)).map (fun _ => (2, 1, 1))) :=
    PolyTM.comp' (g := fun r => (1, 0, 0) :: r.map (fun _ => (2, 1, 1))) hrB s2p_pow2L_polyTM
  have hPB : PolyTM s2pET s2pEL (fun T => s2pPow2Rel (s2pBExp T)) := hPB0
  have hP : PolyTM s2pET s2pEL (fun T => s2pPow2Rel (s2pBExp T) ++ [(1, 0, 0)]) :=
    s2p_app hPB (PolyTM.const s2pET s2pEL [(1, 0, 0)])
  have hTerms : PolyTM s2pET s2pEL (fun T => T.flatMap
      (s2pTermL (s2pPow2Rel (s2pBExp T) ++ [(1, 0, 0)]) (List.range (s2pSteps T)))) :=
    s2p_flatMapOn s2pSplitT (fun (env : List (ℕ × ℕ × ℕ) × List ℕ) t => s2pTermL env.1 env.2 t)
      (PolyTM.pair hP hrS) (PolyTM.id s2pET) s2p_term_polyTM
  have hPK0 : PolyTM s2pET s2pEL
      (fun T => (1, 0, 0) :: (List.range (s2pK T)).map (fun _ => (2, 1, 1))) :=
    PolyTM.comp' (g := fun r => (1, 0, 0) :: r.map (fun _ => (2, 1, 1))) hrK s2p_pow2L_polyTM
  have hPK : PolyTM s2pET s2pEL (fun T => s2pPow2Rel (s2pK T)) := hPK0
  have hSq : PolyTM s2pET s2pEL (fun T => (List.range T.length).map (fun _ => (4, 1, 1))) :=
    PolyTM.comp' hrN (PolyTM.listMap0 splitEncNat (PolyTM.const encNat s2pEG (4, 1, 1)))
  have hKn4 : PolyTM s2pET encNat (fun T => s2pK T + T.length + 4) :=
    s2p_addc (PolyTM.comp₂ hK hlen PolyTM.natAdd) 4
  have hTail : PolyTM s2pET s2pEL (fun T =>
      [(2, 1, 1), (4, 1, s2pK T + T.length + 4), (2, 1, s2pK T + T.length + 4)]) :=
    s2p_c (s2p_g (k 2) (k 1) (k 1)) (s2p_c (s2p_g (k 4) (k 1) hKn4)
      (s2p_c (s2p_g (k 2) (k 1) hKn4) (PolyTM.const s2pET s2pEL [])))
  have hc : PolyTM s2pET encBool (fun T => T.length == 0) := PolyTM.comp₂ hlen (k 0) PolyTM.natBeq
  have hElse := s2p_app (s2p_app (s2p_app (s2p_app
    (PolyTM.const s2pET s2pEL [(0, 0, 0), (1, 0, 0)]) hTerms) hPK) hSq) hTail
  refine PolyTM.of_eq (fun T => ?_) (PolyTM.ite hc (PolyTM.const s2pET s2pEL [(1, 0, 0)]) hElse)
  simp only [s2pRelAll, beq_iff_eq]
  rfl

/-! ### The input pass -/

/-- Encoding of a term as a triple of integers (the same bits as `encPlanarSqrtSumTerm`). -/
abbrev s2pE3 : ℤ × ℤ × ℤ → List Bool := encCat encInt (encCat encInt encInt)

lemma s2pSplit3 : HasPolySplitter s2pE3 :=
  HasPolySplitter.append splitEncInt (HasPolySplitter.append splitEncInt splitEncInt)

/-- The list of `(D, sign)` of `planarSqrtSumToSignedSqrtSum inst`. -/
def s2pIn (inst : PlanarSqrtSumInstance) : List (ℕ × Bool) :=
  ((inst.terms.map (fun t => (t.coeff, t.a, t.b))).filter (fun q => !(q.1.natAbs == 0))).map
    (fun q => (q.1.natAbs * q.1.natAbs *
      (q.2.1.natAbs * q.2.1.natAbs + q.2.2.natAbs * q.2.2.natAbs), decide (0 < q.1)))

lemma s2pIn_polyTM : PolyTM encodePlanarSqrtSum s2pET s2pIn := by
  have h0 : PolyTM encodePlanarSqrtSum (encList s2pE3)
      (fun inst => inst.terms.map (fun t => (t.coeff, t.a, t.b))) :=
    PolyTM.reindex (fun inst =>
      encList_map_eq encPlanarSqrtSumTerm s2pE3 _ (fun t => rfl) inst.terms)
  have hc : PolyTM s2pE3 encInt (fun q => q.1) := PolyTM.fst_cat splitEncInt
  have ha : PolyTM s2pE3 encInt (fun q => q.2.1) :=
    PolyTM.comp' (PolyTM.snd_cat splitEncInt) (PolyTM.fst_cat splitEncInt)
  have hb : PolyTM s2pE3 encInt (fun q => q.2.2) :=
    PolyTM.comp' (PolyTM.snd_cat splitEncInt) (PolyTM.snd_cat splitEncInt)
  have sq : ∀ {f : ℤ × ℤ × ℤ → ℤ}, PolyTM s2pE3 encInt f →
      PolyTM s2pE3 encNat (fun q => (f q).natAbs * (f q).natAbs) := fun h =>
    PolyTM.comp' (PolyTM.comp' h PolyTM.intNatAbs) PolyTM.natSq
  have hpred : PolyTM s2pE3 encBool (fun q => !(q.1.natAbs == 0)) :=
    PolyTM.comp' (PolyTM.comp₂ (PolyTM.comp' hc PolyTM.intNatAbs) (PolyTM.const s2pE3 encNat 0)
      PolyTM.natBeq) PolyTM.bnot
  have hD : PolyTM s2pE3 encNat (fun q => q.1.natAbs * q.1.natAbs *
      (q.2.1.natAbs * q.2.1.natAbs + q.2.2.natAbs * q.2.2.natAbs)) :=
    PolyTM.comp₂ (sq hc) (PolyTM.comp₂ (sq ha) (sq hb) PolyTM.natAdd) PolyTM.natMul
  have hsgn : PolyTM s2pE3 encBool (fun q => decide (0 < q.1)) :=
    PolyTM.comp₂ (PolyTM.const s2pE3 encInt 0) hc PolyTM.intBlt
  have hpair : PolyTM s2pE3 (encProd encNat encBool) (fun q => (q.1.natAbs * q.1.natAbs *
      (q.2.1.natAbs * q.2.1.natAbs + q.2.2.natAbs * q.2.2.natAbs), decide (0 < q.1))) :=
    PolyTM.pair hD hsgn
  have hmap : PolyTM (encList s2pE3) s2pET (fun l => l.map (fun q => (q.1.natAbs * q.1.natAbs *
      (q.2.1.natAbs * q.2.1.natAbs + q.2.2.natAbs * q.2.2.natAbs), decide (0 < q.1)))) :=
    PolyTM.listMap0 s2pSplit3 hpair
  have hall : PolyTM encodePlanarSqrtSum s2pET (fun inst =>
      ((inst.terms.map (fun t => (t.coeff, t.a, t.b))).filter (fun q => !(q.1.natAbs == 0))).map
        (fun q => (q.1.natAbs * q.1.natAbs *
          (q.2.1.natAbs * q.2.1.natAbs + q.2.2.natAbs * q.2.2.natAbs), decide (0 < q.1)))) :=
    PolyTM.comp' (PolyTM.comp' h0 (PolyTM.listFilter0 s2pSplit3 hpred)) hmap
  exact hall

lemma s2pIn_eq (inst : PlanarSqrtSumInstance) :
    List.ofFn (fun i => ((planarSqrtSumToSignedSqrtSum inst).D i,
      (planarSqrtSumToSignedSqrtSum inst).sign i)) = s2pIn inst := by
  have h1 : List.ofFn (fun i => ((planarSqrtSumToSignedSqrtSum inst).D i,
      (planarSqrtSumToSignedSqrtSum inst).sign i)) =
      (inst.terms.filter (fun t => t.coeff ≠ 0)).map (fun t =>
        (t.coeff.natAbs ^ 2 * (t.a.natAbs ^ 2 + t.b.natAbs ^ 2), decide (0 < t.coeff))) := by
    apply List.ext_getElem
    · simp [planarSqrtSumToSignedSqrtSum]
    · intro i h1 h2
      simp [planarSqrtSumToSignedSqrtSum]
  have h2 : (fun x : PlanarSqrtSumTerm => !x.coeff.natAbs == 0) =
      (fun t => !decide (t.coeff = 0)) := by
    funext x
    by_cases h : x.coeff = 0 <;> simp [h]
  rw [h1, s2pIn, List.filter_map, List.map_map]
  simp [Function.comp_def, sq, h2]

/-! ## The reduction -/

lemma s2p_main_polyTM :
    PolyTM encodePlanarSqrtSum encodeSLP
      (fun inst => signedSqrtSumToPosSLP (planarSqrtSumToSignedSqrtSum inst)) := by
  refine s2p_ofRaw (PolyTM.of_eq (fun inst => ?_)
    (PolyTM.comp' (PolyTM.comp' s2pIn_polyTM s2pRelAll_polyTM) s2p_final_polyTM))
  rw [s2p_encode_signed, s2pIn_eq]

/-- `PlanarSqrtSum ≤ PosSLP` as a polynomial-time Turing-machine reduction. -/
noncomputable def planarSqrtSum_le_posSLP_tm :
    PolyTimeTMReduction encodePlanarSqrtSum encodeSLP PlanarSqrtSum.Accepted PosSLP.Accepted where
  map := fun inst => signedSqrtSumToPosSLP (planarSqrtSumToSignedSqrtSum inst)
  correct := fun x => (cor_planarSqrtSum_le_PosSLP x).symm
  polyTime := Classical.choice s2p_main_polyTM

end ConnLean

#print axioms ConnLean.planarSqrtSum_le_posSLP_tm
