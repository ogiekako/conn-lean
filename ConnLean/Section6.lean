import ConnLean.Main
import ConnLean.Consequences
import ConnLean.Encoding

/-!
# Section 6: Consequences, Restricted Regimes, and Complexity Bounds

This module formalizes all theorems of Section 6 of *The Complexity of Connecting Polygons*,
building on the main equivalence `theorem_1_5 : PolyManyOneEquiv CONN.Accepted PLLETR.Accepted`
([`ConnLean.Main`]) and `theorem_1_5_tm` ([`ConnLean.TM2Main`]):

1. **Corollary 20 (`cor:root-sign`, `cor:ch`) — Planar square-root comparisons and `NP^{PosSLP}`:**
   - `corollary_20_planarSqrtSum_le_conn : PolyManyOne PlanarSqrtSum.Accepted CONN.Accepted`
   - `corollary_20_conn_in_np_planarSqrtSum : InNPOracle CONN.Accepted PlanarSqrtSum.Accepted`
   - `corollary_20_conn_in_np_iff : InNP CONN.Accepted ↔ InNP PlanarSqrtSum.Accepted`
   - `corollary_20_sat_le_conn : PolyManyOne CNF.Satisfiable CONN.Accepted` (`CONN` is `NP`-hard)
   - `corollary_20_planarSqrtSum_le_posSLP : PolyManyOne PlanarSqrtSum.Accepted PosSLP.Accepted`
   - `corollary_20_conn_in_np_posSLP : InNPOracle CONN.Accepted PosSLP.Accepted`
   - `corollary_20_not_etr_hard_unless`: any language `E ⪯ₘ CONN` lies in `NP^{PosSLP}`
     (so `CONN` is not `∃ℝ`-hard unless `∃ℝ ⊆ NP^{PosSLP}`).
2. **Theorem 21 (`cor:translations`) — Translations only:**
   - `CONN.TranslationAccepted`: translations-only specialization of `CONN.Accepted`
   - `theorem_21_translations_in_np : InNP CONN.TranslationAccepted`
   - `theorem_21_translations_three_partition`: strong `NP`-hardness from `3-Partition` with
     explicit integer grid vertices bounded by `2L = 8B + 8k + 16`.
3. **Theorem 22 (`thm:convex`) — Convex pieces:**
   - `theorem_22_convex_pieces`: every finite nonempty family of positive-area convex polygons
     admits pairwise interior-disjoint translations and proper rotations whose union has connected
     interior, with each new piece meeting the preceding union in a single positive-length segment.
-/

namespace ConnLean

/-! ## Section 6.0: Minimal Polynomial-Size `NP` and `NP^O` Definitions -/

/-- A computable polynomial-size verifier witnessing `A ∈ NP`. -/
structure NPVerifier {α : Type*} [Sized α] (A : α → Prop) where
  verify : α → List Bool → Bool
  C : ℕ
  d : ℕ
  correct : ∀ x : α,
    A x ↔ ∃ w : List Bool, w.length ≤ C * (Sized.bitSize x + 1) ^ d ∧ verify x w = true

/-- Membership in `NP` (existence of a computable polynomial-size verifier). -/
def InNP {α : Type*} [Sized α] (A : α → Prop) : Prop :=
  Nonempty (NPVerifier A)

/-- A computable polynomial-size positive-query oracle verifier witnessing `A ∈ NP^O`.
Given `(x, w)`, `gen x w = some qs` emits a list of oracle queries `qs : List β` whose count and
individual bit-sizes are polynomially bounded in `bitSize x + w.length`, and accepts iff all
queries `q ∈ qs` are accepted by `O`. -/
structure NPOracleMachine {α β : Type*} [Sized α] [Sized β] (A : α → Prop) (O : β → Prop) where
  gen : α → List Bool → Option (List β)
  Cw : ℕ
  dw : ℕ
  Cq : ℕ
  dq : ℕ
  correct : ∀ x : α,
    A x ↔ ∃ w : List Bool, w.length ≤ Cw * (Sized.bitSize x + 1) ^ dw ∧
      ∃ qs : List β, gen x w = some qs ∧ ∀ q ∈ qs, O q
  queryBound : ∀ (x : α) (w : List Bool) (qs : List β),
    gen x w = some qs →
      qs.length ≤ Cq * (Sized.bitSize x + w.length + 1) ^ dq ∧
      ∀ q ∈ qs, Sized.bitSize q ≤ Cq * (Sized.bitSize x + w.length + 1) ^ dq

/-- Membership in `NP^O` (positive-query nondeterministic polynomial-size oracle class). -/
def InNPOracle {α β : Type*} [Sized α] [Sized β] (A : α → Prop) (O : β → Prop) : Prop :=
  Nonempty (NPOracleMachine A O)

/-! ### Self-delimiting bit-string encoding for witness composition -/

/-- Prefix-free encoding of a bit-string: each bit `b` becomes `[true, b]`, terminated by `[false]`. -/
def encodeBitsPF : List Bool → List Bool
  | [] => [false]
  | b :: t => true :: b :: encodeBitsPF t

/-- Decode one prefix-free bit-string, returning `(decoded, rest)`. -/
def decodeBitsPF : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
      match decodeBitsPF rest with
      | some (bs, rest') => some (b :: bs, rest')
      | none => none
  | _ => none

lemma encodeBitsPF_length (w : List Bool) : (encodeBitsPF w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b t ih => simp only [encodeBitsPF, List.length_cons, ih]; omega

lemma decodeBitsPF_encodeBitsPF (w rest : List Bool) :
    decodeBitsPF (encodeBitsPF w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    simp only [encodeBitsPF, List.cons_append, decodeBitsPF, ih]

private lemma decodeBitsPF_length_lt :
    ∀ (l1 : List Bool) (w l2 : List Bool), decodeBitsPF l1 = some (w, l2) → l2.length < l1.length
  | [], _, _, h => by simp [decodeBitsPF] at h
  | false :: rest, _, _, h => by
      simp only [decodeBitsPF, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
  | true :: [], _, _, h => by simp [decodeBitsPF] at h
  | true :: b :: t', _, _, h => by
      simp only [decodeBitsPF] at h
      cases hdec : decodeBitsPF t' with
      | none => rw [hdec] at h; simp at h
      | some p =>
          rw [hdec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have := decodeBitsPF_length_lt t' p.1 p.2 hdec
          simp only [List.length_cons] at this ⊢; omega

/-- Prefix-free encoding of a list of bit-strings. -/
def encodeBitsListPF : List (List Bool) → List Bool
  | [] => [false]
  | w :: ws => true :: (encodeBitsPF w ++ encodeBitsListPF ws)

set_option linter.unusedVariables false in
/-- Decode a list of bit-strings from a prefix-free encoding. -/
def decodeBitsListPF : List Bool → Option (List (List Bool) × List Bool)
  | false :: rest => some ([], rest)
  | true :: rest =>
      match h : decodeBitsPF rest with
      | some (w, rest₁) =>
          match decodeBitsListPF rest₁ with
          | some (ws, rest₂) => some (w :: ws, rest₂)
          | none => none
      | none => none
  | [] => none
termination_by l => l.length
decreasing_by
  have := decodeBitsPF_length_lt rest w rest₁ h
  simp only [List.length_cons]; omega

lemma decodeBitsListPF_encodeBitsListPF (ws : List (List Bool)) (tail : List Bool) :
    decodeBitsListPF (encodeBitsListPF ws ++ tail) = some (ws, tail) := by
  induction ws with
  | nil => simp [encodeBitsListPF, decodeBitsListPF]
  | cons w t ih =>
    simp only [encodeBitsListPF, List.cons_append, List.append_assoc]
    rw [decodeBitsListPF]
    split
    · rename_i w' rest₁ hdec
      rw [decodeBitsPF_encodeBitsPF] at hdec
      injection hdec with hpair; cases hpair
      rw [ih]
    · rename_i hdec
      rw [decodeBitsPF_encodeBitsPF] at hdec
      cases hdec

lemma encodeBitsListPF_length (ws : List (List Bool)) :
    (encodeBitsListPF ws).length = 1 + (ws.map fun w => 2 * w.length + 2).sum := by
  induction ws with
  | nil => simp [encodeBitsListPF]
  | cons w t ih =>
    simp only [encodeBitsListPF, List.length_cons, List.length_append, encodeBitsPF_length,
      List.map_cons, List.sum_cons, ih]
    omega

/-! ### Closure properties of `InNP` and `InNPOracle` -/

/-- `NP` is closed downward under `PolyManyOne`. -/
def NPVerifier.ofPolyManyOne {α β : Type*} [Sized α] [Sized β]
    {A : α → Prop} {B : β → Prop}
    (red : PolyManyOne A B) (V : NPVerifier B) (C₁ d₁ : ℕ)
    (h₁ : ∀ x, Sized.bitSize (red.map x) ≤ C₁ * (Sized.bitSize x + 1) ^ d₁) :
    NPVerifier A where
  verify x w :=
    decide (w.length ≤ V.C * (Sized.bitSize (red.map x) + 1) ^ V.d) && V.verify (red.map x) w
  C := V.C * (C₁ + 1) ^ V.d
  d := d₁ * V.d
  correct x := by
    rw [red.correct x, V.correct (red.map x)]
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w, le_trans hw ?_, by simp [hw, hv]⟩
      have hmap : Sized.bitSize (red.map x) + 1 ≤ (C₁ + 1) * (Sized.bitSize x + 1) ^ d₁ := by
        have hp : 1 ≤ (Sized.bitSize x + 1) ^ d₁ := Nat.one_le_pow d₁ _ (Nat.succ_pos _)
        have := h₁ x
        nlinarith
      calc V.C * (Sized.bitSize (red.map x) + 1) ^ V.d
          ≤ V.C * ((C₁ + 1) * (Sized.bitSize x + 1) ^ d₁) ^ V.d :=
            Nat.mul_le_mul_left V.C (Nat.pow_le_pow_left hmap V.d)
        _ = V.C * (C₁ + 1) ^ V.d * (Sized.bitSize x + 1) ^ (d₁ * V.d) := by
            rw [mul_pow, ← pow_mul]; ring
    · rintro ⟨w, _, hboth⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
      exact ⟨w, hboth.1, hboth.2⟩

theorem InNP.of_polyManyOne {α β : Type*} [Sized α] [Sized β]
    {A : α → Prop} {B : β → Prop}
    (red : PolyManyOne A B) (hB : InNP B) : InNP A := by
  rcases hB with ⟨V⟩
  rcases red.sizeBound with ⟨C₁, d₁, h₁⟩
  exact ⟨V.ofPolyManyOne red C₁ d₁ h₁⟩

/-- `NP^O` is closed downward under `PolyManyOne` on the problem side. -/
def NPOracleMachine.ofPolyManyOne {α β γ : Type*} [Sized α] [Sized β] [Sized γ]
    {A : α → Prop} {B : β → Prop} {O : γ → Prop}
    (red : PolyManyOne A B) (M : NPOracleMachine B O) (C₁ d₁ : ℕ)
    (h₁ : ∀ x, Sized.bitSize (red.map x) ≤ C₁ * (Sized.bitSize x + 1) ^ d₁) :
    NPOracleMachine A O where
  gen x w :=
    if w.length ≤ M.Cw * (Sized.bitSize (red.map x) + 1) ^ M.dw then
      M.gen (red.map x) w
    else none
  Cw := M.Cw * (C₁ + 1) ^ M.dw
  dw := d₁ * M.dw
  Cq := M.Cq * (C₁ + 1) ^ M.dq
  dq := max 1 d₁ * M.dq
  correct x := by
    rw [red.correct x, M.correct (red.map x)]
    constructor
    · rintro ⟨w, hw, qs, hgen, hO⟩
      refine ⟨w, le_trans hw ?_, qs, ?_, hO⟩
      · have hmap : Sized.bitSize (red.map x) + 1 ≤ (C₁ + 1) * (Sized.bitSize x + 1) ^ d₁ := by
          have hp : 1 ≤ (Sized.bitSize x + 1) ^ d₁ := Nat.one_le_pow d₁ _ (Nat.succ_pos _)
          have := h₁ x
          nlinarith
        calc M.Cw * (Sized.bitSize (red.map x) + 1) ^ M.dw
            ≤ M.Cw * ((C₁ + 1) * (Sized.bitSize x + 1) ^ d₁) ^ M.dw :=
              Nat.mul_le_mul_left M.Cw (Nat.pow_le_pow_left hmap M.dw)
          _ = M.Cw * (C₁ + 1) ^ M.dw * (Sized.bitSize x + 1) ^ (d₁ * M.dw) := by
              rw [mul_pow, ← pow_mul]; ring
      · simp [hw, hgen]
    · rintro ⟨w, _, qs, hgen, hO⟩
      split_ifs at hgen with hw
      exact ⟨w, hw, qs, hgen, hO⟩
  queryBound x w qs hgen := by
    split_ifs at hgen with hw
    have hqb := M.queryBound (red.map x) w qs hgen
    have harg : Sized.bitSize (red.map x) + w.length + 1 ≤
        (C₁ + 1) * (Sized.bitSize x + w.length + 1) ^ max 1 d₁ := by
      have h1x := h₁ x
      have hpow1 : Sized.bitSize x + 1 ≤ Sized.bitSize x + w.length + 1 := by omega
      have hpow_d1 : (Sized.bitSize x + 1) ^ d₁ ≤ (Sized.bitSize x + w.length + 1) ^ max 1 d₁ :=
        le_trans (Nat.pow_le_pow_left hpow1 d₁)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 d₁))
      have hpow_w : w.length + 1 ≤ (Sized.bitSize x + w.length + 1) ^ max 1 d₁ := by
        have h1 : w.length + 1 ≤ (Sized.bitSize x + w.length + 1) ^ 1 := by simp
        exact le_trans h1 (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left 1 d₁))
      calc Sized.bitSize (red.map x) + w.length + 1
          ≤ C₁ * (Sized.bitSize x + 1) ^ d₁ + (w.length + 1) := by omega
        _ ≤ C₁ * (Sized.bitSize x + w.length + 1) ^ max 1 d₁ +
              1 * (Sized.bitSize x + w.length + 1) ^ max 1 d₁ := by
            have := Nat.mul_le_mul_left C₁ hpow_d1
            omega
        _ = (C₁ + 1) * (Sized.bitSize x + w.length + 1) ^ max 1 d₁ := by ring
    have hbound : M.Cq * (Sized.bitSize (red.map x) + w.length + 1) ^ M.dq ≤
        M.Cq * (C₁ + 1) ^ M.dq * (Sized.bitSize x + w.length + 1) ^ (max 1 d₁ * M.dq) := by
      calc M.Cq * (Sized.bitSize (red.map x) + w.length + 1) ^ M.dq
          ≤ M.Cq * ((C₁ + 1) * (Sized.bitSize x + w.length + 1) ^ max 1 d₁) ^ M.dq :=
            Nat.mul_le_mul_left M.Cq (Nat.pow_le_pow_left harg M.dq)
        _ = M.Cq * (C₁ + 1) ^ M.dq * (Sized.bitSize x + w.length + 1) ^ (max 1 d₁ * M.dq) := by
            rw [mul_pow, ← pow_mul]; ring
    exact ⟨le_trans hqb.1 hbound, fun q hq => le_trans (hqb.2 q hq) hbound⟩

theorem InNPOracle.of_polyManyOne {α β γ : Type*} [Sized α] [Sized β] [Sized γ]
    {A : α → Prop} {B : β → Prop} {O : γ → Prop}
    (red : PolyManyOne A B) (hB : InNPOracle B O) : InNPOracle A O := by
  rcases hB with ⟨M⟩
  rcases red.sizeBound with ⟨C₁, d₁, h₁⟩
  exact ⟨M.ofPolyManyOne red C₁ d₁ h₁⟩

/-- `NP^{O₁} ⊆ NP^{O₂}` whenever `O₁ ⪯ₘ O₂`. -/
def NPOracleMachine.mapOracle {α β γ : Type*} [Sized α] [Sized β] [Sized γ]
    {A : α → Prop} {O₁ : β → Prop} {O₂ : γ → Prop}
    (M : NPOracleMachine A O₁) (red : PolyManyOne O₁ O₂) (Cr dr : ℕ)
    (hr : ∀ q, Sized.bitSize (red.map q) ≤ Cr * (Sized.bitSize q + 1) ^ dr) :
    NPOracleMachine A O₂ where
  gen x w := (M.gen x w).map (List.map red.map)
  Cw := M.Cw
  dw := M.dw
  Cq := max M.Cq (Cr * (M.Cq + 1) ^ dr)
  dq := max M.dq (M.dq * dr)
  correct x := by
    rw [M.correct x]
    constructor
    · rintro ⟨w, hw, qs, hgen, hO₁⟩
      refine ⟨w, hw, qs.map red.map, by simp [hgen], ?_⟩
      intro q' hq'
      rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
      exact (red.correct q).mp (hO₁ q hq)
    · rintro ⟨w, hw, qs', hgen', hO₂⟩
      cases hgen : M.gen x w with
      | none => simp [hgen] at hgen'
      | some qs =>
          simp only [hgen, Option.map_some, Option.some.injEq] at hgen'
          subst hgen'
          refine ⟨w, hw, qs, hgen, fun q hq => (red.correct q).mpr (hO₂ _ (List.mem_map_of_mem hq))⟩
  queryBound x w qs' hgen' := by
    cases hgen : M.gen x w with
    | none => simp [hgen] at hgen'
    | some qs =>
        simp only [hgen, Option.map_some, Option.some.injEq] at hgen'
        subst hgen'
        have hqb := M.queryBound x w qs hgen
        constructor
        · rw [List.length_map]
          exact le_trans hqb.1 (Nat.mul_le_mul (le_max_left _ _)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
        · intro q' hq'
          rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
          have hqsz : Sized.bitSize q + 1 ≤ (M.Cq + 1) * (Sized.bitSize x + w.length + 1) ^ M.dq := by
            have hp : 1 ≤ (Sized.bitSize x + w.length + 1) ^ M.dq :=
              Nat.one_le_pow M.dq _ (Nat.succ_pos _)
            have := hqb.2 q hq
            nlinarith
          calc Sized.bitSize (red.map q)
              ≤ Cr * (Sized.bitSize q + 1) ^ dr := hr q
            _ ≤ Cr * ((M.Cq + 1) * (Sized.bitSize x + w.length + 1) ^ M.dq) ^ dr :=
                Nat.mul_le_mul_left Cr (Nat.pow_le_pow_left hqsz dr)
            _ = Cr * (M.Cq + 1) ^ dr * (Sized.bitSize x + w.length + 1) ^ (M.dq * dr) := by
                rw [mul_pow, ← pow_mul]; ring
            _ ≤ max M.Cq (Cr * (M.Cq + 1) ^ dr) *
                  (Sized.bitSize x + w.length + 1) ^ max M.dq (M.dq * dr) :=
                Nat.mul_le_mul (le_max_right _ _)
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

theorem InNPOracle.map_oracle {α β γ : Type*} [Sized α] [Sized β] [Sized γ]
    {A : α → Prop} {O₁ : β → Prop} {O₂ : γ → Prop}
    (hA : InNPOracle A O₁) (red : PolyManyOne O₁ O₂) : InNPOracle A O₂ := by
  rcases hA with ⟨M⟩
  rcases red.sizeBound with ⟨Cr, dr, hr⟩
  exact ⟨M.mapOracle red Cr dr hr⟩

private def checkQueryList {β : Type*} [Sized β] {O : β → Prop} (V : NPVerifier O) :
    List β → List (List Bool) → Bool
  | [], [] => true
  | q :: qs, w :: ws =>
      decide (w.length ≤ V.C * (Sized.bitSize q + 1) ^ V.d) && V.verify q w &&
        checkQueryList V qs ws
  | _, _ => false

private lemma checkQueryList_eq_true {β : Type*} [Sized β] {O : β → Prop}
    (V : NPVerifier O) (qs : List β) (ws : List (List Bool)) :
    checkQueryList V qs ws = true → ∀ q ∈ qs, O q := by
  induction qs generalizing ws with
  | nil => intro _ q hq; simp at hq
  | cons q t ih =>
      cases ws with
      | nil => intro h; simp [checkQueryList] at h
      | cons w wt =>
          intro h x hx
          simp only [checkQueryList, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact (V.correct x).mpr ⟨w, h.1.1, h.1.2⟩
          · exact ih wt h.2 x hxt

private lemma exists_witnesses_for_queries {β : Type*} [Sized β] {O : β → Prop}
    (V : NPVerifier O) (B : ℕ) (qs : List β)
    (hO : ∀ q ∈ qs, O q) (hB : ∀ q ∈ qs, Sized.bitSize q ≤ B) :
    ∃ ws : List (List Bool),
      checkQueryList V qs ws = true ∧
      (ws.map fun w => 2 * w.length + 2).sum ≤ qs.length * (2 * V.C * (B + 1) ^ V.d + 2) := by
  induction qs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons q t ih =>
      rcases (V.correct q).mp (hO q (List.mem_cons_self ..)) with ⟨w, hw, hv⟩
      rcases ih (fun x hx => hO x (List.mem_cons_of_mem q hx))
                (fun x hx => hB x (List.mem_cons_of_mem q hx)) with ⟨ws, hchk, hsum⟩
      refine ⟨w :: ws, ?_, ?_⟩
      · simp [checkQueryList, hw, hv, hchk]
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hqB : Sized.bitSize q ≤ B := hB q (List.mem_cons_self ..)
        have hwB : w.length ≤ V.C * (B + 1) ^ V.d :=
          le_trans hw (Nat.mul_le_mul_left V.C (Nat.pow_le_pow_left (Nat.add_le_add_right hqB 1) V.d))
        nlinarith

/-- If `A ∈ NP^O` (positive queries) and `O ∈ NP`, then `A ∈ NP`. -/
theorem InNPOracle.to_inNP {α β : Type*} [Sized α] [Sized β]
    {A : α → Prop} {O : β → Prop}
    (hA : InNPOracle A O) (hO : InNP O) : InNP A := by
  rcases hA with ⟨M⟩
  rcases hO with ⟨V⟩
  -- Witness `w_all = encodeBitsPF w ++ encodeBitsListPF ws`
  let D := max 1 M.dw
  let K := M.Cw + 1
  let CqB := M.Cq * K ^ M.dq
  let dqB := D * M.dq
  let Ctot := (2 * M.Cw + 2) + CqB * (2 * V.C * (CqB + 1) ^ V.d + 2)
  let dtot := max D (dqB + dqB * V.d)
  refine ⟨{
    verify := fun x w_all =>
      match decodeBitsPF w_all with
      | some (w, rest) =>
          if w.length ≤ M.Cw * (Sized.bitSize x + 1) ^ M.dw then
            match decodeBitsListPF rest with
            | some (ws, []) =>
                match M.gen x w with
                | some qs => checkQueryList V qs ws
                | none => false
            | _ => false
          else false
      | none => false
    C := Ctot
    d := dtot
    correct := fun x => by
      rw [M.correct x]
      constructor
      · rintro ⟨w, hw, qs, hgen, hqs⟩
        have harg : Sized.bitSize x + w.length + 1 ≤ K * (Sized.bitSize x + 1) ^ D := by
          have h1 : Sized.bitSize x + 1 ≤ (Sized.bitSize x + 1) ^ D := by
            have : (Sized.bitSize x + 1) ^ 1 ≤ (Sized.bitSize x + 1) ^ D :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left 1 M.dw)
            simpa using this
          have h2 : w.length ≤ M.Cw * (Sized.bitSize x + 1) ^ D :=
            le_trans hw (Nat.mul_le_mul_left M.Cw
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 M.dw)))
          dsimp only [K]
          nlinarith
        have hqb := M.queryBound x w qs hgen
        have hqBound : M.Cq * (Sized.bitSize x + w.length + 1) ^ M.dq ≤
            CqB * (Sized.bitSize x + 1) ^ dqB := by
          dsimp only [CqB, dqB]
          calc M.Cq * (Sized.bitSize x + w.length + 1) ^ M.dq
              ≤ M.Cq * (K * (Sized.bitSize x + 1) ^ D) ^ M.dq :=
                Nat.mul_le_mul_left M.Cq (Nat.pow_le_pow_left harg M.dq)
            _ = M.Cq * K ^ M.dq * (Sized.bitSize x + 1) ^ (D * M.dq) := by
                rw [mul_pow, ← pow_mul]; ring
        have hqs_len : qs.length ≤ CqB * (Sized.bitSize x + 1) ^ dqB := le_trans hqb.1 hqBound
        have hqs_sz : ∀ q ∈ qs, Sized.bitSize q ≤ CqB * (Sized.bitSize x + 1) ^ dqB :=
          fun q hq => le_trans (hqb.2 q hq) hqBound
        rcases exists_witnesses_for_queries V (CqB * (Sized.bitSize x + 1) ^ dqB) qs hqs hqs_sz
          with ⟨ws, hchk, hsum⟩
        refine ⟨encodeBitsPF w ++ encodeBitsListPF ws, ?_, ?_⟩
        · rw [List.length_append, encodeBitsPF_length, encodeBitsListPF_length]
          have hpow1 : 1 ≤ (Sized.bitSize x + 1) ^ dqB := Nat.one_le_pow dqB _ (Nat.succ_pos _)
          have hB1 : CqB * (Sized.bitSize x + 1) ^ dqB + 1 ≤
              (CqB + 1) * (Sized.bitSize x + 1) ^ dqB := by nlinarith
          have hBpow : (CqB * (Sized.bitSize x + 1) ^ dqB + 1) ^ V.d ≤
              (CqB + 1) ^ V.d * (Sized.bitSize x + 1) ^ (dqB * V.d) := by
            calc (CqB * (Sized.bitSize x + 1) ^ dqB + 1) ^ V.d
                ≤ ((CqB + 1) * (Sized.bitSize x + 1) ^ dqB) ^ V.d :=
                  Nat.pow_le_pow_left hB1 V.d
              _ = (CqB + 1) ^ V.d * (Sized.bitSize x + 1) ^ (dqB * V.d) := by
                  rw [mul_pow, ← pow_mul]
          have hpow_tot1 : (Sized.bitSize x + 1) ^ D ≤ (Sized.bitSize x + 1) ^ dtot :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
          have hpow_tot2 : (Sized.bitSize x + 1) ^ (dqB + dqB * V.d) ≤ (Sized.bitSize x + 1) ^ dtot :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
          have hpow_tot0 : 1 ≤ (Sized.bitSize x + 1) ^ dtot := Nat.one_le_pow dtot _ (Nat.succ_pos _)
          have hwD : w.length ≤ M.Cw * (Sized.bitSize x + 1) ^ dtot :=
            le_trans hw (Nat.mul_le_mul_left M.Cw (le_trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 M.dw)) hpow_tot1))
          have hterm2 : qs.length * (2 * V.C * (CqB * (Sized.bitSize x + 1) ^ dqB + 1) ^ V.d + 2) ≤
              CqB * (2 * V.C * (CqB + 1) ^ V.d + 2) * (Sized.bitSize x + 1) ^ dtot := by
            have h1 : 2 * V.C * (CqB * (Sized.bitSize x + 1) ^ dqB + 1) ^ V.d + 2 ≤
                (2 * V.C * (CqB + 1) ^ V.d + 2) * (Sized.bitSize x + 1) ^ (dqB * V.d) := by
              have hp2 : 1 ≤ (Sized.bitSize x + 1) ^ (dqB * V.d) :=
                Nat.one_le_pow _ _ (Nat.succ_pos _)
              nlinarith
            calc qs.length * (2 * V.C * (CqB * (Sized.bitSize x + 1) ^ dqB + 1) ^ V.d + 2)
                ≤ (CqB * (Sized.bitSize x + 1) ^ dqB) *
                    ((2 * V.C * (CqB + 1) ^ V.d + 2) * (Sized.bitSize x + 1) ^ (dqB * V.d)) :=
                  Nat.mul_le_mul hqs_len h1
              _ = CqB * (2 * V.C * (CqB + 1) ^ V.d + 2) *
                    (Sized.bitSize x + 1) ^ (dqB + dqB * V.d) := by
                  rw [pow_add]; ring
              _ ≤ CqB * (2 * V.C * (CqB + 1) ^ V.d + 2) * (Sized.bitSize x + 1) ^ dtot :=
                  Nat.mul_le_mul_left _ hpow_tot2
          dsimp only [Ctot]
          nlinarith
        · rw [decodeBitsPF_encodeBitsPF]
          simp only [hw, ↓reduceIte]
          have hdec := decodeBitsListPF_encodeBitsListPF ws []
          rw [List.append_nil] at hdec
          simp only [hdec, hgen, hchk]
      · rintro ⟨w_all, _, hv⟩
        cases h1 : decodeBitsPF w_all with
        | none => rw [h1] at hv; simp at hv
        | some p1 =>
            rw [h1] at hv
            rcases p1 with ⟨w, rest⟩
            simp only at hv
            split_ifs at hv with hw
            · cases h2 : decodeBitsListPF rest with
              | none => rw [h2] at hv; simp at hv
              | some p2 =>
                  rw [h2] at hv
                  rcases p2 with ⟨ws, tail⟩
                  cases tail with
                  | nil =>
                      cases hgen : M.gen x w with
                      | none => simp [hgen] at hv
                      | some qs =>
                          simp only [hgen] at hv
                          exact ⟨w, hw, qs, hgen, checkQueryList_eq_true V qs ws hv⟩
                  | cons _ _ => simp at hv }⟩

/-! ## Section 6.1: Corollary 20 (`cor:root-sign`, `cor:ch`) -/

/-- Multiply two nonzero Gaussian integers `IntVec2`. -/
def mulIntVec2 (u v : IntVec2) : IntVec2 where
  a := u.a * v.a - u.b * v.b
  b := u.a * v.b + u.b * v.a
  nonzero := by
    by_contra h
    push Not at h
    have hsq : (u.a ^ 2 + u.b ^ 2) * (v.a ^ 2 + v.b ^ 2) = 0 := by
      have : (u.a * v.a - u.b * v.b) ^ 2 + (u.a * v.b + u.b * v.a) ^ 2 =
          (u.a ^ 2 + u.b ^ 2) * (v.a ^ 2 + v.b ^ 2) := by ring
      rw [← this, h.1, h.2]; norm_num
    have hu : 0 < u.a ^ 2 + u.b ^ 2 := by
      rcases u.nonzero with ha | hb
      · have := sq_pos_of_ne_zero ha; nlinarith [sq_nonneg u.b]
      · have := sq_pos_of_ne_zero hb; nlinarith [sq_nonneg u.a]
    have hv : 0 < v.a ^ 2 + v.b ^ 2 := by
      rcases v.nonzero with ha | hb
      · have := sq_pos_of_ne_zero ha; nlinarith [sq_nonneg v.b]
      · have := sq_pos_of_ne_zero hb; nlinarith [sq_nonneg v.a]
    nlinarith

lemma mulIntVec2_normSq (u v : IntVec2) :
    (mulIntVec2 u v).normSq = u.normSq * v.normSq := by
  have hZ : ((mulIntVec2 u v).normSq : ℤ) = (u.normSq : ℤ) * (v.normSq : ℤ) := by
    unfold IntVec2.normSq mulIntVec2
    push_cast
    simp only [sq_abs]
    ring
  exact_mod_cast hZ

lemma mulIntVec2_len (u v : IntVec2) :
    (mulIntVec2 u v).len = u.len * v.len := by
  rw [IntVec2.len_eq_sqrt_normSq, IntVec2.len_eq_sqrt_normSq, IntVec2.len_eq_sqrt_normSq,
    mulIntVec2_normSq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Unit Gaussian integer `(1, 0)`. -/
def oneIntVec2 : IntVec2 := ⟨1, 0, Or.inl one_ne_zero⟩

lemma oneIntVec2_normSq : oneIntVec2.normSq = 1 := by
  unfold oneIntVec2 IntVec2.normSq; norm_num

lemma oneIntVec2_len : oneIntVec2.len = 1 := by
  rw [IntVec2.len_eq_sqrt_normSq, oneIntVec2_normSq]; norm_num

/-- Product of selected Gaussian integers `∏_{e} u_e^{sel e}` as a single `IntVec2`. -/
def prodSelectedIntVec2 {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) : IntVec2 :=
  (List.finRange m).foldl (fun acc e => if sel e then mulIntVec2 acc (vecs e) else acc) oneIntVec2

private lemma foldl_mulIntVec2_len {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool)
    (l : List (Fin m)) (acc : IntVec2) :
    (l.foldl (fun a e => if sel e then mulIntVec2 a (vecs e) else a) acc).len =
      acc.len * (l.map fun e => if sel e then (vecs e).len else 1).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
      split_ifs with h
      · rw [mulIntVec2_len, mul_assoc]
      · rw [one_mul]

private lemma foldl_mulIntVec2_normSq {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool)
    (l : List (Fin m)) (acc : IntVec2) :
    (l.foldl (fun a e => if sel e then mulIntVec2 a (vecs e) else a) acc).normSq =
      acc.normSq * (l.map fun e => if sel e then (vecs e).normSq else 1).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
      split_ifs with h
      · rw [mulIntVec2_normSq, mul_assoc]
      · rw [one_mul]

lemma prodSelectedIntVec2_len {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) :
    (prodSelectedIntVec2 vecs sel).len =
      ∏ e : Fin m, if sel e then (vecs e).len else 1 := by
  unfold prodSelectedIntVec2
  rw [foldl_mulIntVec2_len, oneIntVec2_len, one_mul]
  rw [← List.ofFn_eq_map, List.prod_ofFn]

lemma prodSelectedIntVec2_normSq {m : ℕ} (vecs : Fin m → IntVec2) (sel : Fin m → Bool) :
    (prodSelectedIntVec2 vecs sel).normSq =
      ∏ e : Fin m, if sel e then (vecs e).normSq else 1 := by
  unfold prodSelectedIntVec2
  rw [foldl_mulIntVec2_normSq, oneIntVec2_normSq, one_mul]
  rw [← List.ofFn_eq_map, List.prod_ofFn]

private lemma s6_natBitLen_mul_le (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
      have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' h1 h2
          _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; ring_nf
      have hlog : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
        Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) hmul
      omega

private lemma s6_natBitLen_add_le (a b : ℕ) : natBitLen (a + b) ≤ max (natBitLen a) (natBitLen b) + 1 := by
  unfold natBitLen
  by_cases hab : a + b = 0
  · rw [hab]; simp
  · have ha : a < 2 ^ (max (Nat.log 2 a) (Nat.log 2 b) + 1) :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) a)
        (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (le_max_left _ _) 1))
    have hb : b < 2 ^ (max (Nat.log 2 a) (Nat.log 2 b) + 1) :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) b)
        (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (le_max_right _ _) 1))
    have hsum : a + b < 2 ^ (max (Nat.log 2 a) (Nat.log 2 b) + 2) := by
      have : 2 ^ (max (Nat.log 2 a) (Nat.log 2 b) + 2) =
          2 ^ (max (Nat.log 2 a) (Nat.log 2 b) + 1) + 2 ^ (max (Nat.log 2 a) (Nat.log 2 b) + 1) := by
        rw [pow_succ]; omega
      omega
    have hlog := Nat.log_lt_of_lt_pow hab hsum
    omega

private lemma s6_natBitLen_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

private lemma natBitLen_normSq_le (u : IntVec2) : natBitLen u.normSq ≤ 2 * intVec2BitLen u := by
  unfold IntVec2.normSq intVec2BitLen intBitLen
  have h1 := s6_natBitLen_add_le (u.a.natAbs ^ 2) (u.b.natAbs ^ 2)
  have h2 : natBitLen (u.a.natAbs ^ 2) ≤ 2 * natBitLen u.a.natAbs := by
    rw [sq]; have := s6_natBitLen_mul_le u.a.natAbs u.a.natAbs; omega
  have h3 : natBitLen (u.b.natAbs ^ 2) ≤ 2 * natBitLen u.b.natAbs := by
    rw [sq]; have := s6_natBitLen_mul_le u.b.natAbs u.b.natAbs; omega
  omega

private lemma intVec2BitLen_le_normSq (u : IntVec2) :
    intVec2BitLen u ≤ 2 * natBitLen u.normSq + 2 := by
  unfold intVec2BitLen intBitLen
  have ha : u.a.natAbs ≤ u.normSq := by
    unfold IntVec2.normSq; nlinarith [Nat.zero_le (u.b.natAbs ^ 2)]
  have hb : u.b.natAbs ≤ u.normSq := by
    unfold IntVec2.normSq; nlinarith [Nat.zero_le (u.a.natAbs ^ 2)]
  have h1 := s6_natBitLen_mono ha
  have h2 := s6_natBitLen_mono hb
  omega

private lemma natBitLen_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    natBitLen (∏ i ∈ s, f i) ≤ 1 + ∑ i ∈ s, natBitLen (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [natBitLen]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hmul := s6_natBitLen_mul_le (f a) (∏ i ∈ s, f i)
      omega

private lemma twosComplement_natAbs_le {W : ℕ} (bits : Fin W → Bool) :
    (twosComplement bits).natAbs ≤ 2 ^ W := by
  unfold twosComplement
  by_cases hW : W = 0
  · simp [hW]
  · rw [dif_neg hW]
    set S1 : ℤ := ∑ i : Fin (W - 1), if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0
    set S2 : ℤ := if bits ⟨W - 1, by omega⟩ then (2 : ℤ) ^ (W - 1) else 0
    have hsum_nonneg : (0 : ℤ) ≤ S1 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have hsum_lt : S1 < (2 : ℤ) ^ (W - 1) := by
      have hle : S1 ≤ ∑ i : Fin (W - 1), (2 : ℤ) ^ i.1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; positivity]
      have hgeom : ∀ n : ℕ, (∑ i : Fin n, (2 : ℤ) ^ i.1) + 1 = (2 : ℤ) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith [pow_succ (2 : ℤ) n]
      linarith [hgeom (W - 1)]
    have hpow : (2 : ℤ) ^ (W - 1) ≤ (2 : ℤ) ^ W :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hS2_lo : (0 : ℤ) ≤ S2 := by dsimp only [S2]; split_ifs <;> positivity
    have hS2_hi : S2 ≤ (2 : ℤ) ^ (W - 1) := by dsimp only [S2]; split_ifs <;> [exact le_rfl; positivity]
    have habs : (S1 - S2).natAbs ≤ 2 ^ W := by
      rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
      push_cast
      constructor <;> linarith
    exact habs

private lemma intBitLen_twosComplement_le {W : ℕ} (bits : Fin W → Bool) :
    intBitLen (twosComplement bits) ≤ W + 2 := by
  unfold intBitLen natBitLen
  have h1 := twosComplement_natAbs_le bits
  have h2 : Nat.log 2 (twosComplement bits).natAbs ≤ W := by
    calc Nat.log 2 (twosComplement bits).natAbs
        ≤ Nat.log 2 (2 ^ W) := Nat.log_mono_right h1
      _ = W := Nat.log_pow (by norm_num) W
  omega

/-- Convert one row `j` of a `WeakRowSystem` (evaluated on witness `w`) into a `PlanarSqrtSumInstance`. -/
def weakRowToPlanarSqrtSum (S : WeakRowSystem) (w : Fin S.circuit.numInputs → Bool)
    (j : Fin S.k) : PlanarSqrtSumInstance where
  terms := (S.rowTerms j).map fun term =>
    let wireVal (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool :=
      S.circuit.evalWire w idx.1 idx.2
    let h : ℤ := twosComplement (fun b => wireVal (term.coeffWires b))
    let p : IntVec2 := prodSelectedIntVec2 S.vecs (fun e => wireVal (term.alphaWires e))
    ⟨h, p.a, p.b, p.nonzero⟩

lemma weakRowToPlanarSqrtSum_accepted_iff (S : WeakRowSystem)
    (w : Fin S.circuit.numInputs → Bool) (j : Fin S.k) :
    PlanarSqrtSum.Accepted (weakRowToPlanarSqrtSum S w j) ↔ 0 ≤ S.evalRow w j := by
  unfold PlanarSqrtSum.Accepted weakRowToPlanarSqrtSum WeakRowSystem.evalRow
  simp only [List.map_map]
  suffices h : (List.map ((fun t : PlanarSqrtSumTerm =>
      (t.coeff : ℝ) * Real.sqrt ((t.a : ℝ) ^ 2 + (t.b : ℝ) ^ 2)) ∘
      fun term =>
        let wireVal (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool :=
          S.circuit.evalWire w idx.1 idx.2
        let h : ℤ := twosComplement (fun b => wireVal (term.coeffWires b))
        let p : IntVec2 := prodSelectedIntVec2 S.vecs (fun e => wireVal (term.alphaWires e))
        ⟨h, p.a, p.b, p.nonzero⟩) (S.rowTerms j)) =
      List.map (fun term =>
        let wireVal (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool :=
          S.circuit.evalWire w idx.1 idx.2
        let h : ℤ := twosComplement (fun b => wireVal (term.coeffWires b))
        let prod : ℝ := ∏ e : Fin S.m,
          if wireVal (term.alphaWires e) then (S.vecs e).len else 1
        (h : ℝ) * prod) (S.rowTerms j) by
    rw [h]
  apply List.map_congr_left
  intro term _
  simp only [Function.comp_apply]
  congr 1
  exact prodSelectedIntVec2_len S.vecs _

lemma weakRowToPlanarSqrtSum_bitSize (S : WeakRowSystem)
    (w : Fin S.circuit.numInputs → Bool) (j : Fin S.k) :
    Sized.bitSize (weakRowToPlanarSqrtSum S w j) ≤ 7 * (Sized.bitSize S + 1) ^ 2 := by
  change 1 + (((S.rowTerms j).map _).map _).sum ≤ 7 * (Sized.bitSize S + 1) ^ 2
  rw [List.map_map]
  have hterm : ∀ term ∈ S.rowTerms j,
      let wireVal (idx : Fin (S.circuit.numInputs + S.circuit.numGates)) : Bool :=
        S.circuit.evalWire w idx.1 idx.2
      let h : ℤ := twosComplement (fun b => wireVal (term.coeffWires b))
      let p : IntVec2 := prodSelectedIntVec2 S.vecs (fun e => wireVal (term.alphaWires e))
      intBitLen h + intBitLen p.a + intBitLen p.b + 1 ≤ 6 * (Sized.bitSize S + 1) := by
    intro term _
    dsimp only
    set p := prodSelectedIntVec2 S.vecs (fun e => S.circuit.evalWire w (term.alphaWires e).1 (term.alphaWires e).2)
    have hh : intBitLen (twosComplement (fun b => S.circuit.evalWire w (term.coeffWires b).1 (term.coeffWires b).2)) ≤
        S.coeffWidth + 2 := intBitLen_twosComplement_le _
    have hp1 : intVec2BitLen p ≤ 2 * natBitLen p.normSq + 2 := intVec2BitLen_le_normSq p
    have hp2 : natBitLen p.normSq ≤ 1 + ∑ e : Fin S.m, natBitLen (if S.circuit.evalWire w (term.alphaWires e).1 (term.alphaWires e).2 then (S.vecs e).normSq else 1) := by
      rw [prodSelectedIntVec2_normSq]
      exact natBitLen_prod_le Finset.univ _
    have hp3 : (∑ e : Fin S.m, natBitLen (if S.circuit.evalWire w (term.alphaWires e).1 (term.alphaWires e).2 then (S.vecs e).normSq else 1)) ≤
        2 * ∑ e : Fin S.m, intVec2BitLen (S.vecs e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      split_ifs
      · exact natBitLen_normSq_le (S.vecs e)
      · unfold natBitLen intVec2BitLen intBitLen; simp; omega
    have hcoeff : S.coeffWidth ≤ Sized.bitSize S := by
      change S.coeffWidth ≤ 1 + S.m + S.k + S.coeffWidth + _ + _ + _; omega
    have hvecs : (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) ≤ Sized.bitSize S := by
      change (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) ≤ 1 + S.m + S.k + S.coeffWidth +
        (∑ e : Fin S.m, intVec2BitLen (S.vecs e)) + _ + _; omega
    unfold intVec2BitLen at hp1
    have hS_pos : 1 ≤ Sized.bitSize S := by
      change 1 ≤ 1 + S.m + S.k + S.coeffWidth + _ + _ + _; omega
    have hp_tot : intBitLen p.a + intBitLen p.b ≤ 4 * Sized.bitSize S + 4 := by
      have h1 : natBitLen p.normSq ≤ 1 + 2 * Sized.bitSize S := by omega
      omega
    omega
  have hsum_le : ∀ (l : List (RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth))
      (f : RowTermSpec (S.circuit.numInputs + S.circuit.numGates) S.m S.coeffWidth → ℕ),
      (∀ t ∈ l, f t ≤ 6 * (Sized.bitSize S + 1)) →
      (l.map f).sum ≤ l.length * (6 * (Sized.bitSize S + 1)) := by
    intro l f hf
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hf a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
        nlinarith
  have hlen : (S.rowTerms j).length ≤ Sized.bitSize S := by
    have h1 : (S.rowTerms j).length ≤ (S.rowTerms j).length * (S.coeffWidth + S.m + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (S.rowTerms j).length * (S.coeffWidth + S.m + 1) ≤
        ∑ i : Fin S.k, (S.rowTerms i).length * (S.coeffWidth + S.m + 1) :=
      Finset.single_le_sum (f := fun i : Fin S.k => (S.rowTerms i).length * (S.coeffWidth + S.m + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    change (S.rowTerms j).length ≤ 1 + S.m + S.k + S.coeffWidth + _ + _ +
      ∑ i : Fin S.k, (S.rowTerms i).length * (S.coeffWidth + S.m + 1)
    omega
  have hmain := hsum_le (S.rowTerms j) _ hterm
  calc 1 + ((S.rowTerms j).map _).sum
      ≤ 1 + (S.rowTerms j).length * (6 * (Sized.bitSize S + 1)) := Nat.add_le_add_left hmain 1
    _ ≤ 7 * (Sized.bitSize S + 1) ^ 2 := by nlinarith

/-- `WeakRowSystem ∈ NP^{PlanarSqrtSum}` (Corollary 20, proof sketch). -/
def weakRow_in_np_planarSqrtSum :
    NPOracleMachine WeakRowSystem.Accepted PlanarSqrtSum.Accepted where
  gen S w :=
    if _hlen : w.length = S.circuit.numInputs then
      let wf : Fin S.circuit.numInputs → Bool := fun i => w.getD i.1 false
      if S.circuit.evalWire wf S.accWire.1 S.accWire.2 = true then
        some (List.ofFn (weakRowToPlanarSqrtSum S wf))
      else none
    else none
  Cw := 1
  dw := 1
  Cq := 7
  dq := 2
  correct S := by
    unfold WeakRowSystem.Accepted
    constructor
    · rintro ⟨wf, hacc, hrows⟩
      refine ⟨List.ofFn wf, ?_, List.ofFn (weakRowToPlanarSqrtSum S wf), ?_, ?_⟩
      · rw [List.length_ofFn]
        have h1 : S.circuit.numInputs ≤ Sized.bitSize S := by
          change S.circuit.numInputs ≤ 1 + S.m + S.k + S.coeffWidth + _ +
            (1 + S.circuit.numInputs + S.circuit.numGates) + _
          omega
        simp; omega
      · have hlen : (List.ofFn wf).length = S.circuit.numInputs := List.length_ofFn
        have hwf : (fun i : Fin S.circuit.numInputs => (List.ofFn wf).getD i.1 false) = wf := by
          funext i
          simp [List.getD_eq_getElem?_getD]
        simp only [hlen, ↓reduceDIte, hwf, hacc, ↓reduceIte]
      · intro q hq
        rw [List.mem_ofFn] at hq
        rcases hq with ⟨j, rfl⟩
        exact (weakRowToPlanarSqrtSum_accepted_iff S wf j).mpr (hrows j)
    · rintro ⟨w, _, qs, hgen, hqs⟩
      dsimp only at hgen
      by_cases hlen : w.length = S.circuit.numInputs
      · simp only [hlen, ↓reduceDIte] at hgen
        by_cases hacc : S.circuit.evalWire (fun i => w.getD i.1 false) S.accWire.1 S.accWire.2 = true
        · simp only [hacc, ↓reduceIte, Option.some.injEq] at hgen
          subst hgen
          let wf : Fin S.circuit.numInputs → Bool := fun i => w.getD i.1 false
          refine ⟨wf, hacc, fun j => ?_⟩
          have hmem : weakRowToPlanarSqrtSum S wf j ∈ List.ofFn (weakRowToPlanarSqrtSum S wf) :=
            List.mem_ofFn.mpr ⟨j, rfl⟩
          exact (weakRowToPlanarSqrtSum_accepted_iff S wf j).mp (hqs _ hmem)
        · simp only [hacc] at hgen; cases hgen
      · simp only [hlen, ↓reduceDIte] at hgen; cases hgen
  queryBound S w qs hgen := by
    dsimp only at hgen
    by_cases hlen : w.length = S.circuit.numInputs
    · simp only [hlen, ↓reduceDIte] at hgen
      by_cases hacc : S.circuit.evalWire (fun i => w.getD i.1 false) S.accWire.1 S.accWire.2 = true
      · simp only [hacc, ↓reduceIte, Option.some.injEq] at hgen
        subst hgen
        have hk : S.k ≤ Sized.bitSize S := by
          change S.k ≤ 1 + S.m + S.k + S.coeffWidth + _ + _ + _; omega
        constructor
        · rw [List.length_ofFn]
          nlinarith
        · intro q hq
          rw [List.mem_ofFn] at hq
          rcases hq with ⟨j, rfl⟩
          have hsz := weakRowToPlanarSqrtSum_bitSize S (fun i => w.getD i.1 false) j
          have hle : Sized.bitSize S + 1 ≤ Sized.bitSize S + w.length + 1 := by omega
          exact le_trans hsz (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hle 2))
      · simp only [hacc] at hgen; cases hgen
    · simp only [hlen, ↓reduceDIte] at hgen; cases hgen

/-- **Corollary 20(a)**: `PlanarSqrtSum ⪯ₘ CONN`. -/
def corollary_20_planarSqrtSum_le_conn : PolyManyOne PlanarSqrtSum.Accepted CONN.Accepted :=
  planarSqrtSum_le_conn

/-- **Corollary 20(b)**: `CONN ∈ NP^{PlanarSqrtSum}`. -/
theorem corollary_20_conn_in_np_planarSqrtSum :
    InNPOracle CONN.Accepted PlanarSqrtSum.Accepted :=
  InNPOracle.of_polyManyOne (conn_le_plletr.trans plletr_to_weakRow_poly)
    ⟨weakRow_in_np_planarSqrtSum⟩

/-- **Corollary 20(c)**: `CONN ∈ NP ↔ PlanarSqrtSum ∈ NP`. -/
theorem corollary_20_conn_in_np_iff :
    InNP CONN.Accepted ↔ InNP PlanarSqrtSum.Accepted :=
  ⟨fun h => InNP.of_polyManyOne corollary_20_planarSqrtSum_le_conn h,
   fun h => corollary_20_conn_in_np_planarSqrtSum.to_inNP h⟩

/-- **Corollary 20(d)**: `CONN` is `NP`-hard (`SAT ⪯ₘ CONN`). -/
def corollary_20_sat_le_conn : PolyManyOne CNF.Satisfiable CONN.Accepted :=
  sat_le_conn

/-- **Corollary 20(e)**: `PlanarSqrtSum ⪯ₘ PosSLP`. -/
def corollary_20_planarSqrtSum_le_posSLP : PolyManyOne PlanarSqrtSum.Accepted PosSLP.Accepted :=
  planarSqrtSum_le_posSLP_poly

/-- **Corollary 20(f)**: `CONN ∈ NP^{PosSLP}`. -/
theorem corollary_20_conn_in_np_posSLP :
    InNPOracle CONN.Accepted PosSLP.Accepted :=
  corollary_20_conn_in_np_planarSqrtSum.map_oracle corollary_20_planarSqrtSum_le_posSLP

/-- **Corollary 20(g) (`∃ℝ` barrier)**:
`CONN` is not `∃ℝ`-hard under polynomial-time many-one reductions unless `∃ℝ ⊆ NP^{PosSLP}`
(stated for any decision problem `E` reducing to `CONN`). -/
theorem corollary_20_not_etr_hard_unless {γ : Type*} [Sized γ] (E : γ → Prop)
    (hred : PolyManyOne E CONN.Accepted) : InNPOracle E PosSLP.Accepted :=
  corollary_20_conn_in_np_posSLP.of_polyManyOne hred

/-! ## Section 6.2: Theorem 21 (`cor:translations` — Translations Only) -/

/-- Pure translation `x ↦ x + t` as a `PlaneRigidMotion` (`rot = (1, 0)`). -/
noncomputable def planeTranslation (t : Schoenflies.Plane) : PlaneRigidMotion where
  rot := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  rot_unit := by simp
  trans := t

/-- **Translations-only `CONN` acceptance**:
Specialization of `CONN.Accepted` ([`ConnLean.Spec`]) allowing only translations (`rot = (1, 0)`). -/
def CONN.TranslationAccepted (inst : ConnInstance) : Prop :=
  ∃ t : Fin inst.n → Schoenflies.Plane,
    let M : Fin inst.n → PlaneRigidMotion := fun i => planeTranslation (t i)
    (∀ i j : Fin inst.n, i ≠ j →
      Disjoint ((M i).apply '' (inst.pieces i).interior)
               ((M j).apply '' (inst.pieces j).interior)) ∧
    IsConnected (_root_.interior (⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region))

/-- Translations-only acceptance on a normalized `CONN` instance. -/
def ConnTranslationAccepted (inst : NormalizedConnInstance) : Prop :=
  ∃ t : Fin inst.n → ℂ,
    IsConnectedAssembly inst ⟨t, fun _ => 1, fun _ => by simp⟩

lemma CONN.TranslationAccepted_scale (c : ℚ) (hc : 0 < c) (inst : ConnInstance) :
    CONN.TranslationAccepted (inst.scale c hc) ↔ CONN.TranslationAccepted inst := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  let f : Schoenflies.Plane ≃ₜ Schoenflies.Plane := Homeomorph.smulOfNeZero (c : ℝ) hcR
  have hcomm : ∀ (t : Schoenflies.Plane) (x : Schoenflies.Plane),
      (planeTranslation ((c : ℝ) • t)).apply ((c : ℝ) • x) =
      (c : ℝ) • (planeTranslation t).apply x := by
    intro t x
    ext k; fin_cases k <;> simp [planeTranslation, PlaneRigidMotion.apply]
  have hcomm_inv : ∀ (t : Schoenflies.Plane) (x : Schoenflies.Plane),
      (planeTranslation ((c : ℝ)⁻¹ • t)).apply x =
      (c : ℝ)⁻¹ • (planeTranslation t).apply ((c : ℝ) • x) := by
    intro t x
    ext k; fin_cases k <;>
      simp [planeTranslation, PlaneRigidMotion.apply] <;>
      field_simp [hcR]
  constructor
  · rintro ⟨t, hdisj, hconn⟩
    refine ⟨fun i => (c : ℝ)⁻¹ • t i, ?_, ?_⟩
    · intro i j hij
      have hd := hdisj i j hij
      dsimp only [ConnInstance.scale] at hd
      rw [RatSimplePolygon.interior_scale c hc, RatSimplePolygon.interior_scale c hc] at hd
      have himg : ∀ k, (planeTranslation ((c : ℝ)⁻¹ • t k)).apply '' (inst.pieces k).interior =
          f.symm '' ((planeTranslation (t k)).apply '' ((fun x : Schoenflies.Plane => (c : ℝ) • x) '' (inst.pieces k).interior)) := by
        intro k; ext y; simp only [Set.mem_image, f, Homeomorph.smulOfNeZero_symm_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(planeTranslation (t k)).apply ((c : ℝ) • x),
            ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, rfl⟩, (hcomm_inv (t k) x).symm⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          exact ⟨x, hx, hcomm_inv (t k) x⟩
      rw [himg i, himg j]
      exact Set.disjoint_image_of_injective f.symm.injective hd
    · have hunion : (⋃ i : Fin inst.n, (planeTranslation ((c : ℝ)⁻¹ • t i)).apply '' (inst.pieces i).region) =
          f.symm '' (⋃ i : Fin inst.n, (planeTranslation (t i)).apply '' ((inst.scale c hc).pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        rw [show ((inst.scale c hc).pieces i).region = (fun x : Schoenflies.Plane => (c : ℝ) • x) '' (inst.pieces i).region from
          RatSimplePolygon.region_scale c hc (inst.pieces i)]
        ext y; simp only [Set.mem_image, f, Homeomorph.smulOfNeZero_symm_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(planeTranslation (t i)).apply ((c : ℝ) • x),
            ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, rfl⟩, (hcomm_inv (t i) x).symm⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          exact ⟨x, hx, hcomm_inv (t i) x⟩
      rw [hunion, ← f.symm.image_interior]
      exact hconn.image _ f.symm.continuous.continuousOn
  · rintro ⟨t, hdisj, hconn⟩
    refine ⟨fun i => (c : ℝ) • t i, ?_, ?_⟩
    · intro i j hij
      have himg : ∀ k, (planeTranslation ((c : ℝ) • t k)).apply '' ((inst.scale c hc).pieces k).interior =
          f '' ((planeTranslation (t k)).apply '' (inst.pieces k).interior) := by
        intro k
        rw [show ((inst.scale c hc).pieces k).interior = (fun x : Schoenflies.Plane => (c : ℝ) • x) '' (inst.pieces k).interior from
          RatSimplePolygon.interior_scale c hc (inst.pieces k)]
        ext y; simp only [Set.mem_image, f, Homeomorph.smulOfNeZero_apply]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(planeTranslation (t k)).apply x, ⟨x, hx, rfl⟩, (hcomm (t k) x).symm⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, hcomm (t k) x⟩
      rw [himg i, himg j]
      exact Set.disjoint_image_of_injective f.injective (hdisj i j hij)
    · have hunion : (⋃ i : Fin inst.n, (planeTranslation ((c : ℝ) • t i)).apply '' ((inst.scale c hc).pieces i).region) =
          f '' (⋃ i : Fin inst.n, (planeTranslation (t i)).apply '' (inst.pieces i).region) := by
        rw [Set.image_iUnion]
        congr 1; funext i
        rw [show ((inst.scale c hc).pieces i).region = (fun x : Schoenflies.Plane => (c : ℝ) • x) '' (inst.pieces i).region from
          RatSimplePolygon.region_scale c hc (inst.pieces i)]
        ext y; simp only [Set.mem_image, f, Homeomorph.smulOfNeZero_apply]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(planeTranslation (t i)).apply x, ⟨x, hx, rfl⟩, (hcomm (t i) x).symm⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(c : ℝ) • x, ⟨x, hx, rfl⟩, hcomm (t i) x⟩
      change IsConnected (_root_.interior (⋃ i : Fin inst.n, (planeTranslation ((c : ℝ) • t i)).apply '' ((inst.scale c hc).pieces i).region))
      rw [hunion, ← f.image_interior]
      exact hconn.image _ f.continuous.continuousOn

lemma CONN.TranslationAccepted_iff_contactConnected (inst : ConnInstance) :
    CONN.TranslationAccepted inst ↔
      ∃ t : Fin inst.n → Schoenflies.Plane,
        let M : Fin inst.n → PlaneRigidMotion := fun i => planeTranslation (t i)
        (∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt) ∧
        contactConnected (fun i => (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon) := by
  unfold CONN.TranslationAccepted
  constructor <;> rintro ⟨t, hdisj, hconn⟩
  · let M : Fin inst.n → PlaneRigidMotion := fun i => planeTranslation (t i)
    have hdisj' : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt := by
      intro i j hij
      rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneRigidMotion.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    rw [← hreg] at hconn
    exact ⟨t, hdisj', (segment_contact_graph_iff (by have := inst.hn; omega) _ hdisj').mp hconn⟩
  · let M : Fin inst.n → PlaneRigidMotion := fun i => planeTranslation (t i)
    have hdisj' : ∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).apply '' (inst.pieces i).interior)
                 ((M j).apply '' (inst.pieces j).interior) := by
      intro i j hij
      change Disjoint ((M i).apply '' (inst.pieces i).toSimplePolygon.polyInt)
                      ((M j).apply '' (inst.pieces j).toSimplePolygon.polyInt)
      rw [← PlaneRigidMotion.polyInt_mapSimplePolygon, ← PlaneRigidMotion.polyInt_mapSimplePolygon]
      exact hdisj i j hij
    have hreg : (⋃ i : Fin inst.n, ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyRegion) =
        ⋃ i : Fin inst.n, (M i).apply '' (inst.pieces i).region := by
      congr 1; funext i
      exact PlaneRigidMotion.polyRegion_mapSimplePolygon (M i) (inst.pieces i).toSimplePolygon
    refine ⟨t, hdisj', ?_⟩
    rw [← hreg]
    exact (segment_contact_graph_iff (by have := inst.hn; omega) _ hdisj).mpr hconn

/-- Normalization preserves translations-only connected assemblies. -/
theorem normalizeConn_translationAccepted_iff (inst : ConnInstance) :
    ConnTranslationAccepted (normalizeConn inst) ↔ CONN.TranslationAccepted inst := by
  set D := commonDenom inst
  have hD : 0 < D := commonDenom_pos inst
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  rw [← CONN.TranslationAccepted_scale (D : ℚ) hDQ inst, CONN.TranslationAccepted_iff_contactConnected]
  have hrtg_symm : ∀ {α : Type} (R : α → α → Prop), (∀ x y, R x y → R y x) →
      ∀ (a0 : α), (∀ i, Relation.ReflTransGen R a0 i) ↔ (∀ i j, Relation.ReflTransGen R i j) := by
    intro α R hsymm a0
    constructor
    · intro h i j
      have hi : Relation.ReflTransGen R i a0 := by
        have hinv := h i
        induction hinv with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih
      exact hi.trans (h j)
    · intro h i; exact h a0 i
  have hM_iff : ∀ M : Fin inst.n → PlaneRigidMotion,
      IsConnectedAssembly (normalizeConn inst) (rigidMotionsToPlacement M) ↔
      (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) ∧
      contactConnected (fun i =>
        (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon) := by
    intro M
    let Q : (i : Fin inst.n) → Schoenflies.ClosedPolygon (inst.pieces i).m := fun i =>
      orientedScaledClosedPoly hD (inst.pieces i)
    have hQ_spec : ∀ i : Fin inst.n,
        (∀ k, (Q i).vertex k = gaussianIntToPlane (orientedScaledVerts D (inst.pieces i) k)) ∧
        (Q i).carrier = ((inst.scale (D : ℚ) hDQ).pieces i).poly.carrier ∧
        Schoenflies.inside (Q i).carrier = ((inst.scale (D : ℚ) hDQ).pieces i).interior ∧
        IsCCW (Q i) := fun i =>
      orientedScaledClosedPoly_spec hD (inst.pieces i) (vert_den_dvd_commonDenom inst i)
    have hdisj_iff : InteriorDisjoint (normalizeConn inst) (rigidMotionsToPlacement M) ↔
        ∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt := by
      constructor <;> intro h i j hij
      · rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon]
        change Disjoint ((M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).interior)
                        ((M j).apply '' ((inst.scale (D : ℚ) hDQ).pieces j).interior)
        rw [← (hQ_spec i).2.2.1, ← (hQ_spec j).2.2.1]
        have hTi := triangulateVerts_spec (inst.pieces i).m (Q i) (orientedScaledVerts D (inst.pieces i)) (hQ_spec i).1
        have hTj := triangulateVerts_spec (inst.pieces j).m (Q j) (orientedScaledVerts D (inst.pieces j)) (hQ_spec j).1
        exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _ hTi.2.2.2.1 hTi.2.2.2.2 hTj.2.2.2.1 hTj.2.2.2.2
          (M i) (M j)).mp (h i j hij)
      · have hTi := triangulateVerts_spec (inst.pieces i).m (Q i) (orientedScaledVerts D (inst.pieces i)) (hQ_spec i).1
        have hTj := triangulateVerts_spec (inst.pieces j).m (Q j) (orientedScaledVerts D (inst.pieces j)) (hQ_spec j).1
        have hd := h i j hij
        rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon] at hd
        change Disjoint ((M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).interior)
                        ((M j).apply '' ((inst.scale (D : ℚ) hDQ).pieces j).interior) at hd
        rw [← (hQ_spec i).2.2.1, ← (hQ_spec j).2.2.1] at hd
        exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _ hTi.2.2.2.1 hTi.2.2.2.2 hTj.2.2.2.1 hTj.2.2.2.2
          (M i) (M j)).mpr hd
    have hadj_iff : (∀ i j : Fin inst.n, i ≠ j →
          Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                   ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) →
        ∀ i j : Fin inst.n,
          PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M) i j ↔
          contactAdj (fun k =>
            (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon) i j := by
      intro hdisj i j
      constructor
      · rintro ⟨hij, e1, he1, e2, he2, hcont⟩
        refine ⟨hij, ?_⟩
        obtain ⟨p, q, hpq, hseg⟩ := edgesInContact_imp_shareSegment hcont
        refine ⟨p, q, hpq, hseg.trans ?_⟩
        have hsub1 : segment ℝ ((M i).apply (gaussianIntToPlane e1.a))
            ((M i).apply (gaussianIntToPlane e1.b)) ⊆
            ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).carrier := by
          simp only [normalizeConn, normalizePiece, mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he1
          obtain ⟨idx, rfl⟩ := he1
          rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
          dsimp only [RatSimplePolygon.toSimplePolygon]
          rw [← (hQ_spec i).2.1, ← (M i).image_segment]
          apply Set.image_mono
          rw [← (hQ_spec i).1 _, ← (hQ_spec i).1 _]
          exact Schoenflies.ClosedPolygon.edge_subset_carrier
        have hsub2 : segment ℝ ((M j).apply (gaussianIntToPlane e2.a))
            ((M j).apply (gaussianIntToPlane e2.b)) ⊆
            ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).carrier := by
          simp only [normalizeConn, normalizePiece, mkPolyEdges, List.mem_map, List.mem_finRange, true_and] at he2
          obtain ⟨idx, rfl⟩ := he2
          rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
          dsimp only [RatSimplePolygon.toSimplePolygon]
          rw [← (hQ_spec j).2.1, ← (M j).image_segment]
          apply Set.image_mono
          rw [← (hQ_spec j).1 _, ← (hQ_spec j).1 _]
          exact Schoenflies.ClosedPolygon.edge_subset_carrier
        exact Set.inter_subset_inter hsub1 hsub2
      · rintro ⟨hij, hshare⟩
        refine ⟨hij, ?_⟩
        have hdisjQ : Disjoint ((M i).mapSimplePolygon ⟨_, Q i⟩).polyInt
                               ((M j).mapSimplePolygon ⟨_, Q j⟩).polyInt := by
          have hd := hdisj i j hij
          rw [PlaneRigidMotion.polyInt_mapSimplePolygon, PlaneRigidMotion.polyInt_mapSimplePolygon] at hd ⊢
          change Disjoint ((M i).apply '' ((inst.scale (D : ℚ) hDQ).pieces i).interior)
                          ((M j).apply '' ((inst.scale (D : ℚ) hDQ).pieces j).interior) at hd
          rw [← (hQ_spec i).2.2.1, ← (hQ_spec j).2.2.1] at hd
          exact hd
        have hshareQ : ShareSegment ((M i).mapSimplePolygon ⟨_, Q i⟩)
                                    ((M j).mapSimplePolygon ⟨_, Q j⟩) := by
          obtain ⟨p, q, hpq, hseg⟩ := hshare
          refine ⟨p, q, hpq, ?_⟩
          have hc1 : ((M i).mapSimplePolygon ⟨_, Q i⟩).carrier =
              ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).carrier := by
            simp only [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
              PlaneRigidMotion.carrier_mapClosedPolygon, (hQ_spec i).2.1]; rfl
          have hc2 : ((M j).mapSimplePolygon ⟨_, Q j⟩).carrier =
              ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).carrier := by
            simp only [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon,
              PlaneRigidMotion.carrier_mapClosedPolygon, (hQ_spec j).2.1]; rfl
          rwa [hc1, hc2]
        exact shareSegment_imp_edgesInContact (Q i) (Q j)
          (orientedScaledVerts D (inst.pieces i)) (orientedScaledVerts D (inst.pieces j))
          (hQ_spec i).1 (hQ_spec j).1
          (orientedScaledVerts_ne_succ hD (inst.pieces i) (vert_den_dvd_commonDenom inst i))
          (orientedScaledVerts_ne_succ hD (inst.pieces j) (vert_den_dvd_commonDenom inst j))
          (hQ_spec i).2.2.2 (hQ_spec j).2.2.2 (M i) (M j) hdisjQ hshareQ
    unfold IsConnectedAssembly contactConnected
    constructor
    · rintro ⟨hd, hconn⟩
      have hd' := hdisj_iff.mp hd
      refine ⟨hd', ?_⟩
      let R := contactAdj (fun k => (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon)
      have heq : PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M) = R := by
        funext i j; exact propext (hadj_iff hd' i j)
      have hconn' : ∀ i : Fin inst.n, Relation.ReflTransGen R ⟨0, inst.hn⟩ i := by
        rw [← heq]; exact hconn
      exact (hrtg_symm R (fun _ _ => contactAdj_symm) ⟨0, inst.hn⟩).mp hconn'
    · rintro ⟨hd', hconn⟩
      refine ⟨hdisj_iff.mpr hd', ?_⟩
      let R := contactAdj (fun k => (M k).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces k).toSimplePolygon)
      have heq : PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M) = R := by
        funext i j; exact propext (hadj_iff hd' i j)
      change ∀ i : Fin inst.n, Relation.ReflTransGen (PiecesInContact (normalizeConn inst) (rigidMotionsToPlacement M)) ⟨0, inst.hn⟩ i
      rw [heq]
      exact (hrtg_symm R (fun _ _ => contactAdj_symm) ⟨0, inst.hn⟩).mpr hconn
  constructor
  · rintro ⟨t, ht⟩
    let pl : Placement inst.n := ⟨t, fun _ => 1, fun _ => by simp⟩
    let M := placementToRigidMotions (n := inst.n) pl
    have hM_rot : ∀ i, M i = planeTranslation (M i).trans := fun i => by
      cases h : M i
      have hrot : (M i).rot = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] := by
        ext k; fin_cases k <;> simp [M, placementToRigidMotions, pl]
      rw [h] at hrot; dsimp only at hrot
      simp [planeTranslation, hrot]
    have heq : rigidMotionsToPlacement M = pl := rigidMotionsToPlacement_placementToRigidMotions pl
    have hM : (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) ∧
        contactConnected (fun i =>
          (M i).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon) :=
      (hM_iff M).mp (heq.symm ▸ ht)
    refine ⟨fun i => (M i).trans, ?_⟩
    have hM' : (∀ i j : Fin inst.n, i ≠ j →
        Disjoint (((planeTranslation (M i).trans)).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon).polyInt
                 (((planeTranslation (M j).trans)).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces j).toSimplePolygon).polyInt) ∧
        contactConnected (fun i =>
          ((planeTranslation (M i).trans)).mapSimplePolygon ((inst.scale (D : ℚ) hDQ).pieces i).toSimplePolygon) := by
      simpa only [← hM_rot] using hM
    exact hM'
  · rintro ⟨t, ht⟩
    let M : Fin inst.n → PlaneRigidMotion := fun i => planeTranslation (t i)
    have hpl := (hM_iff M).mpr ht
    have hR : (rigidMotionsToPlacement M).R = fun _ => 1 := by
      funext i
      apply Complex.ext <;> simp [rigidMotionsToPlacement, M, planeTranslation]
    refine ⟨(rigidMotionsToPlacement M).t, ?_⟩
    have hpleq : (⟨(rigidMotionsToPlacement M).t, fun _ => 1, fun _ => by simp⟩ : Placement inst.n) =
        rigidMotionsToPlacement M := by
      rcases h : rigidMotionsToPlacement M with ⟨t', R', hRu'⟩
      simp only [h] at hR
      subst hR
      rfl
    exact hpleq.symm ▸ hpl

/-- Decidable check whether two nonzero Gaussian integers are antiparallel (`v = -λ u` for `λ > 0`). -/
def isAntiparallel (u v : GaussianInt) : Bool :=
  decide (u.re * v.im - u.im * v.re = 0 ∧ u.re * v.re + u.im * v.im < 0)

lemma isAntiparallel_iff (u v : GaussianInt) (hu : u ≠ 0) :
    isAntiparallel u v = true ↔
      ∃ lam : ℝ, 0 < lam ∧ v.toComplex = -(lam : ℂ) * u.toComplex := by
  unfold isAntiparallel
  simp only [decide_eq_true_eq]
  have hu2 : (0 : ℝ) < (u.re : ℝ) ^ 2 + (u.im : ℝ) ^ 2 := by
    have := (GaussianInt.normSq_pos_iff u).mpr hu
    have hcast : (0 : ℝ) < (u.normSq : ℝ) := by exact_mod_cast this
    rwa [GaussianInt.normSq_cast_real] at hcast
  constructor
  · rintro ⟨hcross, hdot⟩
    have hcrossR : (u.re : ℝ) * (v.im : ℝ) - (u.im : ℝ) * (v.re : ℝ) = 0 := by exact_mod_cast hcross
    have hdotR : (u.re : ℝ) * (v.re : ℝ) + (u.im : ℝ) * (v.im : ℝ) < 0 := by exact_mod_cast hdot
    refine ⟨-((u.re : ℝ) * (v.re : ℝ) + (u.im : ℝ) * (v.im : ℝ)) / ((u.re : ℝ) ^ 2 + (u.im : ℝ) ^ 2),
      div_pos (by linarith) hu2, ?_⟩
    have h1 : (u.re : ℝ) * ((u.re : ℝ) * (v.re : ℝ) + (u.im : ℝ) * (v.im : ℝ)) =
        ((u.re : ℝ) ^ 2 + (u.im : ℝ) ^ 2) * (v.re : ℝ) := by
      linear_combination (u.im : ℝ) * hcrossR
    have h2 : (u.im : ℝ) * ((u.re : ℝ) * (v.re : ℝ) + (u.im : ℝ) * (v.im : ℝ)) =
        ((u.re : ℝ) ^ 2 + (u.im : ℝ) ^ 2) * (v.im : ℝ) := by
      linear_combination -(u.re : ℝ) * hcrossR
    apply Complex.ext <;> simp only [GaussianInt.toComplex, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    · field_simp [ne_of_gt hu2]; linarith
    · field_simp [ne_of_gt hu2]; linarith
  · rintro ⟨lam, hlam, heq⟩
    have hre := congr_arg Complex.re heq
    have him := congr_arg Complex.im heq
    simp only [GaussianInt.toComplex, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    constructor
    · have : (u.re : ℝ) * (v.im : ℝ) - (u.im : ℝ) * (v.re : ℝ) = 0 := by rw [hre, him]; ring
      exact_mod_cast this
    · have : (u.re : ℝ) * (v.re : ℝ) + (u.im : ℝ) * (v.im : ℝ) < 0 := by rw [hre, him]; nlinarith
      exact_mod_cast this

/-- Extract a contact tree aligned by `z = 1` from a translations-only connected assembly. -/
private lemma lemma_translations_contact_tree (inst : NormalizedConnInstance)
    (hacc : ConnTranslationAccepted inst) :
    ∃ (T : ContactTree inst) (t : Fin inst.n → ℂ),
      T.Aligns (fun _ => 1) ∧
      (∀ j : Fin inst.n, T.depth j < inst.n) ∧
      t ⟨0, inst.hn⟩ = 0 ∧
      IsConnectedAssembly inst ⟨t, fun _ => 1, fun _ => by simp⟩ ∧
      ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
        EdgesInContact (t (T.parent j)) 1 (t j) 1 (T.psiEdge j) (T.chiEdge j) := by
  classical
  rcases hacc with ⟨t0, hdisj0, hconn0⟩
  let pl0 : Placement inst.n := ⟨t0, fun _ => 1, fun _ => by simp⟩
  let shift : ℂ := -(t0 ⟨0, inst.hn⟩)
  let t1 : Fin inst.n → ℂ := fun i => t0 i + shift
  let pl1 : Placement inst.n := ⟨t1, fun _ => 1, fun _ => by simp⟩
  have ht1_0 : t1 ⟨0, inst.hn⟩ = 0 := by simp [t1, shift]
  have hpl1_disj : InteriorDisjoint inst pl1 := by
    intro i j hij Δ₁ hΔ₁ Δ₂ hΔ₂
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp1 hp2
    have hmem : ∀ (k : Fin inst.n) (Δ : IntTriangle),
        p ∈ Δ.openInterior (pl1.t k) (pl1.R k) →
        p - shift ∈ Δ.openInterior (pl0.t k) (pl0.R k) := by
      intro k Δ hp s
      have hps := hp s
      have hsub : p - shift - placePt (pl0.t k) (pl0.R k) (Δ.v s) =
          p - placePt (pl1.t k) (pl1.R k) (Δ.v s) := by
        simp only [pl0, pl1, t1, placePt]; ring
      simpa only [hsub, pl0, pl1] using hps
    have hbot : p - shift ∈ Δ₁.openInterior (pl0.t i) (pl0.R i) ∩ Δ₂.openInterior (pl0.t j) (pl0.R j) :=
      ⟨hmem i Δ₁ hp1, hmem j Δ₂ hp2⟩
    rw [hdisj0 i j hij Δ₁ hΔ₁ Δ₂ hΔ₂] at hbot
    exact hbot
  have hpl1_contact : ∀ i j, PiecesInContact inst pl0 i j → PiecesInContact inst pl1 i j := by
    intro i j ⟨hij, e₁, he₁, e₂, he₂, hc⟩
    have hc' := hc.rigid_transform 1 (by simp) shift
    simp only [one_mul] at hc'
    exact ⟨hij, e₁, he₁, e₂, he₂, hc'⟩
  have hpl1_conn : ∀ i : Fin inst.n, Relation.ReflTransGen (PiecesInContact inst pl1) ⟨0, inst.hn⟩ i := by
    intro i
    induction hconn0 i with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hpl1_contact _ _ h)
  let ReachStep : ℕ → Fin inst.n → Prop :=
    Nat.rec (fun i => i = ⟨0, inst.hn⟩)
      (fun _ prev j => ∃ i, prev i ∧ PiecesInContact inst pl1 i j)
  have hreach_ex : ∀ j : Fin inst.n, ∃ d : ℕ, ReachStep d j := by
    intro j
    induction hpl1_conn j with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, _, hd, hstep⟩
  let depthFn (j : Fin inst.n) : ℕ := @Nat.find _ (Classical.decPred _) (hreach_ex j)
  have hdepth0 : depthFn ⟨0, inst.hn⟩ = 0 :=
    (@Nat.find_eq_zero _ (Classical.decPred _) (hreach_ex ⟨0, inst.hn⟩)).mpr rfl
  have hdepth_pos : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ → 0 < depthFn j := by
    intro j hj
    by_contra h
    have h0 : depthFn j = 0 := by omega
    have hs : ReachStep (depthFn j) j := @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
    rw [h0] at hs
    exact hj hs
  have hparent_ex : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      ∃ i : Fin inst.n, depthFn i < depthFn j ∧ PiecesInContact inst pl1 i j := by
    intro j hj
    have hpos := hdepth_pos j hj
    have hs : ReachStep (depthFn j) j := @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
    have hpred : depthFn j = (depthFn j - 1) + 1 := by omega
    rw [hpred] at hs
    rcases hs with ⟨i, hi, hcontact⟩
    refine ⟨i, ?_, hcontact⟩
    have hle : depthFn i ≤ depthFn j - 1 := @Nat.find_min' _ (Classical.decPred _) (hreach_ex i) _ hi
    omega
  -- Shortest-path depth in an `n`-vertex graph is `< n`
  have hdepth_lt : ∀ j : Fin inst.n, depthFn j < inst.n := by
    -- Every depth `0 ≤ k ≤ depthFn j` is attained by some vertex of `Fin inst.n`
    have hattain : ∀ j : Fin inst.n, ∀ k ≤ depthFn j, ∃ v : Fin inst.n, depthFn v = k := by
      intro j
      induction hd : depthFn j using Nat.strongRecOn generalizing j with
      | ind d ih =>
          intro k hk
          by_cases hkj : k = d
          · exact ⟨j, by omega⟩
          · have hne : j ≠ ⟨0, inst.hn⟩ := by
              intro h0; subst h0; rw [hdepth0] at hd; omega
            have hpos := hdepth_pos j hne
            have hs : ReachStep d j := hd ▸ @Nat.find_spec _ (Classical.decPred _) (hreach_ex j)
            have hpred : d = (d - 1) + 1 := by omega
            rw [hpred] at hs
            rcases hs with ⟨i, hi, hcontact⟩
            have hle : depthFn i ≤ d - 1 := @Nat.find_min' _ (Classical.decPred _) (hreach_ex i) _ hi
            have hge : d - 1 ≤ depthFn i := by
              by_contra hlt
              have hs' : ReachStep (depthFn i + 1) j := ⟨i, @Nat.find_spec _ (Classical.decPred _) (hreach_ex i), hcontact⟩
              have hle2 : depthFn j ≤ depthFn i + 1 := @Nat.find_min' _ (Classical.decPred _) (hreach_ex j) (depthFn i + 1) hs'
              rw [hd] at hle2
              omega
            exact ih (d - 1) (by omega) i (by omega) k (by omega)
    intro j
    by_contra hge
    push Not at hge
    let f : Fin (inst.n + 1) → Fin inst.n := fun k =>
      Classical.choose (hattain j k.1 (by omega))
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have h1 : depthFn (f k₁) = k₁.1 := Classical.choose_spec (hattain j k₁.1 (by omega))
      have h2 : depthFn (f k₂) = k₂.1 := Classical.choose_spec (hattain j k₂.1 (by omega))
      exact Fin.ext (by rw [← h1, heq, h2])
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega
  let parentFn (j : Fin inst.n) : Fin inst.n :=
    if hj : j = ⟨0, inst.hn⟩ then ⟨0, inst.hn⟩ else Classical.choose (hparent_ex j hj)
  have hparent_spec : ∀ j : Fin inst.n, (hj : j ≠ ⟨0, inst.hn⟩) →
      depthFn (parentFn j) < depthFn j ∧ PiecesInContact inst pl1 (parentFn j) j := by
    intro j hj
    simp only [parentFn, dif_neg hj]
    exact Classical.choose_spec (hparent_ex j hj)
  have hedges_ex : ∀ j : Fin inst.n, (hj : j ≠ ⟨0, inst.hn⟩) →
      ∃ (ep : Fin (inst.pieces (parentFn j)).edges.length)
        (ec : Fin (inst.pieces j).edges.length),
        EdgesInContact (t1 (parentFn j)) 1 (t1 j) 1
          ((inst.pieces (parentFn j)).edges.get ep) ((inst.pieces j).edges.get ec) := by
    intro j hj
    rcases (hparent_spec j hj).2 with ⟨_, e₁, he₁, e₂, he₂, hc⟩
    rcases List.mem_iff_get.mp he₁ with ⟨ep, rfl⟩
    rcases List.mem_iff_get.mp he₂ with ⟨ec, rfl⟩
    exact ⟨ep, ec, hc⟩
  let pEdge (j : Fin inst.n) : Fin (inst.pieces (parentFn j)).edges.length :=
    if hj : j = ⟨0, inst.hn⟩ then ⟨0, (inst.pieces (parentFn j)).edges_nonempty⟩
    else Classical.choose (hedges_ex j hj)
  let cEdge (j : Fin inst.n) : Fin (inst.pieces j).edges.length :=
    if hj : j = ⟨0, inst.hn⟩ then ⟨0, (inst.pieces j).edges_nonempty⟩
    else Classical.choose (Classical.choose_spec (hedges_ex j hj))
  let T : ContactTree inst := {
    parent := parentFn
    depth := depthFn
    depth_root := hdepth0
    depth_parent_lt := fun j hj => (hparent_spec j hj).1
    parentEdge := pEdge
    childEdge := cEdge
  }
  have hT_contact : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
      EdgesInContact (t1 (T.parent j)) 1 (t1 j) 1 (T.psiEdge j) (T.chiEdge j) := by
    intro j hj
    simp only [ContactTree.psiEdge, ContactTree.chiEdge, T, pEdge, cEdge, dif_neg hj]
    exact Classical.choose_spec (Classical.choose_spec (hedges_ex j hj))
  have halign : T.Aligns (fun _ => 1) := by
    refine ⟨fun _ => by intro h; have := congr_arg GaussianInt.re h; simp at this, rfl, fun j hj => ?_⟩
    rcases (hT_contact j hj).1 with ⟨lam, hlam, heq⟩
    refine ⟨lam, hlam, ?_⟩
    simpa [GaussianInt.toComplex_one] using heq
  exact ⟨T, t1, halign, hdepth_lt, ht1_0, ⟨hpl1_disj, hpl1_conn⟩, hT_contact⟩

/-- Computable rational inverse of a square integer matrix via adjugate / determinant. -/
private def intMatInvRat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  (M.det : ℚ)⁻¹ • (M.adjugate.map (Int.cast (R := ℚ)))

private lemma intMatInvRat_eq_inv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    intMatInvRat M = (M.map (Int.cast (R := ℚ)))⁻¹ := by
  unfold intMatInvRat
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : (M.map (Int.cast (R := ℚ))).det = (M.det : ℚ) := by
    simpa using ((Int.castRingHom ℚ).map_det M).symm
  have hadj : (M.map (Int.cast (R := ℚ))).adjugate = M.adjugate.map (Int.cast (R := ℚ)) := by
    simpa using ((Int.castRingHom ℚ).map_adjugate M).symm
  rw [hdet, hadj]

/-- Exact rational characterization of translations-only connected assembly on normalized instances. -/
private lemma connTranslationAccepted_iff_rat_cert (inst : NormalizedConnInstance) :
    ConnTranslationAccepted inst ↔
      ∃ (T : ContactTree inst) (sides : ChoiceOfSides inst)
        (I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst)),
        (∀ j : Fin inst.n, T.depth j < inst.n) ∧
        (∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
          isAntiparallel (T.psiEdge j).vec (T.chiEdge j).vec = true) ∧
        let z : Fin inst.n → GaussianInt := fun _ => 1
        let A := polytopeA inst T z sides
        let B := polytopeB inst T z sides
        let AI := A.submatrix I id
        let BI := B.submatrix I id
        AI.det ≠ 0 ∧
        let xI_rat : Fin (2 * inst.n - 1) → ℚ :=
          (intMatInvRat AI * BI).mulVec (fun _ => 1)
        (∀ r : Fin (polytopeNumRows inst),
          B.mulVec (fun _ => 1) r ≤ (A.map (Int.cast (R := ℚ))).mulVec xI_rat r) ∧
        0 < xI_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ := by
  let z : Fin inst.n → GaussianInt := fun _ => 1
  have hmu : ContactTree.muVec z = fun _ => (1 : ℝ) := by
    funext i; simp [ContactTree.muVec, z, GaussianInt.toComplex_one]
  have hz_unit : ∀ i : Fin inst.n, (z i).unitRot = 1 := fun i => by
    simp [z, GaussianInt.unitRot, GaussianInt.toComplex_one]
  have halign_iff : ∀ T : ContactTree inst,
      T.Aligns z ↔ ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
        isAntiparallel (T.psiEdge j).vec (T.chiEdge j).vec = true := fun T => by
    constructor
    · intro h j hj
      rw [isAntiparallel_iff _ _ (T.psiEdge j).vec_ne_zero]
      rcases h.2.2 j hj with ⟨lam, hlam, heq⟩
      exact ⟨lam, hlam, by simpa [z, GaussianInt.toComplex_one] using heq⟩
    · intro h
      refine ⟨fun _ => by intro h0; have := congr_arg GaussianInt.re h0; simp [z] at this, rfl, fun j hj => ?_⟩
      rcases (isAntiparallel_iff _ _ (T.psiEdge j).vec_ne_zero).mp (h j hj) with ⟨lam, hlam, heq⟩
      exact ⟨lam, hlam, by simpa [z, GaussianInt.toComplex_one] using heq⟩
  have hrat_iff : ∀ (T : ContactTree inst) (sides : ChoiceOfSides inst)
      (I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst)),
      let A := polytopeA inst T z sides
      let B := polytopeB inst T z sides
      let AI := A.submatrix I id
      let BI := B.submatrix I id
      let M_rat : Matrix (Fin (2 * inst.n - 1)) (Fin inst.n) ℚ :=
        (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
      let xI_rat : Fin (2 * inst.n - 1) → ℚ := (intMatInvRat AI * BI).mulVec (fun _ => 1)
      let xI : Fin (2 * inst.n - 1) → ℝ := (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)
      (xI ∈ TranslationPolytope inst T z sides ∧ 0 < vecToZeta inst xI) ↔
        ((∀ r : Fin (polytopeNumRows inst),
          B.mulVec (fun _ => 1) r ≤ (A.map (Int.cast (R := ℚ))).mulVec xI_rat r) ∧
        0 < xI_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩) := by
    intro T sides I
    dsimp only
    set A := polytopeA inst T z sides
    set B := polytopeB inst T z sides
    set AI := A.submatrix I id
    set BI := B.submatrix I id
    set M_rat := (AI.map (Int.cast (R := ℚ)))⁻¹ * BI
    set xI_rat := (intMatInvRat AI * BI).mulVec (fun _ => 1)
    set xI := (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)
    have hM_eq : intMatInvRat AI * BI = M_rat := by rw [intMatInvRat_eq_inv]
    have hxI_eq : ∀ k, xI k = (xI_rat k : ℝ) := fun k => by
      simp only [xI, xI_rat, hM_eq, hmu, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
        mul_one]
    have hB_eq : ∀ r, ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)) r =
        ((B.mulVec (fun _ => 1) r : ℚ) : ℝ) := fun r => by
      simp only [hmu, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, mul_one]
    have hA_eq : ∀ r, ((A.map (Int.cast (R := ℝ))).mulVec xI) r =
        (((A.map (Int.cast (R := ℚ))).mulVec xI_rat r : ℚ) : ℝ) := fun r => by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hxI_eq, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_intCast]
    have hzeta : vecToZeta inst xI = (xI_rat ⟨2 * inst.n - 2, by have := inst.hn; omega⟩ : ℝ) := by
      unfold vecToZeta; exact hxI_eq _
    change (∀ r, ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)) r ≤
      ((A.map (Int.cast (R := ℝ))).mulVec xI) r) ∧ 0 < vecToZeta inst xI ↔ _
    simp only [hB_eq, hA_eq, hzeta, Rat.cast_le, Rat.cast_pos]
  constructor
  · intro hacc
    rcases lemma_translations_contact_tree inst hacc with ⟨T, t, halign, hdep, ht0, hca, htree⟩
    have hca' : IsConnectedAssembly inst ⟨t, fun i => (z i).unitRot, fun i => by rw [hz_unit i]; simp⟩ := by
      convert hca using 2; funext i; exact hz_unit i
    have htree' : ∀ j : Fin inst.n, j ≠ ⟨0, inst.hn⟩ →
        EdgesInContact (t (T.parent j)) (z (T.parent j)).unitRot (t j) (z j).unitRot
          (T.psiEdge j) (T.chiEdge j) := fun j hj => by
      simpa only [hz_unit] using htree j hj
    rcases lemma_2_7_complete inst T z halign t ht0 hca'.1 htree' with ⟨sides, x0, hx0, hζ0⟩
    rcases (lemma_2_7_vertex_iff inst T z halign sides).mp ⟨x0, hx0, hζ0⟩ with ⟨I, hdet, hxI_mem, hxI_ζ⟩
    rcases (hrat_iff T sides I).mp ⟨hxI_mem, hxI_ζ⟩ with ⟨hrows, hpos⟩
    exact ⟨T, sides, I, hdep, (halign_iff T).mp halign, hdet, hrows, hpos⟩
  · rintro ⟨T, sides, I, _, hanti, hdet, hrows, hpos⟩
    have halign : T.Aligns z := (halign_iff T).mpr hanti
    rcases (hrat_iff T sides I).mpr ⟨hrows, hpos⟩ with ⟨hxI_mem, hxI_ζ⟩
    have hsound := lemma_2_7_sound inst T z halign sides hxI_mem hxI_ζ
    let xI : Fin (2 * inst.n - 1) → ℝ :=
      (((((polytopeA inst T z sides).submatrix I id).map (Int.cast (R := ℚ)))⁻¹ *
        (polytopeB inst T z sides).submatrix I id).map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)
    refine ⟨vecToTrans inst xI, ?_⟩
    convert hsound using 2
    funext i; exact (hz_unit i).symm

/-- Prefix-free encoding of a natural number via LSB bits (same format as `encNat`). -/
private def encNatPF (n : ℕ) : List Bool := encodeBitsPF (natBitsLSB n)

/-- Decode a list of natural numbers encoded as `encodeBitsListPF (l.map natBitsLSB)`. -/
private def natOfBitsLSB : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * natOfBitsLSB t

private lemma natOfBitsLSB_natBitsLSB (n : ℕ) : natOfBitsLSB (natBitsLSB n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [natBitsLSB, natOfBitsLSB]
      | succ m =>
          rw [natBitsLSB, natOfBitsLSB, ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by norm_num))]
          by_cases hodd : (m + 1) % 2 = 1 <;> simp [hodd] <;> omega

private def encodeNatListPF (l : List ℕ) : List Bool :=
  encodeBitsListPF (l.map natBitsLSB)

private def decodeNatListPF (w : List Bool) : Option (List ℕ) :=
  match decodeBitsListPF w with
  | some (bs, []) => some (bs.map natOfBitsLSB)
  | _ => none

private lemma decodeNatListPF_encodeNatListPF (l : List ℕ) :
    decodeNatListPF (encodeNatListPF l) = some l := by
  unfold decodeNatListPF encodeNatListPF
  have h := decodeBitsListPF_encodeBitsListPF (l.map natBitsLSB) []
  rw [List.append_nil] at h
  simp only [h, List.map_map]
  have hid : (natOfBitsLSB ∘ natBitsLSB) = id := funext natOfBitsLSB_natBitsLSB
  simp [hid]

private lemma encodeNatListPF_length_le (l : List ℕ) (B : ℕ) (hB : ∀ x ∈ l, natBitLen x ≤ B) :
    (encodeNatListPF l).length ≤ 1 + l.length * (2 * B + 2) := by
  unfold encodeNatListPF
  rw [encodeBitsListPF_length, List.map_map]
  suffices h : ((l.map (fun x => 2 * (natBitsLSB x).length + 2)).sum) ≤ l.length * (2 * B + 2) by
    simpa [Function.comp_def] using Nat.add_le_add_left h 1
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : (natBitsLSB a).length ≤ B := le_trans (natBitsLSB_length_le a) (hB a (List.mem_cons_self ..))
      have ht := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
      nlinarith

/-- Computable rational verifier for translations-only connected assembly on `NormalizedConnInstance`. -/
private def verifyNormTranslationCert (inst : NormalizedConnInstance) (w : List Bool) : Bool :=
  match decodeNatListPF w with
  | none => false
  | some ns =>
      let n := inst.n
      let tpLen := inst.triPairs.length
      let numRows := polytopeNumRows inst
      let expectedLen := 4 * n + tpLen + (2 * n - 1)
      if hlen : ns.length = expectedLen then
        let getN (k : ℕ) : ℕ := ns.getD k 0
        let parentRaw (i : Fin n) : ℕ := getN i.1
        let depthFn (i : Fin n) : ℕ := getN (n + i.1)
        let pEdgeRaw (i : Fin n) : ℕ := getN (2 * n + i.1)
        let cEdgeRaw (i : Fin n) : ℕ := getN (3 * n + i.1)
        let sidesRaw (p : Fin tpLen) : ℕ := getN (4 * n + p.1)
        let rowRaw (r : Fin (2 * n - 1)) : ℕ := getN (4 * n + tpLen + r.1)
        if hpar : ∀ i : Fin n, parentRaw i < n then
          let parentFn : Fin n → Fin n := fun i => ⟨parentRaw i, hpar i⟩
          if hdep0 : depthFn ⟨0, inst.hn⟩ = 0 then
            if hdeplt : ∀ j : Fin n, j ≠ ⟨0, inst.hn⟩ → depthFn (parentFn j) < depthFn j then
              if hpe : ∀ j : Fin n, pEdgeRaw j < (inst.pieces (parentFn j)).edges.length then
                if hce : ∀ j : Fin n, cEdgeRaw j < (inst.pieces j).edges.length then
                  if hrow : ∀ r : Fin (2 * n - 1), rowRaw r < numRows then
                    let T : ContactTree inst := {
                      parent := parentFn
                      depth := depthFn
                      depth_root := hdep0
                      depth_parent_lt := hdeplt
                      parentEdge := fun j => ⟨pEdgeRaw j, hpe j⟩
                      childEdge := fun j => ⟨cEdgeRaw j, hce j⟩
                    }
                    let sides : ChoiceOfSides inst := fun p =>
                      let v := sidesRaw p
                      (decide (v ≥ 3), ⟨v % 3, Nat.mod_lt v (by norm_num)⟩)
                    let I : Fin (2 * n - 1) → Fin numRows := fun r => ⟨rowRaw r, hrow r⟩
                    let z : Fin n → GaussianInt := fun _ => 1
                    let A := polytopeA inst T z sides
                    let B := polytopeB inst T z sides
                    let AI := A.submatrix I id
                    let BI := B.submatrix I id
                    let xI_rat : Fin (2 * n - 1) → ℚ :=
                      (intMatInvRat AI * BI).mulVec (fun _ => 1)
                    decide (∀ j : Fin n, j ≠ ⟨0, inst.hn⟩ →
                      isAntiparallel (T.psiEdge j).vec (T.chiEdge j).vec = true) &&
                    decide (AI.det ≠ 0) &&
                    decide (∀ r : Fin numRows,
                      B.mulVec (fun _ => 1) r ≤ (A.map (Int.cast (R := ℚ))).mulVec xI_rat r) &&
                    decide (0 < xI_rat ⟨2 * n - 2, by have := inst.hn; omega⟩)
                  else false
                else false
              else false
            else false
          else false
        else false
      else false

private lemma triPairs_length_le_bitSize_sq (inst : NormalizedConnInstance) :
    inst.triPairs.length ≤ (Sized.bitSize inst) ^ 2 := by
  have htot : (∑ i : Fin inst.n, (inst.pieces i).triangles.length) ≤ Sized.bitSize inst := by
    change (∑ i : Fin inst.n, (inst.pieces i).triangles.length) ≤
      1 + inst.n + ∑ i : Fin inst.n, normalizedPolygonBitLen (inst.pieces i)
    have hle : ∀ i : Fin inst.n, (inst.pieces i).triangles.length ≤ normalizedPolygonBitLen (inst.pieces i) := by
      intro i
      unfold normalizedPolygonBitLen
      have hlen : ((inst.pieces i).triangles.map fun Δ => intTriangleBitLen Δ + 1).sum ≥
          (inst.pieces i).triangles.length := by
        have : ∀ l : List IntTriangle, l.length ≤ (l.map fun Δ => intTriangleBitLen Δ + 1).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact this _
      omega
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hle i
    omega
  have htp : inst.triPairs.length ≤ (∑ i : Fin inst.n, (inst.pieces i).triangles.length) ^ 2 := by
    unfold NormalizedConnInstance.triPairs
    rw [List.length_flatMap]
    have hinner : ∀ i : Fin inst.n,
        ((List.finRange inst.n).flatMap fun j =>
          if h : i.1 < j.1 then
            (List.finRange (inst.pieces i).triangles.length).flatMap fun ti =>
              (List.finRange (inst.pieces j).triangles.length).map fun tj =>
                ({ i := i, j := j, hij := by omega, ti := ti, tj := tj } : TriPair inst)
          else []).length ≤
        (inst.pieces i).triangles.length * (∑ j : Fin inst.n, (inst.pieces j).triangles.length) := by
      intro i
      rw [List.length_flatMap]
      have hterm : ∀ j : Fin inst.n,
          (if h : i.1 < j.1 then
            (List.finRange (inst.pieces i).triangles.length).flatMap fun ti =>
              (List.finRange (inst.pieces j).triangles.length).map fun tj =>
                ({ i := i, j := j, hij := by omega, ti := ti, tj := tj } : TriPair inst)
          else []).length ≤ (inst.pieces i).triangles.length * (inst.pieces j).triangles.length := by
        intro j
        split_ifs
        · rw [List.length_flatMap]
          simp [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
        · simp
      calc ((List.finRange inst.n).map _).sum
          ≤ ((List.finRange inst.n).map fun j =>
              (inst.pieces i).triangles.length * (inst.pieces j).triangles.length).sum := by
            have : ∀ l : List (Fin inst.n), ∀ f g : Fin inst.n → ℕ, (∀ x, f x ≤ g x) →
                (l.map f).sum ≤ (l.map g).sum := by
              intro l f g hfg; induction l with
              | nil => simp
              | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := hfg a; omega
            exact this _ _ _ hterm
        _ = ∑ j : Fin inst.n, (inst.pieces i).triangles.length * (inst.pieces j).triangles.length := by
            rw [← List.ofFn_eq_map, List.sum_ofFn]
        _ = (inst.pieces i).triangles.length * ∑ j : Fin inst.n, (inst.pieces j).triangles.length := by
            rw [← Finset.mul_sum]
    calc ((List.finRange inst.n).map _).sum
        ≤ ((List.finRange inst.n).map fun i =>
            (inst.pieces i).triangles.length * ∑ j : Fin inst.n, (inst.pieces j).triangles.length).sum := by
          have : ∀ l : List (Fin inst.n), ∀ f g : Fin inst.n → ℕ, (∀ x, f x ≤ g x) →
              (l.map f).sum ≤ (l.map g).sum := by
            intro l f g hfg; induction l with
            | nil => simp
            | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := hfg a; omega
          exact this _ _ _ hinner
      _ = ∑ i : Fin inst.n, (inst.pieces i).triangles.length *
            ∑ j : Fin inst.n, (inst.pieces j).triangles.length := by
          rw [← List.ofFn_eq_map, List.sum_ofFn]
      _ = (∑ i : Fin inst.n, (inst.pieces i).triangles.length) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  exact le_trans htp (Nat.pow_le_pow_left htot 2)

private lemma ContactTree.ext {inst : NormalizedConnInstance} {T₁ T₂ : ContactTree inst}
    (hp : T₁.parent = T₂.parent) (hd : T₁.depth = T₂.depth)
    (hpe : ∀ j, (T₁.parentEdge j).1 = (T₂.parentEdge j).1)
    (hce : ∀ j, (T₁.childEdge j).1 = (T₂.childEdge j).1) : T₁ = T₂ := by
  cases T₁; cases T₂; dsimp only at hp hd hpe hce; subst hp; subst hd
  congr 1
  · exact funext fun j => Fin.ext (hpe j)
  · exact funext fun j => Fin.ext (hce j)

/-- `ConnTranslationAccepted ∈ NP` via exact rational linear programming verification. -/
def normConn_translations_in_np : NPVerifier ConnTranslationAccepted where
  verify := verifyNormTranslationCert
  C := 200
  d := 4
  correct inst := by
    rw [connTranslationAccepted_iff_rat_cert inst]
    constructor
    · rintro ⟨T, sides, I, hdep, hanti, hdet, hrows, hpos⟩
      let n := inst.n
      let tpLen := inst.triPairs.length
      let l1 : List ℕ := List.ofFn fun i : Fin n => (T.parent i).1
      let l2 : List ℕ := List.ofFn fun i : Fin n => T.depth i
      let l3 : List ℕ := List.ofFn fun i : Fin n => (T.parentEdge i).1
      let l4 : List ℕ := List.ofFn fun i : Fin n => (T.childEdge i).1
      let l5 : List ℕ := List.ofFn fun p : Fin tpLen =>
        (if (sides p).1 then 3 else 0) + (sides p).2.1
      let l6 : List ℕ := List.ofFn fun r : Fin (2 * n - 1) => (I r).1
      let ns : List ℕ := l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6
      have hns_len : ns.length = 4 * n + tpLen + (2 * n - 1) := by
        simp [ns, l1, l2, l3, l4, l5, l6]; omega
      let S := Sized.bitSize inst
      have hn_le : n ≤ S := by
        change inst.n ≤ 1 + inst.n + _; omega
      have htp_le : tpLen ≤ S ^ 2 := triPairs_length_le_bitSize_sq inst
      have hedges_le : ∀ i : Fin n, (inst.pieces i).edges.length ≤ S := by
        intro i
        have h1 : (inst.pieces i).edges.length ≤ normalizedPolygonBitLen (inst.pieces i) := by
          unfold normalizedPolygonBitLen
          have : ∀ l : List IntEdge, l.length ≤ (l.map fun e => intEdgeBitLen e + 1).sum := by
            intro l; induction l with
            | nil => simp
            | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
          have := this (inst.pieces i).edges
          omega
        have h2 : normalizedPolygonBitLen (inst.pieces i) ≤
            ∑ k : Fin inst.n, normalizedPolygonBitLen (inst.pieces k) :=
          Finset.single_le_sum (f := fun k : Fin inst.n => normalizedPolygonBitLen (inst.pieces k))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change (inst.pieces i).edges.length ≤ 1 + inst.n + _
        omega
      have hrows_le : polytopeNumRows inst ≤ 10 * (S + 1) ^ 2 := by
        unfold polytopeNumRows
        have hn' : inst.n ≤ S := hn_le
        have htp' : inst.triPairs.length ≤ S ^ 2 := htp_le
        have hsub : inst.n - 1 ≤ inst.n := Nat.sub_le _ _
        nlinarith
      have hmax_elem : ∀ x ∈ ns, natBitLen x ≤ 10 * (S + 1) := by
        intro x hx
        have hbound_x : x ≤ 10 * (S + 1) ^ 2 := by
          simp only [ns, List.mem_append] at hx
          rcases hx with (((((h | h) | h) | h) | h) | h)
          · rw [List.mem_ofFn] at h; rcases h with ⟨i, rfl⟩; have := (T.parent i).2; nlinarith
          · rw [List.mem_ofFn] at h; rcases h with ⟨i, rfl⟩; have := hdep i; nlinarith
          · rw [List.mem_ofFn] at h; rcases h with ⟨i, rfl⟩; have := (T.parentEdge i).2; have := hedges_le (T.parent i); nlinarith
          · rw [List.mem_ofFn] at h; rcases h with ⟨i, rfl⟩; have := (T.childEdge i).2; have := hedges_le i; nlinarith
          · rw [List.mem_ofFn] at h; rcases h with ⟨p, rfl⟩; have := (sides p).2.2; split_ifs <;> nlinarith
          · rw [List.mem_ofFn] at h; rcases h with ⟨r, rfl⟩; have := (I r).2; omega
        have hlog : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
        -- Use `natBitLen (10 * (S+1)^2) ≤ 10 * (S+1)` via `10 * (S+1)^2 < 2^(10*(S+1) - 1)`
        have hpow_lt : 10 * (S + 1) ^ 2 < 2 ^ (10 * (S + 1) - 1) := by
          have hlin : ∀ m : ℕ, 1 ≤ m → 10 * m ^ 2 < 2 ^ (10 * m - 1) := by
            intro m hm
            induction m with
            | zero => omega
            | succ k ih =>
                by_cases hk : k = 0
                · subst hk; norm_num
                · have h1 := ih (by omega)
                  have hexp : 10 * (k + 1) - 1 = (10 * k - 1) + 10 := by omega
                  rw [hexp, pow_add]
                  have : 2 ^ 10 = 1024 := by norm_num
                  rw [this]
                  nlinarith
          exact hlin (S + 1) (Nat.succ_pos S)
        unfold natBitLen
        by_cases hx0 : x = 0
        · subst hx0; simp; omega
        · have := Nat.log_lt_of_lt_pow hx0 (lt_of_le_of_lt hbound_x hpow_lt)
          omega
      refine ⟨encodeNatListPF ns, ?_, ?_⟩
      · have hlen_enc := encodeNatListPF_length_le ns (10 * (S + 1)) hmax_elem
        have hns_le : ns.length ≤ 7 * (S + 1) ^ 2 := by
          rw [hns_len]
          have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
          nlinarith
        have h1 : 1 + ns.length * (2 * (10 * (S + 1)) + 2) ≤ 200 * (S + 1) ^ 4 := by
          have h2 : (S + 1) ^ 2 * (20 * (S + 1) + 2) ≤ 22 * (S + 1) ^ 3 := by nlinarith
          have h3 : (S + 1) ^ 3 ≤ (S + 1) ^ 4 :=
            Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num)
          nlinarith
        exact le_trans hlen_enc h1
      · unfold verifyNormTranslationCert
        rw [decodeNatListPF_encodeNatListPF]
        dsimp only
        have hget1 : ∀ i : Fin n, ns.getD i.1 0 = (T.parent i).1 := fun i => by
          have hlt : i.1 < l1.length := by simp [l1]
          have hns_eq : ns = l1 ++ (l2 ++ l3 ++ l4 ++ l5 ++ l6) := by simp [ns, List.append_assoc]
          rw [hns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          simp [l1]
        have hget2 : ∀ i : Fin n, ns.getD (n + i.1) 0 = T.depth i := fun i => by
          have hns_eq : ns = l1 ++ (l2 ++ (l3 ++ l4 ++ l5 ++ l6)) := by simp [ns, List.append_assoc]
          have hl1 : l1.length = n := by simp [l1]
          have hl2 : i.1 < l2.length := by simp [l2]
          rw [hns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl1,
            Nat.add_sub_cancel_left, List.getElem?_append_left hl2]
          simp [l2]
        have hget3 : ∀ i : Fin n, ns.getD (2 * n + i.1) 0 = (T.parentEdge i).1 := fun i => by
          have hns_eq : ns = (l1 ++ l2) ++ (l3 ++ (l4 ++ l5 ++ l6)) := by simp [ns, List.append_assoc]
          have hl12 : (l1 ++ l2).length = 2 * n := by simp [l1, l2]; omega
          have hl3 : i.1 < l3.length := by simp [l3]
          rw [hns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl12,
            Nat.add_sub_cancel_left, List.getElem?_append_left hl3]
          simp [l3]
        have hget4 : ∀ i : Fin n, ns.getD (3 * n + i.1) 0 = (T.childEdge i).1 := fun i => by
          have hns_eq : ns = (l1 ++ l2 ++ l3) ++ (l4 ++ (l5 ++ l6)) := by simp [ns, List.append_assoc]
          have hl123 : (l1 ++ l2 ++ l3).length = 3 * n := by simp [l1, l2, l3]; omega
          have hl4 : i.1 < l4.length := by simp [l4]
          rw [hns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl123,
            Nat.add_sub_cancel_left, List.getElem?_append_left hl4]
          simp [l4]
        have hget5 : ∀ p : Fin tpLen, ns.getD (4 * n + p.1) 0 =
            (if (sides p).1 then 3 else 0) + (sides p).2.1 := fun p => by
          have hns_eq : ns = (l1 ++ l2 ++ l3 ++ l4) ++ (l5 ++ l6) := by simp [ns, List.append_assoc]
          have hl14 : (l1 ++ l2 ++ l3 ++ l4).length = 4 * n := by simp [l1, l2, l3, l4]; omega
          have hl5 : p.1 < l5.length := by simp [l5]
          rw [hns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl14,
            Nat.add_sub_cancel_left, List.getElem?_append_left hl5]
          simp [l5]
        have hget6 : ∀ r : Fin (2 * n - 1), ns.getD (4 * n + tpLen + r.1) 0 = (I r).1 := fun r => by
          have hns_eq : ns = (l1 ++ l2 ++ l3 ++ l4 ++ l5) ++ l6 := by simp [ns, List.append_assoc]
          have hl15 : (l1 ++ l2 ++ l3 ++ l4 ++ l5).length = 4 * n + tpLen := by
            simp [l1, l2, l3, l4, l5]; omega
          have hl6 : r.1 < l6.length := by simp [l6]
          rw [hns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl15,
            Nat.add_sub_cancel_left]
          simp [l6]
        have hpar : ∀ i : Fin n, ns.getD i.1 0 < n := fun i => by rw [hget1]; exact (T.parent i).2
        have hpar_eq : (fun i : Fin n => (⟨ns.getD i.1 0, hpar i⟩ : Fin n)) = T.parent :=
          funext fun i => Fin.ext (hget1 i)
        have hdep0 : ns.getD (n + 0) 0 = 0 := by simpa using (hget2 ⟨0, inst.hn⟩).trans T.depth_root
        have hdeplt : ∀ j : Fin n, j ≠ ⟨0, inst.hn⟩ →
            ns.getD (n + (⟨ns.getD j.1 0, hpar j⟩ : Fin n).1) 0 < ns.getD (n + j.1) 0 := fun j hj => by
          have h1 : (⟨ns.getD j.1 0, hpar j⟩ : Fin n) = T.parent j := Fin.ext (hget1 j)
          rw [h1, hget2 (T.parent j), hget2 j]
          exact T.depth_parent_lt j hj
        have hpe : ∀ j : Fin n, ns.getD (2 * n + j.1) 0 <
            (inst.pieces ⟨ns.getD j.1 0, hpar j⟩).edges.length := fun j => by
          have h1 : (⟨ns.getD j.1 0, hpar j⟩ : Fin n) = T.parent j := Fin.ext (hget1 j)
          rw [h1, hget3 j]; exact (T.parentEdge j).2
        have hce : ∀ j : Fin n, ns.getD (3 * n + j.1) 0 < (inst.pieces j).edges.length := fun j => by
          rw [hget4 j]; exact (T.childEdge j).2
        have hrow : ∀ r : Fin (2 * n - 1), ns.getD (4 * n + tpLen + r.1) 0 < polytopeNumRows inst := fun r => by
          rw [hget6 r]; exact (I r).2
        rw [dif_pos hns_len, dif_pos hpar, dif_pos hdep0, dif_pos hdeplt, dif_pos hpe, dif_pos hce, dif_pos hrow]
        have hTeq : ({ parent := fun i => ⟨ns.getD i.1 0, hpar i⟩,
                       depth := fun i => ns.getD (n + i.1) 0,
                       depth_root := hdep0,
                       depth_parent_lt := hdeplt,
                       parentEdge := fun j => ⟨ns.getD (2 * n + j.1) 0, hpe j⟩,
                       childEdge := fun j => ⟨ns.getD (3 * n + j.1) 0, hce j⟩ } : ContactTree inst) = T :=
          ContactTree.ext hpar_eq (funext hget2) hget3 hget4
        have hsides_eq : (fun p : Fin tpLen =>
            (decide (ns.getD (4 * n + p.1) 0 ≥ 3),
             ⟨ns.getD (4 * n + p.1) 0 % 3, Nat.mod_lt _ (by norm_num)⟩)) = sides := by
          funext p
          rw [hget5 p]
          rcases hsp : sides p with ⟨b, s⟩
          cases b <;> ext <;> simp [s.2, Nat.mod_eq_of_lt]
        have hI_eq : (fun r : Fin (2 * n - 1) => (⟨ns.getD (4 * n + tpLen + r.1) 0, hrow r⟩ : Fin (polytopeNumRows inst))) = I :=
          funext fun r => Fin.ext (hget6 r)
        rw [hTeq, hsides_eq, hI_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hanti, hdet⟩, hrows⟩, hpos⟩
    · rintro ⟨w, _, hv⟩
      unfold verifyNormTranslationCert at hv
      cases hdec : decodeNatListPF w with
      | none => rw [hdec] at hv; simp at hv
      | some ns =>
          rw [hdec] at hv
          simp only at hv
          split_ifs at hv with hlen hpar hdep0 hdeplt hpe hce hrow
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            rcases hv with ⟨⟨⟨hanti, hdet⟩, hrows⟩, hpos⟩
            -- Depth bound: re-extract shortest path or simply use `connTranslationAccepted_iff_rat_cert`!
            -- Notice the reverse direction of `connTranslationAccepted_iff_rat_cert` didn't even need `depth < n`;
            -- we can bound depth by using `lemma_2_7_sound` directly!
            let T : ContactTree inst := {
              parent := fun i => ⟨ns.getD i.1 0, hpar i⟩
              depth := fun i => ns.getD (inst.n + i.1) 0
              depth_root := hdep0
              depth_parent_lt := hdeplt
              parentEdge := fun j => ⟨ns.getD (2 * inst.n + j.1) 0, hpe j⟩
              childEdge := fun j => ⟨ns.getD (3 * inst.n + j.1) 0, hce j⟩
            }
            let sides : ChoiceOfSides inst := fun p =>
              (decide (ns.getD (4 * inst.n + p.1) 0 ≥ 3),
               ⟨ns.getD (4 * inst.n + p.1) 0 % 3, Nat.mod_lt _ (by norm_num)⟩)
            let I : Fin (2 * inst.n - 1) → Fin (polytopeNumRows inst) :=
              fun r => ⟨ns.getD (4 * inst.n + inst.triPairs.length + r.1) 0, hrow r⟩
            -- Build a `ConnTranslationAccepted` placement via `lemma_2_7_sound`, then apply `connTranslationAccepted_iff_rat_cert.mp`
            have halign : T.Aligns (fun _ => 1) := by
              refine ⟨fun _ => by intro h0; have := congr_arg GaussianInt.re h0; simp at this, rfl, fun j hj => ?_⟩
              have hanti' : isAntiparallel (T.psiEdge j).vec (T.chiEdge j).vec = true := hanti j hj
              rcases (isAntiparallel_iff _ _ (T.psiEdge j).vec_ne_zero).mp hanti' with ⟨lam, hlam, heq⟩
              exact ⟨lam, hlam, by simpa [GaussianInt.toComplex_one] using heq⟩
            let z : Fin inst.n → GaussianInt := fun _ => 1
            have hmu : ContactTree.muVec z = fun _ => (1 : ℝ) := by
              funext i; simp [ContactTree.muVec, z, GaussianInt.toComplex_one]
            have hz_unit : ∀ i : Fin inst.n, (z i).unitRot = 1 := fun i => by
              simp [z, GaussianInt.unitRot, GaussianInt.toComplex_one]
            set A := polytopeA inst T z sides
            set B := polytopeB inst T z sides
            set AI := A.submatrix I id
            set BI := B.submatrix I id
            set M_rat := intMatInvRat AI * BI
            set xI_rat := M_rat.mulVec (fun _ => 1)
            set xI := (M_rat.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)
            have hxI_eq : ∀ k, xI k = (xI_rat k : ℝ) := fun k => by
              simp only [xI, xI_rat, hmu, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
                mul_one]
            have hxI_mem : xI ∈ TranslationPolytope inst T z sides := by
              intro r
              have hBr : ((B.map (Rat.cast (K := ℝ))).mulVec (ContactTree.muVec z)) r =
                  ((B.mulVec (fun _ => 1) r : ℚ) : ℝ) := by
                simp only [hmu, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, mul_one]
              have hAr : ((A.map (Int.cast (R := ℝ))).mulVec xI) r =
                  (((A.map (Int.cast (R := ℚ))).mulVec xI_rat r : ℚ) : ℝ) := by
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hxI_eq, Rat.cast_sum,
                  Rat.cast_mul, Rat.cast_intCast]
              rw [hBr, hAr]
              exact_mod_cast hrows r
            have hxI_ζ : 0 < vecToZeta inst xI := by
              unfold vecToZeta; rw [hxI_eq]; exact_mod_cast hpos
            have hsound := lemma_2_7_sound inst T z halign sides hxI_mem hxI_ζ
            have hacc : ConnTranslationAccepted inst := by
              refine ⟨vecToTrans inst xI, ?_⟩
              convert hsound using 2
              funext i; exact (hz_unit i).symm
            exact (connTranslationAccepted_iff_rat_cert inst).mp hacc

/-- **Theorem 21 (Part 1 — Membership in `NP`)**:
Translations-only `CONN` belongs to `NP`. -/
theorem theorem_21_translations_in_np : InNP CONN.TranslationAccepted := by
  let red : PolyManyOne CONN.TranslationAccepted ConnTranslationAccepted := {
    map := normalizeConn
    correct := fun inst => (normalizeConn_translationAccepted_iff inst).symm
    sizeBound := normalizeConn_size_bound
  }
  exact InNP.of_polyManyOne red ⟨normConn_translations_in_np⟩

/-- Explicit integer vertex coordinates of the 12-vertex frame polygon `P₀` in the
3-Partition reduction (Theorem 21 / `consequences.tex`). -/
def threePartitionFrameVerts (inst : ThreePartitionInstance) : Fin 12 → ℤ × ℤ
  | 0  => (0, -2 * (4 * (inst.B : ℤ) + 4 * (inst.k : ℤ) + 8))
  | 1  => (2 * (4 * (inst.B : ℤ) + 4 * (inst.k : ℤ) + 8), 0)
  | 2  => (4 * (inst.B : ℤ) + 2 * (inst.k : ℤ) + 10, 4 * (inst.B : ℤ) + 6 * (inst.k : ℤ) + 6)
  | 3  => (4, 4 * (inst.k : ℤ))
  | 4  => (4 * (inst.B : ℤ), 4 * (inst.k : ℤ))
  | 5  => (4 * (inst.B : ℤ), 0)
  | 6  => (0, 0)
  | 7  => (0, 4 * (inst.k : ℤ))
  | 8  => (2, 4 * (inst.k : ℤ))
  | 9  => (4 * (inst.B : ℤ) + 2 * (inst.k : ℤ) + 9, 4 * (inst.B : ℤ) + 6 * (inst.k : ℤ) + 7)
  | 10 => (0, 2 * (4 * (inst.B : ℤ) + 4 * (inst.k : ℤ) + 8))
  | 11 => (-2 * (4 * (inst.B : ℤ) + 4 * (inst.k : ℤ) + 8), 0)

/-- Explicit integer vertex coordinates of the rectangle piece `P_i = [0, 4 a_i] × [0, 4]`. -/
def threePartitionRectVerts (inst : ThreePartitionInstance) (i : Fin (3 * inst.k)) : Fin 4 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (4 * (inst.a i : ℤ), 0)
  | 2 => (4 * (inst.a i : ℤ), 4)
  | 3 => (0, 4)

/-- Every vertex of `P₀` and every `P_i` in the 3-Partition reduction lies on an integer grid
polynomially bounded in `k + B` (and in `[-(8B + 8k + 16), 8B + 8k + 16]²` whenever `a_i ≤ 2B`,
as in standard 3-Partition where `B/4 < a_i < B/2`). -/
theorem threePartition_grid_bound (inst : ThreePartitionInstance) :
    (∀ v : Fin 12,
      (threePartitionFrameVerts inst v).1.natAbs ≤ 8 * inst.B + 8 * inst.k + 16 ∧
      (threePartitionFrameVerts inst v).2.natAbs ≤ 8 * inst.B + 8 * inst.k + 16) ∧
    (∀ (i : Fin (3 * inst.k)) (v : Fin 4),
      (threePartitionRectVerts inst i v).1.natAbs ≤ 4 * inst.k * inst.B ∧
      (threePartitionRectVerts inst i v).2.natAbs ≤ 4) ∧
    ((∀ i, inst.a i ≤ 2 * inst.B) →
      ∀ (i : Fin (3 * inst.k)) (v : Fin 4),
        (threePartitionRectVerts inst i v).1.natAbs ≤ 8 * inst.B + 8 * inst.k + 16 ∧
        (threePartitionRectVerts inst i v).2.natAbs ≤ 8 * inst.B + 8 * inst.k + 16) := by
  have ha_le : ∀ i : Fin (3 * inst.k), inst.a i ≤ inst.k * inst.B := fun i => by
    rw [← inst.hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [threePartitionFrameVerts] <;> omega
  · intro i v
    have hsum_le : inst.a i ≤ inst.k * inst.B := ha_le i
    fin_cases v <;> simp [threePartitionRectVerts, Int.natAbs_mul] <;> nlinarith
  · intro hbound i v
    have hi := hbound i
    fin_cases v <;> simp [threePartitionRectVerts] <;> omega

/-- **Theorem 21 (Part 2 — Strong `NP`-hardness via `3-Partition`)**:
Exact equivalence between `3-Partition` and translations-only connected assembly of the
frame `P₀` and rectangles `P₁, ..., P_{3k}`. -/
theorem theorem_21_translations_three_partition (inst : ThreePartitionInstance) :
    (∃ (t₀ : ℝ × ℝ) (t : Fin (3 * inst.k) → ℝ × ℝ),
      TranslationAssembly (threePartitionFrame inst) (threePartitionRect inst) t₀ t) ↔
    ThreePartition.Accepted inst :=
  thm_translations_three_partition inst

/-! ## Section 6.3: Theorem 22 (`thm:convex` — Convex Pieces Always Connect) -/

/-- **Theorem 22 (`thm:convex`)**:
Every finite nonempty family of positive-area convex polygons admits translations and proper
rotations with pairwise disjoint interiors whose union has connected interior; moreover,
each new piece meets the preceding union in a single boundary segment of positive length. -/
theorem theorem_22_convex_pieces {n : ℕ} (hn : 1 ≤ n) (P : Fin n → ConvexPolygon) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : Fin n → RigidMotion),
      (∀ i j : Fin n, i ≠ j →
        Disjoint (interior ((M i).apply '' (P (σ i)).pts))
                 (interior ((M j).apply '' (P (σ j)).pts))) ∧
      IsConnected (interior (⋃ i : Fin n, (M i).apply '' (P (σ i)).pts)) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        ∃ (v u : ℂ) (ε : ℝ), ‖u‖ = 1 ∧ 0 < ε ∧
          (⋃ j : Fin (k + 1), (M ⟨j.1, by omega⟩).apply '' (P (σ ⟨j.1, by omega⟩)).pts) ∩
            ((M ⟨k + 1, hk⟩).apply '' (P (σ ⟨k + 1, hk⟩)).pts) =
          segment ℝ v (v + (ε : ℂ) * u)) :=
  thm_convex_pieces hn P

end ConnLean
