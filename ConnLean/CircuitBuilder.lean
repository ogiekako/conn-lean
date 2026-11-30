import ConnLean.Defs

namespace ConnLean

/-!
# Polynomial-Size Boolean Circuit Builder

A lightweight, verified compiler for building `BoolCircuit` DAGs over `{const, not, and}`
with bit-vector arithmetic (`add`, `le`, `mul`, `isqrt`, signed two's-complement arithmetic)
and exact semantic correctness lemmas.
-/

/-- A raw gate referencing earlier wires by index. -/
inductive RawGate where
  | const (b : Bool)
  | not (src : ℕ)
  | and (src₁ src₂ : ℕ)
  deriving DecidableEq, Repr

/-- Incremental circuit builder with `numInputs` input wires and `gates` added in order. -/
structure CircuitBuilder (numInputs : ℕ) where
  gates : Array RawGate
  wf : ∀ (k : ℕ) (hk : k < gates.size),
    match gates[k] with
    | .const _ => True
    | .not s => s < numInputs + k
    | .and s₁ s₂ => s₁ < numInputs + k ∧ s₂ < numInputs + k

namespace CircuitBuilder

variable {numInputs : ℕ}

/-- Empty circuit with no gates. -/
def empty (numInputs : ℕ) : CircuitBuilder numInputs where
  gates := #[]
  wf := fun k hk => absurd hk (Nat.not_lt_zero k)

/-- Total number of wires currently in the builder. -/
def numWires (cb : CircuitBuilder numInputs) : ℕ := numInputs + cb.gates.size

/-- Convert a well-formed `RawGate` to a `Gate`. -/
def RawGate.toGate {numInputs k : ℕ} : (g : RawGate) →
    (match g with
      | .const _ => True
      | .not s => s < numInputs + k
      | .and s₁ s₂ => s₁ < numInputs + k ∧ s₂ < numInputs + k) →
    Gate numInputs k
  | .const b, _ => .const b
  | .not s, h => .not ⟨s, h⟩
  | .and s₁ s₂, h => .and ⟨s₁, h.1⟩ ⟨s₂, h.2⟩

lemma RawGate.toGate_const {numInputs k : ℕ} {g : RawGate} {b : Bool} (h : g = .const b) (hwf) :
    RawGate.toGate (numInputs := numInputs) (k := k) g hwf = .const b := by subst h; rfl

lemma RawGate.toGate_not {numInputs k : ℕ} {g : RawGate} {s : ℕ} (h : g = .not s) (hwf)
    (hs : s < numInputs + k) :
    RawGate.toGate (numInputs := numInputs) (k := k) g hwf = .not ⟨s, hs⟩ := by subst h; rfl

lemma RawGate.toGate_and {numInputs k : ℕ} {g : RawGate} {s₁ s₂ : ℕ} (h : g = .and s₁ s₂) (hwf)
    (hs₁ : s₁ < numInputs + k) (hs₂ : s₂ < numInputs + k) :
    RawGate.toGate (numInputs := numInputs) (k := k) g hwf = .and ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ := by subst h; rfl

/-- Convert a `CircuitBuilder` to a `BoolCircuit`. -/
def toBoolCircuit (cb : CircuitBuilder numInputs) : BoolCircuit where
  numInputs := numInputs
  numGates := cb.gates.size
  gates := fun k => RawGate.toGate cb.gates[k.1] (cb.wf k.1 k.2)

@[simp] lemma toBoolCircuit_numInputs (cb : CircuitBuilder numInputs) :
    cb.toBoolCircuit.numInputs = numInputs := rfl

@[simp] lemma toBoolCircuit_numGates (cb : CircuitBuilder numInputs) :
    cb.toBoolCircuit.numGates = cb.gates.size := rfl

/-- Evaluate a wire in `cb` (using `BoolCircuit.evalWire`). -/
def eval (cb : CircuitBuilder numInputs) (w : Fin numInputs → Bool) (idx : ℕ)
    (h : idx < cb.numWires) : Bool :=
  cb.toBoolCircuit.evalWire w idx h

lemma eval_input (cb : CircuitBuilder numInputs) (w : Fin numInputs → Bool)
    (idx : ℕ) (h : idx < numInputs) :
    cb.eval w idx (by unfold numWires; omega) = w ⟨idx, h⟩ := by
  unfold eval
  rw [BoolCircuit.evalWire]
  simp [toBoolCircuit_numInputs, h]

lemma eval_gate_const (cb : CircuitBuilder numInputs) (w : Fin numInputs → Bool)
    (idx : ℕ) (hge : numInputs ≤ idx) (hlt : idx < cb.numWires) (b : Bool)
    (hg : cb.gates[idx - numInputs]'(by unfold numWires at hlt; omega) = .const b) :
    cb.eval w idx hlt = b := by
  unfold eval; rw [BoolCircuit.evalWire, dif_neg (by simp [hge])]
  have hgate : cb.toBoolCircuit.gates ⟨idx - cb.toBoolCircuit.numInputs, by unfold numWires at hlt; simp; omega⟩ =
      .const b :=
    RawGate.toGate_const hg _
  dsimp only; rw [hgate]

lemma eval_gate_not (cb : CircuitBuilder numInputs) (w : Fin numInputs → Bool)
    (idx : ℕ) (hge : numInputs ≤ idx) (hlt : idx < cb.numWires) (s : ℕ)
    (hg : cb.gates[idx - numInputs]'(by unfold numWires at hlt; omega) = .not s) :
    cb.eval w idx hlt = !(cb.eval w s (by
      have hwf := cb.wf (idx - numInputs) (by unfold numWires at hlt; omega)
      rw [hg] at hwf; unfold numWires at hlt ⊢; omega)) := by
  unfold eval; rw [BoolCircuit.evalWire, dif_neg (by simp [hge])]
  have hs : s < cb.toBoolCircuit.numInputs + (idx - cb.toBoolCircuit.numInputs) := by
    have hwf := cb.wf (idx - numInputs) (by unfold numWires at hlt; omega)
    rw [hg] at hwf; exact hwf
  have hgate : cb.toBoolCircuit.gates ⟨idx - cb.toBoolCircuit.numInputs, by unfold numWires at hlt; simp; omega⟩ =
      .not ⟨s, hs⟩ :=
    RawGate.toGate_not hg _ hs
  dsimp only; rw [hgate]

lemma eval_gate_and (cb : CircuitBuilder numInputs) (w : Fin numInputs → Bool)
    (idx : ℕ) (hge : numInputs ≤ idx) (hlt : idx < cb.numWires) (s₁ s₂ : ℕ)
    (hg : cb.gates[idx - numInputs]'(by unfold numWires at hlt; omega) = .and s₁ s₂) :
    cb.eval w idx hlt = ((cb.eval w s₁ (by
      have hwf := cb.wf (idx - numInputs) (by unfold numWires at hlt; omega)
      rw [hg] at hwf; unfold numWires at hlt ⊢; omega)) &&
      (cb.eval w s₂ (by
      have hwf := cb.wf (idx - numInputs) (by unfold numWires at hlt; omega)
      rw [hg] at hwf; unfold numWires at hlt ⊢; omega))) := by
  unfold eval; rw [BoolCircuit.evalWire, dif_neg (by simp [hge])]
  have hs : s₁ < cb.toBoolCircuit.numInputs + (idx - cb.toBoolCircuit.numInputs) ∧
            s₂ < cb.toBoolCircuit.numInputs + (idx - cb.toBoolCircuit.numInputs) := by
    have hwf := cb.wf (idx - numInputs) (by unfold numWires at hlt; omega)
    rw [hg] at hwf; exact hwf
  have hgate : cb.toBoolCircuit.gates ⟨idx - cb.toBoolCircuit.numInputs, by unfold numWires at hlt; simp; omega⟩ =
      .and ⟨s₁, hs.1⟩ ⟨s₂, hs.2⟩ :=
    RawGate.toGate_and hg _ hs.1 hs.2
  dsimp only; rw [hgate]

/-- Append a single well-formed `RawGate` and return `(newBuilder, outputWire)`. -/
def pushGate (cb : CircuitBuilder numInputs) (g : RawGate)
    (hg : match g with
      | .const _ => True
      | .not s => s < cb.numWires
      | .and s₁ s₂ => s₁ < cb.numWires ∧ s₂ < cb.numWires) :
    CircuitBuilder numInputs × ℕ :=
  let cb' : CircuitBuilder numInputs :=
    { gates := cb.gates.push g
      wf := fun k hk => by
        rw [Array.size_push] at hk
        by_cases hlt : k < cb.gates.size
        · rw [Array.getElem_push_lt hlt]
          exact cb.wf k hlt
        · have heq : k = cb.gates.size := by omega
          subst heq
          rw [Array.getElem_push_eq]
          exact hg }
  (cb', cb.numWires)

lemma pushGate_numWires (cb : CircuitBuilder numInputs) (g : RawGate) (hg) :
    (cb.pushGate g hg).1.numWires = cb.numWires + 1 := by
  simp [pushGate, numWires, Array.size_push]; omega

lemma pushGate_wire_lt (cb : CircuitBuilder numInputs) (g : RawGate) (hg) :
    (cb.pushGate g hg).2 < (cb.pushGate g hg).1.numWires := by
  rw [pushGate_numWires]; simp [pushGate]

/-- Appending a gate preserves the evaluation of all existing wires. -/
lemma eval_pushGate_old (cb : CircuitBuilder numInputs) (g : RawGate) (hg)
    (w : Fin numInputs → Bool) (idx : ℕ) (hidx : idx < cb.numWires) :
    (cb.pushGate g hg).1.eval w idx (by rw [pushGate_numWires]; omega) =
      cb.eval w idx hidx := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    by_cases hlt : idx < numInputs
    · rw [eval_input _ w idx hlt, eval_input _ w idx hlt]
    · have hge : numInputs ≤ idx := by omega
      have hk : idx - numInputs < cb.gates.size := by unfold numWires at hidx; omega
      have hget : (cb.pushGate g hg).1.gates[idx - numInputs]'(by simp [pushGate, Array.size_push]; omega) =
          cb.gates[idx - numInputs]'hk := by
        simp [pushGate, Array.getElem_push_lt hk]
      rcases h : cb.gates[idx - numInputs]'hk with b | s | ⟨s₁, s₂⟩
      · rw [eval_gate_const _ w idx hge _ b (hget.trans h), eval_gate_const _ w idx hge _ b h]
      · have hwf := cb.wf (idx - numInputs) hk
        rw [h] at hwf
        rw [eval_gate_not _ w idx hge _ s (hget.trans h), eval_gate_not _ w idx hge _ s h]
        congr 1
        exact ih s (by omega) (by unfold numWires at hidx ⊢; omega)
      · have hwf := cb.wf (idx - numInputs) hk
        rw [h] at hwf
        rw [eval_gate_and _ w idx hge _ s₁ s₂ (hget.trans h), eval_gate_and _ w idx hge _ s₁ s₂ h]
        congr 1
        · exact ih s₁ (by omega) (by unfold numWires at hidx ⊢; omega)
        · exact ih s₂ (by omega) (by unfold numWires at hidx ⊢; omega)

/-- Evaluating the newly pushed gate gives its expected Boolean value. -/
lemma eval_pushGate_const (cb : CircuitBuilder numInputs) (b : Bool)
    (w : Fin numInputs → Bool) :
    let res := cb.pushGate (.const b) trivial
    res.1.eval w res.2 (pushGate_wire_lt cb (.const b) trivial) = b := by
  dsimp only
  have hge : numInputs ≤ (cb.pushGate (.const b) trivial).2 := by simp [pushGate, numWires]
  have hget : (cb.pushGate (.const b) trivial).1.gates[(cb.pushGate (.const b) trivial).2 - numInputs]'(by
      simp [pushGate, numWires, Array.size_push]) = .const b := by
    have heq : cb.numWires - numInputs = cb.gates.size := by unfold numWires; omega
    simp [pushGate, heq]
  exact eval_gate_const _ w _ hge _ b hget

lemma eval_pushGate_not (cb : CircuitBuilder numInputs) (s : ℕ) (hs : s < cb.numWires)
    (w : Fin numInputs → Bool) :
    let res := cb.pushGate (.not s) hs
    res.1.eval w res.2 (pushGate_wire_lt cb (.not s) hs) = !(cb.eval w s hs) := by
  dsimp only
  have hge : numInputs ≤ (cb.pushGate (.not s) hs).2 := by simp [pushGate, numWires]
  have hget : (cb.pushGate (.not s) hs).1.gates[(cb.pushGate (.not s) hs).2 - numInputs]'(by
      simp [pushGate, numWires, Array.size_push]) = .not s := by
    have heq : cb.numWires - numInputs = cb.gates.size := by unfold numWires; omega
    simp [pushGate, heq]
  rw [eval_gate_not _ w _ hge _ s hget]
  congr 1
  exact eval_pushGate_old cb (.not s) hs w s hs

lemma eval_pushGate_and (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs : s₁ < cb.numWires ∧ s₂ < cb.numWires) (w : Fin numInputs → Bool) :
    let res := cb.pushGate (.and s₁ s₂) hs
    res.1.eval w res.2 (pushGate_wire_lt cb (.and s₁ s₂) hs) =
      ((cb.eval w s₁ hs.1) && (cb.eval w s₂ hs.2)) := by
  dsimp only
  have hge : numInputs ≤ (cb.pushGate (.and s₁ s₂) hs).2 := by simp [pushGate, numWires]
  have hget : (cb.pushGate (.and s₁ s₂) hs).1.gates[(cb.pushGate (.and s₁ s₂) hs).2 - numInputs]'(by
      simp [pushGate, numWires, Array.size_push]) = .and s₁ s₂ := by
    have heq : cb.numWires - numInputs = cb.gates.size := by unfold numWires; omega
    simp [pushGate, heq]
  rw [eval_gate_and _ w _ hge _ s₁ s₂ hget]
  congr 1
  · exact eval_pushGate_old cb (.and s₁ s₂) hs w s₁ hs.1
  · exact eval_pushGate_old cb (.and s₁ s₂) hs w s₂ hs.2

/-! ### Extends relation: monotonic circuit growth -/

/-- `cb₂` extends `cb₁` if `cb₂` agrees with `cb₁` on all wires of `cb₁`. -/
def Extends (cb₁ cb₂ : CircuitBuilder numInputs) : Prop :=
  ∃ hle : cb₁.numWires ≤ cb₂.numWires,
    ∀ (w : Fin numInputs → Bool) (idx : ℕ) (h : idx < cb₁.numWires),
      cb₂.eval w idx (Nat.lt_of_lt_of_le h hle) = cb₁.eval w idx h

lemma Extends.refl (cb : CircuitBuilder numInputs) : cb.Extends cb :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

lemma Extends.trans {cb₁ cb₂ cb₃ : CircuitBuilder numInputs}
    (h12 : cb₁.Extends cb₂) (h23 : cb₂.Extends cb₃) : cb₁.Extends cb₃ := by
  rcases h12 with ⟨hle12, hev12⟩
  rcases h23 with ⟨hle23, hev23⟩
  refine ⟨le_trans hle12 hle23, fun w idx h => ?_⟩
  rw [hev23 w idx (Nat.lt_of_lt_of_le h hle12), hev12 w idx h]

lemma Extends.pushGate (cb : CircuitBuilder numInputs) (g : RawGate) (hg) :
    cb.Extends (cb.pushGate g hg).1 := by
  refine ⟨by rw [pushGate_numWires]; omega, fun w idx h => ?_⟩
  exact eval_pushGate_old cb g hg w idx h

/-! ### Derived Boolean combinators -/

/-- A circuit-building step returning a wire index paired with proof of validity and extension. -/
structure WireResult (cb : CircuitBuilder numInputs) (spec : (Fin numInputs → Bool) → Bool) where
  cb' : CircuitBuilder numInputs
  wire : ℕ
  ext : cb.Extends cb'
  lt : wire < cb'.numWires
  correct : ∀ w, cb'.eval w wire lt = spec w

def mkConst (cb : CircuitBuilder numInputs) (b : Bool) :
    WireResult cb (fun _ => b) :=
  let r := cb.pushGate (.const b) trivial
  { cb' := r.1
    wire := r.2
    ext := Extends.pushGate cb (.const b) trivial
    lt := pushGate_wire_lt cb (.const b) trivial
    correct := fun w => eval_pushGate_const cb b w }

def mkInput (cb : CircuitBuilder numInputs) (i : Fin numInputs) :
    WireResult cb (fun w => w i) where
  cb' := cb
  wire := i.1
  ext := Extends.refl cb
  lt := by unfold numWires; omega
  correct := fun w => eval_input cb w i.1 i.2

def mkNot (cb : CircuitBuilder numInputs) (s : ℕ) (hs : s < cb.numWires)
    {spec : (Fin numInputs → Bool) → Bool} (hspec : ∀ w, cb.eval w s hs = spec w) :
    WireResult cb (fun w => !(spec w)) :=
  let r := cb.pushGate (.not s) hs
  { cb' := r.1
    wire := r.2
    ext := Extends.pushGate cb (.not s) hs
    lt := pushGate_wire_lt cb (.not s) hs
    correct := fun w => by rw [eval_pushGate_not, hspec] }

def mkAnd (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    WireResult cb (fun w => spec₁ w && spec₂ w) :=
  let r := cb.pushGate (.and s₁ s₂) ⟨hs₁, hs₂⟩
  { cb' := r.1
    wire := r.2
    ext := Extends.pushGate cb (.and s₁ s₂) ⟨hs₁, hs₂⟩
    lt := pushGate_wire_lt cb (.and s₁ s₂) ⟨hs₁, hs₂⟩
    correct := fun w => by rw [eval_pushGate_and, hspec₁, hspec₂] }

def mkOr (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    WireResult cb (fun w => spec₁ w || spec₂ w) :=
  let n₁ := cb.mkNot s₁ hs₁ hspec₁
  have hs₂' : s₂ < n₁.cb'.numWires := Nat.lt_of_lt_of_le hs₂ n₁.ext.1
  let n₂ := n₁.cb'.mkNot s₂ hs₂' (fun w => by rw [n₁.ext.2 w s₂ hs₂, hspec₂])
  have hn₁' : n₁.wire < n₂.cb'.numWires := Nat.lt_of_lt_of_le n₁.lt n₂.ext.1
  let a := n₂.cb'.mkAnd n₁.wire n₂.wire hn₁' n₂.lt
    (fun w => by rw [n₂.ext.2 w n₁.wire n₁.lt, n₁.correct]) n₂.correct
  let res := a.cb'.mkNot a.wire a.lt a.correct
  { cb' := res.cb'
    wire := res.wire
    ext := n₁.ext.trans (n₂.ext.trans (a.ext.trans res.ext))
    lt := res.lt
    correct := fun w => by rw [res.correct]; cases spec₁ w <;> cases spec₂ w <;> rfl }

def mkXor (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    WireResult cb (fun w => xor (spec₁ w) (spec₂ w)) :=
  let o := cb.mkOr s₁ s₂ hs₁ hs₂ hspec₁ hspec₂
  have hs₁' : s₁ < o.cb'.numWires := Nat.lt_of_lt_of_le hs₁ o.ext.1
  have hs₂' : s₂ < o.cb'.numWires := Nat.lt_of_lt_of_le hs₂ o.ext.1
  let a := o.cb'.mkAnd s₁ s₂ hs₁' hs₂'
    (fun w => by rw [o.ext.2 w s₁ hs₁, hspec₁])
    (fun w => by rw [o.ext.2 w s₂ hs₂, hspec₂])
  let na := a.cb'.mkNot a.wire a.lt a.correct
  have ho' : o.wire < na.cb'.numWires :=
    Nat.lt_of_lt_of_le o.lt (a.ext.trans na.ext).1
  let res := na.cb'.mkAnd o.wire na.wire ho' na.lt
    (fun w => by rw [(a.ext.trans na.ext).2 w o.wire o.lt, o.correct]) na.correct
  { cb' := res.cb'
    wire := res.wire
    ext := o.ext.trans (a.ext.trans (na.ext.trans res.ext))
    lt := res.lt
    correct := fun w => by rw [res.correct]; cases spec₁ w <;> cases spec₂ w <;> rfl }

def mkIff (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    WireResult cb (fun w => spec₁ w == spec₂ w) :=
  let x := cb.mkXor s₁ s₂ hs₁ hs₂ hspec₁ hspec₂
  let res := x.cb'.mkNot x.wire x.lt x.correct
  { cb' := res.cb'
    wire := res.wire
    ext := x.ext.trans res.ext
    lt := res.lt
    correct := fun w => by rw [res.correct]; cases spec₁ w <;> cases spec₂ w <;> rfl }

def mkMux (cb : CircuitBuilder numInputs) (c t f : ℕ)
    (hc : c < cb.numWires) (ht : t < cb.numWires) (hf : f < cb.numWires)
    {sc st sf : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (hst : ∀ w, cb.eval w t ht = st w)
    (hsf : ∀ w, cb.eval w f hf = sf w) :
    WireResult cb (fun w => if sc w then st w else sf w) :=
  let nc := cb.mkNot c hc hsc
  have hc' : c < nc.cb'.numWires := Nat.lt_of_lt_of_le hc nc.ext.1
  have ht' : t < nc.cb'.numWires := Nat.lt_of_lt_of_le ht nc.ext.1
  let ct := nc.cb'.mkAnd c t hc' ht'
    (fun w => by rw [nc.ext.2 w c hc, hsc])
    (fun w => by rw [nc.ext.2 w t ht, hst])
  have hnc' : nc.wire < ct.cb'.numWires := Nat.lt_of_lt_of_le nc.lt ct.ext.1
  have hf' : f < ct.cb'.numWires := Nat.lt_of_lt_of_le hf (nc.ext.trans ct.ext).1
  let ncf := ct.cb'.mkAnd nc.wire f hnc' hf'
    (fun w => by rw [ct.ext.2 w nc.wire nc.lt, nc.correct])
    (fun w => by rw [(nc.ext.trans ct.ext).2 w f hf, hsf])
  have hct' : ct.wire < ncf.cb'.numWires := Nat.lt_of_lt_of_le ct.lt ncf.ext.1
  let res := ncf.cb'.mkOr ct.wire ncf.wire hct' ncf.lt
    (fun w => by rw [ncf.ext.2 w ct.wire ct.lt, ct.correct]) ncf.correct
  { cb' := res.cb'
    wire := res.wire
    ext := nc.ext.trans (ct.ext.trans (ncf.ext.trans res.ext))
    lt := res.lt
    correct := fun w => by rw [res.correct]; cases sc w <;> cases st w <;> cases sf w <;> rfl }

/-! ### Bit-Vector Arithmetic (`Nat` and Two's-Complement `ℤ`) -/

/-- Unsigned value of a little-endian `W`-bit vector. -/
def natVal {W : ℕ} (bits : Fin W → Bool) : ℕ :=
  ∑ i : Fin W, if bits i then 2 ^ i.1 else 0

lemma natVal_zero (bits : Fin 0 → Bool) : natVal bits = 0 := by
  simp [natVal]

lemma natVal_succ {W : ℕ} (bits : Fin (W + 1) → Bool) :
    natVal bits = natVal (fun i : Fin W => bits i.castSucc) +
      (if bits ⟨W, Nat.lt_succ_self W⟩ then 2 ^ W else 0) := by
  unfold natVal
  rw [Fin.sum_univ_castSucc]
  rfl

lemma natVal_lt {W : ℕ} (bits : Fin W → Bool) : natVal bits < 2 ^ W := by
  induction W with
  | zero => simp [natVal]
  | succ W ih =>
    rw [natVal_succ, pow_succ']
    have h := ih (fun i : Fin W => bits i.castSucc)
    cases bits ⟨W, Nat.lt_succ_self W⟩ <;> simp <;> omega

lemma natVal_testBit (n : ℕ) (W : ℕ) (h : n < 2 ^ W) :
    natVal (fun i : Fin W => n.testBit i.1) = n := by
  induction W generalizing n with
  | zero => simp [natVal]; omega
  | succ W ih =>
    rw [natVal_succ]
    have hmod : n % 2 ^ W < 2 ^ W := Nat.mod_lt n (by positivity)
    have hbits : (fun i : Fin W => n.testBit i.castSucc.1) = fun i : Fin W => (n % 2 ^ W).testBit i.1 := by
      funext i
      rw [Nat.testBit_mod_two_pow]
      simp [i.2]
    have hsub : natVal (fun i : Fin W => n.testBit i.castSucc.1) = n % 2 ^ W := by
      rw [hbits]; exact ih (n % 2 ^ W) hmod
    rw [hsub]
    have hdiv : n / 2 ^ W < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using h
    have htb : n.testBit W = decide (n / 2 ^ W = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : (n / 2 ^ W) % 2 = n / 2 ^ W := Nat.mod_eq_of_lt hdiv
      rw [this]
    have hdecomp : n = n % 2 ^ W + 2 ^ W * (n / 2 ^ W) := (Nat.mod_add_div n (2 ^ W)).symm
    have h01 : n / 2 ^ W = 0 ∨ n / 2 ^ W = 1 := by
      rcases Nat.eq_zero_or_pos (n / 2 ^ W) with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (by omega)
    rcases h01 with h0 | h1
    · simp only [htb, h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [h0, mul_zero, add_zero] at hdecomp; exact hdecomp.symm
    · simp only [htb, h1, decide_true, ↓reduceIte]
      rw [h1, mul_one] at hdecomp; exact hdecomp.symm

lemma natVal_mod_two_pow (n : ℕ) (W : ℕ) :
    natVal (fun i : Fin W => n.testBit i.1) = n % 2 ^ W := by
  have hbits : (fun i : Fin W => n.testBit i.1) = (fun i : Fin W => (n % 2 ^ W).testBit i.1) := by
    funext i; rw [Nat.testBit_mod_two_pow]; simp [i.2]
  rw [hbits]
  exact natVal_testBit (n % 2 ^ W) W (Nat.mod_lt n (by positivity))

lemma natVal_testBit_eq {W : ℕ} (f : Fin W → Bool) (j : Fin W) :
    (natVal f).testBit j.1 = f j := by
  induction W with
  | zero => exact j.elim0
  | succ W ih =>
    have hlt : natVal (fun l : Fin W => f l.castSucc) < 2 ^ W := natVal_lt _
    rw [natVal_succ]
    by_cases hj : j.1 < W
    · have hmod : (natVal (fun l : Fin W => f l.castSucc) +
          if f ⟨W, Nat.lt_succ_self W⟩ then 2 ^ W else 0) % 2 ^ W =
          natVal (fun l : Fin W => f l.castSucc) := by
        cases f ⟨W, Nat.lt_succ_self W⟩
        · simp [Nat.mod_eq_of_lt hlt]
        · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have htb := Nat.testBit_mod_two_pow (natVal (fun l : Fin W => f l.castSucc) +
          if f ⟨W, Nat.lt_succ_self W⟩ then 2 ^ W else 0) W j.1
      simp only [hj, decide_true, Bool.true_and] at htb
      rw [← htb, hmod]
      simpa [Fin.castSucc] using ih (fun l : Fin W => f l.castSucc) ⟨j.1, hj⟩
    · have hjeq : j = ⟨W, Nat.lt_succ_self W⟩ := by ext; simp; omega
      rw [hjeq, Nat.testBit_eq_decide_div_mod_eq]
      cases hf : f ⟨W, Nat.lt_succ_self W⟩
      · simp [Nat.div_eq_of_lt hlt]
      · simp [Nat.add_div_right _ (by positivity : 0 < 2 ^ W), Nat.div_eq_of_lt hlt]

lemma twosComplement_eq_natVal_sub {W : ℕ} (hW : 1 ≤ W) (bits : Fin W → Bool) :
    twosComplement bits =
      (natVal bits : ℤ) - (if bits ⟨W - 1, by omega⟩ then (2 : ℤ) ^ W else 0) := by
  unfold twosComplement
  have hne : W ≠ 0 := by omega
  rw [dif_neg hne]
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  rw [natVal_succ]
  have hsum : (natVal (fun i : Fin k => bits i.castSucc) : ℤ) =
      ∑ i : Fin k, if bits ⟨i.1, by omega⟩ then (2 : ℤ) ^ i.1 else 0 := by
    unfold natVal
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    change (if bits ⟨i.1, by omega⟩ = true then (2 : ℤ) ^ i.1 else 0) = _
    rfl
  simp only [Nat.add_sub_cancel] at *
  rw [Nat.cast_add, hsum]
  cases bits ⟨k, Nat.lt_succ_self k⟩
  · simp
    apply Finset.sum_congr rfl; intro i _; rfl
  · simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
    ring_nf
    congr 1

/-- Representation of an integer `z` in `W`-bit two's complement as a natural `< 2^W`. -/
def intToTwosNat (W : ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z then z.toNat % 2 ^ W
  else (2 ^ W - ((-z).toNat % 2 ^ W)) % 2 ^ W

lemma twosComplement_intToTwosNat {W : ℕ} (hW : 1 ≤ W) (z : ℤ)
    (hlo : -((2 : ℤ) ^ (W - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (W - 1)) :
    twosComplement (fun i : Fin W => (intToTwosNat W z).testBit i.1) = z := by
  rw [twosComplement_eq_natVal_sub hW]
  have hlt2 : intToTwosNat W z < 2 ^ W := by
    unfold intToTwosNat; split_ifs <;> exact Nat.mod_lt _ (by positivity)
  rw [natVal_testBit _ W hlt2]
  have hpow : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
    simp [pow_succ']
  have hcast_pow : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  by_cases hz : 0 ≤ z
  · have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    have hnat : z.toNat < 2 ^ (W - 1) := by omega
    have hval : intToTwosNat W z = z.toNat := by
      unfold intToTwosNat; rw [if_pos hz, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have hmsb : z.toNat.testBit (W - 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : z.toNat / 2 ^ (W - 1) = 0 := Nat.div_eq_of_lt hnat
      simp [this]
    simp [hmsb, hzn]
  · have hzn : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hpos : 0 < (-z).toNat := by omega
    have hle : (-z).toNat ≤ 2 ^ (W - 1) := by omega
    have hmod : (-z).toNat % 2 ^ W = (-z).toNat := Nat.mod_eq_of_lt (by omega)
    have hval : intToTwosNat W z = 2 ^ W - (-z).toNat := by
      unfold intToTwosNat
      rw [if_neg hz, hmod, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have hmsb : (2 ^ W - (-z).toNat).testBit (W - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hge1 : 1 ≤ (2 ^ W - (-z).toNat) / 2 ^ (W - 1) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hlt2' : (2 ^ W - (-z).toNat) / 2 ^ (W - 1) < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      have hdiv : (2 ^ W - (-z).toNat) / 2 ^ (W - 1) = 1 := by omega
      simp [hdiv]
    simp only [hmsb, ↓reduceIte]
    have hleW : (-z).toNat ≤ 2 ^ W := by omega
    rw [Nat.cast_sub hleW]
    push_cast
    omega

/-- A `W`-bit vector of wires in `cb` computing `spec : (Fin numInputs → Bool) → ℕ` (mod `2^W`). -/
structure VecResult (cb : CircuitBuilder numInputs) (W : ℕ) (spec : (Fin numInputs → Bool) → ℕ) where
  cb' : CircuitBuilder numInputs
  wires : Fin W → ℕ
  ext : cb.Extends cb'
  lt : ∀ i, wires i < cb'.numWires
  correct : ∀ w, natVal (fun i => cb'.eval w (wires i) (lt i)) = spec w % 2 ^ W

/-- Helper: build a list of `W` independent wires from a family of wire-builders. -/
def mkVecOfBits (cb : CircuitBuilder numInputs) :
    (W : ℕ) → (spec : Fin W → (Fin numInputs → Bool) → Bool) →
    (build : ∀ (i : Fin W) (c : CircuitBuilder numInputs), WireResult c (spec i)) →
    { r : CircuitBuilder numInputs × (Fin W → ℕ) //
      cb.Extends r.1 ∧ (∀ i, r.2 i < r.1.numWires) ∧
      (∀ w i (h : r.2 i < r.1.numWires), r.1.eval w (r.2 i) h = spec i w) }
  | 0, _, _ => ⟨(cb, Fin.elim0), Extends.refl cb, fun i => i.elim0, fun _ i => i.elim0⟩
  | W + 1, spec, build =>
    let prev := mkVecOfBits cb W (fun i => spec i.castSucc) (fun i => build i.castSucc)
    let last := build ⟨W, Nat.lt_succ_self W⟩ prev.1.1
    let wires : Fin (W + 1) → ℕ := fun i =>
      if h : i.1 < W then prev.1.2 ⟨i.1, h⟩ else last.wire
    ⟨(last.cb', wires),
     prev.2.1.trans last.ext,
     fun i => by
       dsimp only [wires]; split_ifs with h
       · exact Nat.lt_of_lt_of_le (prev.2.2.1 ⟨i.1, h⟩) last.ext.1
       · exact last.lt,
     fun w i hi => by
       dsimp only [wires] at hi ⊢
       split_ifs with h
       · have hprev := prev.2.2.1 ⟨i.1, h⟩
         rw [last.ext.2 w (prev.1.2 ⟨i.1, h⟩) hprev, prev.2.2.2 w ⟨i.1, h⟩ hprev]
         have heq : (⟨i.1, h⟩ : Fin W).castSucc = i := by ext; rfl
         rw [heq]
       · have heq : i = ⟨W, Nat.lt_succ_self W⟩ := by ext; simp; omega
         rw [last.correct w, heq]⟩

/-- Constant `W`-bit vector representing `v % 2^W`. -/
def mkConstVec (cb : CircuitBuilder numInputs) (W : ℕ) (v : ℕ) :
    VecResult cb W (fun _ => v) :=
  let r := mkVecOfBits cb W (fun i _ => v.testBit i.1) (fun i c => c.mkConst (v.testBit i.1))
  { cb' := r.1.1
    wires := r.1.2
    ext := r.2.1
    lt := r.2.2.1
    correct := fun w => by
      have h : (fun i : Fin W => r.1.1.eval w (r.1.2 i) (r.2.2.1 i)) = fun i => v.testBit i.1 := by
        funext i; exact r.2.2.2 w i (r.2.2.1 i)
      rw [h, natVal_mod_two_pow] }

/-- Multiplexer between two `W`-bit vectors: `if cond then a else b`. -/
def mkMuxVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    VecResult cb W (fun w => if sc w then sa w else sb w) :=
  let rec go : (k : ℕ) → (hk : k ≤ W) →
      { r : CircuitBuilder numInputs × (Fin k → ℕ) //
        cb.Extends r.1 ∧ (∀ i, r.2 i < r.1.numWires) ∧
        (∀ w i (hi : r.2 i < r.1.numWires),
          r.1.eval w (r.2 i) hi = if sc w then cb.eval w (a ⟨i.1, by omega⟩) (ha _)
                                  else cb.eval w (b ⟨i.1, by omega⟩) (hb _)) }
    | 0, _ => ⟨(cb, Fin.elim0), Extends.refl cb, fun i => i.elim0, fun _ i => i.elim0⟩
    | k + 1, hk =>
      match go k (by omega) with
      | ⟨(cb1, ws1), ext1, lt1, cor1⟩ =>
        let idx : Fin W := ⟨k, hk⟩
        match cb1.mkMux c (a idx) (b idx)
          (Nat.lt_of_lt_of_le hc ext1.1)
          (Nat.lt_of_lt_of_le (ha idx) ext1.1)
          (Nat.lt_of_lt_of_le (hb idx) ext1.1)
          (sc := sc) (st := fun w => cb.eval w (a idx) (ha idx)) (sf := fun w => cb.eval w (b idx) (hb idx))
          (fun w => by rw [ext1.2 w c hc, hsc])
          (fun w => ext1.2 w (a idx) (ha idx))
          (fun w => ext1.2 w (b idx) (hb idx)) with
        | ⟨cb2, mw, ext2, mlt, mcor⟩ =>
          let wires : Fin (k + 1) → ℕ := fun i =>
            if h : i.1 < k then ws1 ⟨i.1, h⟩ else mw
          ⟨(cb2, wires),
           ext1.trans ext2,
           fun i => by
             dsimp only [wires]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (lt1 ⟨i.1, h⟩) ext2.1
             · exact mlt,
           fun w i hi => by
             dsimp only [wires] at hi ⊢; split_ifs with h
             · rw [ext2.2 w (ws1 ⟨i.1, h⟩) (lt1 ⟨i.1, h⟩), cor1 w ⟨i.1, h⟩ (lt1 ⟨i.1, h⟩)]
             · have heq : (⟨i.1, by omega⟩ : Fin W) = idx := by ext; dsimp [idx]; omega
               rw [mcor w, heq]⟩
  match go W le_rfl with
  | ⟨(cbF, wsF), extF, ltF, corF⟩ =>
    { cb' := cbF
      wires := wsF
      ext := extF
      lt := ltF
      correct := fun w => by
        cases hscw : sc w
        · have hbits : (fun i : Fin W => cbF.eval w (wsF i) (ltF i)) =
              fun i => cb.eval w (b i) (hb i) := by
            funext i; rw [corF w i (ltF i), hscw]; rfl
          rw [hbits, hsb w]; simp
        · have hbits : (fun i : Fin W => cbF.eval w (wsF i) (ltF i)) =
              fun i => cb.eval w (a i) (ha i) := by
            funext i; rw [corF w i (ltF i), hscw]; rfl
          rw [hbits, hsa w]; simp }

/-- Full adder on three wires `(a, b, cin)` returning `(sumWire, coutWire)`. -/
def mkFullAdder (cb : CircuitBuilder numInputs) (a b cin : ℕ)
    (ha : a < cb.numWires) (hb : b < cb.numWires) (hcin : cin < cb.numWires)
    {sa sb sc : (Fin numInputs → Bool) → Bool}
    (hsa : ∀ w, cb.eval w a ha = sa w)
    (hsb : ∀ w, cb.eval w b hb = sb w)
    (hsc : ∀ w, cb.eval w cin hcin = sc w) :
    { r : CircuitBuilder numInputs × ℕ × ℕ //
      cb.Extends r.1 ∧ r.2.1 < r.1.numWires ∧ r.2.2 < r.1.numWires ∧
      (∀ w (hs : r.2.1 < r.1.numWires) (hc : r.2.2 < r.1.numWires),
        (if r.1.eval w r.2.1 hs then 1 else 0) + 2 * (if r.1.eval w r.2.2 hc then 1 else 0) =
        (if sa w then 1 else 0) + (if sb w then 1 else 0) + (if sc w then 1 else 0)) } :=
  match cb.mkXor a b ha hb hsa hsb with
  | ⟨cb1, w_ab, ext1, lt_ab, cor_ab⟩ =>
    match cb1.mkXor w_ab cin lt_ab (Nat.lt_of_lt_of_le hcin ext1.1)
      (spec₁ := fun w => xor (sa w) (sb w)) (spec₂ := sc) cor_ab
      (fun w => by rw [ext1.2 w cin hcin, hsc]) with
    | ⟨cb2, w_sum, ext2, lt_sum, cor_sum⟩ =>
      let e12 := ext1.trans ext2
      match cb2.mkAnd a b (Nat.lt_of_lt_of_le ha e12.1) (Nat.lt_of_lt_of_le hb e12.1)
        (spec₁ := sa) (spec₂ := sb)
        (fun w => by rw [e12.2 w a ha, hsa]) (fun w => by rw [e12.2 w b hb, hsb]) with
      | ⟨cb3, w_and1, ext3, lt_and1, cor_and1⟩ =>
        let e23 := ext2.trans ext3
        let e13 := e12.trans ext3
        match cb3.mkAnd w_ab cin (Nat.lt_of_lt_of_le lt_ab e23.1) (Nat.lt_of_lt_of_le hcin e13.1)
          (spec₁ := fun w => xor (sa w) (sb w)) (spec₂ := sc)
          (fun w => by rw [e23.2 w w_ab lt_ab, cor_ab])
          (fun w => by rw [e13.2 w cin hcin, hsc]) with
        | ⟨cb4, w_and2, ext4, lt_and2, cor_and2⟩ =>
          match cb4.mkOr w_and1 w_and2 (Nat.lt_of_lt_of_le lt_and1 ext4.1) lt_and2
            (spec₁ := fun w => sa w && sb w) (spec₂ := fun w => xor (sa w) (sb w) && sc w)
            (fun w => by rw [ext4.2 w w_and1 lt_and1, cor_and1]) cor_and2 with
          | ⟨cb5, w_cout, ext5, lt_cout, cor_cout⟩ =>
            let e_sum := ext3.trans (ext4.trans ext5)
            ⟨(cb5, w_sum, w_cout),
             e13.trans (ext4.trans ext5),
             Nat.lt_of_lt_of_le lt_sum e_sum.1,
             lt_cout,
             fun w hs hc => by
               have hs_eq : cb5.eval w w_sum hs = xor (xor (sa w) (sb w)) (sc w) := by
                 rw [e_sum.2 w w_sum lt_sum, cor_sum]
               have hc_eq : cb5.eval w w_cout hc = ((sa w && sb w) || (xor (sa w) (sb w) && sc w)) :=
                 cor_cout w
               rw [hs_eq, hc_eq]
               cases sa w <;> cases sb w <;> cases sc w <;> decide⟩

/-- Ripple-carry adder for two `W`-bit vectors: computes `(a + b) % 2^W` and final carry-out. -/
def mkAddVecWithCarry (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W)
    (cin : ℕ) (hcin : cin < cb.numWires) {scin : (Fin numInputs → Bool) → Bool}
    (hscin : ∀ w, cb.eval w cin hcin = scin w) :
    { r : CircuitBuilder numInputs × (Fin W → ℕ) × ℕ //
      cb.Extends r.1 ∧ (∀ i, r.2.1 i < r.1.numWires) ∧ r.2.2 < r.1.numWires ∧
      (∀ w (hs : ∀ i, r.2.1 i < r.1.numWires) (hc : r.2.2 < r.1.numWires),
        natVal (fun i => r.1.eval w (r.2.1 i) (hs i)) +
          2 ^ W * (if r.1.eval w r.2.2 hc then 1 else 0) =
        sa w % 2 ^ W + sb w % 2 ^ W + (if scin w then 1 else 0)) } :=
  let rec go : (k : ℕ) → (hk : k ≤ W) →
      { r : CircuitBuilder numInputs × (Fin k → ℕ) × ℕ //
        cb.Extends r.1 ∧ (∀ i, r.2.1 i < r.1.numWires) ∧ r.2.2 < r.1.numWires ∧
        (∀ w (hs : ∀ i, r.2.1 i < r.1.numWires) (hc : r.2.2 < r.1.numWires),
          natVal (fun i => r.1.eval w (r.2.1 i) (hs i)) +
            2 ^ k * (if r.1.eval w r.2.2 hc then 1 else 0) =
          natVal (fun i : Fin k => cb.eval w (a ⟨i.1, by omega⟩) (ha _)) +
          natVal (fun i : Fin k => cb.eval w (b ⟨i.1, by omega⟩) (hb _)) +
          (if scin w then 1 else 0)) }
    | 0, _ => ⟨(cb, Fin.elim0, cin), Extends.refl cb, fun i => i.elim0, hcin,
        fun w _ hc => by simp [natVal_zero, hscin w]⟩
    | k + 1, hk =>
      match go k (by omega) with
      | ⟨(cb1, ws1, c1), ext1, lt1, ltc1, cor1⟩ =>
        let idx : Fin W := ⟨k, hk⟩
        match cb1.mkFullAdder (a idx) (b idx) c1
          (Nat.lt_of_lt_of_le (ha idx) ext1.1)
          (Nat.lt_of_lt_of_le (hb idx) ext1.1)
          ltc1
          (sa := fun w => cb.eval w (a idx) (ha idx))
          (sb := fun w => cb.eval w (b idx) (hb idx))
          (sc := fun w => cb1.eval w c1 ltc1)
          (fun w => ext1.2 w (a idx) (ha idx))
          (fun w => ext1.2 w (b idx) (hb idx))
          (fun _ => rfl) with
        | ⟨(cb2, sw, cw), ext2, lts, ltc, corfa⟩ =>
          let wires : Fin (k + 1) → ℕ := fun i =>
            if h : i.1 < k then ws1 ⟨i.1, h⟩ else sw
          ⟨(cb2, wires, cw),
           ext1.trans ext2,
           fun i => by
             dsimp only [wires]; split_ifs with h
             · exact Nat.lt_of_lt_of_le (lt1 ⟨i.1, h⟩) ext2.1
             · exact lts,
           ltc,
           fun w hs hc => by
             rw [natVal_succ, natVal_succ, natVal_succ]
             have hprev := cor1 w lt1 ltc1
             have hfa := corfa w lts ltc
             have hsub : natVal (fun i : Fin k => cb2.eval w (wires i.castSucc) (hs i.castSucc)) =
                 natVal (fun i : Fin k => cb1.eval w (ws1 i) (lt1 i)) := by
               unfold natVal; apply Finset.sum_congr rfl; intro i _
               have hlt : i.castSucc.1 < k := i.2
               simp only [wires, hlt, ↓reduceDIte]
               have hev : cb2.eval w (ws1 ⟨i.castSucc.1, hlt⟩)
                   (Nat.lt_of_lt_of_le (lt1 ⟨i.castSucc.1, hlt⟩) ext2.1) =
                   cb1.eval w (ws1 i) (lt1 i) := ext2.2 w (ws1 i) (lt1 i)
               exact congrArg (fun b => if b = true then 2 ^ i.1 else 0) hev
             have htop : cb2.eval w (wires ⟨k, Nat.lt_succ_self k⟩) (hs ⟨k, Nat.lt_succ_self k⟩) =
                 cb2.eval w sw lts := by
               simp only [wires, lt_irrefl, ↓reduceDIte]
             rw [hsub, htop]
             have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
             have h1 : (if cb2.eval w sw lts then 2 ^ k else 0) =
                 2 ^ k * (if cb2.eval w sw lts then 1 else 0) := by
               cases cb2.eval w sw lts <;> simp
             have h2 : (if cb.eval w (a idx) (ha idx) then 2 ^ k else 0) =
                 2 ^ k * (if cb.eval w (a idx) (ha idx) then 1 else 0) := by
               cases cb.eval w (a idx) (ha idx) <;> simp
             have h3 : (if cb.eval w (b idx) (hb idx) then 2 ^ k else 0) =
                 2 ^ k * (if cb.eval w (b idx) (hb idx) then 1 else 0) := by
               cases cb.eval w (b idx) (hb idx) <;> simp
             rw [h1, h2, h3, hpow]
             have hfa_mul : 2 ^ k * ((if cb2.eval w sw lts then 1 else 0) +
                 2 * (if cb2.eval w cw ltc then 1 else 0)) =
                 2 ^ k * ((if cb.eval w (a idx) (ha idx) then 1 else 0) +
                 (if cb.eval w (b idx) (hb idx) then 1 else 0) +
                 (if cb1.eval w c1 ltc1 then 1 else 0)) := congrArg (2 ^ k * ·) hfa
             dsimp only at hprev hfa_mul ⊢
             have ha_eq : natVal (fun i : Fin k => cb.eval w (a ⟨i.castSucc.1, by omega⟩) (ha _)) =
                 natVal (fun i : Fin k => cb.eval w (a ⟨i.1, by omega⟩) (ha _)) := rfl
             have hb_eq : natVal (fun i : Fin k => cb.eval w (b ⟨i.castSucc.1, by omega⟩) (hb _)) =
                 natVal (fun i : Fin k => cb.eval w (b ⟨i.1, by omega⟩) (hb _)) := rfl
             rw [ha_eq, hb_eq]
             ring_nf at hfa_mul ⊢
             linarith [hprev, hfa_mul]⟩
  let r := go W le_rfl
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, fun w hs hc => by
    have h := r.2.2.2.2 w hs hc
    rw [h, hsa w, hsb w]⟩

/-- Unsigned `W`-bit addition mod `2^W`. -/
def mkAddVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    VecResult cb W (fun w => sa w + sb w) :=
  let c0 := cb.mkConst false
  let ha' : ∀ i, a i < c0.cb'.numWires := fun i => Nat.lt_of_lt_of_le (ha i) c0.ext.1
  let hb' : ∀ i, b i < c0.cb'.numWires := fun i => Nat.lt_of_lt_of_le (hb i) c0.ext.1
  let res := c0.cb'.mkAddVecWithCarry W a b ha' hb' (sa := sa) (sb := sb)
    (fun w => by
      have h : (fun i => c0.cb'.eval w (a i) (ha' i)) = (fun i => cb.eval w (a i) (ha i)) := by
        funext i; exact c0.ext.2 w (a i) (ha i)
      rw [h, hsa w])
    (fun w => by
      have h : (fun i => c0.cb'.eval w (b i) (hb' i)) = (fun i => cb.eval w (b i) (hb i)) := by
        funext i; exact c0.ext.2 w (b i) (hb i)
      rw [h, hsb w])
    c0.wire c0.lt c0.correct
  { cb' := res.1.1
    wires := res.1.2.1
    ext := c0.ext.trans res.2.1
    lt := res.2.2.1
    correct := fun w => by
      have h := res.2.2.2.2 w res.2.2.1 res.2.2.2.1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
      have hlt := natVal_lt (fun i => res.1.1.eval w (res.1.2.1 i) (res.2.2.1 i))
      have hmod : (natVal (fun i => res.1.1.eval w (res.1.2.1 i) (res.2.2.1 i)) +
          2 ^ W * (if res.1.1.eval w res.1.2.2 res.2.2.2.1 then 1 else 0)) % 2 ^ W =
          natVal (fun i => res.1.1.eval w (res.1.2.1 i) (res.2.2.1 i)) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [← hmod, h, Nat.add_mod_mod, Nat.mod_add_mod] }

/-- Equality test on two `W`-bit vectors: `(a % 2^W == b % 2^W)`. -/
def mkEqVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    WireResult cb (fun w => decide (sa w % 2 ^ W = sb w % 2 ^ W)) :=
  let rec go : (k : ℕ) → (hk : k ≤ W) →
      WireResult cb (fun w => decide (∀ i : Fin k, cb.eval w (a ⟨i.1, by omega⟩) (ha _) = cb.eval w (b ⟨i.1, by omega⟩) (hb _)))
    | 0, _ =>
      let r := cb.mkConst true
      { cb' := r.cb', wire := r.wire, ext := r.ext, lt := r.lt,
        correct := fun w => by rw [r.correct]; simp }
    | k + 1, hk =>
      let prev := go k (by omega)
      let idx : Fin W := ⟨k, hk⟩
      let eqk := prev.cb'.mkIff (a idx) (b idx)
        (Nat.lt_of_lt_of_le (ha idx) prev.ext.1)
        (Nat.lt_of_lt_of_le (hb idx) prev.ext.1)
        (fun w => prev.ext.2 w (a idx) (ha idx))
        (fun w => prev.ext.2 w (b idx) (hb idx))
      let res := eqk.cb'.mkAnd prev.wire eqk.wire
        (Nat.lt_of_lt_of_le prev.lt eqk.ext.1) eqk.lt
        (fun w => by rw [eqk.ext.2 w prev.wire prev.lt, prev.correct])
        eqk.correct
      { cb' := res.cb'
        wire := res.wire
        ext := prev.ext.trans (eqk.ext.trans res.ext)
        lt := res.lt
        correct := fun w => by
          rw [res.correct]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i.1 < k
            · exact h1 ⟨i.1, hi⟩
            · have heq : i.1 = k := by omega
              simpa [idx, heq] using h2
          · intro hall
            exact ⟨fun i => hall i.castSucc, hall ⟨k, Nat.lt_succ_self k⟩⟩ }
  let r := go W le_rfl
  { cb' := r.cb'
    wire := r.wire
    ext := r.ext
    lt := r.lt
    correct := fun w => by
      rw [r.correct]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [← hsa w, ← hsb w]
      constructor
      · intro hall; unfold natVal; apply Finset.sum_congr rfl; intro i _
        have hi := hall i; simp [hi]
      · intro hsum i
        have h1 := natVal_testBit_eq (fun l => cb.eval w (a l) (ha l)) i
        have h2 := natVal_testBit_eq (fun l => cb.eval w (b l) (hb l)) i
        rw [← h1, hsum, h2] }

/-- Unsigned `W`-bit comparison `a % 2^W ≤ b % 2^W`. -/
def mkLeVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    WireResult cb (fun w => decide (sa w % 2 ^ W ≤ sb w % 2 ^ W)) :=
  -- `a ≤ b` iff `b + (2^W - 1 - a) + 1 ≥ 2^W` iff carry-out of `b + (~a) + 1` is true!
  let rec negA : (k : ℕ) → (hk : k ≤ W) →
      { r : CircuitBuilder numInputs × (Fin k → ℕ) //
        cb.Extends r.1 ∧ (∀ i, r.2 i < r.1.numWires) ∧
        (∀ w (hs : ∀ i, r.2 i < r.1.numWires),
          natVal (fun i => r.1.eval w (r.2 i) (hs i)) +
          natVal (fun i : Fin k => cb.eval w (a ⟨i.1, by omega⟩) (ha _)) + 1 = 2 ^ k) }
    | 0, _ => ⟨(cb, Fin.elim0), Extends.refl cb, fun i => i.elim0, fun _ _ => by simp [natVal_zero]⟩
    | k + 1, hk =>
      let prev := negA k (by omega)
      let idx : Fin W := ⟨k, hk⟩
      let nk := prev.1.1.mkNot (a idx) (Nat.lt_of_lt_of_le (ha idx) prev.2.1.1)
        (fun w => prev.2.1.2 w (a idx) (ha idx))
      let wires : Fin (k + 1) → ℕ := fun i =>
        if h : i.1 < k then prev.1.2 ⟨i.1, h⟩ else nk.wire
      ⟨(nk.cb', wires),
       prev.2.1.trans nk.ext,
       fun i => by
         dsimp only [wires]; split_ifs with h
         · exact Nat.lt_of_lt_of_le (prev.2.2.1 ⟨i.1, h⟩) nk.ext.1
         · exact nk.lt,
       fun w hs => by
         rw [natVal_succ, natVal_succ]
         have hprev := prev.2.2.2 w prev.2.2.1
         have hsub : natVal (fun i : Fin k => nk.cb'.eval w (wires i.castSucc) (hs i.castSucc)) =
             natVal (fun i : Fin k => prev.1.1.eval w (prev.1.2 i) (prev.2.2.1 i)) := by
           unfold natVal; apply Finset.sum_congr rfl; intro i _
           have hlt : i.castSucc.1 < k := i.2
           simp only [wires, hlt, ↓reduceDIte]
           have hev : nk.cb'.eval w (prev.1.2 ⟨i.castSucc.1, hlt⟩)
               (Nat.lt_of_lt_of_le (prev.2.2.1 ⟨i.castSucc.1, hlt⟩) nk.ext.1) =
               prev.1.1.eval w (prev.1.2 i) (prev.2.2.1 i) := nk.ext.2 w (prev.1.2 i) (prev.2.2.1 i)
           exact congrArg (fun b => if b = true then 2 ^ i.1 else 0) hev
         have htop : nk.cb'.eval w (wires ⟨k, Nat.lt_succ_self k⟩) (hs ⟨k, Nat.lt_succ_self k⟩) =
             !(cb.eval w (a idx) (ha idx)) := by
           simp only [wires, lt_irrefl, ↓reduceDIte]; exact nk.correct w
         rw [hsub, htop, pow_succ']
         cases cb.eval w (a idx) (ha idx) <;> simp <;> omega⟩
  let invA := negA W le_rfl
  let c1 := invA.1.1.mkConst true
  let he := invA.2.1.trans c1.ext
  let hb' : ∀ i, b i < c1.cb'.numWires := fun i => Nat.lt_of_lt_of_le (hb i) he.1
  let hinv' : ∀ i, invA.1.2 i < c1.cb'.numWires := fun i => Nat.lt_of_lt_of_le (invA.2.2.1 i) c1.ext.1
  let addRes := c1.cb'.mkAddVecWithCarry W
    (fun i => b i) (fun i => invA.1.2 i) hb' hinv'
    (sa := fun w => sb w % 2 ^ W)
    (sb := fun w => 2 ^ W - 1 - sa w % 2 ^ W)
    (fun w => by
      have h : (fun i => c1.cb'.eval w (b i) (hb' i)) = (fun i => cb.eval w (b i) (hb i)) := by
        funext i; exact he.2 w (b i) (hb i)
      rw [h, hsb w, Nat.mod_mod])
    (fun w => by
      have h : (fun i => c1.cb'.eval w (invA.1.2 i) (hinv' i)) =
          (fun i => invA.1.1.eval w (invA.1.2 i) (invA.2.2.1 i)) := by
        funext i; exact c1.ext.2 w (invA.1.2 i) (invA.2.2.1 i)
      rw [h]
      have hinv := invA.2.2.2 w invA.2.2.1
      rw [hsa w] at hinv
      have hlt : sa w % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)
    c1.wire c1.lt c1.correct
  { cb' := addRes.1.1
    wire := addRes.1.2.2
    ext := he.trans addRes.2.1
    lt := addRes.2.2.2.1
    correct := fun w => by
      have h := addRes.2.2.2.2 w addRes.2.2.1 addRes.2.2.2.1
      have hlt := natVal_lt (fun i => addRes.1.1.eval w (addRes.1.2.1 i) (addRes.2.2.1 i))
      have hltA : sa w % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
      have hltB : sb w % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
      simp only [↓reduceIte, Nat.mod_mod] at h
      have hmod2 : (2 ^ W - 1 - sa w % 2 ^ W) % 2 ^ W = 2 ^ W - 1 - sa w % 2 ^ W :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod2] at h
      have hsub_id : 2 ^ W - 1 - sa w % 2 ^ W + (sa w % 2 ^ W) + 1 = 2 ^ W := by omega
      have hsub_eq : 2 ^ W - 1 - sa w % 2 ^ W = 2 ^ W - (1 + sa w % 2 ^ W) := Nat.sub_sub ..
      rw [hsub_eq] at hsub_id h
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      cases hc : addRes.1.1.eval w addRes.1.2.2 addRes.2.2.2.1
      · rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
        constructor
        · intro hle; cases hle
        · intro hle; exfalso; linarith [h, hlt, hsub_id]
      · rw [hc] at h; simp only [↓reduceIte, mul_one] at h
        constructor
        · intro _; linarith [h, hlt, hsub_id]
        · intro _; rfl }

/-- Unsigned `W`-bit shift-and-add multiplication mod `2^W`. -/
def mkMulVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    VecResult cb W (fun w => sa w * sb w) :=
  let rec go : (k : ℕ) → (hk : k ≤ W) →
      VecResult cb W (fun w => sa w * natVal (fun i : Fin k => cb.eval w (b ⟨i.1, by omega⟩) (hb _)))
    | 0, _ =>
      let z := cb.mkConstVec W 0
      { cb' := z.cb', wires := z.wires, ext := z.ext, lt := z.lt,
        correct := fun w => by rw [z.correct]; simp [natVal_zero] }
    | k + 1, hk =>
      let prev := go k (by omega)
      let idx : Fin W := ⟨k, hk⟩
      -- Build shifted `a * 2^k` (low `k` bits are 0, bit `i ≥ k` is `a (i - k)`).
      let c0 := prev.cb'.mkConst false
      let he0 := prev.ext.trans c0.ext
      let shiftedWires : Fin W → ℕ := fun i =>
        if h : k ≤ i.1 then a ⟨i.1 - k, by omega⟩ else c0.wire
      have hsh_lt : ∀ i, shiftedWires i < c0.cb'.numWires := fun i => by
        dsimp only [shiftedWires]; split_ifs with h
        · exact Nat.lt_of_lt_of_le (ha _) he0.1
        · exact c0.lt
      have hsh_val : ∀ w, natVal (fun i => c0.cb'.eval w (shiftedWires i) (hsh_lt i)) =
          (sa w * 2 ^ k) % 2 ^ W := by
        intro w
        -- Sum over `i ≥ k` of `a(i-k) * 2^i = 2^k * ∑_{j < W - k} a(j) * 2^j = (2^k * (sa % 2^W)) % 2^W`
        have hbits : ∀ i : Fin W, c0.cb'.eval w (shiftedWires i) (hsh_lt i) =
            ((sa w % 2 ^ W) * 2 ^ k).testBit i.1 := by
          intro i
          dsimp only [shiftedWires]
          split_ifs with h
          · rw [he0.2 w (a ⟨i.1 - k, by omega⟩) (ha _)]
            rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
            simp only [h, decide_true, Bool.true_and]
            rw [← hsa w]
            exact (natVal_testBit_eq (fun l => cb.eval w (a l) (ha l)) ⟨i.1 - k, by omega⟩).symm
          · rw [c0.correct, Nat.mul_comm, Nat.testBit_two_pow_mul]
            simp [h]
        have hfun : (fun i : Fin W => c0.cb'.eval w (shiftedWires i) (hsh_lt i)) =
            fun i => ((sa w % 2 ^ W) * 2 ^ k).testBit i.1 := funext hbits
        rw [hfun, natVal_mod_two_pow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      let zvec := c0.cb'.mkConstVec W 0
      let he1 := he0.trans zvec.ext
      let hsh_lt1 : ∀ i, shiftedWires i < zvec.cb'.numWires := fun i => Nat.lt_of_lt_of_le (hsh_lt i) zvec.ext.1
      let gated := zvec.cb'.mkMuxVec W (b idx) (Nat.lt_of_lt_of_le (hb idx) he1.1)
        (sc := fun w => cb.eval w (b idx) (hb idx))
        (fun w => he1.2 w (b idx) (hb idx))
        shiftedWires zvec.wires hsh_lt1 zvec.lt
        (sa := fun w => sa w * 2 ^ k) (sb := fun _ => 0)
        (fun w => by
          have h : (fun i => zvec.cb'.eval w (shiftedWires i) (hsh_lt1 i)) =
              (fun i => c0.cb'.eval w (shiftedWires i) (hsh_lt i)) := by
            funext i; exact zvec.ext.2 w (shiftedWires i) (hsh_lt i)
          rw [h, hsh_val w])
        zvec.correct
      let he2 := c0.ext.trans (zvec.ext.trans gated.ext)
      let hprev_lt2 : ∀ i, prev.wires i < gated.cb'.numWires := fun i => Nat.lt_of_lt_of_le (prev.lt i) he2.1
      let added := gated.cb'.mkAddVec W prev.wires gated.wires hprev_lt2 gated.lt
        (sa := fun w => sa w * natVal (fun i : Fin k => cb.eval w (b ⟨i.1, by omega⟩) (hb _)))
        (sb := fun w => if cb.eval w (b idx) (hb idx) then sa w * 2 ^ k else 0)
        (fun w => by
          have h : (fun i => gated.cb'.eval w (prev.wires i) (hprev_lt2 i)) =
              (fun i => prev.cb'.eval w (prev.wires i) (prev.lt i)) := by
            funext i; exact he2.2 w (prev.wires i) (prev.lt i)
          rw [h, prev.correct w])
        gated.correct
      { cb' := added.cb'
        wires := added.wires
        ext := prev.ext.trans (he2.trans added.ext)
        lt := added.lt
        correct := fun w => by
          rw [added.correct w, natVal_succ]
          cases cb.eval w (b idx) (hb idx)
          · simp
          · simp only [↓reduceIte, mul_add]; rfl }
  let r := go W le_rfl
  { cb' := r.cb'
    wires := r.wires
    ext := r.ext
    lt := r.lt
    correct := fun w => by
      rw [r.correct w, hsb w, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] }

/-- Restoring binary square root on `W`-bit input (assuming `sa w < 2 ^ (2 * h)` where `2 * h ≤ W`):
computes `Nat.sqrt (sa w % 2 ^ W)` in `O(W^3)` gates. -/
def mkSqrtVec (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires)
    {sa : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hbound : ∀ w, sa w < 2 ^ W) :
    VecResult cb W (fun w => Nat.sqrt (sa w)) :=
  -- Loop `k` from `W` down to `0`, testing bit `k` with `cand = res + 2^k` and `cand * cand ≤ sa`.
  -- To prevent overflow in `cand * cand`, do the squaring and comparison in `2 * W + 2` bits!
  let W2 := 2 * W + 2
  let rec go : (rem : ℕ) → (hrem : rem ≤ W) → (cur : CircuitBuilder numInputs) → cb.Extends cur →
      (res : Fin W → ℕ) → (hres : ∀ i, res i < cur.numWires) →
      {sres : (Fin numInputs → Bool) → ℕ} →
      (hsres : ∀ w, natVal (fun i => cur.eval w (res i) (hres i)) = sres w % 2 ^ W) →
      (hlo : ∀ w, sres w ≤ Nat.sqrt (sa w)) →
      (hhi : ∀ w, Nat.sqrt (sa w) < sres w + 2 ^ rem) →
      VecResult cur W (fun w => Nat.sqrt (sa w))
    | 0, _, cur, _, res, hres, sres, hsres, hlo, hhi =>
      { cb' := cur
        wires := res
        ext := Extends.refl cur
        lt := hres
        correct := fun w => by
          rw [hsres w]
          have heq : sres w = Nat.sqrt (sa w) := by
            have := hlo w; have := hhi w; simp at this; omega
          rw [heq] }
    | k + 1, hk, cur, hext, res, hres, sres, hsres, hlo, hhi =>
      -- Build `bitk = 2^k` in `W2` bits, zero-extend `res` and `a` to `W2` bits.
      let c0 := cur.mkConst false
      let extA := hext.trans c0.ext
      let resExt : Fin W2 → ℕ := fun i => if h : i.1 < W then res ⟨i.1, h⟩ else c0.wire
      let aExt : Fin W2 → ℕ := fun i => if h : i.1 < W then a ⟨i.1, h⟩ else c0.wire
      have hresExt_lt : ∀ i, resExt i < c0.cb'.numWires := fun i => by
        dsimp only [resExt]; split_ifs with h
        · exact Nat.lt_of_lt_of_le (hres _) c0.ext.1
        · exact c0.lt
      have haExt_lt : ∀ i, aExt i < c0.cb'.numWires := fun i => by
        dsimp only [aExt]; split_ifs with h
        · exact Nat.lt_of_lt_of_le (ha _) extA.1
        · exact c0.lt
      have hres_le : ∀ w, sres w < 2 ^ W := fun w =>
        lt_of_le_of_lt (hlo w) (lt_of_le_of_lt (Nat.sqrt_le_self _) (hbound w))
      have hresExt_val : ∀ w, natVal (fun i => c0.cb'.eval w (resExt i) (hresExt_lt i)) = sres w % 2 ^ W2 := by
        intro w
        have h1 : natVal (fun i => c0.cb'.eval w (resExt i) (hresExt_lt i)) =
            natVal (fun i : Fin W => cur.eval w (res i) (hres i)) := by
          unfold natVal
          have hsub : (Finset.univ : Finset (Fin W2)) =
              (Finset.univ.filter fun i : Fin W2 => i.1 < W) ∪
              (Finset.univ.filter fun i : Fin W2 => ¬ i.1 < W) := by
            ext i; by_cases h : i.1 < W
            · simp [h]
            · simp [h]; omega
          rw [hsub, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin W2 => ¬ i.1 < W),
              (if c0.cb'.eval w (resExt i) (hresExt_lt i) then 2 ^ i.1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hnot : ¬ i.1 < W := (Finset.mem_filter.mp hi).2
            simp [resExt, hnot, c0.correct]
          rw [hz, add_zero]
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; ext; exact congrArg (fun x : Fin W => x.1) h
          · intro j _
            refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
          · intro i hi
            have hlt : i.1 < W := (Finset.mem_filter.mp hi).2
            simp only [resExt, hlt, ↓reduceDIte]
            rw [c0.ext.2 w (res ⟨i.1, hlt⟩) (hres _)]
        rw [h1, hsres w]
        have hltW := hres_le w
        have hle2 : 2 ^ W ≤ 2 ^ W2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt hltW, Nat.mod_eq_of_lt (lt_of_lt_of_le hltW hle2)]
      have haExt_val : ∀ w, natVal (fun i => c0.cb'.eval w (aExt i) (haExt_lt i)) = sa w % 2 ^ W2 := by
        intro w
        have h1 : natVal (fun i => c0.cb'.eval w (aExt i) (haExt_lt i)) =
            natVal (fun i : Fin W => cb.eval w (a i) (ha i)) := by
          unfold natVal
          have hsub : (Finset.univ : Finset (Fin W2)) =
              (Finset.univ.filter fun i : Fin W2 => i.1 < W) ∪
              (Finset.univ.filter fun i : Fin W2 => ¬ i.1 < W) := by
            ext i; by_cases h : i.1 < W
            · simp [h]
            · simp [h]; omega
          rw [hsub, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin W2 => ¬ i.1 < W),
              (if c0.cb'.eval w (aExt i) (haExt_lt i) then 2 ^ i.1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hnot : ¬ i.1 < W := (Finset.mem_filter.mp hi).2
            simp [aExt, hnot, c0.correct]
          rw [hz, add_zero]
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; ext; exact congrArg (fun x : Fin W => x.1) h
          · intro j _
            refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
          · intro i hi
            have hlt : i.1 < W := (Finset.mem_filter.mp hi).2
            simp only [aExt, hlt, ↓reduceDIte]
            rw [extA.2 w (a ⟨i.1, hlt⟩) (ha _)]
        rw [h1, hsa w]
        have hltW := hbound w
        have hle2 : 2 ^ W ≤ 2 ^ W2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt hltW, Nat.mod_eq_of_lt (lt_of_lt_of_le hltW hle2)]
      match c0.cb'.mkConstVec W2 (2 ^ k) with
      | ⟨cb1, w_bit2, ext1, lt_bit2, cor_bit2⟩ =>
        have hresExt1 : ∀ i, resExt i < cb1.numWires := fun i => Nat.lt_of_lt_of_le (hresExt_lt i) ext1.1
        match cb1.mkAddVec W2 resExt w_bit2 hresExt1 lt_bit2 (sa := sres) (sb := fun _ => 2 ^ k)
          (fun w => by
            have h : (fun i => cb1.eval w (resExt i) (hresExt1 i)) =
                (fun i => c0.cb'.eval w (resExt i) (hresExt_lt i)) := by
              funext i; exact ext1.2 w (resExt i) (hresExt_lt i)
            rw [h, hresExt_val w])
          cor_bit2 with
        | ⟨cb2, w_cand2, ext2, lt_cand2, cor_cand2⟩ =>
          match cb2.mkMulVec W2 w_cand2 w_cand2 lt_cand2 lt_cand2 cor_cand2 cor_cand2 with
          | ⟨cb3, w_sq2, ext3, lt_sq2, cor_sq2⟩ =>
            let he_sq := ext1.trans (ext2.trans ext3)
            have haExt3 : ∀ i, aExt i < cb3.numWires := fun i => Nat.lt_of_lt_of_le (haExt_lt i) he_sq.1
            match cb3.mkLeVec W2 w_sq2 aExt lt_sq2 haExt3
              (sa := fun w => (sres w + 2 ^ k) * (sres w + 2 ^ k)) (sb := sa) cor_sq2
              (fun w => by
                have h : (fun i => cb3.eval w (aExt i) (haExt3 i)) =
                    (fun i => c0.cb'.eval w (aExt i) (haExt_lt i)) := by
                  funext i; exact he_sq.2 w (aExt i) (haExt_lt i)
                rw [h, haExt_val w]) with
            | ⟨cb4, w_cmp, ext4, lt_cmp, cor_cmp⟩ =>
              match cb4.mkConstVec W (2 ^ k) with
              | ⟨cb5, w_bitW, ext5, lt_bitW, cor_bitW⟩ =>
                let he_bw := c0.ext.trans (he_sq.trans (ext4.trans ext5))
                have hres5 : ∀ i, res i < cb5.numWires := fun i => Nat.lt_of_lt_of_le (hres i) he_bw.1
                match cb5.mkAddVec W res w_bitW hres5 lt_bitW (sa := sres) (sb := fun _ => 2 ^ k)
                  (fun w => by
                    have h : (fun i => cb5.eval w (res i) (hres5 i)) =
                        (fun i => cur.eval w (res i) (hres i)) := by
                      funext i; exact he_bw.2 w (res i) (hres i)
                    rw [h, hsres w])
                  cor_bitW with
                | ⟨cb6, w_candW, ext6, lt_candW, cor_candW⟩ =>
                  let he_cw := he_bw.trans ext6
                  let he_cmp := ext5.trans ext6
                  have hres6 : ∀ i, res i < cb6.numWires := fun i => Nat.lt_of_lt_of_le (hres i) he_cw.1
                  match cb6.mkMuxVec W w_cmp (Nat.lt_of_lt_of_le lt_cmp he_cmp.1)
                    (sc := fun w => decide ((sres w + 2 ^ k) * (sres w + 2 ^ k) % 2 ^ W2 ≤ sa w % 2 ^ W2))
                    (fun w => by rw [he_cmp.2 w w_cmp lt_cmp, cor_cmp w])
                    w_candW res lt_candW hres6 (sa := fun w => sres w + 2 ^ k) (sb := sres) cor_candW
                    (fun w => by
                      have h : (fun i => cb6.eval w (res i) (hres6 i)) =
                          (fun i => cur.eval w (res i) (hres i)) := by
                        funext i; exact he_cw.2 w (res i) (hres i)
                      rw [h, hsres w]) with
                  | ⟨cb7, w_next, ext7, lt_next, cor_next⟩ =>
                    let he_step := he_cw.trans ext7
                    have hcmp_eq : ∀ w, ((sres w + 2 ^ k) * (sres w + 2 ^ k) % 2 ^ W2 ≤ sa w % 2 ^ W2) ↔
                        (sres w + 2 ^ k ≤ Nat.sqrt (sa w)) := by
                      intro w
                      have hlt1 : sres w < 2 ^ W := hres_le w
                      have hlt2 : 2 ^ k < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
                      have hsum : sres w + 2 ^ k < 2 ^ (W + 1) := by rw [pow_succ']; omega
                      have hsq : (sres w + 2 ^ k) * (sres w + 2 ^ k) < 2 ^ W2 := by
                        have hmul : (sres w + 2 ^ k) * (sres w + 2 ^ k) < 2 ^ (W + 1) * 2 ^ (W + 1) :=
                          Nat.mul_lt_mul_of_lt_of_lt hsum hsum
                        have hpow : 2 ^ (W + 1) * 2 ^ (W + 1) = 2 ^ W2 := by
                          rw [← pow_add]; congr 1; omega
                        omega
                      have hsa_lt : sa w < 2 ^ W2 :=
                        lt_of_lt_of_le (hbound w) (Nat.pow_le_pow_right (by norm_num) (by omega))
                      rw [Nat.mod_eq_of_lt hsq, Nat.mod_eq_of_lt hsa_lt, Nat.le_sqrt]
                    let nextSpec : (Fin numInputs → Bool) → ℕ :=
                      fun w => if decide ((sres w + 2 ^ k) * (sres w + 2 ^ k) % 2 ^ W2 ≤ sa w % 2 ^ W2)
                               then sres w + 2 ^ k else sres w
                    match go k (by omega) cb7 (hext.trans he_step) w_next lt_next
                      (sres := nextSpec)
                      (fun w => cor_next w)
                      (fun w => by
                        dsimp only [nextSpec]
                        split_ifs with h
                        · exact (hcmp_eq w).mp (of_decide_eq_true h)
                        · exact hlo w)
                      (fun w => by
                        dsimp only [nextSpec]
                        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; omega
                        have hhiw := hhi w
                        split_ifs with h
                        · omega
                        · have hnot : ¬ (sres w + 2 ^ k ≤ Nat.sqrt (sa w)) :=
                            fun hc => h (decide_eq_true ((hcmp_eq w).mpr hc))
                          omega) with
                    | ⟨cbF, wsF, extF, ltF, corF⟩ =>
                      { cb' := cbF
                        wires := wsF
                        ext := he_step.trans extF
                        lt := ltF
                        correct := corF }
  let z := cb.mkConstVec W 0
  let res := go W le_rfl z.cb' z.ext z.wires z.lt (sres := fun _ => 0) z.correct
    (fun _ => Nat.zero_le _)
    (fun w => by simp only [zero_add]; exact lt_of_le_of_lt (Nat.sqrt_le_self _) (hbound w))
  { cb' := res.cb'
    wires := res.wires
    ext := z.ext.trans res.ext
    lt := res.lt
    correct := res.correct }


end CircuitBuilder
end ConnLean
