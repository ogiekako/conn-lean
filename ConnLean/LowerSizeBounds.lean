import ConnLean.Defs
import ConnLean.PolyTime
import ConnLean.NormalForm
import ConnLean.PairedWord
import ConnLean.Consequences

namespace ConnLean

/-!
# Polynomial Bit-Size Bounds for Lower-Bound Reductions

Explicit polynomial bit-size bounds (`PolyManyOne`) for the already-verified computable
reductions in:
1. `NormalForm.lean` (`PLLETR ⪯ₘ WeakRowSystem`)
2. `PairedWord.lean` (`WeakRowSystem ⪯ₘ PairedReturnWord`)
3. Composed (`PLLETR ⪯ₘ PairedReturnWord`)
4. `Consequences.lean` (`PlanarSqrtSum ⪯ₘ PLLETR`, `SAT ⪯ₘ PLLETR`,
   `SignedSqrtSum ⪯ₘ PosSLP`, `PlanarSqrtSum ⪯ₘ PosSLP`)
-/

/-! ## Section 1: Bit-Length and Rational-Size Helpers -/

section BitLenHelpers

private lemma natBitLen_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen
  have := Nat.log_mono_right (b := 2) h
  omega

lemma natBitLen_pos (n : ℕ) : 1 ≤ natBitLen n := by
  unfold natBitLen; omega

lemma intBitLen_pos (z : ℤ) : 2 ≤ intBitLen z := by
  unfold intBitLen natBitLen; omega

lemma lt_two_pow_natBitLen (n : ℕ) : n < 2 ^ natBitLen n := by
  unfold natBitLen
  exact Nat.lt_pow_succ_log_self (by norm_num) n

lemma natBitLen_le_of_lt_two_pow {n k : ℕ} (hk : 1 ≤ k) (h : n < 2 ^ k) : natBitLen n ≤ k := by
  unfold natBitLen
  by_cases hn : n = 0
  · subst hn; simp; omega
  · have hlt : Nat.log 2 n < k := (Nat.log_lt_iff_lt_pow (by norm_num) hn).mpr h
    omega

private lemma natBitLen_mul_le (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  have h := nat_log_two_mul_le a b
  omega

private lemma natBitLen_add_le (a b : ℕ) : natBitLen (a + b) ≤ natBitLen a + natBitLen b := by
  have h1 : a < 2 ^ natBitLen a := lt_two_pow_natBitLen a
  have h2 : b < 2 ^ natBitLen b := lt_two_pow_natBitLen b
  have hle : a + b < 2 ^ (natBitLen a + natBitLen b) := by
    have ha : 1 ≤ 2 ^ natBitLen a := Nat.one_le_two_pow
    have hb : 1 ≤ 2 ^ natBitLen b := Nat.one_le_two_pow
    rw [pow_add]
    have hprod : 2 ^ natBitLen a + 2 ^ natBitLen b ≤ 2 ^ natBitLen a * 2 ^ natBitLen b + 1 := by
      nlinarith
    omega
  exact natBitLen_le_of_lt_two_pow (by have := natBitLen_pos a; omega) hle

lemma natBitLen_pow_le (a k : ℕ) : natBitLen (a ^ k) ≤ k * natBitLen a + 1 := by
  induction k with
  | zero => simp [natBitLen]
  | succ k ih =>
    rw [pow_succ]
    have h := natBitLen_mul_le (a ^ k) a
    have hring : (k + 1) * natBitLen a + 1 = (k * natBitLen a + 1) + natBitLen a := by ring
    omega

lemma natBitLen_two_pow (k : ℕ) : natBitLen (2 ^ k) = k + 1 := by
  unfold natBitLen
  rw [Nat.log_pow (by norm_num)]

private lemma natBitLen_le_self_add_one (n : ℕ) : natBitLen n ≤ n + 1 := by
  unfold natBitLen
  have h := Nat.log_le_self 2 n
  omega

lemma nat_clog_le_natBitLen (n : ℕ) : Nat.clog 2 n ≤ natBitLen n := by
  unfold natBitLen
  exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n))

private lemma intBitLen_neg (z : ℤ) : intBitLen (-z) = intBitLen z := by
  simp [intBitLen]

lemma rat_num_den_le_of_eq_div (q : ℚ) (num : ℤ) (den : ℕ) (hden : 0 < den)
    (hq : q = (num : ℚ) / (den : ℚ)) :
    q.num.natAbs ≤ num.natAbs ∧ q.den ≤ den := by
  have h1 : (q.num : ℚ) * (den : ℚ) = (num : ℚ) * (q.den : ℚ) := by
    have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hdn : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
    have hmul : q * (den : ℚ) = (num : ℚ) := by rw [hq]; field_simp [hdn]
    rw [← q.num_div_den] at hmul
    field_simp [hqd] at hmul
    linarith
  have h2 : q.num * (den : ℤ) = num * (q.den : ℤ) := by exact_mod_cast h1
  have h3 : q.num.natAbs * den = num.natAbs * q.den := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ q.num.natAbs * den := ⟨num.natAbs, by linarith⟩
  have hdvd' : q.den ∣ den := q.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hden_le : q.den ≤ den := Nat.le_of_dvd hden hdvd'
  have hnum_le : q.num.natAbs ≤ num.natAbs := by
    have hmul : q.num.natAbs * den ≤ num.natAbs * den := by
      calc q.num.natAbs * den = num.natAbs * q.den := h3
        _ ≤ num.natAbs * den := Nat.mul_le_mul_left _ hden_le
    exact Nat.le_of_mul_le_mul_right hmul hden
  exact ⟨hnum_le, hden_le⟩

private lemma ratBitLen_div_le (num : ℤ) (den : ℕ) (hden : 0 < den) :
    ratBitLen ((num : ℚ) / (den : ℚ)) ≤ intBitLen num + natBitLen den := by
  rcases rat_num_den_le_of_eq_div ((num : ℚ) / (den : ℚ)) num den hden rfl with ⟨hnum, hden'⟩
  unfold ratBitLen intBitLen
  have h1 := natBitLen_mono hnum
  have h2 := natBitLen_mono hden'
  omega

lemma gaussianRatBitLen_conj (g : GaussianRat) :
    gaussianRatBitLen g.conj = gaussianRatBitLen g := by
  unfold gaussianRatBitLen GaussianRat.conj ratBitLen
  simp [intBitLen]

lemma rat_num_le_den_of_sq_le_one (q : ℚ) (hq : q ^ 2 ≤ 1) : q.num.natAbs ≤ q.den := by
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have h1 : (q.num : ℚ) ^ 2 ≤ (q.den : ℚ) ^ 2 := by
    rw [← q.num_div_den, div_pow] at hq
    exact (div_le_one (by positivity)).mp hq
  have h2 : q.num ^ 2 ≤ (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have h3 : (q.num.natAbs : ℤ) ^ 2 ≤ (q.den : ℤ) ^ 2 := by
    rwa [Int.natAbs_sq]
  have h4 : q.num.natAbs ^ 2 ≤ q.den ^ 2 := by exact_mod_cast h3
  by_contra hlt
  push Not at hlt
  have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  rw [← pow_two, ← pow_two] at this
  omega

/-- A `GaussianRat` has common denominator `D > 0` if both coordinates have integer numerators over `D`. -/
def HasCommonDen (g : GaussianRat) (D : ℕ) : Prop :=
  0 < D ∧ ∃ A B : ℤ, g.re = (A : ℚ) / (D : ℚ) ∧ g.im = (B : ℚ) / (D : ℚ)

lemma hasCommonDen_one : HasCommonDen (1 : GaussianRat) 1 := by
  refine ⟨by norm_num, 1, 0, ?_, ?_⟩ <;> simp

lemma hasCommonDen_conj {g : GaussianRat} {D : ℕ} (h : HasCommonDen g D) :
    HasCommonDen g.conj D := by
  rcases h with ⟨hD, A, B, hre, him⟩
  refine ⟨hD, A, -B, hre, ?_⟩
  simp [GaussianRat.conj, him, neg_div]

lemma hasCommonDen_mul {g₁ g₂ : GaussianRat} {D₁ D₂ : ℕ}
    (h₁ : HasCommonDen g₁ D₁) (h₂ : HasCommonDen g₂ D₂) :
    HasCommonDen (g₁ * g₂) (D₁ * D₂) := by
  rcases h₁ with ⟨hD₁, A₁, B₁, hre₁, him₁⟩
  rcases h₂ with ⟨hD₂, A₂, B₂, hre₂, him₂⟩
  refine ⟨Nat.mul_pos hD₁ hD₂, A₁ * A₂ - B₁ * B₂, A₁ * B₂ + B₁ * A₂, ?_, ?_⟩
  · change g₁.re * g₂.re - g₁.im * g₂.im = _
    rw [hre₁, hre₂, him₁, him₂]
    have hd1 : (D₁ : ℚ) ≠ 0 := by exact_mod_cast hD₁.ne'
    have hd2 : (D₂ : ℚ) ≠ 0 := by exact_mod_cast hD₂.ne'
    push_cast; field_simp [hd1, hd2]
  · change g₁.re * g₂.im + g₁.im * g₂.re = _
    rw [hre₁, hre₂, him₁, him₂]
    have hd1 : (D₁ : ℚ) ≠ 0 := by exact_mod_cast hD₁.ne'
    have hd2 : (D₂ : ℚ) ≠ 0 := by exact_mod_cast hD₂.ne'
    push_cast; field_simp [hd1, hd2]

lemma hasCommonDen_npow {g : GaussianRat} {D : ℕ} (h : HasCommonDen g D) (k : ℕ) :
    HasCommonDen (g.npow k) (D ^ k) := by
  induction k with
  | zero => simpa [GaussianRat.npow] using hasCommonDen_one
  | succ k ih =>
    rw [GaussianRat.npow, pow_succ]
    exact hasCommonDen_mul ih h

lemma hasCommonDen_zpowUnit {g : GaussianRat} {D : ℕ} (h : HasCommonDen g D) (z : ℤ) :
    HasCommonDen (g.zpowUnit z) (D ^ z.natAbs) := by
  cases z with
  | ofNat n =>
    simpa [GaussianRat.zpowUnit] using hasCommonDen_npow h n
  | negSucc n =>
    simpa [GaussianRat.zpowUnit] using hasCommonDen_npow (hasCommonDen_conj h) (n + 1)

lemma hasCommonDen_cayley_unit_inv (q : ℕ) (hq : 0 < q) :
    HasCommonDen (GaussianRat.cayley (1 / (q : ℚ))) (q ^ 2 + 1) := by
  refine ⟨by positivity, (q : ℤ) ^ 2 - 1, 2 * (q : ℤ), ?_, ?_⟩
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hq2 : (q : ℚ) ^ 2 + 1 ≠ 0 := by positivity
    simp only [GaussianRat.cayley]
    push_cast
    field_simp [hq0, hq2]
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hq2 : (q : ℚ) ^ 2 + 1 ≠ 0 := by positivity
    simp only [GaussianRat.cayley]
    push_cast
    field_simp [hq0, hq2]

lemma gaussianRatBitLen_unit_of_hasCommonDen {g : GaussianRat} {D : ℕ}
    (hunit : g.normSq = 1) (hD : HasCommonDen g D) :
    gaussianRatBitLen g ≤ 4 * natBitLen D + 2 := by
  rcases hD with ⟨hDpos, A, B, hre, him⟩
  have hre_den : g.re.den ≤ D := (rat_num_den_le_of_eq_div g.re A D hDpos hre).2
  have him_den : g.im.den ≤ D := (rat_num_den_le_of_eq_div g.im B D hDpos him).2
  have hre_sq : g.re ^ 2 ≤ 1 := by
    have : g.re ^ 2 + g.im ^ 2 = 1 := hunit
    nlinarith [sq_nonneg g.im]
  have him_sq : g.im ^ 2 ≤ 1 := by
    have : g.re ^ 2 + g.im ^ 2 = 1 := hunit
    nlinarith [sq_nonneg g.re]
  have hre_num : g.re.num.natAbs ≤ D := le_trans (rat_num_le_den_of_sq_le_one g.re hre_sq) hre_den
  have him_num : g.im.num.natAbs ≤ D := le_trans (rat_num_le_den_of_sq_le_one g.im him_sq) him_den
  unfold gaussianRatBitLen ratBitLen intBitLen
  have h1 := natBitLen_mono hre_num
  have h2 := natBitLen_mono hre_den
  have h3 := natBitLen_mono him_num
  have h4 := natBitLen_mono him_den
  omega

lemma intVec2_normSq_lt_pow (u : IntVec2) : u.normSq < 2 ^ (2 * intVec2BitLen u) := by
  have ha : u.a.natAbs < 2 ^ natBitLen u.a.natAbs := lt_two_pow_natBitLen u.a.natAbs
  have hb : u.b.natAbs < 2 ^ natBitLen u.b.natAbs := lt_two_pow_natBitLen u.b.natAbs
  have ha2 : u.a.natAbs ^ 2 < 2 ^ (2 * natBitLen u.a.natAbs) := by
    rw [two_mul, pow_add, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt ha ha
  have hb2 : u.b.natAbs ^ 2 < 2 ^ (2 * natBitLen u.b.natAbs) := by
    rw [two_mul, pow_add, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt hb hb
  have hle1 : 2 ^ (2 * natBitLen u.a.natAbs) ≤ 2 ^ (2 * intVec2BitLen u - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    unfold intVec2BitLen intBitLen; omega
  have hle2 : 2 ^ (2 * natBitLen u.b.natAbs) ≤ 2 ^ (2 * intVec2BitLen u - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    unfold intVec2BitLen intBitLen; omega
  have hpow : 2 ^ (2 * intVec2BitLen u) = 2 ^ (2 * intVec2BitLen u - 1) + 2 ^ (2 * intVec2BitLen u - 1) := by
    have hge : 1 ≤ 2 * intVec2BitLen u := by unfold intVec2BitLen intBitLen natBitLen; omega
    obtain ⟨k, hk⟩ : ∃ k, 2 * intVec2BitLen u = k + 1 := ⟨2 * intVec2BitLen u - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]; omega
  unfold IntVec2.normSq
  omega

end BitLenHelpers

/-! ## Section 2: `CircuitBuilder` Wire-Count Growth Lemmas -/

section CircuitBuilderSizes

variable {numInputs : ℕ}

lemma mkConst_numWires (cb : CircuitBuilder numInputs) (b : Bool) :
    (cb.mkConst b).cb'.numWires = cb.numWires + 1 :=
  CircuitBuilder.pushGate_numWires cb (.const b) trivial

lemma mkInput_numWires (cb : CircuitBuilder numInputs) (i : Fin numInputs) :
    (cb.mkInput i).cb'.numWires = cb.numWires := rfl

lemma mkNot_numWires (cb : CircuitBuilder numInputs) (s : ℕ) (hs : s < cb.numWires)
    {spec : (Fin numInputs → Bool) → Bool} (hspec : ∀ w, cb.eval w s hs = spec w) :
    (cb.mkNot s hs hspec).cb'.numWires = cb.numWires + 1 :=
  CircuitBuilder.pushGate_numWires cb (.not s) hs

lemma mkAnd_numWires (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    (cb.mkAnd s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb'.numWires = cb.numWires + 1 :=
  CircuitBuilder.pushGate_numWires cb (.and s₁ s₂) ⟨hs₁, hs₂⟩

lemma mkOr_numWires (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    (cb.mkOr s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb'.numWires = cb.numWires + 4 := by
  unfold CircuitBuilder.mkOr
  simp only [mkNot_numWires, mkAnd_numWires]

lemma mkXor_numWires (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    (cb.mkXor s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb'.numWires = cb.numWires + 7 := by
  unfold CircuitBuilder.mkXor
  simp only [mkOr_numWires, mkAnd_numWires, mkNot_numWires]

lemma mkIff_numWires (cb : CircuitBuilder numInputs) (s₁ s₂ : ℕ)
    (hs₁ : s₁ < cb.numWires) (hs₂ : s₂ < cb.numWires)
    {spec₁ spec₂ : (Fin numInputs → Bool) → Bool}
    (hspec₁ : ∀ w, cb.eval w s₁ hs₁ = spec₁ w)
    (hspec₂ : ∀ w, cb.eval w s₂ hs₂ = spec₂ w) :
    (cb.mkIff s₁ s₂ hs₁ hs₂ hspec₁ hspec₂).cb'.numWires = cb.numWires + 8 := by
  unfold CircuitBuilder.mkIff
  simp only [mkXor_numWires, mkNot_numWires]

lemma mkMux_numWires (cb : CircuitBuilder numInputs) (c t f : ℕ)
    (hc : c < cb.numWires) (ht : t < cb.numWires) (hf : f < cb.numWires)
    {sc st sf : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (hst : ∀ w, cb.eval w t ht = st w)
    (hsf : ∀ w, cb.eval w f hf = sf w) :
    (cb.mkMux c t f hc ht hf hsc hst hsf).cb'.numWires = cb.numWires + 7 := by
  unfold CircuitBuilder.mkMux
  simp only [mkNot_numWires, mkAnd_numWires, mkOr_numWires]

lemma mkVecOfBits_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (spec : Fin W → (Fin numInputs → Bool) → Bool)
    (build : ∀ (i : Fin W) (c : CircuitBuilder numInputs), c.WireResult (spec i))
    (step : ℕ) (hstep : ∀ i c, (build i c).cb'.numWires ≤ c.numWires + step) :
    (cb.mkVecOfBits W spec build).1.1.numWires ≤ cb.numWires + W * step := by
  induction W with
  | zero => simp [CircuitBuilder.mkVecOfBits]
  | succ W ih =>
    simp only [CircuitBuilder.mkVecOfBits]
    have h1 := ih (fun i => spec i.castSucc) (fun i => build i.castSucc) (fun i c => hstep i.castSucc c)
    have h2 := hstep ⟨W, Nat.lt_succ_self W⟩ (cb.mkVecOfBits W (fun i => spec i.castSucc) (fun i => build i.castSucc)).1.1
    have hring : (W + 1) * step = W * step + step := by ring
    omega

lemma mkConstVec_numWires_le (cb : CircuitBuilder numInputs) (W v : ℕ) :
    (cb.mkConstVec W v).cb'.numWires ≤ cb.numWires + W := by
  unfold CircuitBuilder.mkConstVec
  have h := mkVecOfBits_numWires_le cb W (fun i _ => v.testBit i.1)
    (fun i c => c.mkConst (v.testBit i.1)) 1 (fun _ c => by rw [mkConst_numWires])
  simpa using h

lemma mkMuxVec_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (c : ℕ) (hc : c < cb.numWires) {sc : (Fin numInputs → Bool) → Bool}
    (hsc : ∀ w, cb.eval w c hc = sc w)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    (cb.mkMuxVec W c hc hsc a b ha hb hsa hsb).cb'.numWires ≤ cb.numWires + 7 * W := by
  unfold CircuitBuilder.mkMuxVec
  suffices hgo : ∀ (k : ℕ) (hk : k ≤ W),
      (CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb k hk).1.1.numWires ≤ cb.numWires + 7 * k by
    have h := hgo W le_rfl
    rcases h_eq : CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb W le_rfl with ⟨⟨cbF, wsF⟩, extF, ltF, corF⟩
    rw [h_eq] at h
    exact h
  intro k hk
  induction k with
  | zero => simp [CircuitBuilder.mkMuxVec.go]
  | succ k ih =>
    have hprev := ih (by omega)
    rw [CircuitBuilder.mkMuxVec.go]
    rcases h_eq : CircuitBuilder.mkMuxVec.go cb W c hc hsc a b ha hb k (by omega) with ⟨⟨cb1, ws1⟩, ext1, lt1, cor1⟩
    rw [h_eq] at hprev
    dsimp only at hprev ⊢
    rw [mkMux_numWires]
    omega

lemma mkFullAdder_numWires (cb : CircuitBuilder numInputs) (a b cin : ℕ)
    (ha : a < cb.numWires) (hb : b < cb.numWires) (hcin : cin < cb.numWires)
    {sa sb sc : (Fin numInputs → Bool) → Bool}
    (hsa : ∀ w, cb.eval w a ha = sa w)
    (hsb : ∀ w, cb.eval w b hb = sb w)
    (hsc : ∀ w, cb.eval w cin hcin = sc w) :
    (cb.mkFullAdder a b cin ha hb hcin hsa hsb hsc).1.1.numWires = cb.numWires + 20 := by
  unfold CircuitBuilder.mkFullAdder
  simp only [mkXor_numWires, mkAnd_numWires, mkOr_numWires]

lemma mkAddVecWithCarry_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W)
    (cin : ℕ) (hcin : cin < cb.numWires) {scin : (Fin numInputs → Bool) → Bool}
    (hscin : ∀ w, cb.eval w cin hcin = scin w) :
    (cb.mkAddVecWithCarry W a b ha hb hsa hsb cin hcin hscin).1.1.numWires ≤ cb.numWires + 20 * W := by
  unfold CircuitBuilder.mkAddVecWithCarry
  suffices hgo : ∀ (k : ℕ) (hk : k ≤ W),
      (CircuitBuilder.mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k hk).1.1.numWires ≤ cb.numWires + 20 * k from
    hgo W le_rfl
  intro k hk
  induction k with
  | zero => simp [CircuitBuilder.mkAddVecWithCarry.go]
  | succ k ih =>
    have hprev := ih (by omega)
    rw [CircuitBuilder.mkAddVecWithCarry.go]
    rcases h1_eq : CircuitBuilder.mkAddVecWithCarry.go cb W a b ha hb cin hcin hscin k (by omega) with
      ⟨⟨cb1, ws1, c1⟩, ext1, lt1, ltc1, cor1⟩
    rw [h1_eq] at hprev
    dsimp only at hprev ⊢
    have hfa := mkFullAdder_numWires cb1 (a ⟨k, hk⟩) (b ⟨k, hk⟩) c1
      (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1) (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1) ltc1
      (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩)) (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩)) (fun _ => rfl)
    rcases h2_eq : cb1.mkFullAdder (a ⟨k, hk⟩) (b ⟨k, hk⟩) c1
      (Nat.lt_of_lt_of_le (ha ⟨k, hk⟩) ext1.1) (Nat.lt_of_lt_of_le (hb ⟨k, hk⟩) ext1.1) ltc1
      (fun w => ext1.2 w (a ⟨k, hk⟩) (ha ⟨k, hk⟩)) (fun w => ext1.2 w (b ⟨k, hk⟩) (hb ⟨k, hk⟩)) (fun _ => rfl) with
      ⟨⟨cb2, sw, cw⟩, ext2, lts, ltc, corfa⟩
    rw [h2_eq] at hfa
    dsimp only at hfa ⊢
    omega

private lemma chain_le {a b c d : ℕ} (h1 : a ≤ b + c) (h2 : b + c ≤ d) : a ≤ d :=
  le_trans h1 h2

private lemma lift_le {a b c d : ℕ} (h1 : a ≤ b) (h2 : b + c ≤ d) : a + c ≤ d := by omega

private lemma lift_le' {a b c₁ c₂ d : ℕ} (h1 : a ≤ b) (h2 : b + (c₁ + c₂) ≤ d) :
    (a + c₁) + c₂ ≤ d := by omega

lemma mkAddVec_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    (cb.mkAddVec W a b ha hb hsa hsb).cb'.numWires ≤ cb.numWires + (20 * W + 1) := by
  unfold CircuitBuilder.mkAddVec
  dsimp only
  refine le_trans (mkAddVecWithCarry_numWires_le ..) ?_
  rw [mkConst_numWires]
  omega

lemma mkEqVec_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    (cb.mkEqVec W a b ha hb hsa hsb).cb'.numWires ≤ cb.numWires + (9 * W + 1) := by
  unfold CircuitBuilder.mkEqVec
  suffices ∀ (k : ℕ) (hk : k ≤ W),
      (CircuitBuilder.mkEqVec.go cb W a b ha hb k hk).cb'.numWires ≤ cb.numWires + (9 * k + 1) from
    this W le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [CircuitBuilder.mkEqVec.go, mkConst_numWires]; omega
  | succ k ih =>
    simp only [CircuitBuilder.mkEqVec.go, mkAnd_numWires, mkIff_numWires]
    have hprev := ih (by omega)
    omega

lemma mkLeVec_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    (cb.mkLeVec W a b ha hb hsa hsb).cb'.numWires ≤ cb.numWires + (21 * W + 1) := by
  unfold CircuitBuilder.mkLeVec
  dsimp only
  have hneg : ∀ (k : ℕ) (hk : k ≤ W),
      (CircuitBuilder.mkLeVec.negA cb W a ha k hk).1.1.numWires ≤ cb.numWires + k := by
    intro k hk
    induction k with
    | zero => simp [CircuitBuilder.mkLeVec.negA]
    | succ k ih =>
      simp only [CircuitBuilder.mkLeVec.negA, mkNot_numWires]
      have hprev := ih (by omega)
      omega
  refine le_trans (mkAddVecWithCarry_numWires_le ..) ?_
  rw [mkConst_numWires]
  have hinv := hneg W le_rfl
  omega

lemma mkMulVec_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (a b : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) (hb : ∀ i, b i < cb.numWires)
    {sa sb : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hsb : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (b i) (hb i)) = sb w % 2 ^ W) :
    (cb.mkMulVec W a b ha hb hsa hsb).cb'.numWires ≤ cb.numWires + (W + W * (28 * W + 2)) := by
  unfold CircuitBuilder.mkMulVec
  dsimp only
  suffices ∀ (k : ℕ) (hk : k ≤ W),
      (CircuitBuilder.mkMulVec.go cb W a b ha hb hsa k hk).cb'.numWires ≤
        cb.numWires + (W + k * (28 * W + 2)) from
    this W le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [CircuitBuilder.mkMulVec.go, zero_mul, add_zero]
    exact mkConstVec_numWires_le cb W 0
  | succ k ih =>
    have hprev := ih (by omega)
    rw [CircuitBuilder.mkMulVec.go]
    dsimp only
    refine chain_le (mkAddVec_numWires_le ..) ?_
    refine lift_le (mkMuxVec_numWires_le ..) ?_
    refine lift_le' (mkConstVec_numWires_le ..) ?_
    rw [mkConst_numWires]
    have hring : (k + 1) * (28 * W + 2) = k * (28 * W + 2) + (28 * W + 2) := by ring
    omega

lemma mkSqrtVec_numWires_le (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires)
    {sa : (Fin numInputs → Bool) → ℕ}
    (hsa : ∀ w, CircuitBuilder.natVal (fun i => cb.eval w (a i) (ha i)) = sa w % 2 ^ W)
    (hbound : ∀ w, sa w < 2 ^ W) :
    (cb.mkSqrtVec W a ha hsa hbound).cb'.numWires ≤ cb.numWires + 200 * (W + 1) ^ 3 := by
  unfold CircuitBuilder.mkSqrtVec
  dsimp only
  set W2 := 2 * W + 2
  have hgo : ∀ (rem : ℕ) (hrem : rem ≤ W) (cur : CircuitBuilder numInputs) (hext : cb.Extends cur)
      (res : Fin W → ℕ) (hres : ∀ i, res i < cur.numWires)
      (sres : (Fin numInputs → Bool) → ℕ)
      (hsres : ∀ w, CircuitBuilder.natVal (fun i => cur.eval w (res i) (hres i)) = sres w % 2 ^ W)
      (hlo : ∀ w, sres w ≤ Nat.sqrt (sa w))
      (hhi : ∀ w, Nat.sqrt (sa w) < sres w + 2 ^ rem),
      (CircuitBuilder.mkSqrtVec.go cb W a ha hsa hbound rem hrem cur hext res hres hsres hlo hhi).cb'.numWires ≤
        cur.numWires + rem * (190 * (W + 1) ^ 2) := by
    intro rem
    induction rem with
    | zero =>
      intro hrem cur hext res hres sres hsres hlo hhi
      change cur.numWires ≤ cur.numWires + 0 * (190 * (W + 1) ^ 2)
      omega
    | succ k ih =>
      intro hk cur hext res hres sres hsres hlo hhi
      unfold CircuitBuilder.mkSqrtVec.go
      dsimp only []
      refine chain_le (ih (by omega) ..) ?_
      refine lift_le (mkMuxVec_numWires_le ..) ?_
      refine lift_le' (mkAddVec_numWires_le ..) ?_
      refine lift_le' (mkConstVec_numWires_le ..) ?_
      refine lift_le' (mkLeVec_numWires_le ..) ?_
      refine lift_le' (mkMulVec_numWires_le ..) ?_
      refine lift_le' (mkAddVec_numWires_le ..) ?_
      refine lift_le' (mkConstVec_numWires_le ..) ?_
      rw [mkConst_numWires]
      have hW2 : (2 * W + 2) + (20 * (2 * W + 2) + 1) + ((2 * W + 2) + (2 * W + 2) * (28 * (2 * W + 2) + 2)) +
          (21 * (2 * W + 2) + 1) + W + (20 * W + 1) + 7 * W + 1 ≤ 190 * (W + 1) ^ 2 := by
        nlinarith
      have hring : (k + 1) * (190 * (W + 1) ^ 2) = k * (190 * (W + 1) ^ 2) + 190 * (W + 1) ^ 2 := by ring
      omega
  refine chain_le (hgo W le_rfl ..) ?_
  refine lift_le (mkConstVec_numWires_le ..) ?_
  have hfinal : W + W * (190 * (W + 1) ^ 2) ≤ 200 * (W + 1) ^ 3 := by
    have h1 : W ≤ (W + 1) ^ 3 := le_trans (Nat.le_succ W) (Nat.le_self_pow (by norm_num) (W + 1))
    have h2 : W * (190 * (W + 1) ^ 2) ≤ 190 * (W + 1) ^ 3 := by
      have : W * (190 * (W + 1) ^ 2) ≤ (W + 1) * (190 * (W + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ W)
      have : (W + 1) * (190 * (W + 1) ^ 2) = 190 * (W + 1) ^ 3 := by ring
      omega
    omega
  omega

end CircuitBuilderSizes

/-! ## Section 3: `toWeakRowSystem` Polynomial Bit-Size Bound (Theorem 4.2) -/

section NormalFormSize

lemma mkNegTwosVec_numWires_le {numInputs : ℕ} (cb : CircuitBuilder numInputs) (W : ℕ)
    (a : Fin W → ℕ) (ha : ∀ i, a i < cb.numWires) :
    (mkNegTwosVec cb W a ha).cb'.numWires ≤ cb.numWires + 32 * (W + 1) ^ 2 := by
  unfold mkNegTwosVec
  dsimp only
  refine chain_le (mkMulVec_numWires_le ..) ?_
  refine lift_le (mkConstVec_numWires_le ..) ?_
  have h3 : W + (W + W * (28 * W + 2)) ≤ 32 * (W + 1) ^ 2 := by nlinarith
  omega

lemma buildValidSel_numWires_le (X : PLLETRInstance) (cb : CircuitBuilder (witnessLen X)) :
    (buildValidSel X cb).cb'.numWires ≤ cb.numWires + (1 + X.n * (3 * X.m ^ 2 + 6 * X.m + 4)) := by
  unfold buildValidSel
  have hex : ∀ (i : Fin X.n) (k : ℕ) (hk : k ≤ X.m) (c : CircuitBuilder (witnessLen X)),
      (buildValidSel.existsBit X i k hk c).cb'.numWires ≤ c.numWires + (1 + 4 * k) := by
    intro i k
    induction k with
    | zero =>
      intro hk c
      simp only [buildValidSel.existsBit, mkConst_numWires]; omega
    | succ k ih =>
      intro hk c
      simp only [buildValidSel.existsBit, mkOr_numWires, mkInput_numWires]
      have hp := ih (by omega) c
      omega
  have hpairs : ∀ (i : Fin X.n) (e₁ : Fin X.m) (k : ℕ) (hk : k ≤ X.m) (c : CircuitBuilder (witnessLen X)),
      (buildValidSel.atMostOnePairs X i e₁ k hk c).cb'.numWires ≤ c.numWires + (1 + 3 * k) := by
    intro i e₁ k
    induction k with
    | zero =>
      intro hk c
      simp only [buildValidSel.atMostOnePairs, mkConst_numWires]; omega
    | succ k ih =>
      intro hk c
      simp only [buildValidSel.atMostOnePairs]
      have hp := ih (by omega) c
      split_ifs
      · simp only [mkAnd_numWires, mkNot_numWires, mkInput_numWires]; omega
      · dsimp only; omega
  have hamo : ∀ (i : Fin X.n) (k : ℕ) (hk : k ≤ X.m) (c : CircuitBuilder (witnessLen X)),
      (buildValidSel.atMostOne X i k hk c).cb'.numWires ≤ c.numWires + (1 + k * (3 * X.m + 2)) := by
    intro i k
    induction k with
    | zero =>
      intro hk c
      simp only [buildValidSel.atMostOne, mkConst_numWires]; omega
    | succ k ih =>
      intro hk c
      simp only [buildValidSel.atMostOne, mkAnd_numWires]
      have h1 := ih (by omega) c
      have h2 := hpairs i ⟨k, hk⟩ X.m le_rfl (buildValidSel.atMostOne X i k (by omega) c).cb'
      have hring : (k + 1) * (3 * X.m + 2) = k * (3 * X.m + 2) + (3 * X.m + 2) := by ring
      omega
  suffices ∀ (k : ℕ) (hk : k ≤ X.n) (c : CircuitBuilder (witnessLen X)),
      (buildValidSel.allVars X k hk c).cb'.numWires ≤ c.numWires + (1 + k * (3 * X.m ^ 2 + 6 * X.m + 4)) from
    this X.n le_rfl cb
  intro k
  induction k with
  | zero =>
    intro hk c
    simp only [buildValidSel.allVars, mkConst_numWires]; omega
  | succ k ih =>
    intro hk c
    simp only [buildValidSel.allVars, mkAnd_numWires]
    have h1 := ih (by omega) c
    have h2 := hex ⟨k, hk⟩ X.m le_rfl (buildValidSel.allVars X k (by omega) c).cb'
    have h3 := hamo ⟨k, hk⟩ X.m le_rfl (buildValidSel.existsBit X ⟨k, hk⟩ X.m le_rfl (buildValidSel.allVars X k (by omega) c).cb').cb'
    have hring1 : X.m * (3 * X.m + 2) = 3 * X.m ^ 2 + 2 * X.m := by ring
    have hring2 : (k + 1) * (3 * X.m ^ 2 + 6 * X.m + 4) =
        k * (3 * X.m ^ 2 + 6 * X.m + 4) + (3 * X.m ^ 2 + 6 * X.m + 4) := by ring
    omega

lemma buildRadicand_numWires_le (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n)
    (aw : Fin X.m → ℕ) (haw : ∀ e, aw e < cb.numWires)
    (hcorA : ∀ w, validSelSpec X w = true → ∀ e, cb.eval w (aw e) (haw e) = monAlphaW X hm mon w e) :
    (buildRadicand X hm W cb mon aw haw hcorA).1.1.numWires ≤
      cb.numWires + (X.m + 1) * (40 * (W + 1) ^ 2) := by
  unfold buildRadicand
  suffices hgo : ∀ (r : ℕ) (hr : r ≤ X.m),
      (buildRadicand.go X hm W cb mon aw haw hcorA r hr).1.1.numWires ≤
        cb.numWires + (W + r * (40 * (W + 1) ^ 2)) by
    have h := hgo X.m le_rfl
    rcases h_eq : buildRadicand.go X hm W cb mon aw haw hcorA X.m le_rfl with ⟨⟨cbF, wF⟩, extF, ltF, corF⟩
    rw [h_eq] at h; dsimp only at h ⊢
    have hW : W ≤ 40 * (W + 1) ^ 2 := by nlinarith
    have hring : (X.m + 1) * (40 * (W + 1) ^ 2) = X.m * (40 * (W + 1) ^ 2) + 40 * (W + 1) ^ 2 := by ring
    omega
  intro r hr
  induction r with
  | zero =>
    unfold buildRadicand.go; dsimp only []
    have h := mkConstVec_numWires_le cb W 1
    omega
  | succ r ih =>
    have hprev := ih (by omega)
    unfold buildRadicand.go; dsimp only []
    rcases h0_eq : buildRadicand.go X hm W cb mon aw haw hcorA r (by omega) with ⟨⟨cb1, wp⟩, ext1, ltp, corp⟩
    rw [h0_eq] at hprev; dsimp only at hprev ⊢
    refine chain_le (mkMuxVec_numWires_le ..) ?_
    refine lift_le (mkMulVec_numWires_le ..) ?_
    refine lift_le' (mkConstVec_numWires_le ..) ?_
    have hstep : W + (W + W * (28 * W + 2)) + 7 * W ≤ 40 * (W + 1) ^ 2 := by nlinarith
    have hring : (r + 1) * (40 * (W + 1) ^ 2) = r * (40 * (W + 1) ^ 2) + 40 * (W + 1) ^ 2 := by ring
    omega

lemma buildMonomial_numWires_le (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (mon : SparseMonomial X.n) :
    (buildMonomial X hm W cb mon).cb'.numWires ≤
      cb.numWires + (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) := by
  unfold buildMonomial
  have happly : ∀ (k : ℕ) (hk : k + 1 ≤ X.n) (c0 : CircuitBuilder (witnessLen X))
      (cw0 : Fin W → ℕ) (aw0 : Fin X.m → ℕ)
      (hcw0 : ∀ b, cw0 b < c0.numWires) (haw0 : ∀ e, aw0 e < c0.numWires)
      (hcorC0 hcorA0) (r : ℕ) (hr : r ≤ X.m),
      (buildMonomial.applyVar X hm W mon k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0 r hr).1.1.numWires ≤
        c0.numWires + r * (90 * (W + 1) ^ 2) := by
    intro k hk c0 cw0 aw0 hcw0 haw0 hcorC0 hcorA0 r hr
    induction r with
    | zero =>
      change c0.numWires ≤ c0.numWires + 0 * (90 * (W + 1) ^ 2); omega
    | succ r ih =>
      generalize h_r : r + 1 = m at hr ⊢
      unfold buildMonomial.applyVar
      extract_lets
      split
      · omega
      · rename_i r' hr'
        have hreq : r' = r := by omega
        subst hreq
        extract_lets; split; rename_i cb1 cw1 aw1 ext1 hcw1 haw1 hcorC1 hcorA1 h0_eq
        have hprev : cb1.numWires ≤ c0.numWires + r' * (90 * (W + 1) ^ 2) := by
          have := congrArg (fun r => r.1.1.numWires) h0_eq; rw [← this]; exact ih (by omega)
        split; rename_i cb2 wSel ext2 ltSel corSel h2_eq
        have h2 : cb2.numWires = cb1.numWires := by
          have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkInput_numWires ..
        split; rename_i cb3 wPow ext3 ltPow corPow h3_eq
        have h3 : cb3.numWires ≤ cb2.numWires + W := by
          have := congrArg (fun r => r.cb'.numWires) h3_eq; rw [← this]; exact mkConstVec_numWires_le ..
        extract_lets; split; rename_i cb4 wMul1 ext4 ltMul1 corMul1 h4_eq
        have h4 : cb4.numWires ≤ cb3.numWires + (W + W * (28 * W + 2)) := by
          have := congrArg (fun r => r.cb'.numWires) h4_eq; rw [← this]; exact mkMulVec_numWires_le ..
        split; rename_i cb5 wD ext5 ltD corD h5_eq
        have h5 : cb5.numWires ≤ cb4.numWires + W := by
          have := congrArg (fun r => r.cb'.numWires) h5_eq; rw [← this]; exact mkConstVec_numWires_le ..
        extract_lets; split; rename_i cb6 wMul2 ext6 ltMul2 corMul2 h6_eq
        have h6 : cb6.numWires ≤ cb5.numWires + (W + W * (28 * W + 2)) := by
          have := congrArg (fun r => r.cb'.numWires) h6_eq; rw [← this]; exact mkMulVec_numWires_le ..
        extract_lets; split; rename_i cb7 wOdd ext7 ltOdd corOdd h7_eq
        have h7 : cb7.numWires = cb6.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h7_eq; rw [← this]; exact mkConst_numWires ..
        extract_lets; split; rename_i cb8 wCarry ext8 ltCarry corCarry h8_eq
        have h8 : cb8.numWires = cb7.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h8_eq; rw [← this]; exact mkAnd_numWires ..
        extract_lets; split; rename_i cb9 wIfSel ext9 ltIfSel corIfSel h9_eq
        have h9 : cb9.numWires ≤ cb8.numWires + 7 * W := by
          have := congrArg (fun r => r.cb'.numWires) h9_eq; rw [← this]; exact mkMuxVec_numWires_le ..
        extract_lets; split; rename_i cb10 cwNext ext10 ltcwNext corcwNext h10_eq
        have h10 : cb10.numWires ≤ cb9.numWires + 7 * W := by
          have := congrArg (fun r => r.cb'.numWires) h10_eq; rw [← this]; exact mkMuxVec_numWires_le ..
        extract_lets; split; rename_i cb11 wTog ext11 ltTog corTog h11_eq
        have h11 : cb11.numWires = cb10.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h11_eq; rw [← this]; exact mkAnd_numWires ..
        extract_lets; split; rename_i cb12 wAlphaNew ext12 ltAlphaNew corAlphaNew h12_eq
        have h12 : cb12.numWires = cb11.numWires + 7 := by
          have := congrArg (fun r => r.cb'.numWires) h12_eq; rw [← this]; exact mkXor_numWires ..
        extract_lets
        have hstep : W + (W + W * (28 * W + 2)) + W + (W + W * (28 * W + 2)) + 1 + 1 + 7 * W + 7 * W + 1 + 7 ≤
            90 * (W + 1) ^ 2 := by
          have : 90 * (W + 1) ^ 2 = 90 * W ^ 2 + 180 * W + 90 := by ring
          have : W * (28 * W + 2) = 28 * W ^ 2 + 2 * W := by ring
          omega
        have hring : r'.succ * (90 * (W + 1) ^ 2) = r' * (90 * (W + 1) ^ 2) + 90 * (W + 1) ^ 2 := by
          rw [Nat.succ_eq_add_one]; ring
        dsimp only
        linarith only [hprev, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hstep, hring]
  have hloop : ∀ (k : ℕ) (hk : k ≤ X.n),
      (buildMonomial.loopVars X hm W cb mon (buildMonomial.applyVar X hm W mon) k hk).1.1.numWires ≤
        cb.numWires + ((W + 1) + k * ((X.m + 1) * (100 * (W + 1) ^ 2))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change ((cb.mkConstVec W (CircuitBuilder.intToTwosNat W mon.coeff)).cb'.mkConst false).cb'.numWires ≤
        cb.numWires + ((W + 1) + 0 * ((X.m + 1) * (100 * (W + 1) ^ 2)))
      rw [mkConst_numWires]
      have h1 := mkConstVec_numWires_le cb W (CircuitBuilder.intToTwosNat W mon.coeff)
      omega
    | succ k ih =>
      intro hk
      generalize h_k : k + 1 = m at hk ⊢
      unfold buildMonomial.loopVars
      try extract_lets
      split
      · omega
      · rename_i k' hk'
        have hkeq : k' = k := by omega
        subst hkeq
        extract_lets; split; rename_i cb1 cw1 aw1 ext1 hcw1 haw1 hcorC1 hcorA1 h0_eq
        have hprev : cb1.numWires ≤ cb.numWires + ((W + 1) + k' * ((X.m + 1) * (100 * (W + 1) ^ 2))) := by
          have := congrArg (fun r => r.1.1.numWires) h0_eq; rw [← this]; exact ih (by omega)
        split; rename_i cb2 wSgn ext2 ltSgn corSgn h2_eq
        have h2 : cb2.numWires = cb1.numWires := by
          have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkInput_numWires ..
        extract_lets; split; rename_i cb3 cwNeg ext3 hcwNeg corNeg h3_eq
        have h3 : cb3.numWires ≤ cb2.numWires + 32 * (W + 1) ^ 2 := by
          have := congrArg (fun r => r.cb'.numWires) h3_eq; rw [← this]; exact mkNegTwosVec_numWires_le ..
        split; rename_i cb4 wOdd ext4 ltOdd corOdd h4_eq
        have h4 : cb4.numWires = cb3.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h4_eq; rw [← this]; exact mkConst_numWires ..
        extract_lets; split; rename_i cb5 wNotSgn ext5 ltNotSgn corNotSgn h5_eq
        have h5 : cb5.numWires = cb4.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h5_eq; rw [← this]; exact mkNot_numWires ..
        split; rename_i cb6 wFlip ext6 ltFlip corFlip h6_eq
        have h6 : cb6.numWires = cb5.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h6_eq; rw [← this]; exact mkAnd_numWires ..
        extract_lets; split; rename_i cb7 cwSgn ext7 hcwSgn corSgnVec h7_eq
        have h7 : cb7.numWires ≤ cb6.numWires + 7 * W := by
          have := congrArg (fun r => r.cb'.numWires) h7_eq; rw [← this]; exact mkMuxVec_numWires_le ..
        extract_lets; split; rename_i cb8 cwF awF ext8 hcwF hawF hcorCF hcorAF h8_eq
        have h8 : cb8.numWires ≤ cb7.numWires + X.m * (90 * (W + 1) ^ 2) := by
          have := congrArg (fun r => r.1.1.numWires) h8_eq; rw [← this]; exact happly k' hk' ..
        have hstep : 32 * (W + 1) ^ 2 + 1 + 1 + 1 + 7 * W + X.m * (90 * (W + 1) ^ 2) ≤
            (X.m + 1) * (100 * (W + 1) ^ 2) := by
          have h1' : 32 * (W + 1) ^ 2 + 3 + 7 * W ≤ 100 * (W + 1) ^ 2 := by
            have : (W + 1) ^ 2 = W ^ 2 + 2 * W + 1 := by ring
            omega
          have h2' : X.m * (90 * (W + 1) ^ 2) ≤ X.m * (100 * (W + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3' : (X.m + 1) * (100 * (W + 1) ^ 2) = X.m * (100 * (W + 1) ^ 2) + 100 * (W + 1) ^ 2 := by ring
          omega
        have hring : k'.succ * ((X.m + 1) * (100 * (W + 1) ^ 2)) =
            k' * ((X.m + 1) * (100 * (W + 1) ^ 2)) + (X.m + 1) * (100 * (W + 1) ^ 2) := by
          rw [Nat.succ_eq_add_one]; ring
        dsimp only
        linarith only [hprev, h2, h3, h4, h5, h6, h7, h8, hstep, hring]
  have hl := hloop X.n le_rfl
  try extract_lets
  split; rename_i cb1 cw1 aw1 ext1 hcw1 haw1 hcorC1 hcorA1 h1_eq
  have hl' : cb1.numWires ≤ cb.numWires + ((W + 1) + X.n * ((X.m + 1) * (100 * (W + 1) ^ 2))) := by
    have := congrArg (fun r => r.1.1.numWires) h1_eq; rw [← this]; exact hl
  (try extract_lets); split; rename_i cb2 rw2 ext2 hrw2 hcorR2 h2_eq
  have hrad : cb2.numWires ≤ cb1.numWires + (X.m + 1) * (40 * (W + 1) ^ 2) := by
    have := congrArg (fun r => r.1.1.numWires) h2_eq; rw [← this]; exact buildRadicand_numWires_le ..
  dsimp only
  have hfin : (W + 1) + X.n * ((X.m + 1) * (100 * (W + 1) ^ 2)) + (X.m + 1) * (40 * (W + 1) ^ 2) ≤
      (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) := by
    have h1 : W + 1 ≤ (X.m + 1) * (10 * (W + 1) ^ 2) := by
      have : (X.m + 1) * (10 * (W + 1) ^ 2) ≥ 1 * (10 * (W + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have : (W + 1) ^ 2 = W ^ 2 + 2 * W + 1 := by ring
      omega
    have h2 : X.n * ((X.m + 1) * (100 * (W + 1) ^ 2)) ≤ X.n * ((X.m + 1) * (150 * (W + 1) ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h3 : (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) =
        X.n * ((X.m + 1) * (150 * (W + 1) ^ 2)) + (X.m + 1) * (150 * (W + 1) ^ 2) := by ring
    have h4 : (X.m + 1) * (10 * (W + 1) ^ 2) + (X.m + 1) * (40 * (W + 1) ^ 2) ≤
        (X.m + 1) * (150 * (W + 1) ^ 2) := by
      have : (X.m + 1) * (10 * (W + 1) ^ 2) + (X.m + 1) * (40 * (W + 1) ^ 2) =
          (X.m + 1) * (50 * (W + 1) ^ 2) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  linarith only [hl', hrad, hfin]

lemma buildPolyTerms_numWires_le (X : PLLETRInstance) (hm : 1 ≤ X.m) (W : ℕ)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n) :
    (buildPolyTerms X hm W cb f).cb'.numWires ≤
      cb.numWires + f.length * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) := by
  unfold buildPolyTerms
  suffices hgo : ∀ (k : ℕ) (hk : k ≤ f.length),
      (buildPolyTerms.go X hm W cb f k hk).1.1.numWires ≤
        cb.numWires + k * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) by
    have h := hgo f.length le_rfl
    rcases h_eq : buildPolyTerms.go X hm W cb f f.length le_rfl with
      ⟨⟨cbF, cwF, awF, rwF⟩, extF, ltcF, ltaF, ltrF, corCF, corAF, corRF⟩
    rw [h_eq] at h; exact h
  intro k hk
  induction k with
  | zero =>
    change cb.numWires ≤ cb.numWires + 0 * _; omega
  | succ k ih =>
    have hprev := ih (by omega)
    unfold buildPolyTerms.go; dsimp only []
    rcases h1_eq : buildPolyTerms.go X hm W cb f k (by omega) with
      ⟨⟨cb1, cw1, aw1, rw1⟩, ext1, ltc1, lta1, ltr1, corC1, corA1, corR1⟩
    rw [h1_eq] at hprev; dsimp only at hprev ⊢
    refine chain_le (buildMonomial_numWires_le ..) ?_
    have hring : (k + 1) * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) =
        k * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) +
          (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) := by ring
    omega

private theorem nat_brecOn_succ_exists {motive : Nat → Sort _} (k : Nat)
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) :
    ∃ (b : Nat.below (motive := motive) (k + 1)),
      Nat.brecOn (k + 1) F = F (k + 1) b ∧
      b.1 = Nat.brecOn k F :=
  ⟨Nat.rec (motive := fun n => Nat.below (motive := motive) (n + 1))
    ⟨F 0 PUnit.unit, PUnit.unit⟩ (fun n ih => ⟨F (n + 1) ih, ih⟩) k, rfl, by
      cases k <;> rfl⟩

lemma buildExactZero_numWires_le (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f) :
    (buildExactZero X hm cb f hf pt).1.1.numWires ≤
      pt.cb'.numWires + (f.length + 1) ^ 2 * (400 * (uniformBitWidth X + 1) ^ 3) := by
  let W := uniformBitWidth X
  have hW4 : 4 ≤ W := uniformBitWidth_ge_four X
  have hb := poly_bounds_of_mem X f hf
  unfold buildExactZero
  have hacc : ∀ (s : Fin f.length) (k : ℕ) (hk : k ≤ f.length)
      (c : CircuitBuilder (witnessLen X)) (hext : pt.cb'.Extends c),
      (buildExactZero.accGroup X hm cb f pt hW4 hb s k hk c hext).1.1.numWires ≤
        c.numWires + (W + k * (350 * (W + 1) ^ 3)) := by
    intro s k
    induction k with
    | zero =>
      intro hk c hext
      change (c.mkConstVec W 0).cb'.numWires ≤ c.numWires + (W + 0 * (350 * (W + 1) ^ 3))
      have h1 := mkConstVec_numWires_le c W 0
      omega
    | succ k ih =>
      intro hk c hext
      delta buildExactZero.accGroup
      rcases nat_brecOn_succ_exists k (buildExactZero.accGroup._f X hm cb f pt hW4 hb s) with ⟨b, hb_eq, hb_fst⟩
      rw [hb_eq]
      conv_lhs => arg 1; arg 1; arg 1; whnf
      have hb_fst' : ∀ hk' c' hext', b.1 hk' c' hext' =
          buildExactZero.accGroup X hm cb f pt hW4 hb s k hk' c' hext' :=
        fun hk' c' hext' => by delta buildExactZero.accGroup; exact congrFun (congrFun (congrFun hb_fst hk') c') hext'
      have hprev := ih (by omega) c hext
      split; rename_i cb1 wSum ext1 ltSum corSum h0_eq
      have hprev' : cb1.numWires ≤ c.numWires + (W + k * (350 * (W + 1) ^ 3)) := by
        have h0_eq' := (hb_fst' (by omega) c hext).symm.trans h0_eq
        have := congrArg (fun r => r.1.1.numWires) h0_eq'
        rw [← this]
        exact hprev
      (try extract_lets); split; rename_i cb2 wProd ext2 ltProd corProd h2_eq
      have h2 : cb2.numWires ≤ cb1.numWires + (W + W * (28 * W + 2)) := by
        have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkMulVec_numWires_le ..
      split; rename_i cb3 wRoot ext3 ltRoot corRoot h3_eq
      have h3 : cb3.numWires ≤ cb2.numWires + 200 * (W + 1) ^ 3 := by
        have := congrArg (fun r => r.cb'.numWires) h3_eq; rw [← this]; exact mkSqrtVec_numWires_le ..
      split; rename_i cb4 wSq ext4 ltSq corSq h4_eq
      have h4 : cb4.numWires ≤ cb3.numWires + (W + W * (28 * W + 2)) := by
        have := congrArg (fun r => r.cb'.numWires) h4_eq; rw [← this]; exact mkMulVec_numWires_le ..
      (try extract_lets); split; rename_i cb5 wSame ext5 ltSame corSame h5_eq
      have h5 : cb5.numWires ≤ cb4.numWires + (9 * W + 1) := by
        have := congrArg (fun r => r.cb'.numWires) h5_eq; rw [← this]; exact mkEqVec_numWires_le ..
      (try extract_lets); split; rename_i cb6 wTerm ext6 ltTerm corTerm h6_eq
      have h6 : cb6.numWires ≤ cb5.numWires + (W + W * (28 * W + 2)) := by
        have := congrArg (fun r => r.cb'.numWires) h6_eq; rw [← this]; exact mkMulVec_numWires_le ..
      (try extract_lets); split; rename_i cb7 wAdd ext7 ltAdd corAdd h7_eq
      have h7 : cb7.numWires ≤ cb6.numWires + (20 * W + 1) := by
        have := congrArg (fun r => r.cb'.numWires) h7_eq; rw [← this]; exact mkAddVec_numWires_le ..
      (try extract_lets); split; rename_i cb8 wNext ext8 ltNext corNext h8_eq
      have h8 : cb8.numWires ≤ cb7.numWires + 7 * W := by
        have := congrArg (fun r => r.cb'.numWires) h8_eq; rw [← this]; exact mkMuxVec_numWires_le ..
      have hstep : 3 * (W + W * (28 * W + 2)) + 200 * (W + 1) ^ 3 + (9 * W + 1) + (20 * W + 1) + 7 * W ≤
          350 * (W + 1) ^ 3 := by
        have : (W + 1) ^ 3 = W ^ 3 + 3 * W ^ 2 + 3 * W + 1 := by ring
        have : W * (28 * W + 2) = 28 * W ^ 2 + 2 * W := by ring
        omega
      have hring : (k + 1) * (350 * (W + 1) ^ 3) = k * (350 * (W + 1) ^ 3) + 350 * (W + 1) ^ 3 := by ring
      dsimp only
      linarith only [hprev', h2, h3, h4, h5, h6, h7, h8, hstep, hring]
  have hall : ∀ (k : ℕ) (hk : k ≤ f.length),
      (buildExactZero.allGroups X hm cb f hf pt hW4 (buildExactZero.accGroup X hm cb f pt hW4 hb) k hk).1.1.numWires ≤
        pt.cb'.numWires + (1 + k * ((f.length + 1) * (380 * (W + 1) ^ 3))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change (pt.cb'.mkConst true).cb'.numWires ≤
        pt.cb'.numWires + (1 + 0 * ((f.length + 1) * (380 * (W + 1) ^ 3)))
      rw [mkConst_numWires]; omega
    | succ k ih =>
      intro hk
      generalize h_k : k + 1 = m at hk ⊢
      unfold buildExactZero.allGroups
      try extract_lets
      split
      · omega
      · rename_i k' hk'
        have hkeq : k' = k := by omega
        subst hkeq
        (try extract_lets); split; rename_i cb1 wPrev ext1 ltPrev corPrev h1_eq
        have hprev : cb1.numWires ≤ pt.cb'.numWires + (1 + k' * ((f.length + 1) * (380 * (W + 1) ^ 3))) := by
          have := congrArg (fun r => r.1.1.numWires) h1_eq; rw [← this]; exact ih (by omega)
        split; rename_i cb2 wGS ext2 ltGS corGS h2_eq
        have hg : cb2.numWires ≤ cb1.numWires + (W + f.length * (350 * (W + 1) ^ 3)) := by
          have := congrArg (fun r => r.1.1.numWires) h2_eq; rw [← this]; exact hacc ⟨k', hk'⟩ f.length le_rfl cb1 ext1
        split; rename_i cb3 wZero ext3 ltZero corZero h3_eq
        have h3 : cb3.numWires ≤ cb2.numWires + W := by
          have := congrArg (fun r => r.cb'.numWires) h3_eq; rw [← this]; exact mkConstVec_numWires_le ..
        (try extract_lets); split; rename_i cb4 wEq0 ext4 ltEq0 corEq0 h4_eq
        have h4 : cb4.numWires ≤ cb3.numWires + (9 * W + 1) := by
          have := congrArg (fun r => r.cb'.numWires) h4_eq; rw [← this]; exact mkEqVec_numWires_le ..
        (try extract_lets); split; rename_i cb5 wAll ext5 ltAll corAll h5_eq
        have h5 : cb5.numWires = cb4.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h5_eq; rw [← this]; exact mkAnd_numWires ..
        have hstep : W + f.length * (350 * (W + 1) ^ 3) + W + (9 * W + 1) + 1 ≤
            (f.length + 1) * (380 * (W + 1) ^ 3) := by
          have h1' : 11 * W + 2 ≤ 380 * (W + 1) ^ 3 := by
            have : 380 * (W + 1) ^ 3 = 380 * W ^ 3 + 1140 * W ^ 2 + 1140 * W + 380 := by ring
            omega
          have h2' : f.length * (350 * (W + 1) ^ 3) ≤ f.length * (380 * (W + 1) ^ 3) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3' : (f.length + 1) * (380 * (W + 1) ^ 3) =
              f.length * (380 * (W + 1) ^ 3) + 380 * (W + 1) ^ 3 := by ring
          omega
        have hring : k'.succ * ((f.length + 1) * (380 * (W + 1) ^ 3)) =
            k' * ((f.length + 1) * (380 * (W + 1) ^ 3)) + (f.length + 1) * (380 * (W + 1) ^ 3) := by
          rw [Nat.succ_eq_add_one]; ring
        dsimp only
        linarith only [hprev, hg, h3, h4, h5, hstep, hring]
  have hfin := hall f.length le_rfl
  try extract_lets
  split; rename_i cbF wF extF ltF corF h_eq
  have hfin' : cbF.numWires ≤ pt.cb'.numWires + (1 + f.length * ((f.length + 1) * (380 * (W + 1) ^ 3))) := by
    have := congrArg (fun r => r.1.1.numWires) h_eq; rw [← this]; exact hfin
  dsimp only
  have hbound : 1 + f.length * ((f.length + 1) * (380 * (W + 1) ^ 3)) ≤
      (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) := by
    have h1 : 1 ≤ (f.length + 1) ^ 2 * (20 * (W + 1) ^ 3) :=
      Nat.one_le_of_lt (by positivity)
    have h2 : f.length * (f.length + 1) ≤ (f.length + 1) ^ 2 := by
      have : (f.length + 1) ^ 2 = f.length * (f.length + 1) + (f.length + 1) := by ring
      omega
    have h3 : f.length * ((f.length + 1) * (380 * (W + 1) ^ 3)) ≤
        (f.length + 1) ^ 2 * (380 * (W + 1) ^ 3) := by
      have : f.length * ((f.length + 1) * (380 * (W + 1) ^ 3)) =
          (f.length * (f.length + 1)) * (380 * (W + 1) ^ 3) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ h2
    have h4 : (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) =
        (f.length + 1) ^ 2 * (380 * (W + 1) ^ 3) + (f.length + 1) ^ 2 * (20 * (W + 1) ^ 3) := by ring
    omega
  change cbF.numWires ≤ pt.cb'.numWires + (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3)
  linarith only [hfin', hbound]

lemma buildSignedRow_size_le (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X)) (f : SparsePoly X.n)
    (hf : f ∈ collectAllPolys X.formula)
    (pt : PolyTermsResult X hm (uniformBitWidth X) cb f)
    (wT : ℕ) (ltT : wT < pt.cb'.numWires) {sT : (Fin (witnessLen X) → Bool) → Bool}
    (corT : ∀ w, pt.cb'.eval w wT ltT = sT w) :
    (buildSignedRow X hm cb f hf pt wT ltT corT).1.1.numWires ≤
      pt.cb'.numWires + (f.length + 1) * (40 * (uniformBitWidth X + 1) ^ 2) ∧
    (buildSignedRow X hm cb f hf pt wT ltT corT).1.2.length ≤ f.length + 1 := by
  let W := uniformBitWidth X
  have hW4 : 4 ≤ W := uniformBitWidth_ge_four X
  have hb := poly_bounds_of_mem X f hf
  unfold buildSignedRow
  try extract_lets
  split
  · rename_i hlen
    split; rename_i cb1 w0 ext1 lt0 cor0 h1_eq
    have h1 : cb1.numWires ≤ pt.cb'.numWires + W := by
      have := congrArg (fun r => r.cb'.numWires) h1_eq; rw [← this]; exact mkConstVec_numWires_le ..
    split; rename_i cb2 wf ext2 ltf corf h2_eq
    have h2 : cb2.numWires = cb1.numWires + 1 := by
      have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkConst_numWires ..
    have hW1 : W + 1 ≤ 40 * (W + 1) ^ 2 := by
      have : 40 * (W + 1) ^ 2 = 40 * W ^ 2 + 80 * W + 40 := by ring
      omega
    dsimp only
    exact ⟨by change cb2.numWires ≤ pt.cb'.numWires + (f.length + 1) * (40 * (W + 1) ^ 2); rw [hlen]; linarith only [h1, h2, hW1], by simp [hlen]⟩
  · rename_i n hlen
    have hgo : ∀ (k : ℕ) (hk : k ≤ f.length),
        (buildSignedRow.go X hm cb f pt wT ltT corT hW4 hb n hlen k hk).1.1.numWires ≤
          pt.cb'.numWires + k * (40 * (W + 1) ^ 2) ∧
        (buildSignedRow.go X hm cb f pt wT ltT corT hW4 hb n hlen k hk).1.2.length = k := by
      intro k
      induction k with
      | zero =>
        intro hk
        change pt.cb'.numWires ≤ pt.cb'.numWires + 0 * _ ∧ [].length = 0; simp
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨hprevW, hprevL⟩
        delta buildSignedRow.go
        rcases nat_brecOn_succ_exists k (buildSignedRow.go._f X hm cb f pt wT ltT corT hW4 hb n hlen) with ⟨b, hb_eq, hb_fst⟩
        rw [hb_eq]
        have hb_fst' : ∀ hk', b.1 hk' = buildSignedRow.go X hm cb f pt wT ltT corT hW4 hb n hlen k hk' :=
          fun hk' => by delta buildSignedRow.go; exact congrFun hb_fst hk'
        constructor
        · conv_lhs => arg 1; arg 1; arg 1; whnf
          split; rename_i cb1 prevRows ext1 len1 lt1 cor1 h0_eq
          have hprevW' : cb1.numWires ≤ pt.cb'.numWires + k * (40 * (W + 1) ^ 2) := by
            have h0_eq' := (hb_fst' (by omega)).symm.trans h0_eq
            have := congrArg (fun r => r.1.1.numWires) h0_eq'; rw [← this]; exact hprevW
          (try extract_lets); split; rename_i cb2 wNeg ext2 ltNeg corNeg h2_eq
          have h2 : cb2.numWires ≤ cb1.numWires + 32 * (W + 1) ^ 2 := by
            have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkNegTwosVec_numWires_le ..
          (try extract_lets); split; rename_i cb3 wRow ext3 ltRow corRow h3_eq
          have h3 : cb3.numWires ≤ cb2.numWires + 7 * W := by
            have := congrArg (fun r => r.cb'.numWires) h3_eq; rw [← this]; exact mkMuxVec_numWires_le ..
          have hstep : 32 * (W + 1) ^ 2 + 7 * W ≤ 40 * (W + 1) ^ 2 := by
            have : (W + 1) ^ 2 = W ^ 2 + 2 * W + 1 := by ring
            omega
          have hring : (k + 1) * (40 * (W + 1) ^ 2) = k * (40 * (W + 1) ^ 2) + 40 * (W + 1) ^ 2 := by ring
          dsimp only
          linarith only [hprevW', h2, h3, hstep, hring]
        · conv_lhs => arg 1; arg 1; arg 1; whnf
          split; rename_i cb1 prevRows ext1 len1 lt1 cor1 h0_eq
          have hprevL' : prevRows.length = k := by
            have h0_eq' := (hb_fst' (by omega)).symm.trans h0_eq
            have := congrArg (fun r => r.1.2.length) h0_eq'; rw [← this]; exact hprevL
          (try extract_lets); split; rename_i cb2 wNeg ext2 ltNeg corNeg h2_eq
          (try extract_lets); split; rename_i cb3 wRow ext3 ltRow corRow h3_eq
          dsimp only
          simp [hprevL']
    split; rename_i cbF rowsF extF lenF ltF corF h_eq
    have hWL := hgo f.length le_rfl
    have hW : cbF.numWires ≤ pt.cb'.numWires + f.length * (40 * (W + 1) ^ 2) := by
      have := congrArg (fun r => r.1.1.numWires) h_eq; rw [← this]; exact hWL.1
    have hL : rowsF.length = f.length := by
      have := congrArg (fun r => r.1.2.length) h_eq; rw [← this]; exact hWL.2
    have hle : f.length * (40 * (W + 1) ^ 2) ≤ (f.length + 1) * (40 * (W + 1) ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    dsimp only
    exact ⟨by change cbF.numWires ≤ pt.cb'.numWires + (f.length + 1) * (40 * (W + 1) ^ 2); linarith only [hW, hle], by omega⟩

/-- Per-atom-squared gate factor for `buildFormula`. -/
private def formulaGateFactor (X : PLLETRInstance) : ℕ :=
  let W := uniformBitWidth X
  (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) + 450 * (W + 1) ^ 3 + 10

lemma sparsePoly_length_lt_size {n : ℕ} (f : SparsePoly n) : f.length < sparsePolySize f := by
  unfold sparsePolySize
  suffices f.length ≤ (f.map sparseMonomialSize).sum by omega
  induction f with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha : 1 ≤ sparseMonomialSize a := by unfold sparseMonomialSize; omega
    omega

private lemma pushGate_numWires {n : ℕ} (cb : CircuitBuilder n) (g : RawGate)
    (hwf : match g with | .const _ => True | .not s => s < cb.numWires | .and s₁ s₂ => s₁ < cb.numWires ∧ s₂ < cb.numWires) :
    (cb.pushGate g hwf).1.numWires = cb.numWires + 1 := by
  simp [CircuitBuilder.pushGate, CircuitBuilder.numWires]; omega

private lemma sq_add_one_le (a : ℕ) : a ^ 2 + 1 ≤ (1 + a) ^ 2 := by
  have : (1 + a) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  omega

private lemma sq_add_sq_add_one_le (a b : ℕ) : a ^ 2 + b ^ 2 + 1 ≤ (1 + a + b) ^ 2 := by
  have : (1 + a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a + 2 * b + 2 * a * b + 1 := by ring
  omega

lemma buildFormula_size_le (X : PLLETRInstance) (hm : 1 ≤ X.m)
    (cb : CircuitBuilder (witnessLen X))
    (φ : QFFormula X.n) (geOff : ℕ)
    (hge : geOff + (collectGeAtoms φ).length ≤ (collectGeAtoms X.formula).length)
    (hpol : ∀ f ∈ collectAllPolys φ, f ∈ collectAllPolys X.formula) :
    (buildFormula X hm cb φ geOff hge hpol).cb'.numWires ≤
      cb.numWires + (qfFormulaSize φ) ^ 2 * formulaGateFactor X ∧
    ((buildFormula X hm cb φ geOff hge hpol).rows.map List.length).sum ≤ qfFormulaSize φ := by
  let W := uniformBitWidth X
  have hK10 : 10 ≤ formulaGateFactor X := by dsimp only [formulaGateFactor]; omega
  induction φ generalizing cb geOff with
  | atom a =>
    cases a with
    | eqZero f =>
      have hf : f ∈ collectAllPolys X.formula := hpol f (by simp [collectAllPolys])
      have hlen : f.length + 1 ≤ 1 + sparsePolySize f := by
        have := sparsePoly_length_lt_size f; omega
      have hsq : (f.length + 1) ^ 2 ≤ (1 + sparsePolySize f) ^ 2 := Nat.pow_le_pow_left hlen 2
      have hlin : f.length ≤ (1 + sparsePolySize f) ^ 2 := by
        have : (1 + sparsePolySize f) ^ 2 = (1 + sparsePolySize f) * (1 + sparsePolySize f) := by ring
        have : 1 + sparsePolySize f ≤ (1 + sparsePolySize f) * (1 + sparsePolySize f) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      constructor
      · conv_lhs => arg 1; arg 1; whnf
        unfold qfFormulaSize
        have hpt := buildPolyTerms_numWires_le X hm W cb f
        split; rename_i cb1 wZ ext1 ltZ corZ h1_eq
        have hez : cb1.numWires ≤ (buildPolyTerms X hm W cb f).cb'.numWires + (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) := by
          have := congrArg (fun r => r.1.1.numWires) h1_eq; rw [← this]; exact buildExactZero_numWires_le X hm cb f hf _
        split; rename_i cb2 wTrue ext2 ltTrue corTrue h2_eq
        have h2 : cb2.numWires = cb1.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkConst_numWires ..
        dsimp only
        have h1' : f.length * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) ≤
            (1 + sparsePolySize f) ^ 2 * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) :=
          Nat.mul_le_mul_right _ hlin
        have h2' : (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) + 1 ≤
            (1 + sparsePolySize f) ^ 2 * (450 * (W + 1) ^ 3 + 10) := by
          have ha : (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) ≤
              (1 + sparsePolySize f) ^ 2 * (400 * (W + 1) ^ 3) :=
            Nat.mul_le_mul_right _ hsq
          have hpos : 1 ≤ (1 + sparsePolySize f) ^ 2 := Nat.one_le_of_lt (by positivity)
          have hb : (1 + sparsePolySize f) ^ 2 * (400 * (W + 1) ^ 3) + (1 + sparsePolySize f) ^ 2 * 10 ≤
              (1 + sparsePolySize f) ^ 2 * (450 * (W + 1) ^ 3 + 10) := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        have h3 : (1 + sparsePolySize f) ^ 2 * formulaGateFactor X =
            (1 + sparsePolySize f) ^ 2 * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) +
            (1 + sparsePolySize f) ^ 2 * (450 * (W + 1) ^ 3 + 10) := by
          dsimp only [W, formulaGateFactor]; ring
        linarith only [hpt, hez, h2, h1', h2', h3]
      · conv_lhs => arg 1; arg 2; arg 1; whnf
        split; split; simp
    | geZero f =>
      have hf : f ∈ collectAllPolys X.formula := hpol f (by simp [collectAllPolys])
      have hlen : f.length + 1 ≤ 1 + sparsePolySize f := by
        have := sparsePoly_length_lt_size f; omega
      have hsq : (f.length + 1) ^ 2 ≤ (1 + sparsePolySize f) ^ 2 := Nat.pow_le_pow_left hlen 2
      have hlin : f.length + 1 ≤ (1 + sparsePolySize f) ^ 2 := by
        have : (1 + sparsePolySize f) ^ 2 = (1 + sparsePolySize f) * (1 + sparsePolySize f) := by ring
        have : 1 + sparsePolySize f ≤ (1 + sparsePolySize f) * (1 + sparsePolySize f) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      constructor
      · conv_lhs => arg 1; arg 1; whnf
        unfold qfFormulaSize
        have hpt := buildPolyTerms_numWires_le X hm W cb f
        split; rename_i cb1 wZ ext1 ltZ corZ h1_eq
        have hez : cb1.numWires ≤ (buildPolyTerms X hm W cb f).cb'.numWires + (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) := by
          have := congrArg (fun r => r.1.1.numWires) h1_eq; rw [← this]; exact buildExactZero_numWires_le X hm cb f hf _
        split; rename_i cb2 wT ext2 ltT corT h2_eq
        have h2 : cb2.numWires = cb1.numWires := by
          have := congrArg (fun r => r.cb'.numWires) h2_eq; rw [← this]; exact mkInput_numWires ..
        split; rename_i cb3 wNotT ext3 ltNotT corNotT h3_eq
        have h3 : cb3.numWires = cb2.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h3_eq; rw [← this]; exact mkNot_numWires ..
        split; rename_i cb4 wBad ext4 ltBad corBad h4_eq
        have h4 : cb4.numWires = cb3.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h4_eq; rw [← this]; exact mkAnd_numWires ..
        split; rename_i cb5 wExcl ext5 ltExcl corExcl h5_eq
        have h5 : cb5.numWires = cb4.numWires + 1 := by
          have := congrArg (fun r => r.cb'.numWires) h5_eq; rw [← this]; exact mkNot_numWires ..
        extract_lets; split; rename_i cb6 row6 ext6 len6 lt6 cor6 hsr_eq
        have hsrW : cb6.numWires ≤ cb5.numWires + (f.length + 1) * (40 * (W + 1) ^ 2) := by
          have := congrArg (fun r => r.1.1.numWires) hsr_eq; rw [← this]; exact (buildSignedRow_size_le ..).1
        dsimp only
        have h1' : f.length * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) ≤
            (1 + sparsePolySize f) ^ 2 * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2' : (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) + 3 + (f.length + 1) * (40 * (W + 1) ^ 2) ≤
            (1 + sparsePolySize f) ^ 2 * (450 * (W + 1) ^ 3 + 10) := by
          have ha : (f.length + 1) ^ 2 * (400 * (W + 1) ^ 3) ≤
              (1 + sparsePolySize f) ^ 2 * (400 * (W + 1) ^ 3) :=
            Nat.mul_le_mul_right _ hsq
          have hb : (f.length + 1) * (40 * (W + 1) ^ 2) ≤
              (1 + sparsePolySize f) ^ 2 * (40 * (W + 1) ^ 3) := by
            have hc : 40 * (W + 1) ^ 2 ≤ 40 * (W + 1) ^ 3 :=
              Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right (by omega) (by omega))
            exact Nat.mul_le_mul hlin hc
          have hpos : 1 ≤ (1 + sparsePolySize f) ^ 2 := Nat.one_le_of_lt (by positivity)
          have hd : (1 + sparsePolySize f) ^ 2 * (400 * (W + 1) ^ 3) +
              (1 + sparsePolySize f) ^ 2 * (40 * (W + 1) ^ 3) + (1 + sparsePolySize f) ^ 2 * 10 ≤
              (1 + sparsePolySize f) ^ 2 * (450 * (W + 1) ^ 3 + 10) := by
            have : (1 + sparsePolySize f) ^ 2 * (400 * (W + 1) ^ 3) +
                (1 + sparsePolySize f) ^ 2 * (40 * (W + 1) ^ 3) + (1 + sparsePolySize f) ^ 2 * 10 =
                (1 + sparsePolySize f) ^ 2 * (440 * (W + 1) ^ 3 + 10) := by ring
            rw [this]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        have h3' : (1 + sparsePolySize f) ^ 2 * formulaGateFactor X =
            (1 + sparsePolySize f) ^ 2 * ((X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2)) +
            (1 + sparsePolySize f) ^ 2 * (450 * (W + 1) ^ 3 + 10) := by
          dsimp only [W, formulaGateFactor]; ring
        linarith only [hpt, hez, h2, h3, h4, h5, hsrW, h1', h2', h3']
      · conv_lhs => arg 1; arg 2; arg 1; whnf
        unfold qfFormulaSize
        split; split; split
        split; split
        extract_lets; split; rename_i cb6 row6 ext6 len6 lt6 cor6 hsr_eq
        have hsrL : row6.length ≤ f.length + 1 := by
          have := congrArg (fun r => r.1.2.length) hsr_eq; rw [← this]; exact (buildSignedRow_size_le ..).2
        dsimp only
        rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
  | const b =>
    constructor
    · conv_lhs => arg 1; arg 1; whnf
      unfold qfFormulaSize
      dsimp only
      simp only [pushGate_numWires]
      omega
    · conv_lhs => arg 1; arg 2; arg 1; whnf
      dsimp only; simp
  | not ψ ih =>
    rcases ih cb geOff hge hpol with ⟨hW, hR⟩
    constructor
    · conv_lhs => arg 1; arg 1; whnf
      unfold qfFormulaSize
      dsimp only
      rw [pushGate_numWires]
      have hsq : (qfFormulaSize ψ) ^ 2 + 1 ≤ (1 + qfFormulaSize ψ) ^ 2 := sq_add_one_le _
      have hmul : ((qfFormulaSize ψ) ^ 2 + 1) * formulaGateFactor X ≤ (1 + qfFormulaSize ψ) ^ 2 * formulaGateFactor X :=
        Nat.mul_le_mul_right (formulaGateFactor X) hsq
      have hring : ((qfFormulaSize ψ) ^ 2 + 1) * formulaGateFactor X = (qfFormulaSize ψ) ^ 2 * formulaGateFactor X + formulaGateFactor X := by ring
      linarith only [hW, hmul, hring, hK10]
    · conv_lhs => arg 1; arg 2; arg 1; whnf
      unfold qfFormulaSize
      dsimp only; omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have hge1 : geOff + (collectGeAtoms ψ₁).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hge2 : geOff + (collectGeAtoms ψ₁).length + (collectGeAtoms ψ₂).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hpol1 : ∀ f ∈ collectAllPolys ψ₁, f ∈ collectAllPolys X.formula :=
      fun f hf => hpol f (by simp [collectAllPolys, hf])
    have hpol2 : ∀ f ∈ collectAllPolys ψ₂, f ∈ collectAllPolys X.formula :=
      fun f hf => hpol f (by simp [collectAllPolys, hf])
    rcases ih₁ cb geOff hge1 hpol1 with ⟨hW1, hR1⟩
    rcases ih₂ (buildFormula X hm cb ψ₁ geOff hge1 hpol1).cb' (geOff + (collectGeAtoms ψ₁).length) hge2 hpol2 with ⟨hW2, hR2⟩
    constructor
    · conv_lhs => arg 1; arg 1; whnf
      unfold qfFormulaSize
      dsimp only
      simp only [pushGate_numWires]
      have hsq : (qfFormulaSize ψ₁) ^ 2 + (qfFormulaSize ψ₂) ^ 2 + 1 ≤
          (1 + qfFormulaSize ψ₁ + qfFormulaSize ψ₂) ^ 2 := sq_add_sq_add_one_le _ _
      have hmul : ((qfFormulaSize ψ₁) ^ 2 + (qfFormulaSize ψ₂) ^ 2 + 1) * formulaGateFactor X ≤
          (1 + qfFormulaSize ψ₁ + qfFormulaSize ψ₂) ^ 2 * formulaGateFactor X :=
        Nat.mul_le_mul_right (formulaGateFactor X) hsq
      have hring : ((qfFormulaSize ψ₁) ^ 2 + (qfFormulaSize ψ₂) ^ 2 + 1) * formulaGateFactor X =
          (qfFormulaSize ψ₁) ^ 2 * formulaGateFactor X + (qfFormulaSize ψ₂) ^ 2 * formulaGateFactor X + formulaGateFactor X := by ring
      linarith only [hW1, hW2, hmul, hring, hK10]
    · conv_lhs => arg 1; arg 2; arg 1; whnf
      unfold qfFormulaSize
      dsimp only
      rw [List.map_append, List.sum_append]
      omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have hge1 : geOff + (collectGeAtoms ψ₁).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hge2 : geOff + (collectGeAtoms ψ₁).length + (collectGeAtoms ψ₂).length ≤ (collectGeAtoms X.formula).length := by
      simp [collectGeAtoms] at hge; omega
    have hpol1 : ∀ f ∈ collectAllPolys ψ₁, f ∈ collectAllPolys X.formula :=
      fun f hf => hpol f (by simp [collectAllPolys, hf])
    have hpol2 : ∀ f ∈ collectAllPolys ψ₂, f ∈ collectAllPolys X.formula :=
      fun f hf => hpol f (by simp [collectAllPolys, hf])
    rcases ih₁ cb geOff hge1 hpol1 with ⟨hW1, hR1⟩
    rcases ih₂ (buildFormula X hm cb ψ₁ geOff hge1 hpol1).cb' (geOff + (collectGeAtoms ψ₁).length) hge2 hpol2 with ⟨hW2, hR2⟩
    constructor
    · conv_lhs => arg 1; arg 1; whnf
      unfold qfFormulaSize
      dsimp only
      simp only [pushGate_numWires, mkNot_numWires, mkAnd_numWires]
      have hsq : (qfFormulaSize ψ₁) ^ 2 + (qfFormulaSize ψ₂) ^ 2 + 1 ≤
          (1 + qfFormulaSize ψ₁ + qfFormulaSize ψ₂) ^ 2 := sq_add_sq_add_one_le _ _
      have hmul : ((qfFormulaSize ψ₁) ^ 2 + (qfFormulaSize ψ₂) ^ 2 + 1) * formulaGateFactor X ≤
          (1 + qfFormulaSize ψ₁ + qfFormulaSize ψ₂) ^ 2 * formulaGateFactor X :=
        Nat.mul_le_mul_right (formulaGateFactor X) hsq
      have hring : ((qfFormulaSize ψ₁) ^ 2 + (qfFormulaSize ψ₂) ^ 2 + 1) * formulaGateFactor X =
          (qfFormulaSize ψ₁) ^ 2 * formulaGateFactor X + (qfFormulaSize ψ₂) ^ 2 * formulaGateFactor X + formulaGateFactor X := by ring
      linarith only [hW1, hW2, hmul, hring, hK10]
    · conv_lhs => arg 1; arg 2; arg 1; whnf
      unfold qfFormulaSize
      dsimp only
      rw [List.map_append, List.sum_append]
      omega

lemma collectGeAtoms_length_le_qfFormulaSize {n : ℕ} (φ : QFFormula n) :
    (collectGeAtoms φ).length ≤ qfFormulaSize φ := by
  induction φ with
  | atom a => cases a <;> simp [collectGeAtoms, qfFormulaSize]
  | const _ => simp [collectGeAtoms, qfFormulaSize]
  | not ψ ih => simp [collectGeAtoms, qfFormulaSize]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [collectGeAtoms, qfFormulaSize]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [collectGeAtoms, qfFormulaSize]; omega

lemma sparsePolySize_le_of_mem_collectAllPolys {n : ℕ} (φ : QFFormula n) (f : SparsePoly n)
    (hf : f ∈ collectAllPolys φ) : sparsePolySize f ≤ qfFormulaSize φ := by
  induction φ with
  | atom a =>
    cases a <;> simp [collectAllPolys] at hf <;> subst hf <;> simp [qfFormulaSize]
  | const _ => simp [collectAllPolys] at hf
  | not ψ ih =>
    simp only [collectAllPolys] at hf
    have := ih hf; simp [qfFormulaSize]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [collectAllPolys, List.mem_append] at hf
    simp only [qfFormulaSize]
    rcases hf with h1 | h2
    · have := ih₁ h1; omega
    · have := ih₂ h2; omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [collectAllPolys, List.mem_append] at hf
    simp only [qfFormulaSize]
    rcases hf with h1 | h2
    · have := ih₁ h1; omega
    · have := ih₂ h2; omega

lemma polyMaxDeg_le_sparsePolySize {n : ℕ} (f : SparsePoly n) :
    polyMaxDeg f ≤ sparsePolySize f := by
  unfold polyMaxDeg sparsePolySize
  suffices f.foldr (fun mon acc => max (∑ i : Fin n, mon.exps i) acc) 0 ≤
      (f.map sparseMonomialSize).sum by omega
  induction f with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have ha : ∑ i : Fin n, a.exps i ≤ sparseMonomialSize a := by unfold sparseMonomialSize; omega
    omega

lemma polyMaxCoeff_lt_two_pow {n : ℕ} (f : SparsePoly n) :
    polyMaxCoeff f < 2 ^ sparsePolySize f := by
  unfold polyMaxCoeff
  suffices ∀ l : List (SparseMonomial n),
      l.foldr (fun mon acc => max mon.coeff.natAbs acc) 0 < 2 ^ (1 + (l.map sparseMonomialSize).sum) from
    this f
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have ha : a.coeff.natAbs < 2 ^ (1 + (sparseMonomialSize a + (t.map sparseMonomialSize).sum)) := by
      have h1 : a.coeff.natAbs < 2 ^ natBitLen a.coeff.natAbs := lt_two_pow_natBitLen a.coeff.natAbs
      have h2 : natBitLen a.coeff.natAbs ≤ 1 + (sparseMonomialSize a + (t.map sparseMonomialSize).sum) := by
        unfold sparseMonomialSize intBitLen; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have ht : t.foldr (fun mon acc => max mon.coeff.natAbs acc) 0 <
        2 ^ (1 + (sparseMonomialSize a + (t.map sparseMonomialSize).sum)) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact max_lt ha ht

lemma maxNormSqProd_le_two_pow (X : PLLETRInstance) :
    maxNormSqProd X ≤ 2 ^ (2 * ∑ e : Fin X.m, intVec2BitLen (X.pairs e)) := by
  unfold maxNormSqProd
  have h1 : ∀ (s : Finset (Fin X.m)),
      ∏ e ∈ s, (X.pairs e).normSq ≤ 2 ^ (2 * ∑ e ∈ s, intVec2BitLen (X.pairs e)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_add, pow_add]
      exact Nat.mul_le_mul (le_of_lt (intVec2_normSq_lt_pow (X.pairs a))) ih
  exact h1 Finset.univ

lemma uniformBitWidth_le (X : PLLETRInstance) :
    uniformBitWidth X ≤ 10 * (Sized.bitSize X + 1) ^ 2 := by
  set N := Sized.bitSize X
  have hsum_le : ∑ e : Fin X.m, intVec2BitLen (X.pairs e) ≤ N := by
    dsimp only [N, Sized.bitSize]; omega
  have hform_le : qfFormulaSize X.formula ≤ N := by
    dsimp only [N, Sized.bitSize]; omega
  have hmaxD : maxNormSqProd X + 1 ≤ 2 ^ (2 * N + 1) := by
    have h1 := maxNormSqProd_le_two_pow X
    have h2 : 2 ^ (2 * ∑ e : Fin X.m, intVec2BitLen (X.pairs e)) ≤ 2 ^ (2 * N) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 * N + 1) = 2 * 2 ^ (2 * N) := by rw [pow_succ]; ring
    have h4 : 1 ≤ 2 ^ (2 * N) := Nat.one_le_two_pow
    omega
  have hpolyC : ∀ f ∈ collectAllPolys X.formula,
      polyCoeffBound X f ≤ 2 ^ (N + (2 * N + 1) * (N + 1)) := by
    intro f hf
    have hfs : sparsePolySize f ≤ N := le_trans (sparsePolySize_le_of_mem_collectAllPolys X.formula f hf) hform_le
    have hc : polyMaxCoeff f + 1 ≤ 2 ^ N := by
      have h1 := polyMaxCoeff_lt_two_pow f
      have h2 : 2 ^ sparsePolySize f ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hfs
      omega
    have hd : polyMaxDeg f + 1 ≤ N + 1 := by
      have := polyMaxDeg_le_sparsePolySize f; omega
    unfold polyCoeffBound
    calc (polyMaxCoeff f + 1) * (maxNormSqProd X + 1) ^ (polyMaxDeg f + 1)
        ≤ 2 ^ N * (2 ^ (2 * N + 1)) ^ (N + 1) := by
          apply Nat.mul_le_mul hc
          calc (maxNormSqProd X + 1) ^ (polyMaxDeg f + 1)
              ≤ (2 ^ (2 * N + 1)) ^ (polyMaxDeg f + 1) := Nat.pow_le_pow_left hmaxD _
            _ ≤ (2 ^ (2 * N + 1)) ^ (N + 1) := Nat.pow_le_pow_right (by positivity) hd
      _ = 2 ^ (N + (2 * N + 1) * (N + 1)) := by rw [← pow_mul, ← pow_add]
  have hmaxC : (collectAllPolys X.formula).foldr (fun f acc => max (polyCoeffBound X f) acc) 1 ≤
      2 ^ (N + (2 * N + 1) * (N + 1)) := by
    suffices ∀ l : List (SparsePoly X.n), (∀ f ∈ l, polyCoeffBound X f ≤ 2 ^ (N + (2 * N + 1) * (N + 1))) →
        l.foldr (fun f acc => max (polyCoeffBound X f) acc) 1 ≤ 2 ^ (N + (2 * N + 1) * (N + 1)) from
      this (collectAllPolys X.formula) hpolyC
    intro l hl
    induction l with
    | nil => simp; exact Nat.one_le_two_pow
    | cons a t ih =>
      simp only [List.foldr_cons]
      exact max_le (hl a (List.mem_cons_self ..)) (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))
  have hmaxLen : (collectAllPolys X.formula).foldr (fun f acc => max f.length acc) 1 ≤ 2 ^ N := by
    suffices ∀ l : List (SparsePoly X.n), (∀ f ∈ l, f.length ≤ N) →
        l.foldr (fun f acc => max f.length acc) 1 ≤ 2 ^ N from
      this (collectAllPolys X.formula) fun f hf => by
        have h1 := sparsePoly_length_lt_size f
        have h2 := sparsePolySize_le_of_mem_collectAllPolys X.formula f hf
        omega
    intro l hl
    induction l with
    | nil => simp; exact Nat.one_le_two_pow
    | cons a t ih =>
      simp only [List.foldr_cons]
      have ha : a.length ≤ 2 ^ N := le_trans (hl a (List.mem_cons_self ..)) (le_of_lt Nat.lt_two_pow_self)
      exact max_le ha (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))
  unfold uniformBitWidth
  set B := (collectAllPolys X.formula).foldr (fun f acc => max f.length acc) 1 *
      (collectAllPolys X.formula).foldr (fun f acc => max (polyCoeffBound X f) acc) 1 *
      (maxNormSqProd X + 1) + (maxNormSqProd X + 1) * (maxNormSqProd X + 1) + 4
  have hB_lt : B < 2 ^ (6 * (N + 1) ^ 2) := by
    have h1 : (collectAllPolys X.formula).foldr (fun f acc => max f.length acc) 1 *
        (collectAllPolys X.formula).foldr (fun f acc => max (polyCoeffBound X f) acc) 1 *
        (maxNormSqProd X + 1) ≤ 2 ^ (4 * N + 1 + (2 * N + 1) * (N + 1)) := by
      calc _ ≤ 2 ^ N * 2 ^ (N + (2 * N + 1) * (N + 1)) * 2 ^ (2 * N + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hmaxLen hmaxC) hmaxD
        _ = 2 ^ (4 * N + 1 + (2 * N + 1) * (N + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have h2 : (maxNormSqProd X + 1) * (maxNormSqProd X + 1) ≤ 2 ^ (4 * N + 2) := by
      calc _ ≤ 2 ^ (2 * N + 1) * 2 ^ (2 * N + 1) := Nat.mul_le_mul hmaxD hmaxD
        _ = 2 ^ (4 * N + 2) := by rw [← pow_add]; congr 1; ring
    have h6eq : 6 * (N + 1) ^ 2 = 6 * N ^ 2 + 12 * N + 6 := by ring
    have h2eq : (2 * N + 1) * (N + 1) = 2 * N ^ 2 + 3 * N + 1 := by ring
    have he1 : 4 * N + 1 + (2 * N + 1) * (N + 1) ≤ 6 * (N + 1) ^ 2 - 2 := by omega
    have he2 : 4 * N + 2 ≤ 6 * (N + 1) ^ 2 - 2 := by omega
    have hpow1 : 2 ^ (4 * N + 1 + (2 * N + 1) * (N + 1)) ≤ 2 ^ (6 * (N + 1) ^ 2 - 2) :=
      Nat.pow_le_pow_right (by norm_num) he1
    have hpow2 : 2 ^ (4 * N + 2) ≤ 2 ^ (6 * (N + 1) ^ 2 - 2) :=
      Nat.pow_le_pow_right (by norm_num) he2
    have hpow4 : 4 < 2 * 2 ^ (6 * (N + 1) ^ 2 - 2) := by
      have : 2 ≤ 6 * (N + 1) ^ 2 - 2 := by omega
      have : 2 ^ 2 ≤ 2 ^ (6 * (N + 1) ^ 2 - 2) := Nat.pow_le_pow_right (by norm_num) this
      omega
    have hpow_eq : 2 ^ (6 * (N + 1) ^ 2) = 4 * 2 ^ (6 * (N + 1) ^ 2 - 2) := by
      have hge : 2 ≤ 6 * (N + 1) ^ 2 := by omega
      obtain ⟨k, hk⟩ : ∃ k, 6 * (N + 1) ^ 2 = k + 2 := ⟨6 * (N + 1) ^ 2 - 2, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_add]; ring
    omega
  have hlog : Nat.log 2 B < 6 * (N + 1) ^ 2 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hB_lt
  nlinarith

lemma trivialWeakRowSystem_bitSize (b : Bool) :
    Sized.bitSize (trivialWeakRowSystem b) ≤ 20 := by
  unfold trivialWeakRowSystem Sized.bitSize instSizedWeakRowSystem instSizedBoolCircuit
  simp [intVec2BitLen, intBitLen, natBitLen, CircuitBuilder.mkConst, CircuitBuilder.pushGate, CircuitBuilder.empty]

theorem toWeakRowSystem_size_bound :
    ∃ C d : ℕ, ∀ X : PLLETRInstance,
      Sized.bitSize (toWeakRowSystem X) ≤ C * (Sized.bitSize X + 1) ^ d := by
  refine ⟨10 ^ 8, 8, fun X => ?_⟩
  set N := Sized.bitSize X
  unfold toWeakRowSystem
  split_ifs with h0 hm
  · have ht := trivialWeakRowSystem_bitSize (evalZeroVarFormula (h0 ▸ X.formula))
    have hp : 1 ≤ (N + 1) ^ 8 := Nat.one_le_pow 8 _ (Nat.succ_pos N)
    nlinarith
  · -- Main case `1 ≤ X.m`
    unfold toWeakRowSystemMain toWeakRowSystemMainSpec
    let W := uniformBitWidth X
    have hN_m : X.m ≤ N := by dsimp only [N, Sized.bitSize]; omega
    have hN_n : X.n ≤ N := by dsimp only [N, Sized.bitSize]; omega
    have hN_pairs : ∑ e : Fin X.m, intVec2BitLen (X.pairs e) ≤ N := by dsimp only [N, Sized.bitSize]; omega
    have hN_form : qfFormulaSize X.formula ≤ N := by dsimp only [N, Sized.bitSize]; omega
    have hW_le : W ≤ 10 * (N + 1) ^ 2 := uniformBitWidth_le X
    have hW1_le : W + 1 ≤ 11 * (N + 1) ^ 2 := by
      have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos N)
      omega
    have hge_le : (collectGeAtoms X.formula).length ≤ N :=
      le_trans (collectGeAtoms_length_le_qfFormulaSize X.formula) hN_form
    have hwlen : witnessLen X ≤ 3 * (N + 1) ^ 2 := by
      unfold witnessLen
      have hnm : X.n * X.m ≤ (N + 1) ^ 2 := by
        have := Nat.mul_le_mul (by omega : X.n ≤ N + 1) (by omega : X.m ≤ N + 1)
        have hring : (N + 1) * (N + 1) = (N + 1) ^ 2 := by ring
        omega
      have hN2 : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) (N + 1)
      omega
    have hK_poly : formulaGateFactor X ≤ 10 ^ 6 * (N + 1) ^ 6 := by
      unfold formulaGateFactor
      have hW1_2 : (W + 1) ^ 2 ≤ 121 * (N + 1) ^ 4 := by
        calc (W + 1) ^ 2 ≤ (11 * (N + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hW1_le 2
          _ = 121 * (N + 1) ^ 4 := by ring
      have hW1_3 : (W + 1) ^ 3 ≤ 1331 * (N + 1) ^ 6 := by
        calc (W + 1) ^ 3 ≤ (11 * (N + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hW1_le 3
          _ = 1331 * (N + 1) ^ 6 := by ring
      have hnm : (X.n + 1) * (X.m + 1) ≤ (N + 1) ^ 2 := by
        have := Nat.mul_le_mul (by omega : X.n + 1 ≤ N + 1) (by omega : X.m + 1 ≤ N + 1)
        have hring : (N + 1) * (N + 1) = (N + 1) ^ 2 := by ring
        omega
      have hp1 : (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) ≤ (N + 1) ^ 2 * (150 * (121 * (N + 1) ^ 4)) :=
        Nat.mul_le_mul hnm (Nat.mul_le_mul_left 150 hW1_2)
      have hp2 : (N + 1) ^ 2 * (150 * (121 * (N + 1) ^ 4)) = 18150 * (N + 1) ^ 6 := by ring
      have hpow6 : 1 ≤ (N + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos N)
      change (X.n + 1) * (X.m + 1) * (150 * (W + 1) ^ 2) + 450 * (W + 1) ^ 3 + 10 ≤ 10 ^ 6 * (N + 1) ^ 6
      omega
    extract_lets
    split; rename_i cb1 wSel ext1 ltSel corSel hVS_eq
    have hVS_le : cb1.numWires ≤ witnessLen X + 1 + X.n * (3 * X.m ^ 2 + 6 * X.m + 4) := by
      have h : cb1.numWires ≤ (CircuitBuilder.empty (witnessLen X)).numWires + (1 + X.n * (3 * X.m ^ 2 + 6 * X.m + 4)) := by
        have := congrArg (fun r => r.cb'.numWires) hVS_eq; rw [← this]; exact buildValidSel_numWires_le X _
      have hcb0 : (CircuitBuilder.empty (witnessLen X)).numWires = witnessLen X := by
        simp [CircuitBuilder.empty, CircuitBuilder.numWires]
      omega
    have hVS_poly : cb1.numWires ≤ 20 * (N + 1) ^ 3 := by
      have h1 : X.m ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hN2 : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) (N + 1)
      have h2 : 3 * X.m ^ 2 + 6 * X.m + 4 ≤ 13 * (N + 1) ^ 2 := by omega
      have h3 : X.n * (3 * X.m ^ 2 + 6 * X.m + 4) ≤ (N + 1) * (13 * (N + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) h2
      have hring : (N + 1) * (13 * (N + 1) ^ 2) = 13 * (N + 1) ^ 3 := by ring
      have h23 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      omega
    split; rename_i cb2 wFormVal wExcl rows ext2 ltFormVal ltExcl rowsLt rowsNonempty rowsLen valCor exclCor rowsCor hF_eq
    have hF_W : cb2.numWires ≤ cb1.numWires + (qfFormulaSize X.formula) ^ 2 * formulaGateFactor X := by
      have := congrArg (fun r => r.cb'.numWires) hF_eq; rw [← this]; exact (buildFormula_size_le X hm cb1 X.formula 0 (by omega) (fun _ h => h)).1
    have hF_R : (rows.map List.length).sum ≤ qfFormulaSize X.formula := by
      have := congrArg (fun r => (r.rows.map List.length).sum) hF_eq; rw [← this]; exact (buildFormula_size_le X hm cb1 X.formula 0 (by omega) (fun _ h => h)).2
    have hF_poly : cb2.numWires ≤ 2 * 10 ^ 6 * (N + 1) ^ 8 := by
      have hq2 : (qfFormulaSize X.formula) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hprod : (qfFormulaSize X.formula) ^ 2 * formulaGateFactor X ≤ (N + 1) ^ 2 * (10 ^ 6 * (N + 1) ^ 6) :=
        Nat.mul_le_mul hq2 hK_poly
      have hring : (N + 1) ^ 2 * (10 ^ 6 * (N + 1) ^ 6) = 10 ^ 6 * (N + 1) ^ 8 := by ring
      have hpow38 : (N + 1) ^ 3 ≤ (N + 1) ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      omega
    have hrow_sum : (rows.map List.length).sum ≤ N := le_trans hF_R hN_form
    split; rename_i cb3 wAnd1 ext3 ltAnd1 corAnd1 hA1_eq
    have hA1 : cb3.numWires = cb2.numWires + 1 := by
      have := congrArg (fun r => r.cb'.numWires) hA1_eq; rw [← this]; exact mkAnd_numWires ..
    split; rename_i cb4 wAcc ext4 ltAcc corAcc hA2_eq
    have hA2 : cb4.numWires = cb3.numWires + 1 := by
      have := congrArg (fun r => r.cb'.numWires) hA2_eq; rw [← this]; exact mkAnd_numWires ..
    split; rename_i cb5 wZeroVec ext5 ltZeroVec corZeroVec hZ_eq
    have hZ : cb5.numWires ≤ cb4.numWires + W := by
      have := congrArg (fun r => r.cb'.numWires) hZ_eq; rw [← this]; exact mkConstVec_numWires_le ..
    split; rename_i cb6 wFalse ext6 ltFalse corFalse hFalse_eq
    have hFalse : cb6.numWires = cb5.numWires + 1 := by
      have := congrArg (fun r => r.cb'.numWires) hFalse_eq; rw [← this]; exact mkConst_numWires ..
    have hgates : cb6.gates.size ≤ 3 * 10 ^ 6 * (N + 1) ^ 8 := by
      have hpow28 : (N + 1) ^ 2 ≤ (N + 1) ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      have hpow08 : 1 ≤ (N + 1) ^ 8 := Nat.one_le_pow 8 _ (Nat.succ_pos N)
      have h6 : cb6.numWires ≤ 3 * 10 ^ 6 * (N + 1) ^ 8 := by omega
      unfold CircuitBuilder.numWires at h6
      omega
    extract_lets
    split_ifs with hk
    · -- Branch `1 ≤ rows.length`
      change 1 + X.m + rows.length + W + (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) +
        (1 + witnessLen X + cb6.gates.size) +
        (∑ j : Fin rows.length, _ * (W + X.m + 1)) ≤ 10 ^ 8 * (N + 1) ^ 8
      conv_lhs => arg 2; arg 2; ext j; arg 1; simp +zetaDelta only []; tactic => erw [List.length_map, List.length_attach]
      have hrows_len : rows.length ≤ N := by rw [rowsLen]; exact hge_le
      have hsum_rows : (∑ j : Fin rows.length, (rows[j.1]'j.2).length * (W + X.m + 1)) ≤
          N * (W + X.m + 1) := by
        rw [← Finset.sum_mul]
        have hfin_sum : (∑ j : Fin rows.length, (rows[j.1]'j.2).length) =
            (rows.map List.length).sum := by
          rw [Fin.sum_univ_def]
          congr 1
          apply List.ext_getElem <;> simp
        rw [hfin_sum]
        exact Nat.mul_le_mul_right _ hrow_sum
      have hN1_pow : N ≤ (N + 1) ^ 8 := le_trans (Nat.le_succ N) (Nat.le_self_pow (by norm_num) (N + 1))
      have hpow28 : (N + 1) ^ 2 ≤ (N + 1) ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      have hpow38 : (N + 1) ^ 3 ≤ (N + 1) ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      have hNWM : N * (W + X.m + 1) ≤ 12 * (N + 1) ^ 3 := by
        have : N * (W + X.m + 1) ≤ (N + 1) * (12 * (N + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (by
            have : X.m + 1 ≤ (N + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (N + 1))
            omega)
        have hring : (N + 1) * (12 * (N + 1) ^ 2) = 12 * (N + 1) ^ 3 := by ring
        omega
      have h1_8 : 1 ≤ (N + 1) ^ 8 := Nat.one_le_pow 8 _ (Nat.succ_pos N)
      omega
    · -- Branch `rows.length = 0`
      change 1 + X.m + 1 + W + (∑ e : Fin X.m, intVec2BitLen (X.pairs e)) +
        (1 + witnessLen X + cb6.gates.size) +
        (∑ _ : Fin 1, 1 * (W + X.m + 1)) ≤ 10 ^ 8 * (N + 1) ^ 8
      have hN1_pow : N ≤ (N + 1) ^ 8 := le_trans (Nat.le_succ N) (Nat.le_self_pow (by norm_num) (N + 1))
      have hpow28 : (N + 1) ^ 2 ≤ (N + 1) ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
      have h1_8 : 1 ≤ (N + 1) ^ 8 := Nat.one_le_pow 8 _ (Nat.succ_pos N)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
      omega
  · have ht := trivialWeakRowSystem_bitSize false
    have hp : 1 ≤ (N + 1) ^ 8 := Nat.one_le_pow 8 _ (Nat.succ_pos N)
    nlinarith

def plletr_to_weakRow_poly : PolyManyOne PLLETR.Accepted WeakRowSystem.Accepted where
  map := toWeakRowSystem
  correct := fun X => (normalForm_accepted_iff X).symm
  sizeBound := toWeakRowSystem_size_bound

end NormalFormSize

/-! ## Section 4: `compileWeakRowSystem` Polynomial Bit-Size Bound (Lemma 4.8) -/

section PairedWordSize

lemma rowSched_length_le (S : WeakRowSystem) (j : Fin S.k) :
    (rowSched S j).length ≤ 2 * (S.rowTerms j).length + 1 := by
  unfold rowSched
  split_ifs <;> simp <;> omega

lemma countTerms_rowSched_le (S : WeakRowSystem) (j : Fin S.k) :
    countTerms (rowSched S j) ≤ 2 * (S.rowTerms j).length := by
  unfold rowSched
  have hmap : ∀ (l : List (RowTermSpec S.circuit.numWires S.m S.coeffWidth)) (neg : Bool),
      countTerms (l.map fun spec => SchedItem.term spec neg) = l.length := by
    intro l neg
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [countTerms, ih]; omega
  split_ifs
  · rw [countTerms_append, countTerms_append, hmap, hmap]; simp [countTerms]; omega
  · rw [hmap]; omega

lemma fullSched_bounds (S : WeakRowSystem) :
    (fullSched S).length ≤ 3 * Sized.bitSize S ∧
    countTerms (fullSched S) ≤ 2 * Sized.bitSize S := by
  set N := Sized.bitSize S
  have hk : S.k ≤ N := by dsimp only [N, Sized.bitSize]; omega
  have hsum_rows : (∑ j : Fin S.k, (S.rowTerms j).length) ≤ N := by
    have h1 : ∑ j : Fin S.k, (S.rowTerms j).length ≤
        ∑ j : Fin S.k, (S.rowTerms j).length * (S.coeffWidth + S.m + 1) := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [N, Sized.bitSize]
    omega
  unfold fullSched
  constructor
  · rw [List.length_flatMap]
    have h1 : ((List.finRange S.k).map (fun x => (rowSched S x).length)).sum =
        ∑ j : Fin S.k, (rowSched S j).length := by
      rw [Fin.sum_univ_def]
    rw [h1]
    calc ∑ j : Fin S.k, (rowSched S j).length
        ≤ ∑ j : Fin S.k, (2 * (S.rowTerms j).length + 1) :=
          Finset.sum_le_sum fun j _ => rowSched_length_le S j
      _ = 2 * (∑ j : Fin S.k, (S.rowTerms j).length) + S.k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ 3 * N := by omega
  · suffices ∀ l : List (Fin S.k), countTerms (l.flatMap (rowSched S)) ≤
        (l.map fun j => 2 * (S.rowTerms j).length).sum by
      have h1 := this (List.finRange S.k)
      have h2 : ((List.finRange S.k).map fun j => 2 * (S.rowTerms j).length).sum =
          2 * ∑ j : Fin S.k, (S.rowTerms j).length := by
        rw [← Fin.sum_univ_def, ← Finset.mul_sum]
      omega
    intro l
    induction l with
    | nil => simp [countTerms]
    | cons j rest ih =>
      simp only [List.flatMap_cons, countTerms_append, List.map_cons, List.sum_cons]
      have hj := countTerms_rowSched_le S j
      omega

lemma maxNormSq_le_two_pow (S : WeakRowSystem) :
    maxNormSq S + 1 ≤ 2 ^ (3 * Sized.bitSize S + 1) := by
  set N := Sized.bitSize S
  have hm : S.m ≤ N := by dsimp only [N, Sized.bitSize]; omega
  have hsum : ∑ e : Fin S.m, intVec2BitLen (S.vecs e) ≤ N := by dsimp only [N, Sized.bitSize]; omega
  have he : ∀ e : Fin S.m, (S.vecs e).normSq + 1 ≤ 2 ^ (2 * N) := by
    intro e
    have h1 := intVec2_normSq_lt_pow (S.vecs e)
    have h2 : intVec2BitLen (S.vecs e) ≤ N := by
      calc intVec2BitLen (S.vecs e) ≤ ∑ e' : Fin S.m, intVec2BitLen (S.vecs e') :=
            Finset.single_le_sum (f := fun e' => intVec2BitLen (S.vecs e')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        _ ≤ N := hsum
    have h3 : 2 ^ (2 * intVec2BitLen (S.vecs e)) ≤ 2 ^ (2 * N) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold maxNormSq
  have hle : ∑ e : Fin S.m, ((S.vecs e).normSq + 1) ≤ S.m * 2 ^ (2 * N) := by
    calc ∑ e : Fin S.m, ((S.vecs e).normSq + 1)
        ≤ ∑ _e : Fin S.m, 2 ^ (2 * N) := Finset.sum_le_sum fun e _ => he e
      _ = S.m * 2 ^ (2 * N) := by simp
  have hN2 : S.m + 1 ≤ 2 ^ (N + 1) := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    have : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc (∑ e : Fin S.m, ((S.vecs e).normSq + 1)) + 1
      ≤ S.m * 2 ^ (2 * N) + 2 ^ (2 * N) := by
        have : 1 ≤ 2 ^ (2 * N) := Nat.one_le_two_pow
        omega
    _ = (S.m + 1) * 2 ^ (2 * N) := by ring
    _ ≤ 2 ^ (N + 1) * 2 ^ (2 * N) := Nat.mul_le_mul_right _ hN2
    _ = 2 ^ (3 * N + 1) := by rw [← pow_add]; congr 1; omega

lemma polyCoeff_le (S : WeakRowSystem) :
    polyCoeff S ≤ 3 * 10 ^ 6 * (Sized.bitSize S + 1) ^ 5 := by
  set N := Sized.bitSize S
  have hm : S.m ≤ N := by dsimp only [N, Sized.bitSize]; omega
  have hcw : S.coeffWidth ≤ N := by dsimp only [N, Sized.bitSize]; omega
  have hci : S.circuit.numInputs ≤ N := by dsimp only [N, Sized.bitSize, instSizedBoolCircuit]; omega
  have hcg : S.circuit.numGates ≤ N := by dsimp only [N, Sized.bitSize, instSizedBoolCircuit]; omega
  rcases fullSched_bounds S with ⟨hflen, hct⟩
  have hbaseLog : Nat.log 2 (2048 * (maxNormSq S + 1) ^ 5) + 6 ≤ 25 * (N + 1) := by
    have h1 := maxNormSq_le_two_pow S
    have h2 : 2048 * (maxNormSq S + 1) ^ 5 < 2 ^ (15 * N + 17) := by
      calc 2048 * (maxNormSq S + 1) ^ 5
          ≤ 2 ^ 11 * (2 ^ (3 * N + 1)) ^ 5 := by
            apply Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 5)
        _ = 2 ^ (15 * N + 16) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ < 2 ^ (15 * N + 17) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h3 : Nat.log 2 (2048 * (maxNormSq S + 1) ^ 5) < 15 * N + 17 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 5 (by omega)))).mpr h2
    omega
  unfold polyCoeff
  set baseLog := Nat.log 2 (2048 * (maxNormSq S + 1) ^ 5) + 6
  set L_coef := S.coeffWidth + 2 + S.m * (baseLog + 6)
  set T_coef := (26 * L_coef + 1) + S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2))
  have hL : L_coef ≤ 35 * (N + 1) ^ 2 := by
    dsimp only [L_coef]
    have h1 : S.m * (baseLog + 6) ≤ (N + 1) * (31 * (N + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hT : T_coef ≤ 5 * 10 ^ 5 * (N + 1) ^ 4 := by
    dsimp only [T_coef]
    have h1 : 8 * (baseLog + 6) + 5 ≤ 260 * (N + 1) := by omega
    have h2 : 46 * L_coef + 2 ≤ 1620 * (N + 1) ^ 2 := by nlinarith
    have h3 : (8 * (baseLog + 6) + 5) * (46 * L_coef + 2) ≤ (260 * (N + 1)) * (1620 * (N + 1) ^ 2) :=
      Nat.mul_le_mul h1 h2
    have h4 : S.m * ((8 * (baseLog + 6) + 5) * (46 * L_coef + 2)) ≤
        (N + 1) * ((260 * (N + 1)) * (1620 * (N + 1) ^ 2)) :=
      Nat.mul_le_mul (by omega) h3
    have hring : (N + 1) * ((260 * (N + 1)) * (1620 * (N + 1) ^ 2)) = 421200 * (N + 1) ^ 4 := by ring
    have hp24 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
    nlinarith
  have hC : 2 * countTerms (fullSched S) * T_coef ≤ 2 * 10 ^ 6 * (N + 1) ^ 5 := by
    have h1 : 2 * countTerms (fullSched S) * T_coef ≤ (4 * (N + 1)) * (5 * 10 ^ 5 * (N + 1) ^ 4) :=
      Nat.mul_le_mul (by omega) hT
    have hring : (4 * (N + 1)) * (5 * 10 ^ 5 * (N + 1) ^ 4) = 2 * 10 ^ 6 * (N + 1) ^ 5 := by ring
    omega
  have hO : (fullSched S).length * (4 * S.m + 4 * L_coef + 1) ≤ 500 * (N + 1) ^ 3 := by
    have h1 : 4 * S.m + 4 * L_coef + 1 ≤ 150 * (N + 1) ^ 2 := by nlinarith
    have h2 : (fullSched S).length * (4 * S.m + 4 * L_coef + 1) ≤ (3 * (N + 1)) * (150 * (N + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) h1
    have hring : (3 * (N + 1)) * (150 * (N + 1) ^ 2) = 450 * (N + 1) ^ 3 := by ring
    omega
  have hp15 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by norm_num) (N + 1)
  have hp35 : (N + 1) ^ 3 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hp05 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow 5 _ (Nat.succ_pos N)
  change S.circuit.numInputs + 2 * S.circuit.numGates + 2 * countTerms (fullSched S) * T_coef +
    (fullSched S).length * (4 * S.m + 4 * L_coef + 1) + 1 ≤ 3 * 10 ^ 6 * (N + 1) ^ 5
  omega

lemma chooseK_le (S : WeakRowSystem) :
    chooseK S ≤ 550 * (Sized.bitSize S + 1) := by
  set N := Sized.bitSize S
  unfold chooseK
  have hpc : polyCoeff S ≤ 3 * 10 ^ 6 * (N + 1) ^ 5 := polyCoeff_le S
  set D := (10 ^ 7 * (2 * polyCoeff S + 2)) ^ 4
  have hD_lt : D < 2 ^ (20 * (N + 1) + 189) := by
    have h1 : 2 * polyCoeff S + 2 ≤ 2 ^ 23 * (N + 1) ^ 5 := by
      have hp5 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow 5 _ (Nat.succ_pos N)
      omega
    have h2 : 10 ^ 7 * (2 * polyCoeff S + 2) ≤ 2 ^ 47 * (N + 1) ^ 5 := by
      have h10 : (10 ^ 7 : ℕ) ≤ 2 ^ 24 := by norm_num
      calc 10 ^ 7 * (2 * polyCoeff S + 2)
          ≤ 2 ^ 24 * (2 ^ 23 * (N + 1) ^ 5) := Nat.mul_le_mul h10 h1
        _ = 2 ^ 47 * (N + 1) ^ 5 := by rw [← mul_assoc, ← pow_add]
    have hNpow : N + 1 ≤ 2 ^ (N + 1) := le_of_lt Nat.lt_two_pow_self
    have h3 : 10 ^ 7 * (2 * polyCoeff S + 2) ≤ 2 ^ (47 + 5 * (N + 1)) := by
      calc 10 ^ 7 * (2 * polyCoeff S + 2)
          ≤ 2 ^ 47 * (N + 1) ^ 5 := h2
        _ ≤ 2 ^ 47 * (2 ^ (N + 1)) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNpow 5)
        _ = 2 ^ (47 + 5 * (N + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    calc D = (10 ^ 7 * (2 * polyCoeff S + 2)) ^ 4 := rfl
      _ ≤ (2 ^ (47 + 5 * (N + 1))) ^ 4 := Nat.pow_le_pow_left h3 4
      _ = 2 ^ (188 + 20 * (N + 1)) := by rw [← pow_mul]; congr 1; ring
      _ < 2 ^ (20 * (N + 1) + 189) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hD_ne : D ≠ 0 := pow_ne_zero 4 (Nat.mul_ne_zero (by norm_num) (Nat.succ_ne_zero _))
  have hlog : Nat.log 2 D < 20 * (N + 1) + 189 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) hD_ne).mpr hD_lt
  change 2 * (Nat.log 2 D + 60) ≤ 550 * (N + 1)
  omega

lemma compileWeakRowSystem_n_le (S : WeakRowSystem) :
    (compileWeakRowSystem S).n ≤ 10 ^ 12 * (Sized.bitSize S + 1) ^ 7 := by
  set N := Sized.bitSize S
  unfold compileWeakRowSystem
  have h1 := compileWordAt_n_le S (chooseK S) (chooseK_ge_two S)
  have hpc := polyCoeff_le S
  have hK := chooseK_le S
  have hK1 : (chooseK S + 1) ^ 2 ≤ 310000 * (N + 1) ^ 2 := by
    have : chooseK S + 1 ≤ 551 * (N + 1) := by omega
    calc (chooseK S + 1) ^ 2 ≤ (551 * (N + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 303601 * (N + 1) ^ 2 := by ring
      _ ≤ 310000 * (N + 1) ^ 2 := by nlinarith
  calc (compileWordAt S (chooseM S) (chooseM_ge_four S)).n
      ≤ polyCoeff S * (chooseK S + 1) ^ 2 := h1
    _ ≤ (3 * 10 ^ 6 * (N + 1) ^ 5) * (310000 * (N + 1) ^ 2) := Nat.mul_le_mul hpc hK1
    _ = 930000000000 * (N + 1) ^ 7 := by ring
    _ ≤ 10 ^ 12 * (N + 1) ^ 7 := by nlinarith

lemma adjV_bitLen_le (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M) (e : Fin S.m) :
    gaussianRatBitLen (adjV S M e) ≤ 4 * natBitLen (factorBound S M) + 2 := by
  rcases adj_factor_bound S hM e with ⟨h1, h2, hq⟩
  have hre_den : (adjV S M e).re.den ≤ factorBound S M :=
    le_trans (Nat.le_mul_of_pos_right _ (adjV S M e).im.den_pos) hq
  have him_den : (adjV S M e).im.den ≤ factorBound S M :=
    le_trans (Nat.le_mul_of_pos_left _ (adjV S M e).re.den_pos) hq
  have hre_num : (adjV S M e).re.num.natAbs ≤ factorBound S M := by
    have hm : (adjV S M e).re.num.natAbs * (adjV S M e).im.den = (adjHat S M e).1.natAbs := by
      unfold adjHat; rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hle : (adjV S M e).re.num.natAbs ≤ (adjV S M e).re.num.natAbs * (adjV S M e).im.den :=
      Nat.le_mul_of_pos_right _ (adjV S M e).im.den_pos
    omega
  have him_num : (adjV S M e).im.num.natAbs ≤ factorBound S M := by
    have hm : (adjV S M e).im.num.natAbs * (adjV S M e).re.den = (adjHat S M e).2.natAbs := by
      unfold adjHat; rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hle : (adjV S M e).im.num.natAbs ≤ (adjV S M e).im.num.natAbs * (adjV S M e).re.den :=
      Nat.le_mul_of_pos_right _ (adjV S M e).re.den_pos
    omega
  unfold gaussianRatBitLen ratBitLen intBitLen
  have ha := natBitLen_mono hre_num
  have hb := natBitLen_mono hre_den
  have hc := natBitLen_mono him_num
  have hd := natBitLen_mono him_den
  omega

lemma digitWeight_bitLen_le (Q T_off L : ℕ) (hQ : 0 < Q) (hT : 0 < T_off) (β : Fin L) :
    ratBitLen (digitWeight Q T_off L β) ≤ L + natBitLen Q + natBitLen T_off + 2 := by
  unfold digitWeight
  have hQT : 0 < Q * T_off := Nat.mul_pos hQ hT
  have hpow_bl : natBitLen (2 ^ β.1) = β.1 + 1 := natBitLen_two_pow β.1
  have hqt_bl : natBitLen (Q * T_off) ≤ natBitLen Q + natBitLen T_off := natBitLen_mul_le Q T_off
  split_ifs
  · have h := ratBitLen_div_le ((2 : ℤ) ^ β.1) (Q * T_off) hQT
    have heq : (((2 : ℤ) ^ β.1 : ℤ) : ℚ) / ((Q * T_off : ℕ) : ℚ) =
        ((2 : ℚ) ^ β.1) / ((Q : ℚ) * (T_off : ℚ)) := by push_cast; rfl
    rw [heq] at h
    have hib : intBitLen ((2 : ℤ) ^ β.1) = β.1 + 2 := by
      unfold intBitLen
      have : ((2 : ℤ) ^ β.1).natAbs = 2 ^ β.1 := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow, Int.natAbs_natCast]
      rw [this, hpow_bl]
    have := β.2
    omega
  · have h := ratBitLen_div_le (-((2 : ℤ) ^ β.1)) (Q * T_off) hQT
    have heq : ((-((2 : ℤ) ^ β.1) : ℤ) : ℚ) / ((Q * T_off : ℕ) : ℚ) =
        -((2 : ℚ) ^ β.1) / ((Q : ℚ) * (T_off : ℚ)) := by push_cast; rfl
    rw [heq] at h
    have hib : intBitLen (-((2 : ℤ) ^ β.1)) = β.1 + 2 := by
      rw [intBitLen_neg]
      unfold intBitLen
      have : ((2 : ℤ) ^ β.1).natAbs = 2 ^ β.1 := by
        rw [← Nat.cast_ofNat, ← Nat.cast_pow, Int.natAbs_natCast]
      rw [this, hpow_bl]
    have := β.2
    omega

lemma circuitAffineEqs_l1Norm_le (C : BoolCircuit) (accWire : Fin (C.numInputs + C.numGates))
    {n₀ : ℕ} (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates)) :
    ∀ eq ∈ circuitAffineEqs C accWire assign, eq.l1Norm ≤ 5 := by
  intro eq heq
  unfold circuitAffineEqs at heq
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at heq
  rcases heq with (⟨k, rfl⟩ | rfl) | ⟨i, hi⟩
  · cases C.gates k with
    | const c => cases c <;> simp [AffineEq.l1Norm]
    | not src => simp [AffineEq.l1Norm]
    | and s₁ s₂ => simp [AffineEq.l1Norm]
  · simp [AffineEq.l1Norm]
  · cases ha : assign i with
    | unassigned => simp [ha] at hi
    | fixedZero =>
      simp only [ha, List.mem_singleton] at hi; subst hi
      simp [AffineEq.l1Norm]
    | wire idx =>
      simp only [ha, List.mem_singleton] at hi; subst hi
      simp [AffineEq.l1Norm]

lemma circuitAffineEqs_length_le (C : BoolCircuit) (accWire : Fin (C.numInputs + C.numGates))
    {n₀ : ℕ} (assign : Fin n₀ → WireAssign (C.numInputs + C.numGates)) :
    (circuitAffineEqs C accWire assign).length ≤ C.numGates + 1 + n₀ := by
  unfold circuitAffineEqs
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
  have hassign : ((List.finRange n₀).flatMap fun i =>
      (match assign i with
      | .unassigned => []
      | .fixedZero => [⟨0, [(⟨circuitCodeAuxCount C + i.1, by omega⟩, 1)]⟩]
      | .wire idx => [⟨0, [(⟨circuitCodeAuxCount C + i.1, by omega⟩, 1),
          (⟨idx.1, by simp [circuitCodeAuxCount]; omega⟩, -1)]⟩] : List (AffineEq (circuitCodeAuxCount C + n₀)))).length ≤ n₀ := by
    rw [List.length_flatMap]
    suffices ∀ l : List (Fin n₀), (l.map fun i =>
        (match assign i with
        | .unassigned => ([] : List (AffineEq (circuitCodeAuxCount C + n₀)))
        | .fixedZero => [⟨0, [(⟨circuitCodeAuxCount C + i.1, by omega⟩, 1)]⟩]
        | .wire idx => [⟨0, [(⟨circuitCodeAuxCount C + i.1, by omega⟩, 1),
            (⟨idx.1, by simp [circuitCodeAuxCount]; omega⟩, -1)]⟩]).length).sum ≤ l.length by
      simpa using this (List.finRange n₀)
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      cases assign a <;> simp <;> omega
  exact Nat.add_le_add_left hassign _

/-- Common-denominator bit-length bound for any base-16 rotation product `∏ (cayley (δ / 16^h))^{z(eq)}`. -/
lemma affineEqs_prod_bitLen_le {n : ℕ} (eqs : List (AffineEq n)) (M : ℕ) (hM : 1 ≤ M)
    (z : AffineEq n → ℤ) (hz : ∀ eq ∈ eqs, (z eq).natAbs ≤ 5) :
    let δ := affineEqsDelta eqs M
    let g := GaussianRat.listProd <|
      eqs.zipIdx.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (z eq)
    gaussianRatBitLen g ≤
      4 * (eqs.length * (10 * (natBitLen (4 * M * affineEqsScale eqs) + 4 * eqs.length + 2) + 2) + 1) + 2 := by
  intro δ g
  have hunit : g.normSq = 1 := by
    apply GaussianRat.listProd_normSq
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨eq, h⟩, _, rfl⟩
    exact GaussianRat.normSq_zpowUnit (GaussianRat.normSq_cayley _) _
  set S0 := 4 * M * affineEqsScale eqs
  have hS0_pos : 0 < S0 := by
    have hs : 1 ≤ affineEqsScale eqs := by unfold affineEqsScale; omega
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hM) hs
  have hden_list : ∀ (l : List (AffineEq n × ℕ)),
      (∀ p ∈ l, (z p.1).natAbs ≤ 5 ∧ p.2 < eqs.length) →
      ∃ D : ℕ, HasCommonDen
        (GaussianRat.listProd (l.map fun (eq, h) => (GaussianRat.cayley (δ / (16 : ℚ) ^ h)).zpowUnit (z eq))) D ∧
        natBitLen D ≤ l.length * (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) + 1 := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨1, hasCommonDen_one, by simp [natBitLen]⟩
    | cons p ps ih =>
      rcases hl p (List.mem_cons_self ..) with ⟨hzp, hhp⟩
      rcases ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) with ⟨D₂, hD₂, hbl₂⟩
      set qh := S0 * 16 ^ p.2
      have hqh_pos : 0 < qh := Nat.mul_pos hS0_pos (by positivity)
      have hdiv_eq : δ / (16 : ℚ) ^ p.2 = 1 / (qh : ℚ) := by
        unfold δ affineEqsDelta
        dsimp only [qh, S0]
        push_cast
        ring
      have hcd1 : HasCommonDen ((GaussianRat.cayley (δ / (16 : ℚ) ^ p.2)).zpowUnit (z p.1))
          ((qh ^ 2 + 1) ^ (z p.1).natAbs) := by
        rw [hdiv_eq]
        exact hasCommonDen_zpowUnit (hasCommonDen_cayley_unit_inv qh hqh_pos) (z p.1)
      refine ⟨(qh ^ 2 + 1) ^ (z p.1).natAbs * D₂, hasCommonDen_mul hcd1 hD₂, ?_⟩
      have hbl_qh : natBitLen qh ≤ natBitLen S0 + 4 * eqs.length + 1 := by
        have h1 := natBitLen_mul_le S0 (16 ^ p.2)
        have h16 : 16 ^ p.2 = 2 ^ (4 * p.2) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        rw [h16, natBitLen_two_pow] at h1
        dsimp only [qh]; rw [h16]; omega
      have hbl_sq1 : natBitLen (qh ^ 2 + 1) ≤ 2 * (natBitLen S0 + 4 * eqs.length + 2) := by
        have h1 := natBitLen_add_le (qh ^ 2) 1
        have h2 := natBitLen_mul_le qh qh
        rw [← pow_two] at h2
        have h1bl : natBitLen 1 = 1 := by simp [natBitLen]
        omega
      have hbl_pow : natBitLen ((qh ^ 2 + 1) ^ (z p.1).natAbs) ≤
          10 * (natBitLen S0 + 4 * eqs.length + 2) + 1 := by
        have h1 := natBitLen_pow_le (qh ^ 2 + 1) (z p.1).natAbs
        have h2 : (z p.1).natAbs * natBitLen (qh ^ 2 + 1) ≤
            5 * (2 * (natBitLen S0 + 4 * eqs.length + 2)) :=
          Nat.mul_le_mul hzp hbl_sq1
        omega
      have hmul := natBitLen_mul_le ((qh ^ 2 + 1) ^ (z p.1).natAbs) D₂
      simp only [List.length_cons]
      have hring : (ps.length + 1) * (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) + 1 =
          ps.length * (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) + 1 +
          (10 * (natBitLen S0 + 4 * eqs.length + 2) + 2) := by ring
      omega
  have hzip_ok : ∀ p ∈ eqs.zipIdx, (z p.1).natAbs ≤ 5 ∧ p.2 < eqs.length := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hz eqs[i] (List.getElem_mem hi), hi⟩
  rcases hden_list eqs.zipIdx hzip_ok with ⟨D, hD, hbl⟩
  rw [List.length_zipIdx] at hbl
  have hfin := gaussianRatBitLen_unit_of_hasCommonDen hunit hD
  omega

lemma buildOrigLevels_motion_bitLen_le (S : WeakRowSystem) {M : ℕ} (hM : 4 ≤ M)
    (T_off numWires : ℕ) (hT : 0 < T_off)
    (cItems : List (CompiledItem S (bitWidth S M))) :
    ∀ lvl ∈ buildOrigLevels S M T_off numWires cItems,
      gaussianRatBitLen lvl.fwdFalse.v ≤ 4 * natBitLen (factorBound S M) + 6 ∧
      gaussianRatBitLen lvl.fwdFalse.d ≤ bitWidth S M + natBitLen (adjQProd S M) + natBitLen T_off + 8 ∧
      gaussianRatBitLen lvl.fwdTrue.v ≤ 4 * natBitLen (factorBound S M) + 6 ∧
      gaussianRatBitLen lvl.fwdTrue.d ≤ bitWidth S M + natBitLen (adjQProd S M) + natBitLen T_off + 8 := by
  have hid_v : gaussianRatBitLen idMotion.v ≤ 6 := by
    simp [idMotion, gaussianRatBitLen, ratBitLen, intBitLen, natBitLen]
  have hid_d : gaussianRatBitLen idMotion.d ≤ 6 := by
    simp [idMotion, gaussianRatBitLen, ratBitLen, intBitLen, natBitLen]
  have hzero_rat : ratBitLen (0 : ℚ) = 3 := by
    simp [ratBitLen, intBitLen, natBitLen]
  induction cItems with
  | nil => intro lvl hlvl; cases hlvl
  | cons it rest ih =>
    intro lvl hlvl
    cases it with
    | checkpoint _ =>
      simp only [buildOrigLevels, List.mem_cons] at hlvl
      rcases hlvl with rfl | hrest
      · dsimp only; refine ⟨by omega, by omega, by omega, by omega⟩
      · exact ih lvl hrest
    | term spec _ reW imW =>
      simp only [buildOrigLevels, List.mem_append] at hlvl
      rcases hlvl with hterm | hrest
      · unfold termBlockLevels compBlockLevels mirrorBlockLevels at hterm
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_replicate] at hterm
        rcases hterm with (((⟨e, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨e, rfl⟩) | ((⟨e, rfl⟩ | ⟨_, rfl⟩) | ⟨e, rfl⟩)
        · -- turnLvls
          have hv := adjV_bitLen_le S hM e
          dsimp only
          refine ⟨by omega, by omega, by simpa [adjVMotion] using (by omega : gaussianRatBitLen (adjV S M e) ≤ _),
            by simp [adjVMotion, gaussianRatBitLen, hzero_rat]⟩
        · -- reLvls
          have hd := digitWeight_bitLen_le (adjQProd S M) T_off (bitWidth S M) (adjQProd_pos S M) hT β
          dsimp only
          refine ⟨by omega, by omega, by dsimp only [idMotion] at hid_v; omega,
            by dsimp only [gaussianRatBitLen]; rw [hzero_rat]; omega⟩
        · -- imLvls
          have hd := digitWeight_bitLen_le (adjQProd S M) T_off (bitWidth S M) (adjQProd_pos S M) hT β
          dsimp only
          refine ⟨by omega, by omega, by dsimp only [idMotion] at hid_v; omega,
            by dsimp only [gaussianRatBitLen]; rw [hzero_rat]; omega⟩
        · -- unturnLvls
          have hv := adjV_bitLen_le S hM e
          dsimp only
          refine ⟨by omega, by omega,
            by simpa [adjVConjMotion, gaussianRatBitLen_conj] using (by omega : gaussianRatBitLen (adjV S M e) ≤ _),
            by simp [adjVConjMotion, gaussianRatBitLen, hzero_rat]⟩
        · -- mirror turnLvls
          have hv := adjV_bitLen_le S hM e
          dsimp only
          refine ⟨by omega, by omega,
            by simpa [adjVConjMotion, gaussianRatBitLen_conj] using (by omega : gaussianRatBitLen (adjV S M e) ≤ _),
            by simp [adjVConjMotion, gaussianRatBitLen, hzero_rat]⟩
        · -- mirror midLvls
          dsimp only
          refine ⟨by omega, by omega, by omega, by omega⟩
        · -- mirror unturnLvls
          have hv := adjV_bitLen_le S hM e
          dsimp only
          refine ⟨by omega, by omega, by simpa [adjVMotion] using (by omega : gaussianRatBitLen (adjV S M e) ≤ _),
            by simp [adjVMotion, gaussianRatBitLen, hzero_rat]⟩
      · exact ih lvl hrest

theorem compileWeakRowSystem_size_bound :
    ∃ C d : ℕ, ∀ S : WeakRowSystem,
      Sized.bitSize (compileWeakRowSystem S) ≤ C * (Sized.bitSize S + 1) ^ d := by
  refine ⟨10 ^ 40, 21, fun S => ?_⟩
  set N := Sized.bitSize S
  set M := chooseM S
  have hM : 4 ≤ M := chooseM_ge_four S
  set W := compileWeakRowSystem S
  set compiled := compileSchedCircuit S M S.circuit (fullSched S)
  set C_ext := compiled.1
  set cItems := compiled.2
  set n_aux := circuitCodeAuxCount C_ext
  set n₀ := (buildOrigLevels S M 1 C_ext.numWires cItems).length
  set Λ_nat := 10 ^ 7 * (2 * (n_aux + n₀) + 2)
  set T_off := 2 ^ (bitWidth S M + 2) * countTerms (fullSched S) * Λ_nat
  set origLevels := buildOrigLevels S M T_off C_ext.numWires cItems
  have hlen : origLevels.length = n₀ := buildOrigLevels_length_indep S M T_off 1 C_ext.numWires cItems
  have hWn_eq : W.n = n_aux + n₀ := rfl
  have hWn : W.n ≤ 10 ^ 12 * (N + 1) ^ 7 := compileWeakRowSystem_n_le S
  have hK : chooseK S ≤ 550 * (N + 1) := chooseK_le S
  have hm : S.m ≤ N := by dsimp only [N, Sized.bitSize]; omega
  have hcw : S.coeffWidth ≤ N := by dsimp only [N, Sized.bitSize]; omega
  rcases fullSched_bounds S with ⟨_, hct⟩
  -- Bound `natBitLen (factorBound S M)`
  have hbl_FB : natBitLen (factorBound S M) ≤ 2500 * (N + 1) := by
    unfold factorBound
    have hM_bl : natBitLen M = chooseK S + 1 := natBitLen_two_pow (chooseK S)
    have hmn : maxNormSq S + 1 ≤ 2 ^ (3 * N + 1) := maxNormSq_le_two_pow S
    have hmn_bl : natBitLen (maxNormSq S + 1) ≤ 3 * N + 2 := by
      have := natBitLen_mono hmn
      rw [natBitLen_two_pow] at this
      exact this
    have h1 := natBitLen_mul_le (1024 * M ^ 4) ((maxNormSq S + 1) ^ 5)
    have h2 := natBitLen_mul_le 1024 (M ^ 4)
    have h3 := natBitLen_pow_le M 4
    have h4 := natBitLen_pow_le (maxNormSq S + 1) 5
    have h1024 : natBitLen 1024 = 11 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, natBitLen_two_pow]
    omega
  -- Bound `bitWidth S M`
  have hBW : bitWidth S M ≤ 3000 * (N + 1) ^ 2 := by
    unfold bitWidth
    have hlog : Nat.log 2 (2 * factorBound S M) ≤ natBitLen (factorBound S M) + 1 := by
      have h1 := natBitLen_mul_le 2 (factorBound S M)
      have h2 : natBitLen 2 = 2 := by
        simpa using natBitLen_two_pow 1
      unfold natBitLen at h1 h2 ⊢
      omega
    have hmul : S.m * (Nat.log 2 (2 * factorBound S M) + 2) ≤ (N + 1) * (2503 * (N + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  -- Bound `natBitLen (adjQProd S M)`
  have hbl_Q : natBitLen (adjQProd S M) ≤ 3000 * (N + 1) ^ 2 := by
    have hprod_le : adjQProd S M ≤ (factorBound S M) ^ S.m := by
      unfold adjQProd
      calc ∏ e : Fin S.m, adjQ S M e
          ≤ ∏ _e : Fin S.m, factorBound S M := Finset.prod_le_prod' fun e _ => (adj_factor_bound S hM e).2.2
        _ = (factorBound S M) ^ S.m := by simp
    have h1 := natBitLen_mono hprod_le
    have h2 := natBitLen_pow_le (factorBound S M) S.m
    have hmul : S.m * natBitLen (factorBound S M) ≤ (N + 1) * (2500 * (N + 1)) :=
      Nat.mul_le_mul (by omega) hbl_FB
    nlinarith
  -- Bound `natBitLen T_off`
  have hbl_T : natBitLen T_off ≤ 4000 * (N + 1) ^ 2 := by
    dsimp only [T_off]
    have h1 := natBitLen_mul_le (2 ^ (bitWidth S M + 2) * countTerms (fullSched S)) Λ_nat
    have h2 := natBitLen_mul_le (2 ^ (bitWidth S M + 2)) (countTerms (fullSched S))
    rw [natBitLen_two_pow] at h2
    have h3 : natBitLen (countTerms (fullSched S)) ≤ 2 * N + 1 :=
      le_trans (natBitLen_mono hct) (natBitLen_le_self_add_one (2 * N))
    have hL_lt : Λ_nat ≤ 10 ^ 20 * (N + 1) ^ 7 := by
      dsimp only [Λ_nat]
      have hp7 : 1 ≤ (N + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos N)
      omega
    have hL_bl : natBitLen Λ_nat ≤ 100 * (N + 1) := by
      have ha := natBitLen_mono hL_lt
      have hb := natBitLen_mul_le (10 ^ 20) ((N + 1) ^ 7)
      have hc := natBitLen_pow_le (N + 1) 7
      have hd := natBitLen_le_self_add_one (N + 1)
      have he : natBitLen (10 ^ 20) ≤ 70 := by
        apply natBitLen_le_of_lt_two_pow (by norm_num); norm_num
      omega
    nlinarith
  have hT_pos : 0 < T_off := by
    have hct_pos := countTerms_fullSched_pos S
    have hL_pos : 0 < Λ_nat := by dsimp only [Λ_nat]; omega
    exact Nat.mul_pos (Nat.mul_pos (by positivity) hct_pos) hL_pos
  -- Bound `W.tau0` and `W.tau i` via `affineEqs_prod_bitLen_le`
  set assign : Fin n₀ → WireAssign C_ext.numWires :=
    fun i => (origLevels[i.1]'(by omega)).assign
  set accExt : Fin C_ext.numWires :=
    ⟨S.accWire.1, by
      rcases compileSchedCircuit_spec S hM S.circuit le_rfl (fullSched S) with ⟨hext, _, _⟩
      exact hext.lt_numWires S.accWire.2⟩
  set eqs := circuitAffineEqs C_ext accExt assign
  have heqs_len : eqs.length ≤ W.n + 1 := by
    have h1 : eqs.length ≤ C_ext.numGates + 1 + n₀ := circuitAffineEqs_length_le C_ext accExt assign
    have h2 : C_ext.numGates ≤ n_aux := by dsimp only [n_aux, circuitCodeAuxCount]; omega
    omega
  have hscale : affineEqsScale eqs ≤ 5 * W.n + 6 := by
    unfold affineEqsScale
    have hsum : (eqs.map AffineEq.l1Norm).sum ≤ eqs.length * 5 := by
      have hl1 := circuitAffineEqs_l1Norm_le C_ext accExt assign
      suffices ∀ l : List (AffineEq (circuitCodeAuxCount C_ext + n₀)),
          (∀ eq ∈ l, eq.l1Norm ≤ 5) → (l.map AffineEq.l1Norm).sum ≤ l.length * 5 from
        this eqs hl1
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        omega
    omega
  have hbl_S0 : natBitLen (4 * M * affineEqsScale eqs) ≤ 1000 * (N + 1) := by
    have h1 := natBitLen_mul_le (4 * M) (affineEqsScale eqs)
    have h2 := natBitLen_mul_le 4 M
    have h4 : natBitLen 4 = 3 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, natBitLen_two_pow]
    have hM_bl : natBitLen M = chooseK S + 1 := natBitLen_two_pow (chooseK S)
    have hsc_le : affineEqsScale eqs ≤ 6 * 10 ^ 12 * (N + 1) ^ 7 := by
      have hp7 : 1 ≤ (N + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos N)
      omega
    have hsc_bl : natBitLen (affineEqsScale eqs) ≤ 100 * (N + 1) := by
      have ha := natBitLen_mono hsc_le
      have hb := natBitLen_mul_le (6 * 10 ^ 12) ((N + 1) ^ 7)
      have hc := natBitLen_pow_le (N + 1) 7
      have hd := natBitLen_le_self_add_one (N + 1)
      have he : natBitLen (6 * 10 ^ 12) ≤ 45 := by
        apply natBitLen_le_of_lt_two_pow (by norm_num); norm_num
      omega
    omega
  have htau_bound : ∀ (z : AffineEq (n_aux + n₀) → ℤ), (∀ eq ∈ eqs, (z eq).natAbs ≤ 5) →
      gaussianRatBitLen (GaussianRat.listProd <| eqs.zipIdx.map fun (eq, h) =>
        (GaussianRat.cayley (affineEqsDelta eqs M / (16 : ℚ) ^ h)).zpowUnit (z eq)) ≤
      10 ^ 27 * (N + 1) ^ 14 := by
    intro z hz
    have h := affineEqs_prod_bitLen_le eqs M (by omega) z hz
    dsimp only at h
    have heq_le : eqs.length ≤ 2 * 10 ^ 12 * (N + 1) ^ 7 := by
      have hp7 : 1 ≤ (N + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos N)
      omega
    have hinner : 10 * (natBitLen (4 * M * affineEqsScale eqs) + 4 * eqs.length + 2) + 2 ≤
        10 ^ 14 * (N + 1) ^ 7 := by
      have hp17 : N + 1 ≤ (N + 1) ^ 7 := Nat.le_self_pow (by norm_num) (N + 1)
      omega
    have hmul : eqs.length * (10 * (natBitLen (4 * M * affineEqsScale eqs) + 4 * eqs.length + 2) + 2) ≤
        (2 * 10 ^ 12 * (N + 1) ^ 7) * (10 ^ 14 * (N + 1) ^ 7) := Nat.mul_le_mul heq_le hinner
    have hring : (2 * 10 ^ 12 * (N + 1) ^ 7) * (10 ^ 14 * (N + 1) ^ 7) = 2 * 10 ^ 26 * (N + 1) ^ 14 := by ring
    have hp14 : 1 ≤ (N + 1) ^ 14 := Nat.one_le_pow 14 _ (Nat.succ_pos N)
    exact le_trans h (by omega)
  have htau0 : gaussianRatBitLen W.tau0 ≤ 10 ^ 27 * (N + 1) ^ 14 := by
    apply htau_bound (fun eq => eq.const)
    intro eq heq
    have hl1 := circuitAffineEqs_l1Norm_le C_ext accExt assign eq heq
    unfold AffineEq.l1Norm at hl1; omega
  have htau_i : ∀ i : Fin W.n, gaussianRatBitLen (W.tau i) ≤ 10 ^ 27 * (N + 1) ^ 14 := by
    intro i
    apply htau_bound (fun eq => eq.coeffOf i)
    intro eq heq
    have hl1 := circuitAffineEqs_l1Norm_le C_ext accExt assign eq heq
    have hco := AffineEq.abs_coeffOf_le eq i
    unfold AffineEq.l1Norm at hl1; omega
  -- Bound each `W.fwd i a`
  have hfwd_v : ∀ i a, gaussianRatBitLen (W.fwd i a).v ≤ 10 ^ 5 * (N + 1) := by
    intro i a
    have hid_v : gaussianRatBitLen idMotion.v ≤ 6 := by
      simp [idMotion, gaussianRatBitLen, ratBitLen, intBitLen, natBitLen]
    change gaussianRatBitLen (if h : i.1 < n_aux then idMotion else
      if a then (origLevels[i.1 - n_aux]'(by omega)).fwdTrue else (origLevels[i.1 - n_aux]'(by omega)).fwdFalse).v ≤ _
    split_ifs with hlt
    · omega
    · have hmem : origLevels[i.1 - n_aux]'(by omega) ∈ origLevels := List.getElem_mem (by omega)
      have hbd := (buildOrigLevels_motion_bitLen_le S hM T_off C_ext.numWires hT_pos cItems _ hmem).2.2.1
      omega
    · have hmem : origLevels[i.1 - n_aux]'(by omega) ∈ origLevels := List.getElem_mem (by omega)
      have hbd := (buildOrigLevels_motion_bitLen_le S hM T_off C_ext.numWires hT_pos cItems _ hmem).1
      omega
  have hfwd_d : ∀ i a, gaussianRatBitLen (W.fwd i a).d ≤ 10 ^ 5 * (N + 1) ^ 2 := by
    intro i a
    have hid_d : gaussianRatBitLen idMotion.d ≤ 6 := by
      simp [idMotion, gaussianRatBitLen, ratBitLen, intBitLen, natBitLen]
    have hp2 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos N)
    change gaussianRatBitLen (if h : i.1 < n_aux then idMotion else
      if a then (origLevels[i.1 - n_aux]'(by omega)).fwdTrue else (origLevels[i.1 - n_aux]'(by omega)).fwdFalse).d ≤ _
    split_ifs with hlt
    · linarith only [hid_d, hp2]
    · have hmem : origLevels[i.1 - n_aux]'(by omega) ∈ origLevels := List.getElem_mem (by omega)
      have hbd := (buildOrigLevels_motion_bitLen_le S hM T_off C_ext.numWires hT_pos cItems _ hmem).2.2.2
      linarith only [hbd, hBW, hbl_Q, hbl_T, hp2]
    · have hmem : origLevels[i.1 - n_aux]'(by omega) ∈ origLevels := List.getElem_mem (by omega)
      have hbd := (buildOrigLevels_motion_bitLen_le S hM T_off C_ext.numWires hT_pos cItems _ hmem).2.1
      linarith only [hbd, hBW, hbl_Q, hbl_T, hp2]
  -- Combine everything into `Sized.bitSize W`
  change 1 + W.n + gaussianRatBitLen W.tau0 +
    ∑ i : Fin W.n,
      (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
       gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
       gaussianRatBitLen (W.tau i)) ≤ 10 ^ 40 * (N + 1) ^ 21
  have hterm_le : ∀ i : Fin W.n,
      gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
      gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
      gaussianRatBitLen (W.tau i) ≤ 2 * 10 ^ 27 * (N + 1) ^ 14 := by
    intro i
    have h1 := hfwd_v i false
    have h2 := hfwd_d i false
    have h3 := hfwd_v i true
    have h4 := hfwd_d i true
    have h5 := htau_i i
    have hp1_14 : N + 1 ≤ (N + 1) ^ 14 := Nat.le_self_pow (by norm_num) (N + 1)
    have hp2_14 : (N + 1) ^ 2 ≤ (N + 1) ^ 14 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
    omega
  have hsum_le : ∑ i : Fin W.n,
      (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
       gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
       gaussianRatBitLen (W.tau i)) ≤ W.n * (2 * 10 ^ 27 * (N + 1) ^ 14) := by
    calc _ ≤ ∑ _i : Fin W.n, (2 * 10 ^ 27 * (N + 1) ^ 14) := Finset.sum_le_sum fun i _ => hterm_le i
      _ = W.n * (2 * 10 ^ 27 * (N + 1) ^ 14) := by simp
  have hprod_le : W.n * (2 * 10 ^ 27 * (N + 1) ^ 14) ≤ 2 * 10 ^ 39 * (N + 1) ^ 21 := by
    calc W.n * (2 * 10 ^ 27 * (N + 1) ^ 14)
        ≤ (10 ^ 12 * (N + 1) ^ 7) * (2 * 10 ^ 27 * (N + 1) ^ 14) := Nat.mul_le_mul_right _ hWn
      _ = 2 * 10 ^ 39 * (N + 1) ^ 21 := by ring
  have hp0 : 1 ≤ (N + 1) ^ 21 := Nat.one_le_pow 21 _ (Nat.succ_pos N)
  have hp7 : (N + 1) ^ 7 ≤ (N + 1) ^ 21 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  have hp14 : (N + 1) ^ 14 ≤ (N + 1) ^ 21 := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  omega

def weakRow_to_pairedWord_poly :
    PolyManyOne WeakRowSystem.Accepted (fun W : PairedReturnWord => W.Accepted W.height) where
  map := compileWeakRowSystem
  correct := fun S => (pairedWord_accepted_iff S).symm
  sizeBound := compileWeakRowSystem_size_bound

def plletr_to_pairedWord_poly :
    PolyManyOne PLLETR.Accepted (fun W : PairedReturnWord => W.Accepted W.height) :=
  plletr_to_weakRow_poly.trans weakRow_to_pairedWord_poly

end PairedWordSize

/-! ## Section 5: Section 7 `PolyManyOne` Reductions (`Consequences.lean`) -/

section ConsequencesSizes

instance : Sized CNF where
  bitSize φ := 1 + φ.numVars + (φ.clauses.map fun c => 1 + c.length).sum

instance : Sized SignedSqrtSumInstance where
  bitSize inst := 1 + inst.n + ∑ i : Fin inst.n, natBitLen (inst.D i)

instance : Sized SLP where
  bitSize C := 1 + C.numGates

lemma qfFormulaSize_bigAnd {n : ℕ} (fs : List (QFFormula n)) :
    qfFormulaSize (QFFormula.bigAnd fs) = 1 + (fs.map fun φ => 1 + qfFormulaSize φ).sum := by
  induction fs with
  | nil => simp [QFFormula.bigAnd, qfFormulaSize]
  | cons φ rest ih =>
    simp only [QFFormula.bigAnd, qfFormulaSize, List.map_cons, List.sum_cons, ih]
    omega

lemma qfFormulaSize_bigOr {n : ℕ} (fs : List (QFFormula n)) :
    qfFormulaSize (QFFormula.bigOr fs) = 1 + (fs.map fun φ => 1 + qfFormulaSize φ).sum := by
  induction fs with
  | nil => simp [QFFormula.bigOr, qfFormulaSize]
  | cons φ rest ih =>
    simp only [QFFormula.bigOr, qfFormulaSize, List.map_cons, List.sum_cons, ih]
    omega

lemma sparseMonomialSize_singleVar {n : ℕ} (c : ℤ) (i : Fin n) (d : ℕ) :
    sparseMonomialSize (singleVarMonomial c i d) = intBitLen c + d + n + 1 := by
  unfold sparseMonomialSize singleVarMonomial
  simp

lemma sparseMonomialSize_const {n : ℕ} (c : ℤ) :
    sparseMonomialSize (constMonomial (n := n) c) = intBitLen c + n + 1 := by
  unfold sparseMonomialSize constMonomial
  simp

/-- Corollary 7.1 packaged as `PolyManyOne`: `PlanarSqrtSum ⪯ₘ PLLETR`. -/
def planarSqrtSum_le_plletr_poly : PolyManyOne PlanarSqrtSum.Accepted PLLETR.Accepted where
  map := planarSqrtSumToPLLETR
  correct := fun inst => (cor_planarSqrtSum_le_PLLETR inst).symm
  sizeBound := by
    refine ⟨50, 2, fun inst => ?_⟩
    set N := Sized.bitSize inst
    have hlen_le : inst.terms.length ≤ N := by
      dsimp only [N, Sized.bitSize]
      suffices inst.terms.length ≤ (inst.terms.map fun t => intBitLen t.coeff + intBitLen t.a + intBitLen t.b + 1).sum by omega
      induction inst.terms with
      | nil => simp
      | cons t ts ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have hsum_terms : (∑ i : Fin inst.terms.length,
        (intBitLen (inst.terms.get i).coeff + intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b + 1)) ≤ N := by
      dsimp only [N, Sized.bitSize]
      have heq : (∑ i : Fin inst.terms.length,
          (intBitLen (inst.terms.get i).coeff + intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b + 1)) =
          (inst.terms.map fun t => intBitLen t.coeff + intBitLen t.a + intBitLen t.b + 1).sum := by
        rw [Fin.sum_univ_def]
        conv_rhs => rw [← List.map_get_finRange inst.terms]
        rw [List.map_map]; rfl
      omega
    have hpairs : (∑ i : Fin inst.terms.length, intVec2BitLen ((planarSqrtSumToPLLETR inst).pairs i)) ≤ N := by
      calc _ ≤ ∑ i : Fin inst.terms.length,
            (intBitLen (inst.terms.get i).coeff + intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b + 1) := by
            apply Finset.sum_le_sum; intro i _
            simp only [planarSqrtSumToPLLETR, intVec2BitLen]; omega
        _ ≤ N := hsum_terms
    have hbigAnd : qfFormulaSize (QFFormula.bigAnd ((List.finRange inst.terms.length).map fun i =>
        let t := inst.terms.get i
        QFFormula.and (.atom (.geZero (varPoly i))) (.atom (.eqZero (varSqSubConst i (t.a ^ 2 + t.b ^ 2)))))) ≤
        20 * (N + 1) ^ 2 := by
      rw [qfFormulaSize_bigAnd, List.map_map]
      have hfin : ((List.finRange inst.terms.length).map ((fun φ => 1 + qfFormulaSize φ) ∘ fun i =>
          let t := inst.terms.get i
          QFFormula.and (.atom (.geZero (varPoly i))) (.atom (.eqZero (varSqSubConst i (t.a ^ 2 + t.b ^ 2)))))).sum =
          ∑ i : Fin inst.terms.length,
            (1 + qfFormulaSize (QFFormula.and (.atom (.geZero (varPoly i)))
              (.atom (.eqZero (varSqSubConst i ((inst.terms.get i).a ^ 2 + (inst.terms.get i).b ^ 2)))))) := by
        rw [Fin.sum_univ_def]; rfl
      rw [hfin]
      have hterm : ∀ i : Fin inst.terms.length,
          1 + qfFormulaSize (QFFormula.and (.atom (.geZero (varPoly i)))
            (.atom (.eqZero (varSqSubConst i ((inst.terms.get i).a ^ 2 + (inst.terms.get i).b ^ 2))))) ≤
          3 * inst.terms.length + 2 * (intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b) + 18 := by
        intro i
        set t := inst.terms.get i
        simp only [qfFormulaSize, varPoly, varSqSubConst, sparsePolySize, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, sparseMonomialSize_singleVar, sparseMonomialSize_const,
          intBitLen_neg]
        have h1 : intBitLen 1 = 2 := by simp [intBitLen, natBitLen]
        have hsq : intBitLen (t.a ^ 2 + t.b ^ 2) ≤ 2 * (intBitLen t.a + intBitLen t.b) := by
          unfold intBitLen
          have ha : (t.a ^ 2 + t.b ^ 2).natAbs = t.a.natAbs ^ 2 + t.b.natAbs ^ 2 := by
            have hnn : 0 ≤ t.a ^ 2 + t.b ^ 2 := by positivity
            have hcast : ((t.a.natAbs ^ 2 + t.b.natAbs ^ 2 : ℕ) : ℤ) = t.a ^ 2 + t.b ^ 2 := by
              push_cast; simp
            rw [← hcast, Int.natAbs_natCast]
          rw [ha]
          have hadd := natBitLen_add_le (t.a.natAbs ^ 2) (t.b.natAbs ^ 2)
          have hpa := natBitLen_mul_le t.a.natAbs t.a.natAbs
          have hpb := natBitLen_mul_le t.b.natAbs t.b.natAbs
          rw [← pow_two] at hpa hpb
          omega
        omega
      calc 1 + ∑ i : Fin inst.terms.length, _
          ≤ 1 + ∑ i : Fin inst.terms.length,
              (3 * inst.terms.length + 2 * (intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b) + 18) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hterm i) 1
        _ = 1 + (inst.terms.length * (3 * inst.terms.length + 18) +
              2 * ∑ i : Fin inst.terms.length, (intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 20 * (N + 1) ^ 2 := by
            have h2 : ∑ i : Fin inst.terms.length, (intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b) ≤ N := by
              calc _ ≤ ∑ i : Fin inst.terms.length,
                    (intBitLen (inst.terms.get i).coeff + intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b + 1) :=
                    Finset.sum_le_sum fun i _ => by omega
                _ ≤ N := hsum_terms
            nlinarith
    have hlin : qfFormulaSize (.atom (.geZero (linearCombPoly fun i : Fin inst.terms.length => (inst.terms.get i).coeff))) ≤
        5 * (N + 1) ^ 2 := by
      simp only [qfFormulaSize, linearCombPoly, sparsePolySize, List.map_map]
      have hfin : ((List.finRange inst.terms.length).map (sparseMonomialSize ∘ fun i => singleVarMonomial (inst.terms.get i).coeff i 1)).sum =
          ∑ i : Fin inst.terms.length, (intBitLen (inst.terms.get i).coeff + 1 + inst.terms.length + 1) := by
        rw [Fin.sum_univ_def]
        congr 1; apply List.map_congr_left; intro i _
        simp [sparseMonomialSize_singleVar]
      rw [hfin]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hc : ∑ i : Fin inst.terms.length, intBitLen (inst.terms.get i).coeff ≤ N := by
        calc _ ≤ ∑ i : Fin inst.terms.length,
              (intBitLen (inst.terms.get i).coeff + intBitLen (inst.terms.get i).a + intBitLen (inst.terms.get i).b + 1) :=
              Finset.sum_le_sum fun i _ => by omega
          _ ≤ N := hsum_terms
      nlinarith
    have hbigAnd' : qfFormulaSize (QFFormula.bigAnd ((List.finRange inst.terms.length).map fun i =>
        let t := inst.terms.get i
        QFFormula.and (.atom (.geZero (varPoly i))) (.atom (.eqZero (varSqSubConst i (t.a ^ 2 + t.b ^ 2)))))) ≤
        20 * (N + 1) ^ 2 := hbigAnd
    have hlin' : qfFormulaSize (.atom (.geZero (linearCombPoly fun i : Fin inst.terms.length => (inst.terms.get i).coeff))) ≤
        5 * (N + 1) ^ 2 := hlin
    have hN2 : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) (N + 1)
    show 1 + inst.terms.length + inst.terms.length +
      (∑ i : Fin inst.terms.length, intVec2BitLen ((planarSqrtSumToPLLETR inst).pairs i)) +
      (1 + qfFormulaSize (QFFormula.bigAnd ((List.finRange inst.terms.length).map fun i =>
        let t := inst.terms.get i
        QFFormula.and (.atom (.geZero (varPoly i))) (.atom (.eqZero (varSqSubConst i (t.a ^ 2 + t.b ^ 2)))))) +
        qfFormulaSize (.atom (.geZero (linearCombPoly fun i : Fin inst.terms.length => (inst.terms.get i).coeff)))) ≤
      50 * (N + 1) ^ 2
    omega

/-- Corollary 7.3 (NP-hardness) packaged as `PolyManyOne`: `SAT ⪯ₘ PLLETR`. -/
def sat_le_plletr_poly : PolyManyOne CNF.Satisfiable PLLETR.Accepted where
  map := cnfToPLLETR
  correct := fun φ => (cor_sat_le_PLLETR φ).symm
  sizeBound := by
    refine ⟨30, 2, fun φ => ?_⟩
    set N := Sized.bitSize φ
    have hnv : φ.numVars ≤ N := by dsimp only [N, Sized.bitSize]; omega
    have hcl : (φ.clauses.map fun c => 1 + c.length).sum ≤ N := by dsimp only [N, Sized.bitSize]; omega
    have hlit : ∀ lit : CNFLiteral φ.numVars, sparsePolySize (litPoly lit) ≤ 2 * φ.numVars + 10 := by
      intro lit
      unfold litPoly sparsePolySize
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        sparseMonomialSize_singleVar, sparseMonomialSize_const]
      have h1 : intBitLen 1 = 2 := by simp [intBitLen, natBitLen]
      have h2 : intBitLen (-1) = 2 := by simp [intBitLen, natBitLen]
      cases lit.pos <;> simp [h1, h2] <;> omega
    have hform : qfFormulaSize (cnfToPLLETR φ).formula ≤ (2 * φ.numVars + 15) * (φ.clauses.map fun c => 1 + c.length).sum + 1 := by
      unfold cnfToPLLETR
      dsimp only
      rw [qfFormulaSize_bigAnd, List.map_map]
      suffices ∀ cs : List (List (CNFLiteral φ.numVars)),
          (cs.map ((fun ψ => 1 + qfFormulaSize ψ) ∘ fun c =>
            QFFormula.bigOr (c.map fun lit => .atom (.eqZero (litPoly lit))))).sum ≤
          (2 * φ.numVars + 15) * (cs.map fun c => 1 + c.length).sum by
        have := this φ.clauses; omega
      intro cs
      induction cs with
      | nil => simp
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have hc : 1 + qfFormulaSize (QFFormula.bigOr (c.map fun lit => .atom (.eqZero (litPoly lit)))) ≤
            (2 * φ.numVars + 15) * (1 + c.length) := by
          rw [qfFormulaSize_bigOr, List.map_map]
          have hsum_c : (c.map ((fun ψ => 1 + qfFormulaSize ψ) ∘ fun lit => .atom (.eqZero (litPoly lit)))).sum ≤
              c.length * (2 * φ.numVars + 12) := by
            induction c with
            | nil => simp
            | cons l ls ihl =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply, qfFormulaSize, List.length_cons]
              have := hlit l
              have hring : (ls.length + 1) * (2 * φ.numVars + 12) = ls.length * (2 * φ.numVars + 12) + (2 * φ.numVars + 12) := by ring
              omega
          have hring : (2 * φ.numVars + 15) * (1 + c.length) = (2 * φ.numVars + 15) + c.length * (2 * φ.numVars + 15) := by ring
          have hle : c.length * (2 * φ.numVars + 12) ≤ c.length * (2 * φ.numVars + 15) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hring : (2 * φ.numVars + 15) * (1 + c.length + (rest.map fun c => 1 + c.length).sum) =
            (2 * φ.numVars + 15) * (1 + c.length) + (2 * φ.numVars + 15) * (rest.map fun c => 1 + c.length).sum := by ring
        omega
    change 1 + 1 + φ.numVars + (∑ _ : Fin 1, intVec2BitLen ⟨1, 0, Or.inl one_ne_zero⟩) +
      qfFormulaSize (cnfToPLLETR φ).formula ≤ 30 * (N + 1) ^ 2
    have hv : ∑ _ : Fin 1, intVec2BitLen ⟨1, 0, Or.inl one_ne_zero⟩ = 4 := by
      simp [intVec2BitLen, intBitLen, natBitLen]
    rw [hv]
    nlinarith

/-! ### `SLPBuilder` Gate-Count Bounds for Lemma 7.2 and Corollary 7.3 -/

lemma slp_pushZero_size (b : SLPBuilder) : (SLPBuilder.pushZero b).builder.gates.size = b.gates.size + 1 :=
  SLPBuilder.push_size b .zero trivial

lemma slp_pushOne_size (b : SLPBuilder) : (SLPBuilder.pushOne b).builder.gates.size = b.gates.size + 1 :=
  SLPBuilder.push_size b .one trivial

lemma slp_pushAdd_size (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) :
    (SLPBuilder.pushAdd b i j hi hj).builder.gates.size = b.gates.size + 1 :=
  SLPBuilder.push_size b (.add i j) ⟨hi, hj⟩

lemma slp_pushSub_size (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) :
    (SLPBuilder.pushSub b i j hi hj).builder.gates.size = b.gates.size + 1 :=
  SLPBuilder.push_size b (.sub i j) ⟨hi, hj⟩

lemma slp_pushMul_size (b : SLPBuilder) (i j : ℕ) (hi : i < b.gates.size) (hj : j < b.gates.size) :
    (SLPBuilder.pushMul b i j hi hj).builder.gates.size = b.gates.size + 1 :=
  SLPBuilder.push_size b (.mul i j) ⟨hi, hj⟩

lemma slp_buildNat_size (b : SLPBuilder) : ∀ m : ℕ,
    (SLPBuilder.buildNat b m).builder.gates.size ≤ b.gates.size + 3 * natBitLen m
  | 0 => by
    simp only [SLPBuilder.buildNat, slp_pushZero_size, natBitLen]; simp
  | 1 => by
    simp only [SLPBuilder.buildNat, slp_pushOne_size, natBitLen]; simp
  | m + 2 => by
    have ih := slp_buildNat_size b ((m + 2) / 2)
    have hbl : natBitLen ((m + 2) / 2) + 1 = natBitLen (m + 2) := by
      unfold natBitLen
      have hlog := Nat.log_div_base 2 (m + 2)
      have hge1 : 1 ≤ Nat.log 2 (m + 2) := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num
      omega
    unfold SLPBuilder.buildNat
    dsimp only
    split_ifs
    · simp only [slp_pushAdd_size]; omega
    · simp only [slp_pushAdd_size, slp_pushOne_size]; omega
termination_by m => m

lemma slp_buildPow2_size (b : SLPBuilder) (k : ℕ) :
    (SLPBuilder.buildPow2 b k).builder.gates.size = b.gates.size + k + 1 := by
  induction k with
  | zero => simp [SLPBuilder.buildPow2, slp_pushOne_size]
  | succ k ih =>
    simp only [SLPBuilder.buildPow2, slp_pushAdd_size]
    omega

lemma slp_buildIterSq_size (b : SLPBuilder) (w : ℕ) (hw : w < b.gates.size) (n : ℕ) :
    (SLPBuilder.buildIterSq b w hw n).builder.gates.size = b.gates.size + n := by
  induction n with
  | zero => simp [SLPBuilder.buildIterSq]
  | succ n ih =>
    simp only [SLPBuilder.buildIterSq, slp_pushMul_size]
    omega

lemma slp_newtonStep_size (b : SLPBuilder) (wD wN wQ : ℕ)
    (hD : wD < b.gates.size) (hN : wN < b.gates.size) (hQ : wQ < b.gates.size) :
    (SLPBuilder.newtonStep b wD wN wQ hD hN hQ).builder.gates.size = b.gates.size + 6 := by
  unfold SLPBuilder.newtonStep
  simp only [slp_pushMul_size, slp_pushAdd_size]

lemma slp_buildNewton_size (b : SLPBuilder) (D bExp steps : ℕ) :
    (SLPBuilder.buildNewton b D bExp steps).builder.gates.size ≤
      b.gates.size + bExp + 2 + steps * (3 * natBitLen D + 6) := by
  induction steps with
  | zero =>
    simp only [SLPBuilder.buildNewton, slp_pushOne_size, slp_buildPow2_size]; omega
  | succ steps ih =>
    simp only [SLPBuilder.buildNewton, slp_newtonStep_size]
    have hnat := slp_buildNat_size (SLPBuilder.buildNewton b D bExp steps).builder D
    have hring : (steps + 1) * (3 * natBitLen D + 6) = steps * (3 * natBitLen D + 6) + (3 * natBitLen D + 6) := by ring
    omega

lemma slp_combineRat_size (b : SLPBuilder) (wN₁ wQ₁ wN₂ wQ₂ : ℕ)
    (hN₁ : wN₁ < b.gates.size) (hQ₁ : wQ₁ < b.gates.size)
    (hN₂ : wN₂ < b.gates.size) (hQ₂ : wQ₂ < b.gates.size) (sgn : Bool) :
    (SLPBuilder.combineRat b wN₁ wQ₁ wN₂ wQ₂ hN₁ hQ₁ hN₂ hQ₂ sgn).builder.gates.size = b.gates.size + 4 := by
  unfold SLPBuilder.combineRat
  cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte, slp_pushMul_size, slp_pushAdd_size, slp_pushSub_size]

lemma slp_buildNewtonSum_size (b : SLPBuilder) (inst : SignedSqrtSumInstance)
    (bExp steps : ℕ) (M : ℕ) (hM : ∀ i : Fin inst.n, natBitLen (inst.D i) ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ inst.n),
      (SLPBuilder.buildNewtonSum b inst bExp steps k hk).builder.gates.size ≤
        b.gates.size + 2 + k * (bExp + 6 + steps * (3 * M + 6)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [SLPBuilder.buildNewtonSum, slp_pushOne_size, slp_pushZero_size]; omega
  | succ k ih =>
    intro hk
    simp only [SLPBuilder.buildNewtonSum, slp_combineRat_size]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hnew := slp_buildNewton_size (SLPBuilder.buildNewtonSum b inst bExp steps k (Nat.le_of_succ_le hk)).builder
      (inst.D ⟨k, hk⟩) bExp steps
    have hDi : natBitLen (inst.D ⟨k, hk⟩) ≤ M := hM ⟨k, hk⟩
    have hstep : steps * (3 * natBitLen (inst.D ⟨k, hk⟩) + 6) ≤ steps * (3 * M + 6) :=
      Nat.mul_le_mul_left steps (by omega)
    have hring : (k + 1) * (bExp + 6 + steps * (3 * M + 6)) =
        k * (bExp + 6 + steps * (3 * M + 6)) + (bExp + 6 + steps * (3 * M + 6)) := by ring
    omega

lemma bitBound_le_bitSize (inst : SignedSqrtSumInstance) :
    bitBound inst ≤ Sized.bitSize inst := by
  set N := Sized.bitSize inst
  have h1 : 1 ≤ N := by dsimp only [N, Sized.bitSize]; omega
  unfold bitBound
  apply max_le h1
  suffices ∀ (l : List (Fin inst.n)) (acc : ℕ), acc ≤ N →
      l.foldl (fun a i => max a (Nat.clog 2 (inst.D i))) acc ≤ N from
    this (List.finRange inst.n) 0 (Nat.zero_le N)
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons i rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    apply max_le hacc
    have hi : natBitLen (inst.D i) ≤ N := by
      have hle : natBitLen (inst.D i) ≤ ∑ j : Fin inst.n, natBitLen (inst.D j) :=
        Finset.single_le_sum (f := fun j => natBitLen (inst.D j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [N, Sized.bitSize]; omega
    exact le_trans (nat_clog_le_natBitLen (inst.D i)) hi

/-- Lemma 7.2 packaged as `PolyManyOne`: `SignedSqrtSum ⪯ₘ PosSLP`. -/
def signedSqrtSum_le_posSLP_poly : PolyManyOne SignedSqrtSum.Accepted PosSLP.Accepted where
  map := signedSqrtSumToPosSLP
  correct := fun inst => (lem_signed_posslp inst).symm
  sizeBound := by
    refine ⟨200, 3, fun inst => ?_⟩
    set N := Sized.bitSize inst
    unfold signedSqrtSumToPosSLP
    split_ifs with hn
    · change 1 + (SLPBuilder.pushOne SLPBuilder.empty).builder.gates.size ≤ 200 * (N + 1) ^ 3
      rw [slp_pushOne_size]
      have : SLPBuilder.empty.gates.size = 0 := rfl
      have hp : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos N)
      nlinarith
    · set bExp := bitBound inst
      set K := bExp + Nat.clog 2 (inst.n + 1) + 2
      set rSteps := inst.n + Nat.clog 2 (K + 1) + 3
      have hn_le : inst.n ≤ N := by dsimp only [N, Sized.bitSize]; omega
      have hbExp_le : bExp ≤ N := bitBound_le_bitSize inst
      have hK_le : K ≤ 2 * N + 4 := by
        have h1 : Nat.clog 2 (inst.n + 1) ≤ inst.n + 2 :=
          le_trans (nat_clog_le_natBitLen (inst.n + 1)) (natBitLen_le_self_add_one (inst.n + 1))
        omega
      have hrSteps_le : rSteps ≤ 3 * N + 10 := by
        have h1 : Nat.clog 2 (K + 1) ≤ K + 2 :=
          le_trans (nat_clog_le_natBitLen (K + 1)) (natBitLen_le_self_add_one (K + 1))
        omega
      have hsteps_le : bExp + rSteps ≤ 4 * N + 10 := by omega
      have hDi : ∀ i : Fin inst.n, natBitLen (inst.D i) ≤ N := by
        intro i
        have hle : natBitLen (inst.D i) ≤ ∑ j : Fin inst.n, natBitLen (inst.D j) :=
          Finset.single_le_sum (f := fun j => natBitLen (inst.D j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [N, Sized.bitSize]; omega
      change 1 + (SLPBuilder.pushAdd _ _ _ _ _).builder.gates.size ≤ 200 * (N + 1) ^ 3
      simp only [slp_pushAdd_size, slp_pushMul_size, slp_buildIterSq_size, slp_buildPow2_size]
      have hsum := slp_buildNewtonSum_size SLPBuilder.empty inst bExp (bExp + rSteps) N hDi inst.n le_rfl
      have hemp : SLPBuilder.empty.gates.size = 0 := rfl
      have hinner : bExp + 6 + (bExp + rSteps) * (3 * N + 6) ≤ 100 * (N + 1) ^ 2 := by nlinarith
      have hmul : inst.n * (bExp + 6 + (bExp + rSteps) * (3 * N + 6)) ≤ (N + 1) * (100 * (N + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) hinner
      have hring : (N + 1) * (100 * (N + 1) ^ 2) = 100 * (N + 1) ^ 3 := by ring
      change 1 + ((SLPBuilder.empty.buildNewtonSum inst bExp (bExp + rSteps) inst.n le_rfl).builder.gates.size +
        K + 1 + inst.n + 1 + 1 + 1) ≤ 200 * (N + 1) ^ 3
      nlinarith

/-- Helper reduction `PlanarSqrtSum ⪯ₘ SignedSqrtSum`. -/
def planarSqrtSum_le_signedSqrtSum_poly :
    PolyManyOne PlanarSqrtSum.Accepted SignedSqrtSum.Accepted where
  map := planarSqrtSumToSignedSqrtSum
  correct := fun inst => by
    unfold SignedSqrtSum.Accepted PlanarSqrtSum.Accepted
    rw [planarSqrtSumToSignedSqrtSum_eval]
  sizeBound := by
    refine ⟨4, 1, fun inst => ?_⟩
    set N := Sized.bitSize inst
    unfold planarSqrtSumToSignedSqrtSum
    set nz := inst.terms.filter (fun t => t.coeff ≠ 0)
    change 1 + nz.length + ∑ i : Fin nz.length,
        natBitLen ((nz.get i).coeff.natAbs ^ 2 * ((nz.get i).a.natAbs ^ 2 + (nz.get i).b.natAbs ^ 2)) ≤
      4 * (N + 1) ^ 1
    have hterm : ∀ t : PlanarSqrtSumTerm,
        1 + natBitLen (t.coeff.natAbs ^ 2 * (t.a.natAbs ^ 2 + t.b.natAbs ^ 2)) ≤
        3 * (intBitLen t.coeff + intBitLen t.a + intBitLen t.b + 1) := by
      intro t
      have h1 := natBitLen_mul_le (t.coeff.natAbs ^ 2) (t.a.natAbs ^ 2 + t.b.natAbs ^ 2)
      have h2 := natBitLen_add_le (t.a.natAbs ^ 2) (t.b.natAbs ^ 2)
      have hc := natBitLen_mul_le t.coeff.natAbs t.coeff.natAbs
      have ha := natBitLen_mul_le t.a.natAbs t.a.natAbs
      have hb := natBitLen_mul_le t.b.natAbs t.b.natAbs
      rw [← pow_two] at hc ha hb
      unfold intBitLen
      omega
    have hfin : nz.length + ∑ i : Fin nz.length,
        natBitLen ((nz.get i).coeff.natAbs ^ 2 * ((nz.get i).a.natAbs ^ 2 + (nz.get i).b.natAbs ^ 2)) =
        (nz.map fun t => 1 + natBitLen (t.coeff.natAbs ^ 2 * (t.a.natAbs ^ 2 + t.b.natAbs ^ 2))).sum := by
      rw [Fin.sum_univ_def]
      conv_rhs => rw [← List.map_get_finRange nz]
      rw [List.map_map]
      have hadd : ∀ l : List (Fin nz.length),
          (l.map fun i => 1 + natBitLen ((nz.get i).coeff.natAbs ^ 2 * ((nz.get i).a.natAbs ^ 2 + (nz.get i).b.natAbs ^ 2))).sum =
          l.length + (l.map fun i => natBitLen ((nz.get i).coeff.natAbs ^ 2 * ((nz.get i).a.natAbs ^ 2 + (nz.get i).b.natAbs ^ 2))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
      have h := hadd (List.finRange nz.length)
      rw [List.length_finRange] at h
      exact h.symm
    have hfilter_le : ∀ (l : List PlanarSqrtSumTerm) (p : PlanarSqrtSumTerm → Bool),
        ((l.filter p).map fun t => 1 + natBitLen (t.coeff.natAbs ^ 2 * (t.a.natAbs ^ 2 + t.b.natAbs ^ 2))).sum ≤
        3 * (l.map fun t => intBitLen t.coeff + intBitLen t.a + intBitLen t.b + 1).sum := by
      intro l p
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]
          have := hterm t
          omega
        · omega
    have hbd := hfilter_le inst.terms (fun t => decide (t.coeff ≠ 0))
    dsimp only [N, Sized.bitSize, nz] at *
    rw [pow_one]
    omega

/-- Corollary 7.3 packaged as `PolyManyOne`: `PlanarSqrtSum ⪯ₘ PosSLP`. -/
def planarSqrtSum_le_posSLP_poly : PolyManyOne PlanarSqrtSum.Accepted PosSLP.Accepted :=
  planarSqrtSum_le_signedSqrtSum_poly.trans signedSqrtSum_le_posSLP_poly

end ConsequencesSizes

end ConnLean
