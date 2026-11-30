import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic

namespace ConnLean

/-!
# Lemma 4.1: Exact Zero Testing Without Factorization

Complete sorry-free proof of:
1. Square-root Besicovitch theorem over `ℚ`: for any finite set of primes `P`,
   `{ √(∏_{p ∈ A} p) : A ⊆ P }` is linearly independent over `ℚ`.
2. Equivalence of `sameSquareClass d₁ d₂` (`Nat.sqrt (d₁ * d₂) ^ 2 = d₁ * d₂`) with
   equality of squarefree parts.
3. Exactness of the computable, factorization-free decision procedure `exactZeroTest`:
   `exactZeroTest terms = true ↔ ∑ t ∈ terms, (t.1 : ℝ) * Real.sqrt t.2 = 0`.
-/

section Besicovitch

/-- The intermediate field `ℚ(√p : p ∈ P) ⊆ ℝ`. -/
noncomputable def sqrtField (P : Finset ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ((fun p : ℕ => Real.sqrt (p : ℝ)) '' (P : Set ℕ))

lemma mem_sqrtField_of_mem {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    Real.sqrt (p : ℝ) ∈ sqrtField P := by
  apply IntermediateField.subset_adjoin
  exact ⟨p, hp, rfl⟩

lemma sqrtField_mono {P Q : Finset ℕ} (h : P ⊆ Q) : sqrtField P ≤ sqrtField Q := by
  rw [sqrtField, IntermediateField.adjoin_le_iff]
  rintro _ ⟨p, hp, rfl⟩
  exact mem_sqrtField_of_mem (h hp)

lemma ratCast_mem_sqrtField (P : Finset ℕ) (q : ℚ) : (q : ℝ) ∈ sqrtField P :=
  (sqrtField P).algebraMap_mem q

lemma natCast_mem_sqrtField (P : Finset ℕ) (n : ℕ) : (n : ℝ) ∈ sqrtField P := by
  have h := ratCast_mem_sqrtField P (n : ℚ)
  rw [Rat.cast_natCast] at h
  exact h

/-- Every element of `ℚ(√r : r ∈ insert p P)` has the form `a + b √p` with `a, b ∈ ℚ(√r : r ∈ P)`. -/
lemma mem_sqrtField_insert {P : Finset ℕ} {p : ℕ} (hp : 0 < p) {x : ℝ}
    (hx : x ∈ sqrtField (insert p P)) :
    ∃ a b : ℝ, a ∈ sqrtField P ∧ b ∈ sqrtField P ∧ x = a + b * Real.sqrt (p : ℝ) := by
  let K := sqrtField P
  let sp := Real.sqrt (p : ℝ)
  have hsp_sq : sp * sp = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hsp_ne : sp ≠ 0 := Real.sqrt_ne_zero'.mpr hp_pos
  -- Build the intermediate field `S = { a + b √p : a, b ∈ K }` directly.
  let S : IntermediateField ℚ ℝ :=
    { carrier := { y : ℝ | ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ y = a + b * sp }
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, K.add_mem ha₁ ha₂, K.add_mem hb₁ hb₂, by ring⟩
      zero_mem' := ⟨0, 0, K.zero_mem, K.zero_mem, by ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂ + (p : ℝ) * (b₁ * b₂), a₁ * b₂ + b₁ * a₂,
          K.add_mem (K.mul_mem ha₁ ha₂) (K.mul_mem (natCast_mem_sqrtField P p) (K.mul_mem hb₁ hb₂)),
          K.add_mem (K.mul_mem ha₁ hb₂) (K.mul_mem hb₁ ha₂), ?_⟩
        calc (a₁ + b₁ * sp) * (a₂ + b₂ * sp)
            = a₁ * a₂ + (b₁ * b₂) * (sp * sp) + (a₁ * b₂ + b₁ * a₂) * sp := by ring
          _ = a₁ * a₂ + (p : ℝ) * (b₁ * b₂) + (a₁ * b₂ + b₁ * a₂) * sp := by rw [hsp_sq]; ring
      one_mem' := ⟨1, 0, K.one_mem, K.zero_mem, by ring⟩
      inv_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        by_cases h0 : a + b * sp = 0
        · rw [h0, inv_zero]
          exact ⟨0, 0, K.zero_mem, K.zero_mem, by ring⟩
        · by_cases hconj : a - b * sp = 0
          · -- Then a = b * sp, so a + b * sp = 2 * b * sp.
            have ha_eq : a = b * sp := sub_eq_zero.mp hconj
            have hb_ne : b ≠ 0 := by
              intro hb0
              apply h0
              rw [ha_eq, hb0]; ring
            refine ⟨0, (2 * b * (p : ℝ))⁻¹, K.zero_mem,
              K.inv_mem (K.mul_mem (K.mul_mem (natCast_mem_sqrtField P 2) hb) (natCast_mem_sqrtField P p)), ?_⟩
            rw [ha_eq]
            have h2b : 2 * b * sp ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb_ne) hsp_ne
            have h2bp : 2 * b * (p : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb_ne) hp_ne
            field_simp [h2b, h2bp]
            nlinarith [hsp_sq]
          · -- Standard rationalization: (a + b √p)⁻¹ = (a - b √p) / (a^2 - p b^2).
            let denom : ℝ := a * a - (p : ℝ) * (b * b)
            have hdenom_eq : (a + b * sp) * (a - b * sp) = denom := by
              dsimp [denom]
              calc (a + b * sp) * (a - b * sp)
                  = a * a - (b * b) * (sp * sp) := by ring
                _ = a * a - (p : ℝ) * (b * b) := by rw [hsp_sq]; ring
            have hdenom_ne : denom ≠ 0 := by
              rw [← hdenom_eq]
              exact mul_ne_zero h0 hconj
            have hdenom_mem : denom ∈ K :=
              K.sub_mem (K.mul_mem ha ha) (K.mul_mem (natCast_mem_sqrtField P p) (K.mul_mem hb hb))
            refine ⟨a * denom⁻¹, (-b) * denom⁻¹,
              K.mul_mem ha (K.inv_mem hdenom_mem),
              K.mul_mem (K.neg_mem hb) (K.inv_mem hdenom_mem), ?_⟩
            symm
            apply eq_inv_of_mul_eq_one_right
            calc (a + b * sp) * (a * denom⁻¹ + -b * denom⁻¹ * sp)
                = ((a + b * sp) * (a - b * sp)) * denom⁻¹ := by ring
              _ = denom * denom⁻¹ := by rw [hdenom_eq]
              _ = 1 := mul_inv_cancel₀ hdenom_ne
      algebraMap_mem' := fun q => ⟨(q : ℝ), 0, K.algebraMap_mem q, K.zero_mem, by simp⟩ }
  have hle : sqrtField (insert p P) ≤ S := by
    rw [sqrtField, IntermediateField.adjoin_le_iff]
    rintro y ⟨r, hr, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert] at hr
    rcases hr with rfl | hrP
    · exact ⟨0, 1, K.zero_mem, K.one_mem, by ring⟩
    · exact ⟨Real.sqrt (r : ℝ), 0, mem_sqrtField_of_mem hrP, K.zero_mem, by ring⟩
  exact hle hx

/-- If `m > 0` is squarefree and divisible by a prime `q`, then `√m ∉ ℚ`. -/
lemma sqrt_not_rat_of_squarefree {m q : ℕ} (hm : Squarefree m) (hq : Nat.Prime q) (hqm : q ∣ m) :
    ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt (m : ℝ) := by
  intro r hr
  have hr2 : (r : ℝ) ^ 2 = (m : ℝ) := by
    rw [hr, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hrq : r ^ 2 = (m : ℚ) := by exact_mod_cast hr2
  have hnum : (r.num : ℤ) ^ 2 = (m : ℤ) * (r.den : ℤ) ^ 2 := by
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hmul : (r.num : ℚ) ^ 2 = (m : ℚ) * (r.den : ℚ) ^ 2 := by
      have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hr_eq, div_pow] at hrq
      exact (div_eq_iff (pow_ne_zero 2 hden_ne)).mp hrq
    exact_mod_cast hmul
  have hnat : r.num.natAbs ^ 2 = m * r.den ^ 2 := by
    have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((m * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hnum
    exact_mod_cast h1
  have hq_num2 : q ∣ r.num.natAbs ^ 2 := by
    rw [hnat]
    exact dvd_mul_of_dvd_left hqm _
  have hq_num : q ∣ r.num.natAbs := hq.dvd_of_dvd_pow hq_num2
  have hq2_num2 : q ^ 2 ∣ r.num.natAbs ^ 2 := pow_dvd_pow_of_dvd hq_num 2
  rw [hnat] at hq2_num2
  have hcop : Nat.Coprime q r.den := by
    have hrc : Nat.Coprime r.num.natAbs r.den := r.reduced
    exact hrc.coprime_dvd_left hq_num
  have hq2_m : q * q ∣ m := by
    have hpow : q ^ 2 ∣ m := ((hcop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hq2_num2
    simpa [sq] using hpow
  exact hq.not_isUnit (hm q hq2_m)

/-- Key induction: for any finite set of primes `P`, if `m > 0` is squarefree and has a prime
divisor `q ∉ P`, then `√m ∉ ℚ(√p : p ∈ P)`. -/
theorem sqrt_not_mem_sqrtField :
    ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
      ∀ {m q : ℕ}, Squarefree m → 0 < m → Nat.Prime q → q ∣ m → q ∉ P →
        Real.sqrt (m : ℝ) ∉ sqrtField P := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ m q hm _ hq hqm _ hmem
    have hbot : sqrtField ∅ = ⊥ := by simp [sqrtField]
    rw [hbot, IntermediateField.mem_bot] at hmem
    rcases hmem with ⟨r, hr⟩
    exact sqrt_not_rat_of_squarefree hm hq hqm r hr
  | @insert p P hp_notMem ih =>
    intro hPrimes m q hm hm_pos hq hqm hq_notMem hmem
    have hp_prime : Nat.Prime p := hPrimes p (Finset.mem_insert_self p P)
    have hP_primes : ∀ r ∈ P, Nat.Prime r :=
      fun r hr => hPrimes r (Finset.mem_insert_of_mem hr)
    have hq_ne_p : q ≠ p := fun h => hq_notMem (h ▸ Finset.mem_insert_self p P)
    have hq_notP : q ∉ P := fun h => hq_notMem (Finset.mem_insert_of_mem h)
    have hsp_notP : Real.sqrt (p : ℝ) ∉ sqrtField P :=
      ih hP_primes hp_prime.squarefree hp_prime.pos hp_prime dvd_rfl hp_notMem
    rcases mem_sqrtField_insert hp_prime.pos hmem with ⟨a, b, ha, hb, hEq⟩
    -- Square both sides: m = (a^2 + p b^2) + (2 a b) √p
    have hsq : (m : ℝ) = a * a + (p : ℝ) * (b * b) + (2 * a * b) * Real.sqrt (p : ℝ) := by
      have h1 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg m)
      have h2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg p)
      calc (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := h1.symm
        _ = (a + b * Real.sqrt (p : ℝ)) * (a + b * Real.sqrt (p : ℝ)) := by rw [hEq]
        _ = a * a + (b * b) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) +
            (2 * a * b) * Real.sqrt (p : ℝ) := by ring
        _ = a * a + (p : ℝ) * (b * b) + (2 * a * b) * Real.sqrt (p : ℝ) := by rw [h2]; ring
    by_cases hab : a ≠ 0 ∧ b ≠ 0
    · -- Then √p ∈ sqrtField P, contradiction!
      have h2ab_ne : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hab.1) hab.2
      have hsp_eq : Real.sqrt (p : ℝ) = ((m : ℝ) - (a * a + (p : ℝ) * (b * b))) / (2 * a * b) := by
        apply eq_div_of_mul_eq h2ab_ne
        linarith [hsq]
      have hsp_in : Real.sqrt (p : ℝ) ∈ sqrtField P := by
        rw [hsp_eq]
        exact (sqrtField P).div_mem
          ((sqrtField P).sub_mem (natCast_mem_sqrtField P m)
            ((sqrtField P).add_mem ((sqrtField P).mul_mem ha ha)
              ((sqrtField P).mul_mem (natCast_mem_sqrtField P p) ((sqrtField P).mul_mem hb hb))))
          ((sqrtField P).mul_mem ((sqrtField P).mul_mem (natCast_mem_sqrtField P 2) ha) hb)
      exact hsp_notP hsp_in
    · rw [not_and_or, not_not, not_not] at hab
      rcases hab with ha0 | hb0
      · -- a = 0, so √m = b * √p.
        rw [ha0, zero_add] at hEq
        by_cases hpm : p ∣ m
        · rcases hpm with ⟨m', hm'⟩
          have hm'_pos : 0 < m' := by
            rcases Nat.eq_zero_or_pos m' with rfl | hpos
            · simp at hm'; omega
            · exact hpos
          have hm'_sf : Squarefree m' := by
            rw [hm'] at hm
            exact hm.of_mul_right
          have hqm' : q ∣ m' := by
            have h1 : q ∣ p * m' := hm' ▸ hqm
            rcases hq.dvd_mul.mp h1 with hqp | hqm'
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp) hq_ne_p
            · exact hqm'
          have hsm'_eq : Real.sqrt (m' : ℝ) = b := by
            have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp_prime.pos)
            have hprod : Real.sqrt (m : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (m' : ℝ) := by
              rw [hm', Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
            rw [hprod] at hEq
            have : Real.sqrt (m' : ℝ) * Real.sqrt (p : ℝ) = b * Real.sqrt (p : ℝ) := by linarith
            exact mul_right_cancel₀ hsp_ne this
          exact ih hP_primes hm'_sf hm'_pos hq hqm' hq_notP (hsm'_eq ▸ hb)
        · -- ¬ p ∣ m, so m' = p * m is squarefree and √(p * m) = p * b ∈ sqrtField P.
          have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hpm
          have hpm_sf : Squarefree (p * m) :=
            (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hm⟩
          have hpm_pos : 0 < p * m := Nat.mul_pos hp_prime.pos hm_pos
          have hqpm : q ∣ p * m := dvd_mul_of_dvd_right hqm p
          have hspm_eq : Real.sqrt ((p * m : ℕ) : ℝ) = (p : ℝ) * b := by
            rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), hEq]
            have h2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg p)
            calc Real.sqrt (p : ℝ) * (b * Real.sqrt (p : ℝ))
                = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * b := by ring
              _ = (p : ℝ) * b := by rw [h2]
          have hpb_mem : (p : ℝ) * b ∈ sqrtField P :=
            (sqrtField P).mul_mem (natCast_mem_sqrtField P p) hb
          exact ih hP_primes hpm_sf hpm_pos hq hqpm hq_notP (hspm_eq ▸ hpb_mem)
      · -- b = 0, so √m = a ∈ sqrtField P.
        rw [hb0, zero_mul, add_zero] at hEq
        exact ih hP_primes hm hm_pos hq hqm hq_notP (hEq ▸ ha)

/-- For any `A ⊆ P`, `√(∏_{p ∈ A} p) ∈ sqrtField P`. -/
lemma sqrt_prod_mem_sqrtField {P A : Finset ℕ} (hAP : A ⊆ P) :
    Real.sqrt ((∏ p ∈ A, p : ℕ) : ℝ) ∈ sqrtField P := by
  induction A using Finset.induction_on with
  | empty =>
    simp [(sqrtField P).one_mem]
  | @insert a A ha ih =>
    have haP : a ∈ P := hAP (Finset.mem_insert_self a A)
    have hA_sub : A ⊆ P := fun x hx => hAP (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
    exact (sqrtField P).mul_mem (mem_sqrtField_of_mem haP) (ih hA_sub)

/-- Square-root Besicovitch theorem over `ℚ`: for any finite set of primes `P`,
the `2^|P|` square roots `A ↦ √(∏_{p ∈ A} p)` are linearly independent over `ℚ`. -/
theorem sqrt_powerset_linearIndependent :
    ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
      LinearIndependent ℚ (fun A : P.powerset => Real.sqrt ((∏ p ∈ A.1, p : ℕ) : ℝ)) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    rw [Fintype.linearIndependent_iff]
    intro g hg A
    have hA : A = ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      exact fun hx => Finset.notMem_empty x (Finset.mem_powerset.mp A.2 hx)
    have hsum : ∑ B : (∅ : Finset ℕ).powerset, (g B : ℝ) * Real.sqrt ((∏ p ∈ B.1, p : ℕ) : ℝ) =
        (g ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩ : ℝ) := by
      rw [Finset.sum_eq_single ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩]
      · simp
      · intro B _ hB
        exfalso; apply hB; ext x
        simp only [Finset.notMem_empty, iff_false]
        exact fun hx => Finset.notMem_empty x (Finset.mem_powerset.mp B.2 hx)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Rat.smul_def] at hg
    rw [hsum] at hg
    rw [hA]
    exact_mod_cast hg
  | @insert p P hp_notMem ih =>
    intro hPrimes
    have hp_prime : Nat.Prime p := hPrimes p (Finset.mem_insert_self p P)
    have hP_primes : ∀ r ∈ P, Nat.Prime r :=
      fun r hr => hPrimes r (Finset.mem_insert_of_mem hr)
    have hsp_notP : Real.sqrt (p : ℝ) ∉ sqrtField P :=
      sqrt_not_mem_sqrtField P hP_primes hp_prime.squarefree hp_prime.pos hp_prime dvd_rfl hp_notMem
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Rat.smul_def] at hg
    -- Split the sum over `(insert p P).powerset` into `A ⊆ P` (without `p`) and `insert p A` (with `p`).
    let g₀ : P.powerset → ℚ := fun A =>
      g ⟨A.1, Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp A.2) (Finset.subset_insert p P))⟩
    let g₁ : P.powerset → ℚ := fun A =>
      g ⟨insert p A.1, Finset.mem_powerset.mpr (Finset.insert_subset_insert p (Finset.mem_powerset.mp A.2))⟩
    let S₀ : ℝ := ∑ A : P.powerset, (g₀ A : ℝ) * Real.sqrt ((∏ r ∈ A.1, r : ℕ) : ℝ)
    let S₁ : ℝ := ∑ A : P.powerset, (g₁ A : ℝ) * Real.sqrt ((∏ r ∈ A.1, r : ℕ) : ℝ)
    have hS₀_mem : S₀ ∈ sqrtField P := by
      apply Subalgebra.sum_mem (sqrtField P).toSubalgebra
      intro A _
      exact (sqrtField P).mul_mem (ratCast_mem_sqrtField P (g₀ A))
        (sqrt_prod_mem_sqrtField (Finset.mem_powerset.mp A.2))
    have hS₁_mem : S₁ ∈ sqrtField P := by
      apply Subalgebra.sum_mem (sqrtField P).toSubalgebra
      intro A _
      exact (sqrtField P).mul_mem (ratCast_mem_sqrtField P (g₁ A))
        (sqrt_prod_mem_sqrtField (Finset.mem_powerset.mp A.2))
    have hsplit : ∑ B : (insert p P).powerset, (g B : ℝ) * Real.sqrt ((∏ r ∈ B.1, r : ℕ) : ℝ) =
        S₀ + S₁ * Real.sqrt (p : ℝ) := by
      have hpart : (Finset.univ : Finset (insert p P).powerset) =
          (Finset.univ.filter fun B : (insert p P).powerset => p ∉ B.1) ∪
          (Finset.univ.filter fun B : (insert p P).powerset => p ∈ B.1) := by
        ext B; by_cases hpB : p ∈ B.1 <;> simp [hpB]
      rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1
      · refine Finset.sum_bij (fun B hB => ⟨B.1, Finset.mem_powerset.mpr (fun x hx => by
            have hnot : p ∉ B.1 := (Finset.mem_filter.mp hB).2
            rcases Finset.mem_insert.mp (Finset.mem_powerset.mp B.2 hx) with rfl | hxP
            · exact absurd hx hnot
            · exact hxP)⟩) ?_ ?_ ?_ ?_
        · intro B hB; exact Finset.mem_univ _
        · intro B₁ _ B₂ _ h; ext x; exact iff_of_eq (congrArg (fun C => x ∈ C.1) h)
        · intro A _
          refine ⟨⟨A.1, Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp A.2) (Finset.subset_insert p P))⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hpA => hp_notMem (Finset.mem_powerset.mp A.2 hpA)⟩
          · rfl
        · intro B _; rfl
      · rw [Finset.sum_mul]
        refine Finset.sum_bij (fun B _ => ⟨B.1.erase p, Finset.mem_powerset.mpr (fun x hx => by
            rcases Finset.mem_erase.mp hx with ⟨hxp, hxB⟩
            rcases Finset.mem_insert.mp (Finset.mem_powerset.mp B.2 hxB) with rfl | hxP
            · exact absurd rfl hxp
            · exact hxP)⟩) ?_ ?_ ?_ ?_
        · intro B _; exact Finset.mem_univ _
        · intro B₁ hB₁ B₂ hB₂ h
          have hp₁ : p ∈ B₁.1 := (Finset.mem_filter.mp hB₁).2
          have hp₂ : p ∈ B₂.1 := (Finset.mem_filter.mp hB₂).2
          have heq : B₁.1.erase p = B₂.1.erase p := congrArg Subtype.val h
          ext x
          by_cases hxp : x = p
          · subst hxp; simp [hp₁, hp₂]
          · have := congrArg (fun S => x ∈ S) heq
            simpa [Finset.mem_erase, hxp] using this
        · intro A _
          refine ⟨⟨insert p A.1, Finset.mem_powerset.mpr (Finset.insert_subset_insert p (Finset.mem_powerset.mp A.2))⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self p A.1⟩
          · ext x
            have hpA : p ∉ A.1 := fun h => hp_notMem (Finset.mem_powerset.mp A.2 h)
            simp [Finset.erase_insert hpA]
        · intro B hB
          have hpB : p ∈ B.1 := (Finset.mem_filter.mp hB).2
          have hins : insert p (B.1.erase p) = B.1 := Finset.insert_erase hpB
          have hg_eq : g₁ ⟨B.1.erase p, Finset.mem_powerset.mpr (fun x hx => by
              rcases Finset.mem_erase.mp hx with ⟨hxp, hxB⟩
              rcases Finset.mem_insert.mp (Finset.mem_powerset.mp B.2 hxB) with rfl | hxP
              · exact absurd rfl hxp
              · exact hxP)⟩ = g B := by
            dsimp [g₁]
            congr 1; exact Subtype.ext hins
          rw [hg_eq]
          have hprod : (∏ r ∈ B.1, r : ℕ) = p * (∏ r ∈ B.1.erase p, r : ℕ) := by
            rw [← Finset.mul_prod_erase B.1 (fun r => r) hpB]
          rw [hprod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
          ring
    rw [hsplit] at hg
    have hS₁_zero : S₁ = 0 := by
      by_contra hne
      have hsp_eq : Real.sqrt (p : ℝ) = -S₀ / S₁ := by
        apply eq_div_of_mul_eq hne
        linarith [hg]
      have hsp_in : Real.sqrt (p : ℝ) ∈ sqrtField P := by
        rw [hsp_eq]
        exact (sqrtField P).div_mem ((sqrtField P).neg_mem hS₀_mem) hS₁_mem
      exact hsp_notP hsp_in
    have hS₀_zero : S₀ = 0 := by
      rw [hS₁_zero, zero_mul, add_zero] at hg
      exact hg
    have hg₀_zero : ∀ A : P.powerset, g₀ A = 0 := by
      have := (Fintype.linearIndependent_iff.mp (ih hP_primes)) g₀
      apply this
      simpa only [Rat.smul_def, smul_eq_mul] using hS₀_zero
    have hg₁_zero : ∀ A : P.powerset, g₁ A = 0 := by
      have := (Fintype.linearIndependent_iff.mp (ih hP_primes)) g₁
      apply this
      simpa only [Rat.smul_def, smul_eq_mul] using hS₁_zero
    intro B
    by_cases hpB : p ∈ B.1
    · let A : P.powerset := ⟨B.1.erase p, Finset.mem_powerset.mpr (fun x hx => by
        rcases Finset.mem_erase.mp hx with ⟨hxp, hxB⟩
        rcases Finset.mem_insert.mp (Finset.mem_powerset.mp B.2 hxB) with rfl | hxP
        · exact absurd rfl hxp
        · exact hxP)⟩
      have hB_eq : B = ⟨insert p A.1, Finset.mem_powerset.mpr (Finset.insert_subset_insert p (Finset.mem_powerset.mp A.2))⟩ := by
        exact Subtype.ext (Finset.insert_erase hpB).symm
      rw [hB_eq]
      exact hg₁_zero A
    · let A : P.powerset := ⟨B.1, Finset.mem_powerset.mpr (fun x hx => by
        rcases Finset.mem_insert.mp (Finset.mem_powerset.mp B.2 hx) with rfl | hxP
        · exact absurd hx hpB
        · exact hxP)⟩
      have hB_eq : B = ⟨A.1, Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp A.2) (Finset.subset_insert p P))⟩ := rfl
      rw [hB_eq]
      exact hg₀_zero A

end Besicovitch

/-! ## Computable Factorization-Free Exact Zero Test (Lemma 4.1) -/

/-- Decidable equivalence relation on positive naturals: `d₁ * d₂` is a perfect square. -/
def sameSquareClass (d₁ d₂ : ℕ) : Bool :=
  Nat.sqrt (d₁ * d₂) ^ 2 == d₁ * d₂

theorem sameSquareClass_iff (d₁ d₂ : ℕ) :
    sameSquareClass d₁ d₂ = true ↔ ∃ k : ℕ, k * k = d₁ * d₂ := by
  unfold sameSquareClass
  simp only [beq_iff_eq, sq]
  constructor
  · intro h
    exact ⟨Nat.sqrt (d₁ * d₂), h⟩
  · rintro ⟨k, hk⟩
    have hsq : Nat.sqrt (d₁ * d₂) = k := by
      rw [← hk, Nat.sqrt_eq]
    rw [hsq, hk]

/-- Computable exact-zero test for `∑ (c, D) ∈ terms, c * √D = 0` without factorization. -/
def exactZeroTest (terms : List (ℚ × ℕ)) : Bool :=
  terms.all fun (_, ds) =>
    let groupSum : ℚ :=
      (terms.filter fun (_, dt) => sameSquareClass dt ds).foldl
        (fun acc (ct, dt) => acc + ct * (Nat.sqrt (dt * ds) : ℚ)) 0
    groupSum == 0

/-! ### Squarefree / Square-Root Decomposition and Exactness of `exactZeroTest` -/

/-- Prime factors of `d` appearing with odd exponent. -/
noncomputable def oddPrimes (d : ℕ) : Finset ℕ :=
  d.primeFactors.filter fun p => d.factorization p % 2 = 1

/-- Squarefree part of `d`. -/
noncomputable def sqFreePart (d : ℕ) : ℕ :=
  ∏ p ∈ oddPrimes d, p

/-- Square-root part of `d`, so that `d = sqFreePart d * (sqRootPart d)^2`. -/
noncomputable def sqRootPart (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)

lemma oddPrimes_subset_primeFactors (d : ℕ) : oddPrimes d ⊆ d.primeFactors :=
  Finset.filter_subset _ _

lemma mem_oddPrimes_iff {d p : ℕ} : p ∈ oddPrimes d ↔ d.factorization p % 2 = 1 := by
  unfold oddPrimes
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hne : d.factorization p ≠ 0 := by omega
    exact Nat.mem_primeFactors.mpr (by
      have hsupp := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hsupp
      exact Nat.mem_primeFactors.mp hsupp)

lemma sqFreePart_pos (d : ℕ) : 0 < sqFreePart d := by
  unfold sqFreePart
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (oddPrimes_subset_primeFactors d hp)).pos

lemma sqRootPart_pos (d : ℕ) : 0 < sqRootPart d := by
  unfold sqRootPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma eq_sqFreePart_mul_sqRootPart_sq {d : ℕ} (hd : 0 < d) :
    d = sqFreePart d * sqRootPart d ^ 2 := by
  have hfac := Nat.prod_factorization_pow_eq_self hd.ne'
  conv_lhs => rw [← hfac]
  rw [Finsupp.prod]
  rw [Nat.support_factorization]
  unfold sqFreePart sqRootPart oddPrimes
  rw [← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hdiv : d.factorization p = d.factorization p % 2 + 2 * (d.factorization p / 2) :=
    (Nat.mod_add_div (d.factorization p) 2).symm
  rcases Nat.mod_two_eq_zero_or_one (d.factorization p) with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte, one_mul]
    rw [← pow_mul, mul_comm]
    conv_lhs => rw [hdiv, h0, zero_add]
  · simp only [h1, ↓reduceIte]
    rw [← pow_mul, mul_comm (d.factorization p / 2) 2, ← pow_succ']
    conv_lhs => rw [hdiv, h1]
    ring_nf

lemma sqrt_eq_sqRootPart_mul_sqrt_sqFreePart {d : ℕ} (hd : 0 < d) :
    Real.sqrt (d : ℝ) = (sqRootPart d : ℝ) * Real.sqrt ((sqFreePart d : ℕ) : ℝ) := by
  conv_lhs => rw [eq_sqFreePart_mul_sqRootPart_sq hd]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

lemma sameSquareClass_iff_oddPrimes_eq {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    sameSquareClass d₁ d₂ = true ↔ oddPrimes d₁ = oddPrimes d₂ := by
  rw [sameSquareClass_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk
      exact (Nat.mul_pos h₁ h₂).ne' hk.symm
    ext p
    rw [mem_oddPrimes_iff, mem_oddPrimes_iff]
    have hfac : (k * k).factorization p = (d₁ * d₂).factorization p := congrArg (fun n => n.factorization p) hk
    rw [Nat.factorization_mul hk_ne hk_ne, Nat.factorization_mul h₁.ne' h₂.ne'] at hfac
    simp only [Finsupp.add_apply] at hfac
    omega
  · intro heq
    have hsf : sqFreePart d₁ = sqFreePart d₂ := by
      unfold sqFreePart; rw [heq]
    refine ⟨sqFreePart d₁ * sqRootPart d₁ * sqRootPart d₂, ?_⟩
    conv_rhs => rw [eq_sqFreePart_mul_sqRootPart_sq h₁, eq_sqFreePart_mul_sqRootPart_sq h₂, ← hsf]
    ring

lemma natSqrt_mul_of_sameSquareClass {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hs : sameSquareClass d₁ d₂ = true) :
    Nat.sqrt (d₁ * d₂) = sqFreePart d₂ * sqRootPart d₁ * sqRootPart d₂ := by
  have heq := (sameSquareClass_iff_oddPrimes_eq h₁ h₂).mp hs
  have hsf : sqFreePart d₁ = sqFreePart d₂ := by unfold sqFreePart; rw [heq]
  have hmul : d₁ * d₂ = (sqFreePart d₂ * sqRootPart d₁ * sqRootPart d₂) *
      (sqFreePart d₂ * sqRootPart d₁ * sqRootPart d₂) := by
    conv_lhs => rw [eq_sqFreePart_mul_sqRootPart_sq h₁, eq_sqFreePart_mul_sqRootPart_sq h₂, hsf]
    ring
  rw [hmul, Nat.sqrt_eq]

lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- **Lemma 4.1 (Exact Zero Testing without Factorization).**
For any list of rational-weighted square roots `(c_t, D_t)` with `D_t > 0`,
`exactZeroTest` returns `true` if and only if `∑ c_t √D_t = 0`. -/
theorem exactZeroTest_iff (terms : List (ℚ × ℕ)) (hpos : ∀ t ∈ terms, 0 < t.2) :
    exactZeroTest terms = true ↔
      (terms.map fun t => (t.1 : ℝ) * Real.sqrt (t.2 : ℝ)).sum = 0 := by
  -- Collect all prime factors of all `D_t` in `terms`.
  let P : Finset ℕ := terms.foldr (fun t acc => t.2.primeFactors ∪ acc) ∅
  have hP_sub : ∀ t ∈ terms, t.2.primeFactors ⊆ P := by
    suffices ∀ (l : List (ℚ × ℕ)) (t : ℚ × ℕ), t ∈ l →
        t.2.primeFactors ⊆ l.foldr (fun t acc => t.2.primeFactors ∪ acc) ∅ from this terms
    intro l t ht
    induction l with
    | nil => cases ht
    | cons a l ih =>
      simp only [List.mem_cons] at ht
      rcases ht with rfl | htl
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (ih htl) Finset.subset_union_right
  have hP_primes : ∀ p ∈ P, Nat.Prime p := by
    suffices ∀ (l : List (ℚ × ℕ)) (p : ℕ),
        p ∈ l.foldr (fun t acc => t.2.primeFactors ∪ acc) ∅ → Nat.Prime p from this terms
    intro l p hp
    induction l with
    | nil => exact absurd hp (Finset.notMem_empty p)
    | cons a l ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hp
      rcases hp with hpa | hpl
      · exact Nat.prime_of_mem_primeFactors hpa
      · exact ih hpl
  -- Group coefficient `g A : ℚ` for each subset `A ⊆ P`.
  let g : P.powerset → ℚ := fun A =>
    ((terms.filter fun t => decide (oddPrimes t.2 = A.1)).map
      fun t => t.1 * (sqRootPart t.2 : ℚ)).sum
  -- Show the real sum equals `∑ A : P.powerset, (g A : ℝ) * √(∏ p ∈ A, p)`.
  have hsum_eq : (terms.map fun t => (t.1 : ℝ) * Real.sqrt (t.2 : ℝ)).sum =
      ∑ A : P.powerset, (g A : ℝ) * Real.sqrt ((∏ p ∈ A.1, p : ℕ) : ℝ) := by
    have hstep : ∀ (l : List (ℚ × ℕ)), (∀ t ∈ l, 0 < t.2 ∧ oddPrimes t.2 ⊆ P) →
        (l.map fun t => (t.1 : ℝ) * Real.sqrt (t.2 : ℝ)).sum =
        ∑ A : P.powerset,
          (((l.filter fun t => decide (oddPrimes t.2 = A.1)).map
              fun t => t.1 * (sqRootPart t.2 : ℚ)).sum : ℝ) *
            Real.sqrt ((∏ p ∈ A.1, p : ℕ) : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a (List.mem_cons_self ..)
        have ht : ∀ x ∈ t, 0 < x.2 ∧ oddPrimes x.2 ⊆ P :=
          fun x hx => hl x (List.mem_cons_of_mem a hx)
        simp only [List.map_cons, List.sum_cons, ih ht]
        let A₀ : P.powerset := ⟨oddPrimes a.2, Finset.mem_powerset.mpr ha.2⟩
        have hterm : (a.1 : ℝ) * Real.sqrt (a.2 : ℝ) =
            ∑ A : P.powerset,
              (if oddPrimes a.2 = A.1 then ((a.1 * (sqRootPart a.2 : ℚ) : ℚ) : ℝ) else 0) *
                Real.sqrt ((∏ p ∈ A.1, p : ℕ) : ℝ) := by
          rw [Finset.sum_eq_single A₀]
          · simp only [A₀, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast]
            rw [sqrt_eq_sqRootPart_mul_sqrt_sqFreePart ha.1]
            unfold sqFreePart; ring
          · intro B _ hBA
            have hne : oddPrimes a.2 ≠ B.1 := fun h => hBA (Subtype.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ A₀) h
        rw [hterm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro A _
        rw [List.filter_cons]
        by_cases hA : oddPrimes a.2 = A.1
        · simp only [hA, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, Rat.cast_add]
          ring
        · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    exact hstep terms (fun t ht => ⟨hpos t ht, Finset.Subset.trans (oddPrimes_subset_primeFactors t.2) (hP_sub t ht)⟩)
  -- Relate `exactZeroTest terms = true` to `∀ A : P.powerset, g A = 0`.
  have hli := Fintype.linearIndependent_iff.mp (sqrt_powerset_linearIndependent P hP_primes)
  rw [hsum_eq]
  constructor
  · intro htest
    have hg0 : ∀ A : P.powerset, g A = 0 := by
      intro A
      by_cases hex : ∃ s ∈ terms, oddPrimes s.2 = A.1
      · rcases hex with ⟨⟨cs, ds⟩, hs_mem, hs_eq⟩
        have hds_pos : 0 < ds := hpos (cs, ds) hs_mem
        unfold exactZeroTest at htest
        rw [List.all_eq_true] at htest
        have hgs := htest (cs, ds) hs_mem
        simp only [beq_iff_eq] at hgs
        rw [foldl_add_eq_sum, zero_add] at hgs
        have hfilt : (terms.filter fun t => sameSquareClass t.2 ds) =
            (terms.filter fun t => decide (oddPrimes t.2 = A.1)) := by
          apply List.filter_congr
          intro t ht
          have ht_pos : 0 < t.2 := hpos t ht
          rw [Bool.eq_iff_iff, sameSquareClass_iff_oddPrimes_eq ht_pos hds_pos, decide_eq_true_iff, hs_eq]
        have hmap : ((terms.filter fun t => sameSquareClass t.2 ds).map
            fun t => t.1 * (Nat.sqrt (t.2 * ds) : ℚ)).sum =
            ((sqFreePart ds * sqRootPart ds : ℕ) : ℚ) * g A := by
          dsimp only [g]
          rw [← hfilt]
          have hscale : ∀ (l : List (ℚ × ℕ)),
              (∀ t ∈ l, 0 < t.2 ∧ sameSquareClass t.2 ds = true) →
              (l.map fun t => t.1 * (Nat.sqrt (t.2 * ds) : ℚ)).sum =
              ((sqFreePart ds * sqRootPart ds : ℕ) : ℚ) *
                (l.map fun t => t.1 * (sqRootPart t.2 : ℚ)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              have ha := hl a (List.mem_cons_self ..)
              have ht := fun x hx => hl x (List.mem_cons_of_mem a hx)
              simp only [List.map_cons, List.sum_cons, ih ht]
              rw [natSqrt_mul_of_sameSquareClass ha.1 hds_pos ha.2]
              push_cast; ring
          exact hscale _ (fun t ht => by
            rcases List.mem_filter.mp ht with ⟨htm, hts⟩
            exact ⟨hpos t htm, hts⟩)
        rw [hmap] at hgs
        have hc_ne : ((sqFreePart ds * sqRootPart ds : ℕ) : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos (sqFreePart_pos ds) (sqRootPart_pos ds)).ne'
        exact (mul_eq_zero.mp hgs).resolve_left hc_ne
      · push Not at hex
        have hfilt_nil : (terms.filter fun t => decide (oddPrimes t.2 = A.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht
          simp [hex t ht]
        simp [g, hfilt_nil]
    apply Finset.sum_eq_zero
    intro A _
    rw [hg0 A]; simp
  · intro hsum0
    have hg0 : ∀ A : P.powerset, g A = 0 := by
      apply hli
      simpa only [Rat.smul_def] using hsum0
    unfold exactZeroTest
    rw [List.all_eq_true]
    rintro ⟨cs, ds⟩ hs_mem
    have hds_pos : 0 < ds := hpos (cs, ds) hs_mem
    let A : P.powerset := ⟨oddPrimes ds, Finset.mem_powerset.mpr
      (Finset.Subset.trans (oddPrimes_subset_primeFactors ds) (hP_sub (cs, ds) hs_mem))⟩
    simp only [beq_iff_eq]
    rw [foldl_add_eq_sum, zero_add]
    have hfilt : (terms.filter fun t => sameSquareClass t.2 ds) =
        (terms.filter fun t => decide (oddPrimes t.2 = A.1)) := by
      apply List.filter_congr
      intro t ht
      rw [Bool.eq_iff_iff, sameSquareClass_iff_oddPrimes_eq (hpos t ht) hds_pos, decide_eq_true_iff]
    have hmap : ((terms.filter fun t => sameSquareClass t.2 ds).map
        fun t => t.1 * (Nat.sqrt (t.2 * ds) : ℚ)).sum =
        ((sqFreePart ds * sqRootPart ds : ℕ) : ℚ) * g A := by
      dsimp only [g]
      rw [← hfilt]
      have hscale : ∀ (l : List (ℚ × ℕ)),
          (∀ t ∈ l, 0 < t.2 ∧ sameSquareClass t.2 ds = true) →
          (l.map fun t => t.1 * (Nat.sqrt (t.2 * ds) : ℚ)).sum =
          ((sqFreePart ds * sqRootPart ds : ℕ) : ℚ) *
            (l.map fun t => t.1 * (sqRootPart t.2 : ℚ)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hl a (List.mem_cons_self ..)
          have ht := fun x hx => hl x (List.mem_cons_of_mem a hx)
          simp only [List.map_cons, List.sum_cons, ih ht]
          rw [natSqrt_mul_of_sameSquareClass ha.1 hds_pos ha.2]
          push_cast; ring
      exact hscale _ (fun t ht => by
        rcases List.mem_filter.mp ht with ⟨htm, hts⟩
        exact ⟨hpos t htm, hts⟩)
    rw [hmap, hg0 A, mul_zero]

end ConnLean
