import ConnLean.Variants.VariantUpperCert
import ConnLean.Encoding

/-!
# Direct Polynomial-Size `PLLETRInstance` Encoding of `VariantCert`

This file constructs a direct, 100% computable, polynomial-size reduction
`variantNormToPLLETR (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) : PLLETRInstance`
and `variantToPLLETR (allowRefl reqSimple : Bool) (inst : ConnInstance) : PLLETRInstance`,
without `BoolCircuit` or `CircuitBuilder`, and proves:
1. `variantNormToPLLETR_accepted_iff` and `variantToPLLETR_accepted_iff`
2. `variantNormToPLLETR_n_bound` and `variantNormToPLLETR_size_bound`
   (polynomial in `Sized.bitSize N` and `(encodeNormalizedConn N).length`),
   plus `variantToPLLETR_size_bound` (polynomial in `Sized.bitSize inst`).
-/

namespace ConnLean

/-! ## Section 1: Uniform Coordinate & Integer Bit-Width Bounds -/

section Bounds

private lemma vf_lt_two_pow_natBitLen (n : ℕ) : n < 2 ^ natBitLen n := by
  unfold natBitLen
  exact Nat.lt_pow_succ_log_self (by norm_num) n

private lemma vf_natBitLen_pos (n : ℕ) : 1 ≤ natBitLen n := by
  unfold natBitLen; omega

private lemma vf_natBitLen_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

private lemma vf_natBitLen_le_self_add_one (a : ℕ) : natBitLen a ≤ a + 1 := by
  unfold natBitLen
  have h : Nat.log 2 a ≤ a := Nat.log_le_self 2 a
  omega

private lemma vf_list_le_foldr_max : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by cases hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (vf_list_le_foldr_max l hx) (le_max_right _ _)

/-- Uniform coordinate bound on all edge endpoints and triangle vertices of `N` (at least `1`). -/
def vertBound (N : NormalizedConnInstance) : ℕ :=
  max
    (1 + ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).edges.map fun e =>
        max (max e.a.re.natAbs e.a.im.natAbs) (max e.b.re.natAbs e.b.im.natAbs)).foldr max 0)
    (1 + ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).triangles.flatMap fun Δ =>
        (List.finRange 3).map fun q =>
          max (Δ.v q).re.natAbs (Δ.v q).im.natAbs).foldr max 0)

lemma one_le_vertBound (N : NormalizedConnInstance) : 1 ≤ vertBound N := by
  unfold vertBound
  exact le_trans (Nat.le_add_right 1 _) (le_max_left _ _)

lemma edge_vert_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin (N.withRefl τ).n) (e : IntEdge) (he : e ∈ ((N.withRefl τ).pieces i).edges) :
    e.a.re.natAbs ≤ vertBound N ∧ e.a.im.natAbs ≤ vertBound N ∧
    e.b.re.natAbs ≤ vertBound N ∧ e.b.im.natAbs ≤ vertBound N := by
  have hmem0 : ∃ e₀ ∈ (N.pieces i).edges,
      ((e.a.re.natAbs = e₀.a.re.natAbs ∧ e.a.im.natAbs = e₀.a.im.natAbs) ∧
       (e.b.re.natAbs = e₀.b.re.natAbs ∧ e.b.im.natAbs = e₀.b.im.natAbs)) ∨
      ((e.a.re.natAbs = e₀.b.re.natAbs ∧ e.a.im.natAbs = e₀.b.im.natAbs) ∧
       (e.b.re.natAbs = e₀.a.re.natAbs ∧ e.b.im.natAbs = e₀.a.im.natAbs)) := by
    dsimp only [NormalizedConnInstance.withRefl] at he
    split_ifs at he
    · simp only [NormalizedPolygon.reflectY, List.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      refine ⟨e₀, he₀, Or.inr ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩⟩ <;>
        simp [IntEdge.reflectY, GaussianInt.conj, Int.natAbs_neg]
    · exact ⟨e, he, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  rcases hmem0 with ⟨e₀, he₀, h⟩
  have hle : max (max e₀.a.re.natAbs e₀.a.im.natAbs) (max e₀.b.re.natAbs e₀.b.im.natAbs) ≤
      vertBound N := by
    have hmemL :
        max (max e₀.a.re.natAbs e₀.a.im.natAbs) (max e₀.b.re.natAbs e₀.b.im.natAbs) ∈
          ((List.finRange N.n).flatMap fun j =>
            (N.pieces j).edges.map fun e =>
              max (max e.a.re.natAbs e.a.im.natAbs) (max e.b.re.natAbs e.b.im.natAbs)) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
    unfold vertBound
    exact le_trans (vf_list_le_foldr_max _ hmemL) (le_trans (Nat.le_add_left _ 1) (le_max_left _ _))
  have ha0 : e₀.a.re.natAbs ≤ vertBound N ∧ e₀.a.im.natAbs ≤ vertBound N :=
    ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hle),
     le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hle)⟩
  have hb0 : e₀.b.re.natAbs ≤ vertBound N ∧ e₀.b.im.natAbs ≤ vertBound N :=
    ⟨le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle),
     le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle)⟩
  rcases h with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ | ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  · exact ⟨ha1 ▸ ha0.1, ha2 ▸ ha0.2, hb1 ▸ hb0.1, hb2 ▸ hb0.2⟩
  · exact ⟨ha1 ▸ hb0.1, ha2 ▸ hb0.2, hb1 ▸ ha0.1, hb2 ▸ ha0.2⟩

lemma tri_vert_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin (N.withRefl τ).n) (Δ : IntTriangle) (hΔ : Δ ∈ ((N.withRefl τ).pieces i).triangles)
    (q : Fin 3) :
    (Δ.v q).re.natAbs ≤ vertBound N ∧ (Δ.v q).im.natAbs ≤ vertBound N := by
  have hmem0 : ∃ Δ₀ ∈ (N.pieces i).triangles, ∃ q₀ : Fin 3,
      (Δ.v q).re.natAbs = (Δ₀.v q₀).re.natAbs ∧ (Δ.v q).im.natAbs = (Δ₀.v q₀).im.natAbs := by
    dsimp only [NormalizedConnInstance.withRefl] at hΔ
    split_ifs at hΔ
    · simp only [NormalizedPolygon.reflectY, List.mem_map] at hΔ
      rcases hΔ with ⟨Δ₀, hΔ₀, rfl⟩
      fin_cases q
      · exact ⟨Δ₀, hΔ₀, 0, rfl, by simp [IntTriangle.reflectY, GaussianInt.conj, Int.natAbs_neg]⟩
      · exact ⟨Δ₀, hΔ₀, 2, rfl, by simp [IntTriangle.reflectY, GaussianInt.conj, Int.natAbs_neg]⟩
      · exact ⟨Δ₀, hΔ₀, 1, rfl, by simp [IntTriangle.reflectY, GaussianInt.conj, Int.natAbs_neg]⟩
    · exact ⟨Δ, hΔ, q, rfl, rfl⟩
  rcases hmem0 with ⟨Δ₀, hΔ₀, q₀, hre, him⟩
  have hle : max (Δ₀.v q₀).re.natAbs (Δ₀.v q₀).im.natAbs ≤ vertBound N := by
    have hmemL : max (Δ₀.v q₀).re.natAbs (Δ₀.v q₀).im.natAbs ∈
        ((List.finRange N.n).flatMap fun j =>
          (N.pieces j).triangles.flatMap fun Δ' =>
            (List.finRange 3).map fun q' => max (Δ'.v q').re.natAbs (Δ'.v q').im.natAbs) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_flatMap.mpr ⟨Δ₀, hΔ₀, List.mem_map.mpr ⟨q₀, List.mem_finRange q₀, rfl⟩⟩⟩
    unfold vertBound
    exact le_trans (vf_list_le_foldr_max _ hmemL) (le_trans (Nat.le_add_left _ 1) (le_max_right _ _))
  rw [hre, him]
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

/-- Uniform two's-complement bit-width for all signed integer slots of `N`. -/
def variantIntWidth (N : NormalizedConnInstance) : ℕ :=
  let n := N.n
  let d := 2 * n - 1
  let bG := natBitLen (geomBound N)
  let bV := natBitLen (vertBound N)
  let bB := natBitLen (refinedMaxEntry N)
  let bD := natBitLen d
  10 + (d + 2) * (bD + bB + 1) + (5 * n + 4) * (n * (bG + 1) + 1) + bG + bV

lemma two_le_variantIntWidth (N : NormalizedConnInstance) : 2 ≤ variantIntWidth N := by
  unfold variantIntWidth
  dsimp only
  omega

lemma one_le_variantIntWidth (N : NormalizedConnInstance) : 1 ≤ variantIntWidth N :=
  le_trans (by decide) (two_le_variantIntWidth N)

lemma signed_lt_of_natAbs_lt {z : ℤ} {M : ℕ} (h : z.natAbs < M) :
    -(M : ℤ) ≤ z ∧ z < (M : ℤ) := by
  have h1 : |z| < (M : ℤ) := by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr h
  exact ⟨by linarith [abs_nonneg z, neg_abs_le z], lt_of_le_of_lt (le_abs_self z) h1⟩

/-- Every intermediate integer bound for `N` fits strictly inside `(-2^(W-1), 2^(W-1))`. -/
lemma variantIntWidth_master_bound (N : NormalizedConnInstance) :
    let n := N.n
    let d := 2 * n - 1
    let G := geomBound N
    let V := vertBound N
    let B := refinedMaxEntry N
    let Zb := (4 * G ^ 2) ^ n
    let Bnum := 16 * Zb ^ 2 * G * V
    let W := variantIntWidth N
    (d * B + 1) ^ 2 * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ n < 2 ^ (W - 1) := by
  intro n d G V B Zb Bnum W
  set bG := natBitLen G
  set bV := natBitLen V
  set bB := natBitLen B
  set bD := natBitLen d
  have hd_lt : d < 2 ^ bD := vf_lt_two_pow_natBitLen d
  have hB_lt : B < 2 ^ bB := vf_lt_two_pow_natBitLen B
  have hG_lt : G < 2 ^ bG := vf_lt_two_pow_natBitLen G
  have hV_lt : V < 2 ^ bV := vf_lt_two_pow_natBitLen V
  have hdB_lt : d * B + 1 ≤ 2 ^ (bD + bB + 1) := by
    have hmul : d * B < 2 ^ (bD + bB) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hd_lt hB_lt
    have hpow : 2 ^ (bD + bB) ≤ 2 ^ (bD + bB + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    exact le_trans (Nat.succ_le_of_lt hmul) hpow
  have hdB_pow : (d * B + 1) ^ 2 * (d * B) ^ d ≤ 2 ^ ((d + 2) * (bD + bB + 1)) := by
    have h1 : (d * B + 1) ^ 2 ≤ (2 ^ (bD + bB + 1)) ^ 2 := Nat.pow_le_pow_left hdB_lt 2
    have h2 : (d * B) ^ d ≤ (2 ^ (bD + bB + 1)) ^ d :=
      Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ 1) hdB_lt) d
    calc (d * B + 1) ^ 2 * (d * B) ^ d
        ≤ (2 ^ (bD + bB + 1)) ^ 2 * (2 ^ (bD + bB + 1)) ^ d := Nat.mul_le_mul h1 h2
      _ = (2 ^ (bD + bB + 1)) ^ (d + 2) := by rw [← pow_add, add_comm 2 d]
      _ = 2 ^ ((d + 2) * (bD + bB + 1)) := by rw [← pow_mul, mul_comm]
  have hZb_lt : Zb < 2 ^ (2 * n * (bG + 1)) := by
    have h4G : 4 * G ^ 2 < 2 ^ (2 * (bG + 1)) := by
      have hG2 : G ^ 2 < (2 ^ bG) ^ 2 := Nat.pow_lt_pow_left hG_lt (by norm_num)
      have h4 : 4 * (2 ^ bG) ^ 2 = 2 ^ (2 * (bG + 1)) := by
        calc 4 * (2 ^ bG) ^ 2 = 2 ^ 2 * 2 ^ (2 * bG) := by
              rw [← pow_mul, mul_comm bG 2]; norm_num
          _ = 2 ^ (2 * (bG + 1)) := by rw [← pow_add]; congr 1; ring
      nlinarith
    have hn_pos : 0 < n := N.hn
    calc Zb = (4 * G ^ 2) ^ n := rfl
      _ < (2 ^ (2 * (bG + 1))) ^ n := Nat.pow_lt_pow_left h4G (by omega)
      _ = 2 ^ (2 * n * (bG + 1)) := by rw [← pow_mul]; congr 1; ring
  have h2Z2_lt : 2 * Zb ^ 2 < 2 ^ (4 * (n * (bG + 1) + 1)) := by
    have h1 : 2 * Zb ^ 2 < 2 ^ (1 + 4 * n * (bG + 1)) := by
      have hZ2 : Zb ^ 2 < 2 ^ (4 * n * (bG + 1)) := by
        calc Zb ^ 2 < (2 ^ (2 * n * (bG + 1))) ^ 2 := Nat.pow_lt_pow_left hZb_lt (by norm_num)
          _ = 2 ^ (4 * n * (bG + 1)) := by rw [← pow_mul]; congr 1; ring
      rw [pow_add, pow_one]
      exact Nat.mul_lt_mul_of_pos_left hZ2 (by norm_num)
    have hexp : 1 + 4 * n * (bG + 1) ≤ 4 * (n * (bG + 1) + 1) := by
      have : 4 * (n * (bG + 1) + 1) = 4 * n * (bG + 1) + 4 := by ring
      clear hZb_lt h1 hd_lt hB_lt hG_lt hV_lt hdB_lt hdB_pow
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hexp)
  have h2Z2_pow : (2 * Zb ^ 2) ^ n ≤ 2 ^ (4 * n * (n * (bG + 1) + 1)) := by
    calc (2 * Zb ^ 2) ^ n
        ≤ (2 ^ (4 * (n * (bG + 1) + 1))) ^ n := Nat.pow_le_pow_left (le_of_lt h2Z2_lt) n
      _ = 2 ^ (4 * n * (n * (bG + 1) + 1)) := by rw [← pow_mul]; congr 1; ring
  have hBnum_lt : Bnum < 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV) := by
    have hBnum_eq : Bnum = 8 * (2 * Zb ^ 2) * G * V := by dsimp only [Bnum]; ring
    rw [hBnum_eq]
    have h1 : 8 * (2 * Zb ^ 2) < 2 ^ (3 + 4 * (n * (bG + 1) + 1)) := by
      rw [pow_add, show (2 ^ 3 : ℕ) = 8 by norm_num]
      exact Nat.mul_lt_mul_of_pos_left h2Z2_lt (by norm_num)
    have h2 : 8 * (2 * Zb ^ 2) * G < 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h1 hG_lt
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt h2 hV_lt
  have hW_eq : W - 1 =
      9 + (d + 2) * (bD + bB + 1) + (5 * n + 4) * (n * (bG + 1) + 1) + bG + bV := by
    dsimp only [W, variantIntWidth, n, d, G, V, B, bG, bV, bB, bD]
    clear hd_lt hB_lt hG_lt hV_lt hdB_lt hdB_pow hZb_lt h2Z2_lt h2Z2_pow hBnum_lt
    omega
  have hmul1 : (d * B + 1) ^ 2 * (d * B) ^ d * Bnum <
      2 ^ ((d + 2) * (bD + bB + 1)) * 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV) := by
    have hpow_pos : 0 < 2 ^ ((d + 2) * (bD + bB + 1)) := Nat.two_pow_pos _
    calc (d * B + 1) ^ 2 * (d * B) ^ d * Bnum
        ≤ 2 ^ ((d + 2) * (bD + bB + 1)) * Bnum := Nat.mul_le_mul_right Bnum hdB_pow
      _ < 2 ^ ((d + 2) * (bD + bB + 1)) * 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV) :=
          Nat.mul_lt_mul_of_pos_left hBnum_lt hpow_pos
  have hmul2 : (d * B + 1) ^ 2 * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ n <
      2 ^ ((d + 2) * (bD + bB + 1)) * 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV) *
        2 ^ (4 * n * (n * (bG + 1) + 1)) := by
    have hZb_pos : 0 < Zb :=
      Nat.pow_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (one_le_geomBound N)))
    have h2z_pos : 0 < (2 * Zb ^ 2) ^ n :=
      Nat.pow_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos hZb_pos))
    calc (d * B + 1) ^ 2 * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ n
        < (2 ^ ((d + 2) * (bD + bB + 1)) * 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV)) *
            (2 * Zb ^ 2) ^ n :=
          Nat.mul_lt_mul_of_pos_right hmul1 h2z_pos
      _ ≤ (2 ^ ((d + 2) * (bD + bB + 1)) * 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV)) *
            2 ^ (4 * n * (n * (bG + 1) + 1)) :=
          Nat.mul_le_mul_left _ h2Z2_pow
  have hpow_eq : 2 ^ ((d + 2) * (bD + bB + 1)) * 2 ^ (3 + 4 * (n * (bG + 1) + 1) + bG + bV) *
      2 ^ (4 * n * (n * (bG + 1) + 1)) =
      2 ^ (3 + (d + 2) * (bD + bB + 1) + (4 * n + 4) * (n * (bG + 1) + 1) + bG + bV) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hexp_le : 3 + (d + 2) * (bD + bB + 1) + (4 * n + 4) * (n * (bG + 1) + 1) + bG + bV ≤ W - 1 := by
    rw [hW_eq]
    have h4n : 4 * n + 4 ≤ 5 * n + 4 := by
      clear hmul1 hmul2 hpow_eq hBnum_lt h2Z2_pow h2Z2_lt hZb_lt hdB_pow hdB_lt hd_lt hB_lt hG_lt hV_lt
      omega
    have hm := Nat.mul_le_mul_right (n * (bG + 1) + 1) h4n
    clear hmul1 hmul2 hpow_eq hBnum_lt h2Z2_pow h2Z2_lt hZb_lt hdB_pow hdB_lt hd_lt hB_lt hG_lt hV_lt
    omega
  rw [hpow_eq] at hmul2
  exact lt_of_lt_of_le hmul2 (Nat.pow_le_pow_right (by norm_num) hexp_le)

end Bounds

/-! ## Section 2: Uniform Block Variable Layout (`mkVar` and Accessors) -/

section VarLayout

/-- Offset of block `b : Fin K` given block sizes `sz : Fin K → ℕ`. -/
def blockOffset {K : ℕ} (sz : Fin K → ℕ) (b : Fin K) : ℕ :=
  ((List.finRange b.1).map fun i => sz ⟨i.1, Nat.lt_trans i.2 b.2⟩).sum

/-- Total number of variables across all blocks `0 .. K-1`. -/
def totalVars {K : ℕ} (sz : Fin K → ℕ) : ℕ :=
  ((List.finRange K).map sz).sum

private lemma blockOffset_add_sz_le_prefix {K : ℕ} (sz : Fin K → ℕ) (m : ℕ) (hm : m ≤ K)
    (b : Fin K) (hb : b.1 < m) :
    blockOffset sz b + sz b ≤
      ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).sum := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hsplit : ((List.finRange (m + 1)).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
        ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩) ++
          [sz ⟨m, hm⟩] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_map, List.length_finRange] at hi1
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi])]
          simp
        · have hieq : i = m := by omega
          subst hieq
          rw [List.getElem_append_right (by simp)]
          simp
    rw [hsplit, List.sum_append, List.sum_singleton]
    by_cases hbm : b.1 < m
    · exact le_trans (ih (by omega) hbm) (Nat.le_add_right _ _)
    · have hbm' : b.1 = m := by omega
      have hbeq : b = ⟨m, hm⟩ := Fin.ext hbm'
      subst hbeq
      have h1 : blockOffset sz ⟨m, hm⟩ =
          ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum := rfl
      rw [h1]

lemma blockOffset_add_sz_le {K : ℕ} (sz : Fin K → ℕ) (b : Fin K) :
    blockOffset sz b + sz b ≤ totalVars sz := by
  have h := blockOffset_add_sz_le_prefix sz K le_rfl b b.2
  simpa [totalVars, Fin.eta] using h

lemma blockOffset_add_sz_le_of_lt {K : ℕ} (sz : Fin K → ℕ) {b₁ b₂ : Fin K} (h : b₁ < b₂) :
    blockOffset sz b₁ + sz b₁ ≤ blockOffset sz b₂ :=
  blockOffset_add_sz_le_prefix sz b₂.1 (le_of_lt b₂.2) b₁ h

/-- Variable index for offset `idx` inside block `b`. -/
def mkVar {K : ℕ} (sz : Fin K → ℕ) (b : Fin K) (idx : Fin (sz b)) : Fin (totalVars sz) :=
  ⟨blockOffset sz b + idx.1,
    lt_of_lt_of_le (Nat.add_lt_add_left idx.2 _) (blockOffset_add_sz_le sz b)⟩

lemma mkVar_inj {K : ℕ} (sz : Fin K → ℕ) {b₁ b₂ : Fin K}
    {i₁ : Fin (sz b₁)} {i₂ : Fin (sz b₂)}
    (h : mkVar sz b₁ i₁ = mkVar sz b₂ i₂) :
    b₁ = b₂ ∧ i₁.1 = i₂.1 := by
  have hv := congr_arg Fin.val h
  simp only [mkVar] at hv
  rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · have hle := blockOffset_add_sz_le_of_lt sz hlt
    have hi1 := i₁.2
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · have hle := blockOffset_add_sz_le_of_lt sz hgt
    have hi2 := i₂.2
    omega

/-- Pack `(i, j) : Fin a × Fin b` into `Fin (a * b)`. -/
def finPair {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.1 * b + j.1, by
    calc i.1 * b + j.1 < i.1 * b + b := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b i.2⟩

lemma finPair_inj {a b : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b}
    (h : finPair i₁ j₁ = finPair i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congr_arg Fin.val h
  simp only [finPair] at hv
  have hb : 0 < b := Nat.pos_of_ne_zero (fun hb0 => by subst hb0; exact Fin.elim0 j₁)
  have hj : j₁.1 = j₂.1 := by
    have hm := congr_arg (· % b) hv
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hm
    exact hm
  have hi : i₁.1 = i₂.1 := by
    have : i₁.1 * b = i₂.1 * b := by omega
    exact Nat.eq_of_mul_eq_mul_right hb this
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Total number of variable blocks (`0 .. 32` Boolean/bit blocks, `33` real `y` block). -/
abbrev numVarBlocks : ℕ := 34

/-- Sizes of the 34 contiguous variable blocks for `N` as a list. -/
def varBlockSizesList (N : NormalizedConnInstance) : List ℕ :=
  [ N.n,                                              -- 0: tau
    N.n * N.n,                                        -- 1: parent
    N.n * N.n,                                        -- 2: depth
    N.n * N.numEdges,                                 -- 3: pEdge
    N.n * N.numEdges,                                 -- 4: cEdge
    N.triPairs.length,                                -- 5: sideOwner
    N.triPairs.length * 3,                            -- 6: sideIdx
    5 * N.numEdges * N.numEdges * 3,                  -- 7: signTable
    (2 * N.n - 1) * refinedNumRows N,                 -- 8: selectI
    N.numEdges + 1,                                   -- 9: cycLen
    N.numEdges * N.numEdges,                          -- 10: cyc
    N.numEdges,                                       -- 11: inCycPrefix
    N.numEdges * N.numEdges,                          -- 12: expVar
    N.numEdges * N.numEdges,                          -- 13: cycAdjVar
    N.n * variantIntWidth N,                          -- 14: zRe
    N.n * variantIntWidth N,                          -- 15: zIm
    N.n * variantIntWidth N,                          -- 16: zMidRe
    N.n * variantIntWidth N,                          -- 17: zMidIm
    N.n * N.n * variantIntWidth N,                    -- 18: zProdRe
    N.n * N.n * variantIntWidth N,                    -- 19: zProdIm
    (N.n + 1) * variantIntWidth N,                    -- 20: prefNs
    (N.n + 1) * variantIntWidth N,                    -- 21: suffNs
    N.n * variantIntWidth N,                          -- 22: otherNs
    refinedNumRows N * (2 * N.n - 1) * variantIntWidth N, -- 23: A
    refinedNumRows N * N.n * variantIntWidth N,       -- 24: B
    (2 * N.n - 1) * (2 * N.n - 1) * variantIntWidth N, -- 25: AI
    (2 * N.n - 1) * N.n * variantIntWidth N,          -- 26: BI
    variantIntWidth N,                                -- 27: Delta
    (2 * N.n - 1) * (2 * N.n - 1) * variantIntWidth N, -- 28: C
    (2 * N.n - 1) * N.n * variantIntWidth N,          -- 29: CB
    (2 * N.n - 1) * N.n * variantIntWidth N,          -- 30: X
    refinedNumRows N * N.n * variantIntWidth N,       -- 31: DB
    refinedNumRows N * N.n * variantIntWidth N,       -- 32: W
    N.n * (2 * (N.n - 1))                             -- 33: y
  ]

lemma varBlockSizesList_length (N : NormalizedConnInstance) :
    (varBlockSizesList N).length = numVarBlocks := rfl

/-- Sizes of the 34 contiguous variable blocks for `N`. -/
def varBlockSizes (N : NormalizedConnInstance) (b : Fin numVarBlocks) : ℕ :=
  (varBlockSizesList N)[b.1]'(by rw [varBlockSizesList_length]; exact b.2)

def varCount (N : NormalizedConnInstance) : ℕ :=
  totalVars (varBlockSizes N)

def boolVarCount (N : NormalizedConnInstance) : ℕ :=
  blockOffset (varBlockSizes N) ⟨33, by decide⟩

lemma boolVarCount_le_varCount (N : NormalizedConnInstance) :
    boolVarCount N ≤ varCount N := by
  have h := blockOffset_add_sz_le (varBlockSizes N) ⟨33, by decide⟩
  unfold boolVarCount varCount
  omega

lemma mkVar_lt_boolVarCount {N : NormalizedConnInstance} {b : Fin numVarBlocks}
    (hb : b.1 < 33) (idx : Fin (varBlockSizes N b)) :
    (mkVar (varBlockSizes N) b idx).1 < boolVarCount N := by
  have hlt : b < ⟨33, by decide⟩ := hb
  have hle := blockOffset_add_sz_le_of_lt (varBlockSizes N) hlt
  change blockOffset (varBlockSizes N) b + idx.1 < blockOffset (varBlockSizes N) ⟨33, by decide⟩
  have hidx := idx.2
  omega

lemma yVar_ge_boolVarCount (N : NormalizedConnInstance) (idx : Fin (varBlockSizes N ⟨33, by decide⟩)) :
    boolVarCount N ≤ (mkVar (varBlockSizes N) ⟨33, by decide⟩ idx).1 := by
  change blockOffset (varBlockSizes N) ⟨33, by decide⟩ ≤
    blockOffset (varBlockSizes N) ⟨33, by decide⟩ + idx.1
  omega

-- Named variable accessors
def tauVar (N : NormalizedConnInstance) (i : Fin N.n) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨0, by decide⟩ i

def parentVar (N : NormalizedConnInstance) (j p : Fin N.n) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨1, by decide⟩ (finPair j p)

def depthVar (N : NormalizedConnInstance) (j d : Fin N.n) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨2, by decide⟩ (finPair j d)

def pEdgeVar (N : NormalizedConnInstance) (j : Fin N.n) (α : Fin N.numEdges) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨3, by decide⟩ (finPair j α)

def cEdgeVar (N : NormalizedConnInstance) (j : Fin N.n) (α : Fin N.numEdges) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨4, by decide⟩ (finPair j α)

def sideOwnerVar (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨5, by decide⟩ pIdx

def sideIdxVar (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) (s : Fin 3) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨6, by decide⟩ (finPair pIdx s)

def signVar (N : NormalizedConnInstance) (tag : Fin 5) (α β : Fin N.numEdges) (s : Fin 3) :
    Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨7, by decide⟩ (finPair (finPair (finPair tag α) β) s)

def selectIVar (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (r : Fin (refinedNumRows N)) :
    Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨8, by decide⟩ (finPair k r)

def cycLenVar (N : NormalizedConnInstance) (ℓ : Fin (N.numEdges + 1)) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨9, by decide⟩ ℓ

def cycVar (N : NormalizedConnInstance) (k α : Fin N.numEdges) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨10, by decide⟩ (finPair k α)

def inCycPrefixVar (N : NormalizedConnInstance) (k : Fin N.numEdges) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨11, by decide⟩ k

def expVar (N : NormalizedConnInstance) (α δ : Fin N.numEdges) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨12, by decide⟩ (finPair α δ)

def cycAdjVar (N : NormalizedConnInstance) (γ₁ γ₂ : Fin N.numEdges) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨13, by decide⟩ (finPair γ₁ γ₂)

def zReSlot (N : NormalizedConnInstance) (j : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨14, by decide⟩ (finPair j b)

def zImSlot (N : NormalizedConnInstance) (j : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨15, by decide⟩ (finPair j b)

def zMidReSlot (N : NormalizedConnInstance) (j : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨16, by decide⟩ (finPair j b)

def zMidImSlot (N : NormalizedConnInstance) (j : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨17, by decide⟩ (finPair j b)

def zProdReSlot (N : NormalizedConnInstance) (i j : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨18, by decide⟩ (finPair (finPair i j) b)

def zProdImSlot (N : NormalizedConnInstance) (i j : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨19, by decide⟩ (finPair (finPair i j) b)

def prefNsSlot (N : NormalizedConnInstance) (k : Fin (N.n + 1)) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨20, by decide⟩ (finPair k b)

def suffNsSlot (N : NormalizedConnInstance) (k : Fin (N.n + 1)) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨21, by decide⟩ (finPair k b)

def otherNsSlot (N : NormalizedConnInstance) (m : Fin N.n) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨22, by decide⟩ (finPair m b)

def aSlot (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1)) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨23, by decide⟩ (finPair (finPair r k) b)

def bSlot (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨24, by decide⟩ (finPair (finPair r m) b)

def aiSlot (N : NormalizedConnInstance) (k l : Fin (2 * N.n - 1)) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨25, by decide⟩ (finPair (finPair k l) b)

def biSlot (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨26, by decide⟩ (finPair (finPair k m) b)

def deltaSlot (N : NormalizedConnInstance) : Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨27, by decide⟩ b

def cSlot (N : NormalizedConnInstance) (k l : Fin (2 * N.n - 1)) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨28, by decide⟩ (finPair (finPair k l) b)

def cbSlot (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨29, by decide⟩ (finPair (finPair k m) b)

def xSlot (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨30, by decide⟩ (finPair (finPair k m) b)

def dbSlot (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨31, by decide⟩ (finPair (finPair r m) b)

def wSlot (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n) :
    Fin (variantIntWidth N) → Fin (varCount N) :=
  fun b => mkVar (varBlockSizes N) ⟨32, by decide⟩ (finPair (finPair r m) b)

def yVar (N : NormalizedConnInstance) (m : Fin N.n) (t : Fin (2 * (N.n - 1))) : Fin (varCount N) :=
  mkVar (varBlockSizes N) ⟨33, by decide⟩ (finPair m t)

private lemma tauVar_lt (N : NormalizedConnInstance) (i : Fin N.n) :
    (tauVar N i).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma parentVar_lt (N : NormalizedConnInstance) (j p : Fin N.n) :
    (parentVar N j p).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma depthVar_lt (N : NormalizedConnInstance) (j d : Fin N.n) :
    (depthVar N j d).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma pEdgeVar_lt (N : NormalizedConnInstance) (j : Fin N.n) (α : Fin N.numEdges) :
    (pEdgeVar N j α).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma cEdgeVar_lt (N : NormalizedConnInstance) (j : Fin N.n) (α : Fin N.numEdges) :
    (cEdgeVar N j α).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma sideOwnerVar_lt (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) :
    (sideOwnerVar N pIdx).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma sideIdxVar_lt (N : NormalizedConnInstance) (pIdx : Fin N.triPairs.length) (s : Fin 3) :
    (sideIdxVar N pIdx s).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma signVar_lt (N : NormalizedConnInstance) (tag : Fin 5) (α β : Fin N.numEdges) (s : Fin 3) :
    (signVar N tag α β s).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma selectIVar_lt (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (r : Fin (refinedNumRows N)) :
    (selectIVar N k r).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma cycLenVar_lt (N : NormalizedConnInstance) (ℓ : Fin (N.numEdges + 1)) :
    (cycLenVar N ℓ).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma cycVar_lt (N : NormalizedConnInstance) (k α : Fin N.numEdges) :
    (cycVar N k α).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma inCycPrefixVar_lt (N : NormalizedConnInstance) (k : Fin N.numEdges) :
    (inCycPrefixVar N k).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma expVar_lt (N : NormalizedConnInstance) (α δ : Fin N.numEdges) :
    (expVar N α δ).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma cycAdjVar_lt (N : NormalizedConnInstance) (γ₁ γ₂ : Fin N.numEdges) :
    (cycAdjVar N γ₁ γ₂).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma zReSlot_lt (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zReSlot N j b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma zImSlot_lt (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zImSlot N j b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma zMidReSlot_lt (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zMidReSlot N j b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma zMidImSlot_lt (N : NormalizedConnInstance) (j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zMidImSlot N j b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma zProdReSlot_lt (N : NormalizedConnInstance) (i j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zProdReSlot N i j b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma zProdImSlot_lt (N : NormalizedConnInstance) (i j : Fin N.n) (b : Fin (variantIntWidth N)) :
    (zProdImSlot N i j b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma prefNsSlot_lt (N : NormalizedConnInstance) (k : Fin (N.n + 1)) (b : Fin (variantIntWidth N)) :
    (prefNsSlot N k b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma suffNsSlot_lt (N : NormalizedConnInstance) (k : Fin (N.n + 1)) (b : Fin (variantIntWidth N)) :
    (suffNsSlot N k b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma otherNsSlot_lt (N : NormalizedConnInstance) (m : Fin N.n) (b : Fin (variantIntWidth N)) :
    (otherNsSlot N m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma aSlot_lt (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1))
    (b : Fin (variantIntWidth N)) :
    (aSlot N r k b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma bSlot_lt (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (bSlot N r m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma aiSlot_lt (N : NormalizedConnInstance) (k l : Fin (2 * N.n - 1))
    (b : Fin (variantIntWidth N)) :
    (aiSlot N k l b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma biSlot_lt (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (biSlot N k m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma deltaSlot_lt (N : NormalizedConnInstance) (b : Fin (variantIntWidth N)) :
    (deltaSlot N b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma cSlot_lt (N : NormalizedConnInstance) (k l : Fin (2 * N.n - 1))
    (b : Fin (variantIntWidth N)) :
    (cSlot N k l b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma cbSlot_lt (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (cbSlot N k m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma xSlot_lt (N : NormalizedConnInstance) (k : Fin (2 * N.n - 1)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (xSlot N k m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma dbSlot_lt (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (dbSlot N r m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _
private lemma wSlot_lt (N : NormalizedConnInstance) (r : Fin (refinedNumRows N)) (m : Fin N.n)
    (b : Fin (variantIntWidth N)) :
    (wSlot N r m b).1 < boolVarCount N := mkVar_lt_boolVarCount (by decide) _

end VarLayout

/-! ## Section 3: Polynomial & `QFFormula` Combinators -/

section Combinators

def vfBigAnd {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .const true
  | φ :: fs => .and φ (vfBigAnd fs)

lemma vfBigAnd_eval {n : ℕ} (fs : List (QFFormula n)) (x : Fin n → ℝ) :
    (vfBigAnd fs).eval x ↔ ∀ φ ∈ fs, φ.eval x := by
  induction fs with
  | nil => simp [vfBigAnd, QFFormula.eval]
  | cons φ fs ih =>
    simp only [vfBigAnd, QFFormula.eval, ih, List.mem_cons, forall_eq_or_imp]

def vfBigOr {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .const false
  | φ :: fs => .or φ (vfBigOr fs)

lemma vfBigOr_eval {n : ℕ} (fs : List (QFFormula n)) (x : Fin n → ℝ) :
    (vfBigOr fs).eval x ↔ ∃ φ ∈ fs, φ.eval x := by
  induction fs with
  | nil => simp [vfBigOr, QFFormula.eval]
  | cons φ fs ih =>
    simp only [vfBigOr, QFFormula.eval, ih, List.mem_cons, exists_eq_or_imp]

def varEqBool {n : ℕ} (v : Fin n) (b : Bool) : QFFormula n :=
  .atom (.eqZero [smLinear 1 v, smConst (if b then -1 else 1)])

lemma varEqBool_eval {n : ℕ} (v : Fin n) (b : Bool) (x : Fin n → ℝ) :
    (varEqBool v b).eval x ↔ x v = if b then 1 else -1 := by
  simp only [varEqBool, QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval]
  cases b <;> constructor <;> intro h <;> simp at h ⊢ <;> linarith

def imp1 {n : ℕ} (v : Fin n) (b : Bool) (φ : QFFormula n) : QFFormula n :=
  .or (.not (varEqBool v b)) φ

def imp2 {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool) (φ : QFFormula n) : QFFormula n :=
  imp1 v₁ b₁ (imp1 v₂ b₂ φ)

def imp3 {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (φ : QFFormula n) : QFFormula n :=
  imp1 v₁ b₁ (imp1 v₂ b₂ (imp1 v₃ b₃ φ))

def imp4 {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (v₄ : Fin n) (b₄ : Bool) (φ : QFFormula n) : QFFormula n :=
  imp1 v₁ b₁ (imp1 v₂ b₂ (imp1 v₃ b₃ (imp1 v₄ b₄ φ)))

lemma imp1_eval {n : ℕ} (v : Fin n) (b : Bool) (φ : QFFormula n) (x : Fin n → ℝ) :
    (imp1 v b φ).eval x ↔ (x v = (if b then 1 else -1) → φ.eval x) := by
  simp only [imp1, QFFormula.eval, varEqBool_eval]
  tauto

lemma imp2_eval {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (φ : QFFormula n) (x : Fin n → ℝ) :
    (imp2 v₁ b₁ v₂ b₂ φ).eval x ↔
      (x v₁ = (if b₁ then 1 else -1) → x v₂ = (if b₂ then 1 else -1) → φ.eval x) := by
  simp only [imp2, imp1_eval]

lemma imp3_eval {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (φ : QFFormula n) (x : Fin n → ℝ) :
    (imp3 v₁ b₁ v₂ b₂ v₃ b₃ φ).eval x ↔
      (x v₁ = (if b₁ then 1 else -1) → x v₂ = (if b₂ then 1 else -1) →
        x v₃ = (if b₃ then 1 else -1) → φ.eval x) := by
  simp only [imp3, imp1_eval]

lemma imp4_eval {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (v₄ : Fin n) (b₄ : Bool) (φ : QFFormula n) (x : Fin n → ℝ) :
    (imp4 v₁ b₁ v₂ b₂ v₃ b₃ v₄ b₄ φ).eval x ↔
      (x v₁ = (if b₁ then 1 else -1) → x v₂ = (if b₂ then 1 else -1) →
        x v₃ = (if b₃ then 1 else -1) → x v₄ = (if b₄ then 1 else -1) → φ.eval x) := by
  simp only [imp4, imp1_eval]

/-- One-hot constraint `∑_{q < K} (x_{vars q} + 1) - 2 = 0` for `{±1}`-valued variables. -/
def oneHot {n K : ℕ} (vars : Fin K → Fin n) : QFFormula n :=
  .atom (.eqZero (((List.finRange K).map fun q => smLinear 1 (vars q)) ++ [smConst ((K : ℤ) - 2)]))

lemma oneHot_eval_iff {n K : ℕ} (vars : Fin K → Fin n) (b : Fin K → Bool) (x : Fin n → ℝ)
    (hx : ∀ q : Fin K, x (vars q) = if b q then 1 else -1) :
    (oneHot vars).eval x ↔ ∃! q : Fin K, b q = true := by
  simp only [oneHot, QFFormula.eval, QFAtom.eval]
  rw [SparsePoly.eval_append]
  have h1 : SparsePoly.eval ((List.finRange K).map fun q => smLinear 1 (vars q)) x =
      ∑ q : Fin K, (1 : ℝ) * x (vars q) := by
    simp only [SparsePoly.eval, List.map_map, Function.comp_def, smLinear_eval, Int.cast_one]
    rw [← Fin.sum_univ_def]
  have h2 : SparsePoly.eval [smConst ((K : ℤ) - 2)] x = ((K : ℝ) - 2) := by
    simp [SparsePoly.eval, smConst_eval]
  rw [h1, h2]
  have hsum : (∑ q : Fin K, (1 : ℝ) * x (vars q)) =
      2 * ((Finset.univ.filter (fun q : Fin K => b q = true)).card : ℝ) - (K : ℝ) := by
    have hterm : ∀ q : Fin K, (1 : ℝ) * x (vars q) = (if b q = true then (2 : ℝ) else 0) - 1 := by
      intro q
      rw [hx q]
      cases b q <;> norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
  rw [hsum]
  constructor
  · intro h
    have hcard : (Finset.univ.filter (fun q : Fin K => b q = true)).card = 1 := by
      have hr : ((Finset.univ.filter (fun q : Fin K => b q = true)).card : ℝ) = 1 := by linarith
      exact_mod_cast hr
    rcases Finset.card_eq_one.mp hcard with ⟨q₀, hq₀⟩
    refine ⟨q₀, ?_, ?_⟩
    · have : q₀ ∈ Finset.univ.filter (fun q : Fin K => b q = true) := by rw [hq₀]; simp
      exact (Finset.mem_filter.mp this).2
    · intro q hq
      have hmem : q ∈ Finset.univ.filter (fun q : Fin K => b q = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      rw [hq₀, Finset.mem_singleton] at hmem
      exact hmem
  · rintro ⟨q₀, hq₀, huniq⟩
    have hfilt : Finset.univ.filter (fun q : Fin K => b q = true) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq q, fun h => h ▸ hq₀⟩
    rw [hfilt, Finset.card_singleton]
    norm_num

/-- Polynomial `2 * twosComplement slot` over `{±1}` variables (`W ≥ 1`). -/
def twoIntPoly {n W : ℕ} (hW : 1 ≤ W) (slot : Fin W → Fin n) : SparsePoly n :=
  ((List.finRange (W - 1)).map fun i =>
    smLinear ((2 : ℤ) ^ i.1) (slot ⟨i.1, by omega⟩)) ++
  [ smLinear (-((2 : ℤ) ^ (W - 1))) (slot ⟨W - 1, by omega⟩),
    smConst (-1) ]

lemma twoIntPoly_eval {n W : ℕ} (hW : 1 ≤ W) (slot : Fin W → Fin n)
    (bits : Fin W → Bool) (x : Fin n → ℝ)
    (hx : ∀ b : Fin W, x (slot b) = if bits b then 1 else -1) :
    (twoIntPoly hW slot).eval x = 2 * (twosComplement bits : ℝ) := by
  unfold twoIntPoly
  rw [SparsePoly.eval_append]
  simp only [SparsePoly.eval, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval]
  rw [← Fin.sum_univ_def]
  push_cast
  have h1 : (∑ i : Fin (W - 1), (2 : ℝ) ^ i.1 * x (slot ⟨i.1, by omega⟩)) =
      ∑ i : Fin (W - 1), ((2 : ℤ) ^ i.1 : ℝ) * (if bits ⟨i.1, by omega⟩ then (1 : ℝ) else -1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hx]
    push_cast
    rfl
  rw [h1, hx, two_mul_twosComplement_eq hW bits]
  push_cast
  ring

def polyScale {n : ℕ} (c : ℤ) (p : SparsePoly n) : SparsePoly n :=
  p.map fun m => { coeff := c * m.coeff, exps := m.exps }

lemma polyScale_eval {n : ℕ} (c : ℤ) (p : SparsePoly n) (x : Fin n → ℝ) :
    (polyScale c p).eval x = (c : ℝ) * p.eval x := by
  induction p with
  | nil => simp [polyScale, SparsePoly.eval]
  | cons m p ih =>
    simp only [polyScale, List.map_cons, SparsePoly.eval, List.sum_cons] at ih ⊢
    have hm : (SparseMonomial.mk (c * m.coeff) m.exps).eval x = (c : ℝ) * m.eval x := by
      simp [SparseMonomial.eval, mul_assoc]
    rw [hm, ih, mul_add]

def polySub {n : ℕ} (p q : SparsePoly n) : SparsePoly n :=
  p ++ polyScale (-1) q

lemma polySub_eval {n : ℕ} (p q : SparsePoly n) (x : Fin n → ℝ) :
    (polySub p q).eval x = p.eval x - q.eval x := by
  rw [polySub, SparsePoly.eval_append, polyScale_eval]
  push_cast; ring

def mulMon {n : ℕ} (m₁ m₂ : SparseMonomial n) : SparseMonomial n :=
  { coeff := m₁.coeff * m₂.coeff, exps := fun v => m₁.exps v + m₂.exps v }

lemma mulMon_eval {n : ℕ} (m₁ m₂ : SparseMonomial n) (x : Fin n → ℝ) :
    (mulMon m₁ m₂).eval x = m₁.eval x * m₂.eval x := by
  simp only [mulMon, SparseMonomial.eval, pow_add, Finset.prod_mul_distrib, Int.cast_mul]
  ring

def polyMul {n : ℕ} (p q : SparsePoly n) : SparsePoly n :=
  p.flatMap fun m₁ => q.map (mulMon m₁)

lemma polyMul_eval {n : ℕ} (p q : SparsePoly n) (x : Fin n → ℝ) :
    (polyMul p q).eval x = p.eval x * q.eval x := by
  unfold polyMul
  rw [SparsePoly.eval_flatMap]
  have hterm : ∀ m₁ ∈ p, SparsePoly.eval (q.map (mulMon m₁)) x = m₁.eval x * q.eval x := by
    intro m₁ _
    induction q with
    | nil => simp [SparsePoly.eval]
    | cons m₂ q ih =>
      simp only [List.map_cons, SparsePoly.eval, List.sum_cons] at ih ⊢
      rw [mulMon_eval, ih, mul_add]
  have hmap : (p.map fun m₁ => SparsePoly.eval (q.map (mulMon m₁)) x) =
      p.map (fun m₁ => m₁.eval x * q.eval x) :=
    List.map_congr_left hterm
  rw [hmap]
  clear hterm hmap
  induction p with
  | nil => simp [SparsePoly.eval]
  | cons m₁ p ih =>
    simp only [List.map_cons, List.sum_cons, SparsePoly.eval] at ih ⊢
    rw [ih]; ring

def polySum {n : ℕ} (ps : List (SparsePoly n)) : SparsePoly n :=
  ps.flatMap id

lemma polySum_eval {n : ℕ} (ps : List (SparsePoly n)) (x : Fin n → ℝ) :
    (polySum ps).eval x = (ps.map fun p => p.eval x).sum := by
  unfold polySum
  rw [SparsePoly.eval_flatMap]
  rfl

/-- Equation `lhsSlot = (∑ (c, s) ∈ terms, c * s) + c0` for two's-complement integer slots. -/
def slotLinEq {n W : ℕ} (hW : 1 ≤ W) (lhsSlot : Fin W → Fin n)
    (terms : List (ℤ × (Fin W → Fin n))) (c0 : ℤ) : QFFormula n :=
  let rhs : SparsePoly n :=
    polySum (terms.map fun (c, s) => polyScale c (twoIntPoly hW s)) ++ [smConst (2 * c0)]
  .atom (.eqZero (polySub (twoIntPoly hW lhsSlot) rhs))

lemma slotLinEq_eval {n W : ℕ} (hW : 1 ≤ W) (lhsSlot : Fin W → Fin n)
    (terms : List (ℤ × (Fin W → Fin n))) (c0 : ℤ) (x : Fin n → ℝ)
    (vLhs : ℤ) (hLhs : (twoIntPoly hW lhsSlot).eval x = 2 * (vLhs : ℝ))
    (vTerm : (Fin W → Fin n) → ℤ)
    (hTerms : ∀ p ∈ terms, (twoIntPoly hW p.2).eval x = 2 * (vTerm p.2 : ℝ)) :
    (slotLinEq hW lhsSlot terms c0).eval x ↔
      vLhs = (terms.map fun p => p.1 * vTerm p.2).sum + c0 := by
  simp only [slotLinEq, QFFormula.eval, QFAtom.eval]
  rw [polySub_eval, SparsePoly.eval_append, polySum_eval, hLhs]
  have hconst : SparsePoly.eval [smConst (2 * c0)] x = 2 * (c0 : ℝ) := by
    simp [SparsePoly.eval, smConst_eval]
  have hmap : ((terms.map fun p => polyScale p.1 (twoIntPoly hW p.2)).map fun q => q.eval x).sum =
      2 * ((terms.map fun p => p.1 * vTerm p.2).sum : ℝ) := by
    rw [List.map_map]
    clear hLhs hconst
    induction terms with
    | nil => simp
    | cons p ts ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_def, Int.cast_add, Int.cast_mul, mul_add]
      rw [polyScale_eval, hTerms p (by simp)]
      have ih' := ih (fun q hq => hTerms q (by simp [hq]))
      simp only [Function.comp_def] at ih'
      rw [ih']
      ring
  set S : ℤ := (terms.map fun p => p.1 * vTerm p.2).sum
  rw [hconst, hmap]
  constructor
  · intro h
    have hr : (vLhs : ℝ) = (S + c0 : ℝ) := by linarith
    exact_mod_cast hr
  · intro h
    have hr : (vLhs : ℝ) = (S + c0 : ℝ) := by exact_mod_cast h
    linarith

/-- Equation `slotA * slotB = slotC` for two's-complement integer slots. -/
def intMulEq {n W : ℕ} (hW : 1 ≤ W) (slotA slotB slotC : Fin W → Fin n) : QFFormula n :=
  .atom (.eqZero (polySub (polyMul (twoIntPoly hW slotA) (twoIntPoly hW slotB))
    (polyScale 2 (twoIntPoly hW slotC))))

lemma intMulEq_eval {n W : ℕ} (hW : 1 ≤ W) (slotA slotB slotC : Fin W → Fin n) (x : Fin n → ℝ)
    (vA vB vC : ℤ)
    (hA : (twoIntPoly hW slotA).eval x = 2 * (vA : ℝ))
    (hB : (twoIntPoly hW slotB).eval x = 2 * (vB : ℝ))
    (hC : (twoIntPoly hW slotC).eval x = 2 * (vC : ℝ)) :
    (intMulEq hW slotA slotB slotC).eval x ↔ vA * vB = vC := by
  simp only [intMulEq, QFFormula.eval, QFAtom.eval]
  rw [polySub_eval, polyMul_eval, polyScale_eval, hA, hB, hC]
  push_cast
  constructor
  · intro h
    have hr : ((vA * vB : ℤ) : ℝ) = (vC : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  · intro h
    have hr : ((vA * vB : ℤ) : ℝ) = (vC : ℝ) := by exact_mod_cast h
    push_cast at hr
    linarith

/-- Equation `∑ p ∈ pairs, p.1 * p.2 - cSign * rhsSlot = 0`. -/
def intSumMulEq {n W : ℕ} (hW : 1 ≤ W)
    (pairs : List ((Fin W → Fin n) × (Fin W → Fin n)))
    (posSign : Bool) (rhsSlot : Fin W → Fin n) : QFFormula n :=
  let lhs := polySum (pairs.map fun (sA, sB) => polyMul (twoIntPoly hW sA) (twoIntPoly hW sB))
  let rhs := polyScale (if posSign then 2 else -2) (twoIntPoly hW rhsSlot)
  .atom (.eqZero (polySub lhs rhs))

lemma intSumMulEq_eval {n W : ℕ} (hW : 1 ≤ W)
    (pairs : List ((Fin W → Fin n) × (Fin W → Fin n)))
    (posSign : Bool) (rhsSlot : Fin W → Fin n) (x : Fin n → ℝ)
    (vFn : (Fin W → Fin n) → ℤ)
    (hPairs : ∀ p ∈ pairs,
      (twoIntPoly hW p.1).eval x = 2 * (vFn p.1 : ℝ) ∧
      (twoIntPoly hW p.2).eval x = 2 * (vFn p.2 : ℝ))
    (hRhs : (twoIntPoly hW rhsSlot).eval x = 2 * (vFn rhsSlot : ℝ)) :
    (intSumMulEq hW pairs posSign rhsSlot).eval x ↔
      (pairs.map fun p => vFn p.1 * vFn p.2).sum =
        (if posSign then 1 else -1) * vFn rhsSlot := by
  simp only [intSumMulEq, QFFormula.eval, QFAtom.eval]
  rw [polySub_eval, polySum_eval, polyScale_eval, hRhs]
  have hsum : ((pairs.map fun p => polyMul (twoIntPoly hW p.1) (twoIntPoly hW p.2)).map
      fun q => q.eval x).sum =
      4 * ((pairs.map fun p => vFn p.1 * vFn p.2).sum : ℝ) := by
    rw [List.map_map]
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_def, Int.cast_add, Int.cast_mul, mul_add]
      have hp := hPairs p (by simp)
      rw [polyMul_eval, hp.1, hp.2]
      have ih' := ih (fun q hq => hPairs q (by simp [hq]))
      simp only [Function.comp_def] at ih'
      rw [ih']
      ring
  set S : ℤ := (pairs.map fun p => vFn p.1 * vFn p.2).sum
  rw [hsum]
  cases posSign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> intro h
  · have hr : (S : ℝ) = ((-1 * vFn rhsSlot : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    exact_mod_cast hr
  · have hr : (S : ℝ) = ((-1 * vFn rhsSlot : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hr ⊢; linarith
  · have hr : (S : ℝ) = ((1 * vFn rhsSlot : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    exact_mod_cast hr
  · have hr : (S : ℝ) = ((1 * vFn rhsSlot : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hr ⊢; linarith

/-- Equation `∑ p ∈ pairs, p.1 * p.2 = mulA * mulB + rhsSlot` (for `W = A*X - DB*otherNs`). -/
def intSumMulSubProdEq {n W : ℕ} (hW : 1 ≤ W)
    (pairs : List ((Fin W → Fin n) × (Fin W → Fin n)))
    (mulA mulB rhsSlot : Fin W → Fin n) : QFFormula n :=
  let lhs := polySum (pairs.map fun (sA, sB) => polyMul (twoIntPoly hW sA) (twoIntPoly hW sB))
  let rhs := polyMul (twoIntPoly hW mulA) (twoIntPoly hW mulB) ++
    polyScale 2 (twoIntPoly hW rhsSlot)
  .atom (.eqZero (polySub lhs rhs))

lemma intSumMulSubProdEq_eval {n W : ℕ} (hW : 1 ≤ W)
    (pairs : List ((Fin W → Fin n) × (Fin W → Fin n)))
    (mulA mulB rhsSlot : Fin W → Fin n) (x : Fin n → ℝ)
    (vFn : (Fin W → Fin n) → ℤ)
    (hPairs : ∀ p ∈ pairs,
      (twoIntPoly hW p.1).eval x = 2 * (vFn p.1 : ℝ) ∧
      (twoIntPoly hW p.2).eval x = 2 * (vFn p.2 : ℝ))
    (hMulA : (twoIntPoly hW mulA).eval x = 2 * (vFn mulA : ℝ))
    (hMulB : (twoIntPoly hW mulB).eval x = 2 * (vFn mulB : ℝ))
    (hRhs : (twoIntPoly hW rhsSlot).eval x = 2 * (vFn rhsSlot : ℝ)) :
    (intSumMulSubProdEq hW pairs mulA mulB rhsSlot).eval x ↔
      (pairs.map fun p => vFn p.1 * vFn p.2).sum - vFn mulA * vFn mulB = vFn rhsSlot := by
  simp only [intSumMulSubProdEq, QFFormula.eval, QFAtom.eval]
  rw [polySub_eval, polySum_eval, SparsePoly.eval_append,
    polyMul_eval, polyScale_eval, hMulA, hMulB, hRhs]
  have hsum : ((pairs.map fun p => polyMul (twoIntPoly hW p.1) (twoIntPoly hW p.2)).map
      fun q => q.eval x).sum =
      4 * ((pairs.map fun p => vFn p.1 * vFn p.2).sum : ℝ) := by
    rw [List.map_map]
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_def, Int.cast_add, Int.cast_mul, mul_add]
      have hp := hPairs p (by simp)
      rw [polyMul_eval, hp.1, hp.2]
      have ih' := ih (fun q hq => hPairs q (by simp [hq]))
      simp only [Function.comp_def] at ih'
      rw [ih']
      ring
  set S : ℤ := (pairs.map fun p => vFn p.1 * vFn p.2).sum
  rw [hsum]
  constructor
  · intro h
    have hr : (S - vFn mulA * vFn mulB : ℝ) = (vFn rhsSlot : ℝ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast hr
  · intro h
    have hr : (S - vFn mulA * vFn mulB : ℝ) = (vFn rhsSlot : ℝ) := by exact_mod_cast h
    push_cast at hr ⊢; linarith

/-- Bounds `lo ≤ slot ≤ hi` for a two's-complement slot. -/
def intBounds {n W : ℕ} (hW : 1 ≤ W) (lo hi : ℤ) (slot : Fin W → Fin n) : QFFormula n :=
  .and
    (.atom (.geZero (polySub (twoIntPoly hW slot) [smConst (2 * lo)])))
    (.atom (.geZero (polySub [smConst (2 * hi)] (twoIntPoly hW slot))))

lemma intBounds_eval {n W : ℕ} (hW : 1 ≤ W) (lo hi : ℤ) (slot : Fin W → Fin n)
    (x : Fin n → ℝ) (v : ℤ) (hv : (twoIntPoly hW slot).eval x = 2 * (v : ℝ)) :
    (intBounds hW lo hi slot).eval x ↔ lo ≤ v ∧ v ≤ hi := by
  simp only [intBounds, QFFormula.eval, QFAtom.eval]
  rw [polySub_eval, polySub_eval, hv]
  have hc1 : SparsePoly.eval [smConst (2 * lo)] x = 2 * (lo : ℝ) := by
    simp [SparsePoly.eval, smConst_eval]
  have hc2 : SparsePoly.eval [smConst (2 * hi)] x = 2 * (hi : ℝ) := by
    simp [SparsePoly.eval, smConst_eval]
  rw [hc1, hc2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (show (lo : ℝ) ≤ (v : ℝ) by linarith),
           by exact_mod_cast (show (v : ℝ) ≤ (hi : ℝ) by linarith)⟩
  · rintro ⟨h1, h2⟩
    have h1r : (lo : ℝ) ≤ (v : ℝ) := by exact_mod_cast h1
    have h2r : (v : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

/-- Length-product polynomial `∑_{m < N.n} (2 * slot m) * ∏_t y_{m, t}`. -/
def rowLenProdPoly (N : NormalizedConnInstance)
    (slot : Fin N.n → Fin (variantIntWidth N) → Fin (varCount N)) : SparsePoly (varCount N) :=
  (List.finRange N.n).flatMap fun m =>
    let yExps : Fin (varCount N) → ℕ := fun v =>
      ((List.finRange (2 * (N.n - 1))).map fun t => if v = yVar N m t then 1 else 0).sum
    (twoIntPoly (one_le_variantIntWidth N) (slot m)).map fun mon =>
      { coeff := mon.coeff, exps := fun v => mon.exps v + yExps v }

lemma rowLenProdPoly_eval (N : NormalizedConnInstance)
    (slot : Fin N.n → Fin (variantIntWidth N) → Fin (varCount N))
    (x : Fin (varCount N) → ℝ)
    (vSlot : Fin N.n → ℤ)
    (hSlot : ∀ m : Fin N.n, (twoIntPoly (one_le_variantIntWidth N) (slot m)).eval x = 2 * (vSlot m : ℝ)) :
    (rowLenProdPoly N slot).eval x =
      2 * ∑ m : Fin N.n, (vSlot m : ℝ) * ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t) := by
  unfold rowLenProdPoly
  rw [SparsePoly.eval_flatMap]
  have hmap : ((List.finRange N.n).map fun m =>
      SparsePoly.eval ((twoIntPoly (one_le_variantIntWidth N) (slot m)).map fun mon =>
        { coeff := mon.coeff
          exps := fun v => mon.exps v +
            ((List.finRange (2 * (N.n - 1))).map fun t => if v = yVar N m t then 1 else 0).sum :
          SparseMonomial (varCount N) }) x) =
      (List.finRange N.n).map fun m =>
        2 * ((vSlot m : ℝ) * ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) := by
    apply List.map_congr_left
    intro m _
    let yExps : Fin (varCount N) → ℕ := fun v =>
      ((List.finRange (2 * (N.n - 1))).map fun t => if v = yVar N m t then 1 else 0).sum
    have hyProd : (∏ v : Fin (varCount N), x v ^ yExps v) =
        ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t) := by
      have hyExp_sum : ∀ v : Fin (varCount N),
          yExps v = ∑ t : Fin (2 * (N.n - 1)), if v = yVar N m t then 1 else 0 := by
        intro v
        dsimp only [yExps]
        rw [← Fin.sum_univ_def]
      simp_rw [hyExp_sum, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro t _
      rw [Finset.prod_eq_single (yVar N m t)]
      · simp
      · intro v _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpoly : SparsePoly.eval ((twoIntPoly (one_le_variantIntWidth N) (slot m)).map fun mon =>
        { coeff := mon.coeff, exps := fun v => mon.exps v + yExps v :
          SparseMonomial (varCount N) }) x =
        (twoIntPoly (one_le_variantIntWidth N) (slot m)).eval x *
          (∏ v : Fin (varCount N), x v ^ yExps v) := by
      induction (twoIntPoly (one_le_variantIntWidth N) (slot m)) with
      | nil => simp [SparsePoly.eval]
      | cons mon mons ih =>
        simp only [List.map_cons, SparsePoly.eval, List.sum_cons] at ih ⊢
        have hm : (SparseMonomial.mk mon.coeff (fun v => mon.exps v + yExps v)).eval x =
            mon.eval x * ∏ v : Fin (varCount N), x v ^ yExps v := by
          simp only [SparseMonomial.eval, pow_add, Finset.prod_mul_distrib]
          ring
        rw [hm, ih, add_mul]
    rw [hpoly, hyProd, hSlot m]
    ring
  rw [hmap, ← Fin.sum_univ_def, Finset.mul_sum]

end Combinators

/-! ## Section 4: `diffDotRow` Helpers, Tree-Path Products, Cycle Check & `variantNormToPLLETR` -/

section FormulaConstruction

/-- Convert `Sign3` to `Fin 3`. -/
def Sign3.toFin3 : Sign3 → Fin 3
  | .neg  => 0
  | .zero => 1
  | .pos  => 2

/-- Convert `Fin 3` to `Sign3`. -/
def fin3ToSign3 : Fin 3 → Sign3
  | ⟨0, _⟩ => .neg
  | ⟨1, _⟩ => .zero
  | ⟨2, _⟩ => .pos

lemma fin3ToSign3_toFin3 (s : Sign3) : fin3ToSign3 s.toFin3 = s := by
  cases s <;> rfl

lemma toFin3_fin3ToSign3 (k : Fin 3) : (fin3ToSign3 k).toFin3 = k := by
  fin_cases k <;> rfl

/-- Conditionally reflected global edge `α` of `N`. -/
def condReflectEdge (N : NormalizedConnInstance) (α : Fin N.numEdges) (b : Bool) : IntEdge :=
  if b then (N.allEdges.get α).reflectY else N.allEdges.get α

lemma condReflectEdge_eq_edgeAt (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (α : Fin N.numEdges) :
    condReflectEdge N α (τ (ownerPiece N α)) = edgeAt N τ α := by
  have h0 : edgeAt N (fun _ => false) α = N.allEdges.get α := by
    simpa [NormalizedConnInstance.withRefl] using edgeAt_eq_withRefl_allEdges N (fun _ => false) α
  rw [edgeAt_eq_cond_reflect N τ α, h0]
  rfl

/-- Conditionally reflected triangle `(i, ti)` of `N`. -/
def condReflectTri (N : NormalizedConnInstance) (i : Fin N.n)
    (ti : Fin (N.pieces i).triangles.length) (b : Bool) : IntTriangle :=
  if b then ((N.pieces i).triangles.get ti).reflectY else (N.pieces i).triangles.get ti

lemma condReflectTri_eq_withRefl (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin N.n) (ti : Fin (N.pieces i).triangles.length) :
    condReflectTri N i ti (τ i) =
      ((N.withRefl τ).pieces i).triangles.get
        ⟨ti.1, by rw [N.withRefl_pieces_triangles_length]; exact ti.2⟩ := by
  unfold condReflectTri NormalizedConnInstance.withRefl
  cases h : τ i <;> simp [h, NormalizedPolygon.reflectY]

private lemma finRange_map_val_eq_range (k : ℕ) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private lemma triPairs_map_congr (n₁ n₂ : ℕ) (hn : n₁ = n₂)
    (t₁ : Fin n₁ → ℕ) (t₂ : Fin n₂ → ℕ)
    (ht : ∀ (i₁ : Fin n₁) (i₂ : Fin n₂), i₁.1 = i₂.1 → t₁ i₁ = t₂ i₂) :
    ((List.finRange n₁).flatMap fun i =>
      (List.finRange n₁).flatMap fun j =>
        if _ : i < j then
          (List.finRange (t₁ i)).flatMap fun ti =>
            (List.finRange (t₁ j)).map fun tj => (i.1, ti.1, j.1, tj.1)
        else []) =
    ((List.finRange n₂).flatMap fun i =>
      (List.finRange n₂).flatMap fun j =>
        if _ : i < j then
          (List.finRange (t₂ i)).flatMap fun ti =>
            (List.finRange (t₂ j)).map fun tj => (i.1, ti.1, j.1, tj.1)
        else []) := by
  subst hn
  refine congr_arg (fun f => List.flatMap f _) (funext fun i => ?_)
  refine congr_arg (fun f => List.flatMap f _) (funext fun j => ?_)
  by_cases hij : i < j
  · rw [dif_pos hij, dif_pos hij]
    have hi := ht i i rfl
    have hj := ht j j rfl
    have hf1 : ∀ k₁ k₂ : ℕ, k₁ = k₂ →
        ((List.finRange k₁).flatMap fun ti =>
          ((List.finRange (t₁ j)).map fun tj => (i.1, ti.1, j.1, tj.1))) =
        ((List.finRange k₂).flatMap fun ti =>
          ((List.finRange (t₂ j)).map fun tj => (i.1, ti.1, j.1, tj.1))) := by
      rintro k₁ _ rfl
      refine congr_arg (fun f => List.flatMap f _) (funext fun ti => ?_)
      have hf2 : ∀ m₁ m₂ : ℕ, m₁ = m₂ →
          ((List.finRange m₁).map fun tj => (i.1, ti.1, j.1, tj.1)) =
          ((List.finRange m₂).map fun tj => (i.1, ti.1, j.1, tj.1)) := by
        rintro m₁ _ rfl; rfl
      exact hf2 _ _ hj
    exact hf1 _ _ hi
  · rw [dif_neg hij, dif_neg hij]

lemma triPairs_map_vals_withRefl (N : NormalizedConnInstance) (τ : Fin N.n → Bool) :
    ((N.withRefl τ).triPairs.map fun tp => (tp.i.1, tp.ti.1, tp.j.1, tp.tj.1)) =
      N.triPairs.map fun tp => (tp.i.1, tp.ti.1, tp.j.1, tp.tj.1) := by
  have step1 : ∀ (M : NormalizedConnInstance),
      (M.triPairs.map fun tp => (tp.i.1, tp.ti.1, tp.j.1, tp.tj.1)) =
      ((List.finRange M.n).flatMap fun i =>
        (List.finRange M.n).flatMap fun j =>
          if _ : i < j then
            (List.finRange (M.pieces i).triangles.length).flatMap fun ti =>
              (List.finRange (M.pieces j).triangles.length).map fun tj => (i.1, ti.1, j.1, tj.1)
          else []) := by
    intro M
    unfold NormalizedConnInstance.triPairs
    rw [List.map_flatMap]
    refine congr_arg (fun f => List.flatMap f _) (funext fun i => ?_)
    rw [List.map_flatMap]
    refine congr_arg (fun f => List.flatMap f _) (funext fun j => ?_)
    by_cases h : i < j
    · rw [dif_pos h, dif_pos h, List.map_flatMap]
      refine congr_arg (fun f => List.flatMap f _) (funext fun ti => ?_)
      rw [List.map_map]; rfl
    · rw [dif_neg h, dif_neg h, List.map_nil]
  rw [step1 (N.withRefl τ), step1 N]
  exact triPairs_map_congr (N.withRefl τ).n N.n (N.withRefl_n τ)
    (fun i => ((N.withRefl τ).pieces i).triangles.length)
    (fun i => (N.pieces i).triangles.length)
    (fun i₁ i₂ h => by
      have hi : i₁ = ⟨i₂.1, by rw [N.withRefl_n]; exact i₂.2⟩ := Fin.ext h
      subst hi
      exact N.withRefl_pieces_triangles_length τ i₂)

lemma withRefl_triPairs_get (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (pIdx : Fin N.triPairs.length) :
    let tp0 := N.triPairs.get pIdx
    let tp1 := (N.withRefl τ).triPairs.get ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩
    tp1.i = tp0.i ∧ tp1.j = tp0.j ∧ tp1.ti.1 = tp0.ti.1 ∧ tp1.tj.1 = tp0.tj.1 := by
  have h := congr_arg (fun l => l[pIdx.1]?) (triPairs_map_vals_withRefl N τ)
  have h1 : pIdx.1 < (N.withRefl τ).triPairs.length := by rw [N.withRefl_triPairs_length]; exact pIdx.2
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem pIdx.2] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨Fin.ext h.1, Fin.ext h.2.2.1, h.2.1, h.2.2.2⟩

/-- Row constraints for `intDiffDotRow N_τ z g i₁ p₁ i₂ p₂ cζ` when `g` is constant. -/
def diffDotRowConstsEq (N : NormalizedConnInstance) (r : Fin (refinedNumRows N))
    (g : GaussianInt) (i₁ : Fin N.n) (p₁ : GaussianInt)
    (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) : QFFormula (varCount N) :=
  let hW := one_le_variantIntWidth N
  let d := 2 * N.n - 1
  let aFs := (List.finRange d).map fun k =>
    let aVal : ℤ :=
      (if k.1 = d - 1 then cζ else 0) +
      (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then g.re else 0) +
      (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then g.im else 0) -
      (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then g.re else 0) -
      (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then g.im else 0)
    slotLinEq hW (aSlot N r k) [] aVal
  let u₁ := g.conj * p₁
  let u₂ := g.conj * p₂
  let bFs := (List.finRange N.n).map fun m =>
    let t2 : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if m = i₂ then [(u₂.re, zReSlot N i₂), (-u₂.im, zImSlot N i₂)] else []
    let t1 : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if m = i₁ then [(-u₁.re, zReSlot N i₁), (u₁.im, zImSlot N i₁)] else []
    slotLinEq hW (bSlot N r m) (t2 ++ t1) 0
  vfBigAnd (aFs ++ bFs)

lemma diffDotRowConstsEq_eval (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin (N.withRefl τ).n → GaussianInt) (r : Fin (refinedNumRows N))
    (g : GaussianInt) (i₁ : Fin N.n) (p₁ : GaussianInt)
    (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) (x : Fin (varCount N) → ℝ)
    (vSlot : (Fin (variantIntWidth N) → Fin (varCount N)) → ℤ)
    (hSlot : ∀ s, (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ))
    (hzRe : ∀ j : Fin N.n, vSlot (zReSlot N j) = (z j).re)
    (hzIm : ∀ j : Fin N.n, vSlot (zImSlot N j) = (z j).im) :
    (diffDotRowConstsEq N r g i₁ p₁ i₂ p₂ cζ).eval x ↔
      (∀ k : Fin (2 * N.n - 1),
        vSlot (aSlot N r k) = (intDiffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).a k) ∧
      (∀ m : Fin N.n,
        vSlot (bSlot N r m) = (intDiffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).bNum m) := by
  have hdn : 2 * N.n - 1 - 1 = 2 * N.n - 2 := by omega
  have hbTerms : ∀ m : Fin N.n, ∀ p ∈
      (if m = i₂ then [((g.conj * p₂).re, zReSlot N i₂), (-(g.conj * p₂).im, zImSlot N i₂)] else []) ++
      (if m = i₁ then [(-(g.conj * p₁).re, zReSlot N i₁), ((g.conj * p₁).im, zImSlot N i₁)] else []),
      (twoIntPoly (one_le_variantIntWidth N) p.2).eval x = 2 * (vSlot p.2 : ℝ) := by
    intro m p hp
    rw [List.mem_append] at hp
    rcases hp with h | h
    · split_ifs at h with hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zReSlot_lt N i₂)
        · exact hSlot _ (zImSlot_lt N i₂)
      · cases h
    · split_ifs at h with hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zReSlot_lt N i₁)
        · exact hSlot _ (zImSlot_lt N i₁)
      · cases h
  unfold diffDotRowConstsEq
  rw [vfBigAnd_eval]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨fun k => ?_, fun m => ?_⟩
    · have hk := (slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (aSlot_lt N r k)) vSlot
        (fun p hp => by cases hp)).mp (h _ (Or.inl ⟨k, rfl⟩))
      simp only [intDiffDotRow, diffDotRow, NormalizedConnInstance.withRefl_n, List.map_nil,
        List.sum_nil, zero_add] at hk ⊢
      rw [hdn] at hk
      exact hk
    · have hm := (slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (bSlot_lt N r m)) vSlot
        (hbTerms m)).mp (h _ (Or.inr ⟨m, rfl⟩))
      rw [List.map_append, List.sum_append] at hm
      have ht2 : ((if m = i₂ then [((g.conj * p₂).re, zReSlot N i₂),
          (-(g.conj * p₂).im, zImSlot N i₂)] else []).map
          fun p => p.1 * vSlot p.2).sum =
          if m = i₂ then (g.conj * z i₂ * p₂).re else 0 := by
        split_ifs
        · simp [hzRe, hzIm, GaussianInt.mul_re]; ring
        · simp
      have ht1 : ((if m = i₁ then [(-(g.conj * p₁).re, zReSlot N i₁),
          ((g.conj * p₁).im, zImSlot N i₁)] else []).map
          fun p => p.1 * vSlot p.2).sum =
          if m = i₁ then -((g.conj * z i₁ * p₁).re) else 0 := by
        split_ifs
        · simp [hzRe, hzIm, GaussianInt.mul_re]; ring
        · simp
      rw [ht2, ht1] at hm
      simp only [intDiffDotRow, add_zero] at hm ⊢
      by_cases h1 : m = i₁ <;> by_cases h2 : m = i₂
      · subst h1; simp [h2, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re,
          GaussianInt.conj_im] at hm ⊢; linarith
      · subst h1; simp [h2, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re,
          GaussianInt.conj_im] at hm ⊢; linarith
      · subst h2; simp [h1, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re,
          GaussianInt.conj_im] at hm ⊢; linarith
      · simp [h1, h2] at hm ⊢; linarith
  · rintro ⟨ha, hb⟩ φ (⟨k, rfl⟩ | ⟨m, rfl⟩)
    · rw [slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (aSlot_lt N r k)) vSlot (fun p hp => by cases hp)]
      have hak := ha k
      simp only [intDiffDotRow, diffDotRow, NormalizedConnInstance.withRefl_n] at hak
      simp only [List.map_nil, List.sum_nil, zero_add, hdn]
      exact hak
    · rw [slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (bSlot_lt N r m)) vSlot (hbTerms m)]
      rw [List.map_append, List.sum_append]
      have ht2 : ((if m = i₂ then [((g.conj * p₂).re, zReSlot N i₂),
          (-(g.conj * p₂).im, zImSlot N i₂)] else []).map
          fun p => p.1 * vSlot p.2).sum =
          if m = i₂ then (g.conj * z i₂ * p₂).re else 0 := by
        split_ifs
        · simp [hzRe, hzIm, GaussianInt.mul_re]; ring
        · simp
      have ht1 : ((if m = i₁ then [(-(g.conj * p₁).re, zReSlot N i₁),
          ((g.conj * p₁).im, zImSlot N i₁)] else []).map
          fun p => p.1 * vSlot p.2).sum =
          if m = i₁ then -((g.conj * z i₁ * p₁).re) else 0 := by
        split_ifs
        · simp [hzRe, hzIm, GaussianInt.mul_re]; ring
        · simp
      rw [ht2, ht1]
      have hbm := hb m
      simp only [intDiffDotRow] at hbm
      by_cases h1 : m = i₁ <;> by_cases h2 : m = i₂
      · subst h1; simp [h2, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re,
          GaussianInt.conj_im] at hbm ⊢; linarith
      · subst h1; simp [h2, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re,
          GaussianInt.conj_im] at hbm ⊢; linarith
      · subst h2; simp [h1, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re,
          GaussianInt.conj_im] at hbm ⊢; linarith
      · simp [h1, h2] at hbm ⊢; linarith

/-- Row constraints for `intDiffDotRow N_τ z (gc * z ig) i₁ p₁ i₂ p₂ cζ`. -/
def diffDotRowLinEq (N : NormalizedConnInstance) (r : Fin (refinedNumRows N))
    (gc : GaussianInt) (ig : Fin N.n) (i₁ : Fin N.n) (p₁ : GaussianInt)
    (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) : QFFormula (varCount N) :=
  let hW := one_le_variantIntWidth N
  let d := 2 * N.n - 1
  let aFs := (List.finRange d).map fun k =>
    let c0 : ℤ := if k.1 = d - 1 then cζ else 0
    let t1re : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then
        [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)]
      else []
    let t1im : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then
        [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)]
      else []
    let t2re : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then
        [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)]
      else []
    let t2im : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then
        [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)]
      else []
    slotLinEq hW (aSlot N r k) (t1re ++ t1im ++ t2re ++ t2im) c0
  let u₁ := gc.conj * p₁
  let u₂ := gc.conj * p₂
  let bFs := (List.finRange N.n).map fun m =>
    let t2 : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if m = i₂ then [(u₂.re, zProdReSlot N ig i₂), (-u₂.im, zProdImSlot N ig i₂)] else []
    let t1 : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N))) :=
      if m = i₁ then [(-u₁.re, zProdReSlot N ig i₁), (u₁.im, zProdImSlot N ig i₁)] else []
    slotLinEq hW (bSlot N r m) (t2 ++ t1) 0
  vfBigAnd (aFs ++ bFs)

lemma diffDotRowLinEq_eval (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin (N.withRefl τ).n → GaussianInt) (r : Fin (refinedNumRows N))
    (gc : GaussianInt) (ig : Fin N.n) (i₁ : Fin N.n) (p₁ : GaussianInt)
    (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) (x : Fin (varCount N) → ℝ)
    (vSlot : (Fin (variantIntWidth N) → Fin (varCount N)) → ℤ)
    (hSlot : ∀ s, (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ))
    (hzRe : ∀ j : Fin N.n, vSlot (zReSlot N j) = (z j).re)
    (hzIm : ∀ j : Fin N.n, vSlot (zImSlot N j) = (z j).im)
    (hzProdRe : ∀ i j : Fin N.n, vSlot (zProdReSlot N i j) = ((z i).conj * z j).re)
    (hzProdIm : ∀ i j : Fin N.n, vSlot (zProdImSlot N i j) = ((z i).conj * z j).im) :
    (diffDotRowLinEq N r gc ig i₁ p₁ i₂ p₂ cζ).eval x ↔
      (∀ k : Fin (2 * N.n - 1),
        vSlot (aSlot N r k) =
          (intDiffDotRow (N.withRefl τ) z (gc * z ig) i₁ p₁ i₂ p₂ cζ).a k) ∧
      (∀ m : Fin N.n,
        vSlot (bSlot N r m) =
          (intDiffDotRow (N.withRefl τ) z (gc * z ig) i₁ p₁ i₂ p₂ cζ).bNum m) := by
  have hdn : 2 * N.n - 1 - 1 = 2 * N.n - 2 := by omega
  have haTerms : ∀ k : Fin (2 * N.n - 1), ∀ p ∈
      (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)] else []) ++
      (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)] else []) ++
      (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)] else []) ++
      (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)] else []),
      (twoIntPoly (one_le_variantIntWidth N) p.2).eval x = 2 * (vSlot p.2 : ℝ) := by
    intro k p hp
    simp only [List.mem_append] at hp
    rcases hp with ((h | h) | h) | h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zReSlot_lt N ig)
        · exact hSlot _ (zImSlot_lt N ig)
      · cases h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zImSlot_lt N ig)
        · exact hSlot _ (zReSlot_lt N ig)
      · cases h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zReSlot_lt N ig)
        · exact hSlot _ (zImSlot_lt N ig)
      · cases h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zImSlot_lt N ig)
        · exact hSlot _ (zReSlot_lt N ig)
      · cases h
  have hbTerms : ∀ m : Fin N.n, ∀ p ∈
      (if m = i₂ then [((gc.conj * p₂).re, zProdReSlot N ig i₂), (-(gc.conj * p₂).im, zProdImSlot N ig i₂)] else []) ++
      (if m = i₁ then [(-(gc.conj * p₁).re, zProdReSlot N ig i₁), ((gc.conj * p₁).im, zProdImSlot N ig i₁)] else []),
      (twoIntPoly (one_le_variantIntWidth N) p.2).eval x = 2 * (vSlot p.2 : ℝ) := by
    intro m p hp
    rw [List.mem_append] at hp
    rcases hp with h | h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zProdReSlot_lt N ig i₂)
        · exact hSlot _ (zProdImSlot_lt N ig i₂)
      · cases h
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hSlot _ (zProdReSlot_lt N ig i₁)
        · exact hSlot _ (zProdImSlot_lt N ig i₁)
      · cases h
  have ha_sum : ∀ k : Fin (2 * N.n - 1),
      ((if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)] else []).map
        fun p => p.1 * vSlot p.2).sum +
      ((if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)] else []).map
        fun p => p.1 * vSlot p.2).sum +
      ((if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)] else []).map
        fun p => p.1 * vSlot p.2).sum +
      ((if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)] else []).map
        fun p => p.1 * vSlot p.2).sum +
      (if k.1 = 2 * N.n - 1 - 1 then cζ else 0) =
      (intDiffDotRow (N.withRefl τ) z (gc * z ig) i₁ p₁ i₂ p₂ cζ).a k := by
    intro k
    have hgre : (gc * z ig).re = gc.re * (z ig).re - gc.im * (z ig).im := rfl
    have hgim : (gc * z ig).im = gc.re * (z ig).im + gc.im * (z ig).re := rfl
    have h1a : ((if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then
        [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)] else []).map fun p => p.1 * vSlot p.2).sum =
        if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then (gc * z ig).re else 0 := by
      by_cases h : i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1)
      · simp [h, hzRe, hzIm, hgre]; ring
      · simp [h]
    have h1b : ((if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then
        [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)] else []).map fun p => p.1 * vSlot p.2).sum =
        if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then (gc * z ig).im else 0 := by
      by_cases h : i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1
      · simp [h, hzRe, hzIm, hgim]
      · simp [h]
    have h2a : ((if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then
        [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)] else []).map fun p => p.1 * vSlot p.2).sum =
        -(if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then (gc * z ig).re else 0) := by
      by_cases h : i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1)
      · simp [h, hzRe, hzIm, hgre]; ring
      · simp [h]
    have h2b : ((if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then
        [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)] else []).map fun p => p.1 * vSlot p.2).sum =
        -(if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then (gc * z ig).im else 0) := by
      by_cases h : i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1
      · simp [h, hzRe, hzIm, hgim]; ring
      · simp [h]
    rw [h1a, h1b, h2a, h2b, hdn]
    simp only [intDiffDotRow, diffDotRow, NormalizedConnInstance.withRefl_n]
    omega
  have hb_sum : ∀ m : Fin N.n,
      ((if m = i₂ then [((gc.conj * p₂).re, zProdReSlot N ig i₂),
          (-(gc.conj * p₂).im, zProdImSlot N ig i₂)] else []).map
        fun p => p.1 * vSlot p.2).sum +
      ((if m = i₁ then [(-(gc.conj * p₁).re, zProdReSlot N ig i₁),
          ((gc.conj * p₁).im, zProdImSlot N ig i₁)] else []).map
        fun p => p.1 * vSlot p.2).sum =
      (intDiffDotRow (N.withRefl τ) z (gc * z ig) i₁ p₁ i₂ p₂ cζ).bNum m := by
    intro m
    have hmul : ∀ (i : Fin N.n) (p : GaussianInt),
        ((gc * z ig).conj * z i * p).re =
          (gc.conj * p).re * ((z ig).conj * z i).re -
          (gc.conj * p).im * ((z ig).conj * z i).im := by
      intro i p
      simp only [GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.conj_re, GaussianInt.conj_im]
      ring
    have h2 : ((if m = i₂ then [((gc.conj * p₂).re, zProdReSlot N ig i₂),
        (-(gc.conj * p₂).im, zProdImSlot N ig i₂)] else []).map fun p => p.1 * vSlot p.2).sum =
        if m = i₂ then ((gc * z ig).conj * z i₂ * p₂).re else 0 := by
      by_cases h : m = i₂
      · simp [h, hzProdRe, hzProdIm, hmul]; ring
      · simp [h]
    have h1 : ((if m = i₁ then [(-(gc.conj * p₁).re, zProdReSlot N ig i₁),
        ((gc.conj * p₁).im, zProdImSlot N ig i₁)] else []).map fun p => p.1 * vSlot p.2).sum =
        -(if m = i₁ then ((gc * z ig).conj * z i₁ * p₁).re else 0) := by
      by_cases h : m = i₁
      · simp [h, hzProdRe, hzProdIm, hmul]; ring
      · simp [h]
    rw [h2, h1]
    rfl
  unfold diffDotRowLinEq
  rw [vfBigAnd_eval]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨fun k => ?_, fun m => ?_⟩
    · have hk := (slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (aSlot_lt N r k)) vSlot
        (haTerms k)).mp (h _ (Or.inl ⟨k, rfl⟩))
      simp only [List.map_append, List.sum_append] at hk
      rw [hk, ha_sum k]
    · have hm := (slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (bSlot_lt N r m)) vSlot
        (hbTerms m)).mp (h _ (Or.inr ⟨m, rfl⟩))
      simp only [List.map_append, List.sum_append] at hm
      rw [hm, hb_sum m, add_zero]
  · rintro ⟨ha, hb⟩ φ (⟨k, rfl⟩ | ⟨m, rfl⟩)
    · rw [slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (aSlot_lt N r k)) vSlot (haTerms k)]
      simp only [List.map_append, List.sum_append]
      rw [ha k, ha_sum k]
    · rw [slotLinEq_eval _ _ _ _ x (vSlot _) (hSlot _ (bSlot_lt N r m)) vSlot (hbTerms m)]
      simp only [List.map_append, List.sum_append]
      rw [hb m, hb_sum m, add_zero]

private lemma vf_getElem_congr {α : Type*} (l : List α) (a b : ℕ) (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

private lemma vf_getElem_flatMap_finRange {α : Type*} (n K : ℕ) (f : Fin n → List α)
    (hf : ∀ i : Fin n, (f i).length = K) (i : Fin n) (q : Fin K) :
    ((List.finRange n).flatMap f)[i.1 * K + q.1]'(by
      rw [List.length_flatMap]
      have hmap : ((List.finRange n).map fun j => (f j).length) = (List.finRange n).map fun _ => K :=
        List.map_congr_left fun j _ => hf j
      rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      calc i.1 * K + q.1 < i.1 * K + K := Nat.add_lt_add_left q.2 _
        _ = (i.1 + 1) * K := by ring
        _ ≤ n * K := Nat.mul_le_mul_right K i.2) =
      (f i)[q.1]'(by rw [hf i]; exact q.2) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have heq : (List.finRange (n + 1)).flatMap f = f 0 ++ (List.finRange n).flatMap (fun j => f j.succ) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have hlen0 : (f 0).length = K := hf 0
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, zero_add]
      have hbd0 : q.1 < ((List.finRange (n + 1)).flatMap f).length := by
        rw [heq, List.length_append, hlen0]; exact lt_of_lt_of_le q.2 (Nat.le_add_right _ _)
      rw [List.getElem_of_eq heq hbd0, List.getElem_append_left (by rw [hlen0]; exact q.2)]
    | succ i' =>
      have hbd : (i'.succ.1) * K + q.1 < ((List.finRange (n + 1)).flatMap f).length := by
        rw [List.length_flatMap]
        have hmap : ((List.finRange (n + 1)).map fun j => (f j).length) =
            (List.finRange (n + 1)).map fun _ => K := List.map_congr_left fun j _ => hf j
        rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
        calc i'.succ.1 * K + q.1 < i'.succ.1 * K + K := Nat.add_lt_add_left q.2 _
          _ = (i'.1 + 2) * K := by simp only [Fin.val_succ]; ring
          _ ≤ (n + 1) * K := Nat.mul_le_mul_right K i'.succ.2
      have hge : (f 0).length ≤ i'.succ.1 * K + q.1 := by
        rw [hlen0]
        have : 1 * K ≤ i'.succ.1 * K := Nat.mul_le_mul_right K (by simp)
        omega
      rw [List.getElem_of_eq heq hbd, List.getElem_append_right hge]
      have hsub : i'.succ.1 * K + q.1 - (f 0).length = i'.1 * K + q.1 := by
        rw [hlen0, Fin.val_succ, Nat.add_mul, one_mul]; omega
      refine Eq.trans (vf_getElem_congr _ _ _ _ (by
        rw [List.length_flatMap]
        have hmap : ((List.finRange n).map fun j => (f j.succ).length) =
            (List.finRange n).map fun _ => K := List.map_congr_left fun j _ => hf j.succ
        rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
        calc i'.1 * K + q.1 < i'.1 * K + K := Nat.add_lt_add_left q.2 _
          _ = (i'.1 + 1) * K := by ring
          _ ≤ n * K := Nat.mul_le_mul_right K i'.2) hsub) ?_
      exact ih (fun j => f j.succ) (fun j => hf j.succ) i'

private lemma intPolytopeRows_contact_len (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) :
    ((List.finRange (N_τ.n - 1)).flatMap fun idx =>
      let j : Fin N_τ.n := ⟨idx.1 + 1, by omega⟩
      let i : Fin N_τ.n := T.parent j
      let eP := T.psiEdge j
      let eC := T.chiEdge j
      let gPar := z i * eP.vec
      let gPerp := GaussianInt.I * z i * eP.vec
      [ intDiffDotRow N_τ z gPerp i eP.a j eC.a 0,
        intDiffDotRow N_τ z gPerp j eC.a i eP.a 0,
        intDiffDotRow N_τ z gPar j eC.a i eP.a (-1),
        intDiffDotRow N_τ z gPar i eP.b j eC.b (-1) ]).length = 4 * (N_τ.n - 1) := by
  rw [List.length_flatMap]
  simp [List.map_const', mul_comm]

private lemma intPolytopeRows_sep_len (N_τ : NormalizedConnInstance)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ) :
    ((List.finRange N_τ.triPairs.length).flatMap fun pIdx =>
      let tp := N_τ.triPairs.get pIdx
      let Δi := (N_τ.pieces tp.i).triangles.get tp.ti
      let Δj := (N_τ.pieces tp.j).triangles.get tp.tj
      let (owner, sideIdx) := sides pIdx
      if !owner then
        let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
        (List.finRange 3).map fun q =>
          intDiffDotRow N_τ z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
        (List.finRange 3).map fun q =>
          intDiffDotRow N_τ z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length = 3 * N_τ.triPairs.length := by
  rw [List.length_flatMap]
  have hmap : ∀ pIdx : Fin N_τ.triPairs.length,
      (let tp := N_τ.triPairs.get pIdx
       let Δi := (N_τ.pieces tp.i).triangles.get tp.ti
       let Δj := (N_τ.pieces tp.j).triangles.get tp.tj
       let (owner, sideIdx) := sides pIdx
       if !owner then
         let g := -GaussianInt.I * z tp.i * Δi.sideVec sideIdx
         (List.finRange 3).map fun q =>
           intDiffDotRow N_τ z g tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
       else
         let g := -GaussianInt.I * z tp.j * Δj.sideVec sideIdx
         (List.finRange 3).map fun q =>
           intDiffDotRow N_τ z g tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0).length = 3 := by
    intro pIdx; dsimp only; split_ifs <;> simp
  simp only [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]

private lemma intPolytopeRows_length' (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ) :
    (intPolytopeRows N_τ T z sides).length = polytopeNumRows N_τ := by
  unfold intPolytopeRows polytopeNumRows
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [intPolytopeRows_contact_len N_τ T z, intPolytopeRows_sep_len N_τ z sides]

private lemma intPolytopeRows_get_contact (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ)
    (idx : Fin (N_τ.n - 1)) (q : Fin 4) :
    let j : Fin N_τ.n := ⟨idx.1 + 1, by omega⟩
    let i := T.parent j
    let eP := T.psiEdge j
    let eC := T.chiEdge j
    let gPar := z i * eP.vec
    let gPerp := GaussianInt.I * z i * eP.vec
    let r := 4 * idx.1 + q.1
    (intPolytopeRows N_τ T z sides)[r]'(by
      rw [intPolytopeRows_length']; unfold polytopeNumRows; have := idx.2; have := q.2; omega) =
      [ intDiffDotRow N_τ z gPerp i eP.a j eC.a 0,
        intDiffDotRow N_τ z gPerp j eC.a i eP.a 0,
        intDiffDotRow N_τ z gPar j eC.a i eP.a (-1),
        intDiffDotRow N_τ z gPar i eP.b j eC.b (-1) ][q.1]'q.2 := by
  intro j i eP eC gPar gPerp r
  have hc_len := intPolytopeRows_contact_len N_τ T z
  have hr_lt : r < 4 * (N_τ.n - 1) := by dsimp only [r]; have := idx.2; have := q.2; omega
  unfold intPolytopeRows; dsimp only
  rw [List.getElem_append_left, List.getElem_append_left]
  · have hflat := vf_getElem_flatMap_finRange (N_τ.n - 1) 4
      (fun idx' =>
        let j' : Fin N_τ.n := ⟨idx'.1 + 1, by omega⟩
        let i' := T.parent j'
        let eP' := T.psiEdge j'
        let eC' := T.chiEdge j'
        let gPar' := z i' * eP'.vec
        let gPerp' := GaussianInt.I * z i' * eP'.vec
        [ intDiffDotRow N_τ z gPerp' i' eP'.a j' eC'.a 0,
          intDiffDotRow N_τ z gPerp' j' eC'.a i' eP'.a 0,
          intDiffDotRow N_τ z gPar' j' eC'.a i' eP'.a (-1),
          intDiffDotRow N_τ z gPar' i' eP'.b j' eC'.b (-1) ])
      (fun _ => rfl) idx q
    refine Eq.trans (vf_getElem_congr _ r (idx.1 * 4 + q.1) (by rw [hc_len]; exact hr_lt)
      (by rw [hc_len]; have := idx.2; have := q.2; omega) (by dsimp only [r]; omega)) ?_
    exact hflat
  · rw [hc_len]; exact hr_lt
  · rw [List.length_append, hc_len]; omega

private lemma intPolytopeRows_get_sep (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ)
    (pIdx : Fin N_τ.triPairs.length) (q : Fin 3) :
    let tp := N_τ.triPairs.get pIdx
    let Δi := (N_τ.pieces tp.i).triangles.get tp.ti
    let Δj := (N_τ.pieces tp.j).triangles.get tp.tj
    let owner := (sides pIdx).1
    let sideIdx := (sides pIdx).2
    let r := 4 * (N_τ.n - 1) + 3 * pIdx.1 + q.1
    (intPolytopeRows N_τ T z sides)[r]'(by
      rw [intPolytopeRows_length']; unfold polytopeNumRows; have := pIdx.2; have := q.2; omega) =
      if !owner then
        intDiffDotRow N_τ z (-GaussianInt.I * z tp.i * Δi.sideVec sideIdx)
          tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        intDiffDotRow N_τ z (-GaussianInt.I * z tp.j * Δj.sideVec sideIdx)
          tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0 := by
  intro tp Δi Δj owner sideIdx r
  have hc_len := intPolytopeRows_contact_len N_τ T z
  have hs_len := intPolytopeRows_sep_len N_τ z sides
  unfold intPolytopeRows; dsimp only
  rw [List.getElem_append_left, List.getElem_append_right]
  · have hflat := vf_getElem_flatMap_finRange N_τ.triPairs.length 3
      (fun pIdx0 =>
        let tp0 := N_τ.triPairs.get pIdx0
        let Δi0 := (N_τ.pieces tp0.i).triangles.get tp0.ti
        let Δj0 := (N_τ.pieces tp0.j).triangles.get tp0.tj
        let (owner0, sideIdx0) := sides pIdx0
        if !owner0 then
          let g := -GaussianInt.I * z tp0.i * Δi0.sideVec sideIdx0
          (List.finRange 3).map fun q0 =>
            intDiffDotRow N_τ z g tp0.j (Δj0.v q0) tp0.i (Δi0.v sideIdx0) 0
        else
          let g := -GaussianInt.I * z tp0.j * Δj0.sideVec sideIdx0
          (List.finRange 3).map fun q0 =>
            intDiffDotRow N_τ z g tp0.i (Δi0.v q0) tp0.j (Δj0.v sideIdx0) 0)
      (fun pIdx0 => by dsimp only; split_ifs <;> simp) pIdx q
    have hsub_lt : r - ((List.finRange (N_τ.n - 1)).flatMap fun idx' =>
        let j' : Fin N_τ.n := ⟨idx'.1 + 1, by omega⟩
        let i' := T.parent j'
        let eP' := T.psiEdge j'
        let eC' := T.chiEdge j'
        let gPar' := z i' * eP'.vec
        let gPerp' := GaussianInt.I * z i' * eP'.vec
        [ intDiffDotRow N_τ z gPerp' i' eP'.a j' eC'.a 0,
          intDiffDotRow N_τ z gPerp' j' eC'.a i' eP'.a 0,
          intDiffDotRow N_τ z gPar' j' eC'.a i' eP'.a (-1),
          intDiffDotRow N_τ z gPar' i' eP'.b j' eC'.b (-1) ]).length <
        ((List.finRange N_τ.triPairs.length).flatMap fun pIdx0 =>
          let tp0 := N_τ.triPairs.get pIdx0
          let Δi0 := (N_τ.pieces tp0.i).triangles.get tp0.ti
          let Δj0 := (N_τ.pieces tp0.j).triangles.get tp0.tj
          let (owner0, sideIdx0) := sides pIdx0
          if !owner0 then
            let g := -GaussianInt.I * z tp0.i * Δi0.sideVec sideIdx0
            (List.finRange 3).map fun q0 =>
              intDiffDotRow N_τ z g tp0.j (Δj0.v q0) tp0.i (Δi0.v sideIdx0) 0
          else
            let g := -GaussianInt.I * z tp0.j * Δj0.sideVec sideIdx0
            (List.finRange 3).map fun q0 =>
              intDiffDotRow N_τ z g tp0.i (Δi0.v q0) tp0.j (Δj0.v sideIdx0) 0).length := by
      rw [hc_len, hs_len]; dsimp only [r]; have := pIdx.2; have := q.2; omega
    refine Eq.trans (vf_getElem_congr _ _ (pIdx.1 * 3 + q.1) hsub_lt
      (by rw [hs_len]; have := pIdx.2; have := q.2; omega)
      (by rw [hc_len]; dsimp only [r]; omega)) ?_
    rw [hflat]
    dsimp only [tp, Δi, Δj, owner, sideIdx]
    split_ifs
    · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  · rw [hc_len]; dsimp only [r]; omega
  · rw [List.length_append, hc_len, hs_len]; dsimp only [r]; have := pIdx.2; have := q.2; omega

private lemma intPolytopeRows_get_marginLow (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ) :
    let r := 4 * (N_τ.n - 1) + 3 * N_τ.triPairs.length
    (intPolytopeRows N_τ T z sides)[r]'(by
      rw [intPolytopeRows_length']; unfold polytopeNumRows; omega) =
      intMarginLowRow N_τ := by
  intro r
  have hc_len := intPolytopeRows_contact_len N_τ T z
  have hs_len := intPolytopeRows_sep_len N_τ z sides
  unfold intPolytopeRows; dsimp only
  rw [List.getElem_append_right]
  · exact vf_getElem_congr [intMarginLowRow N_τ, intMarginHighRow N_τ z] _ 0
      (by rw [List.length_append, hc_len, hs_len]; dsimp only [r]; simp only [List.length_cons, List.length_nil]; omega)
      (by simp)
      (by rw [List.length_append, hc_len, hs_len]; dsimp only [r]; omega)
  · rw [List.length_append, hc_len, hs_len]

private lemma intPolytopeRows_get_marginHigh (N_τ : NormalizedConnInstance) (T : ContactTree N_τ)
    (z : Fin N_τ.n → GaussianInt) (sides : ChoiceOfSides N_τ) :
    let r := 4 * (N_τ.n - 1) + 3 * N_τ.triPairs.length + 1
    (intPolytopeRows N_τ T z sides)[r]'(by
      rw [intPolytopeRows_length']; unfold polytopeNumRows; omega) =
      intMarginHighRow N_τ z := by
  intro r
  have hc_len := intPolytopeRows_contact_len N_τ T z
  have hs_len := intPolytopeRows_sep_len N_τ z sides
  unfold intPolytopeRows; dsimp only
  rw [List.getElem_append_right]
  · exact vf_getElem_congr [intMarginLowRow N_τ, intMarginHighRow N_τ z] _ 1
      (by rw [List.length_append, hc_len, hs_len]; dsimp only [r]; simp only [List.length_cons, List.length_nil]; omega)
      (by simp)
      (by rw [List.length_append, hc_len, hs_len]; dsimp only [r]; omega)
  · rw [List.length_append, hc_len, hs_len]; dsimp only [r]; omega

lemma refinedIntRows_get_contact (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (idx : Fin (N.n - 1)) (q : Fin 4) :
    let j : Fin (N.withRefl τ).n := ⟨idx.1 + 1, by simp; omega⟩
    let i := T.parent j
    let eP := T.psiEdge j
    let eC := T.chiEdge j
    let gPar := z i * eP.vec
    let gPerp := GaussianInt.I * z i * eP.vec
    let r : Fin (refinedNumRows N) := ⟨4 * idx.1 + q.1, by
      unfold refinedNumRows polytopeNumRows
      have := idx.2; have := q.2; omega⟩
    (refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
      [ intDiffDotRow (N.withRefl τ) z gPerp i eP.a j eC.a 0,
        intDiffDotRow (N.withRefl τ) z gPerp j eC.a i eP.a 0,
        intDiffDotRow (N.withRefl τ) z gPar j eC.a i eP.a (-1),
        intDiffDotRow (N.withRefl τ) z gPar i eP.b j eC.b (-1) ].get q := by
  intro j i eP eC gPar gPerp r
  have hr_lt : r.1 < (intPolytopeRows (N.withRefl τ) T z sides).length := by
    rw [intPolytopeRows_length']; unfold polytopeNumRows
    simp only [r, NormalizedConnInstance.withRefl_n]; have := idx.2; have := q.2; omega
  rw [List.get_eq_getElem, List.get_eq_getElem]
  unfold refinedIntRows
  rw [List.getElem_append_left hr_lt]
  exact intPolytopeRows_get_contact (N.withRefl τ) T z sides ⟨idx.1, by simp⟩ q

lemma refinedIntRows_get_sep (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (pIdx : Fin N.triPairs.length) (q : Fin 3) :
    let pIdx' : Fin (N.withRefl τ).triPairs.length :=
      ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩
    let tp := (N.withRefl τ).triPairs.get pIdx'
    let Δi := ((N.withRefl τ).pieces tp.i).triangles.get tp.ti
    let Δj := ((N.withRefl τ).pieces tp.j).triangles.get tp.tj
    let (owner, sideIdx) := sides pIdx'
    let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
      unfold refinedNumRows polytopeNumRows
      have := pIdx.2; have := q.2; omega⟩
    (refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
      if !owner then
        intDiffDotRow (N.withRefl τ) z (-GaussianInt.I * z tp.i * Δi.sideVec sideIdx)
          tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
      else
        intDiffDotRow (N.withRefl τ) z (-GaussianInt.I * z tp.j * Δj.sideVec sideIdx)
          tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0 := by
  intro pIdx' tp Δi Δj
  cases h_sides : sides pIdx' with | mk owner sideIdx =>
  dsimp only
  have hr_bd : 4 * (N.n - 1) + 3 * pIdx.1 + q.1 < refinedNumRows N := by
    unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega
  have hr_lt : 4 * (N.n - 1) + 3 * pIdx.1 + q.1 < (intPolytopeRows (N.withRefl τ) T z sides).length := by
    rw [intPolytopeRows_length']; unfold polytopeNumRows
    simp only [NormalizedConnInstance.withRefl_n, N.withRefl_triPairs_length]
    have := pIdx.2; have := q.2; omega
  rw [List.get_eq_getElem]
  unfold refinedIntRows
  rw [List.getElem_append_left hr_lt]
  refine Eq.trans (vf_getElem_congr _ (4 * (N.n - 1) + 3 * pIdx.1 + q.1)
    (4 * ((N.withRefl τ).n - 1) + 3 * pIdx'.1 + q.1) hr_lt
    (by rw [intPolytopeRows_length']; unfold polytopeNumRows
        have := pIdx'.2; have := q.2; omega)
    (by simp only [pIdx', NormalizedConnInstance.withRefl_n])) ?_
  have hsep := intPolytopeRows_get_sep (N.withRefl τ) T z sides pIdx' q
  dsimp only at hsep
  rw [h_sides] at hsep
  exact hsep

lemma refinedIntRows_get_marginLow (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * N.triPairs.length, by
      unfold refinedNumRows polytopeNumRows; omega⟩
    (refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
      intMarginLowRow (N.withRefl τ) := by
  intro r
  have hr_lt : r.1 < (intPolytopeRows (N.withRefl τ) T z sides).length := by
    rw [intPolytopeRows_length']; unfold polytopeNumRows
    simp only [r, NormalizedConnInstance.withRefl_n, N.withRefl_triPairs_length]; omega
  rw [List.get_eq_getElem]
  unfold refinedIntRows
  rw [List.getElem_append_left hr_lt]
  refine Eq.trans (vf_getElem_congr _ r.1 (4 * ((N.withRefl τ).n - 1) + 3 * (N.withRefl τ).triPairs.length)
    hr_lt (by rw [intPolytopeRows_length']; unfold polytopeNumRows; omega)
    (by simp only [r, NormalizedConnInstance.withRefl_n, N.withRefl_triPairs_length])) ?_
  exact intPolytopeRows_get_marginLow (N.withRefl τ) T z sides

lemma refinedIntRows_get_marginHigh (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges) :
    let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * N.triPairs.length + 1, by
      unfold refinedNumRows polytopeNumRows; omega⟩
    (refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
      intMarginHighRow (N.withRefl τ) z := by
  intro r
  have hr_lt : r.1 < (intPolytopeRows (N.withRefl τ) T z sides).length := by
    rw [intPolytopeRows_length']; unfold polytopeNumRows
    simp only [r, NormalizedConnInstance.withRefl_n, N.withRefl_triPairs_length]; omega
  rw [List.get_eq_getElem]
  unfold refinedIntRows
  rw [List.getElem_append_left hr_lt]
  refine Eq.trans (vf_getElem_congr _ r.1 (4 * ((N.withRefl τ).n - 1) + 3 * (N.withRefl τ).triPairs.length + 1)
    hr_lt (by rw [intPolytopeRows_length']; unfold polytopeNumRows; omega)
    (by simp only [r, NormalizedConnInstance.withRefl_n, N.withRefl_triPairs_length])) ?_
  exact intPolytopeRows_get_marginHigh (N.withRefl τ) T z sides

private lemma intSignPairRows_length (N_τ : NormalizedConnInstance) (z : Fin N_τ.n → GaussianInt)
    (g : GaussianInt) (i₁ : Fin N_τ.n) (p₁ : GaussianInt)
    (i₂ : Fin N_τ.n) (p₂ : GaussianInt) (s : Sign3) :
    (intSignPairRows N_τ z g i₁ p₁ i₂ p₂ s).length = 2 := by
  cases s <;> rfl

private lemma intSignTableRows_get (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin N.n → GaussianInt) (st : SignTable N.numEdges)
    (α β : Fin N.numEdges) (tag : Fin 5) (q : Fin 2)
    (hidx : α.1 * (10 * N.numEdges) + (β.1 * 10 + (2 * tag.1 + q.1)) <
      (intSignTableRows N τ z st).length) :
    (intSignTableRows N τ z st)[α.1 * (10 * N.numEdges) + (β.1 * 10 + (2 * tag.1 + q.1))]'hidx =
      let N_τ := N.withRefl τ
      let iα : Fin N_τ.n := ownerPiece N α
      let iβ : Fin N_τ.n := ownerPiece N β
      let eα := edgeAt N τ α
      let eβ := edgeAt N τ β
      let hβ := z iβ * eβ.vec
      if tag.1 = 0 then
        (intSignPairRows N_τ z 1 iα eα.a iβ eβ.a (st.sx α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 1 then
        (intSignPairRows N_τ z GaussianInt.I iα eα.a iβ eβ.a (st.sy α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 2 then
        (intSignPairRows N_τ z (-GaussianInt.I * hβ) iα eα.a iβ eβ.a (st.sPerp α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 3 then
        (intSignPairRows N_τ z hβ iα eα.a iβ eβ.a (st.sParA α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else
        (intSignPairRows N_τ z hβ iα eα.a iβ eβ.b (st.sParB α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2) := by
  have hinner_len : ∀ α' : Fin N.numEdges,
      ((List.finRange N.numEdges).flatMap fun β' => intSignCellRows N τ z st α' β').length =
        10 * N.numEdges := by
    intro α'
    rw [List.length_flatMap]
    have hmap : ((List.finRange N.numEdges).map fun β' => (intSignCellRows N τ z st α' β').length) =
        (List.finRange N.numEdges).map (fun _ => 10) :=
      List.map_congr_left fun β' _ => by
        unfold intSignCellRows; simp only [List.length_append]
        cases st.sx α' β' <;> cases st.sy α' β' <;> cases st.sPerp α' β' <;>
          cases st.sParA α' β' <;> cases st.sParB α' β' <;> rfl
    rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_comm]
  have hcell_len : ∀ α' β' : Fin N.numEdges, (intSignCellRows N τ z st α' β').length = 10 := by
    intro α' β'
    unfold intSignCellRows; simp only [List.length_append]
    cases st.sx α' β' <;> cases st.sy α' β' <;> cases st.sPerp α' β' <;>
      cases st.sParA α' β' <;> cases st.sParB α' β' <;> rfl
  have hq_idx : β.1 * 10 + (2 * tag.1 + q.1) < 10 * N.numEdges := by
    have := β.2; have := tag.2; have := q.2; nlinarith
  have hflat1 := vf_getElem_flatMap_finRange N.numEdges (10 * N.numEdges)
    (fun α' => (List.finRange N.numEdges).flatMap fun β' => intSignCellRows N τ z st α' β')
    hinner_len α ⟨β.1 * 10 + (2 * tag.1 + q.1), hq_idx⟩
  have hflat2 := vf_getElem_flatMap_finRange N.numEdges 10
    (fun β' => intSignCellRows N τ z st α β')
    (hcell_len α) β ⟨2 * tag.1 + q.1, by have := tag.2; have := q.2; omega⟩
  unfold intSignTableRows
  refine Eq.trans hflat1 ?_
  refine Eq.trans hflat2 ?_
  unfold intSignCellRows
  dsimp only
  have h2len : ∀ (g : GaussianInt) (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
      (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt) (s : Sign3),
      (intSignPairRows (N.withRefl τ) z g i₁ p₁ i₂ p₂ s).length = 2 := by
    intro _ _ _ _ _ s; cases s <;> rfl
  have hl0 : (intSignPairRows (N.withRefl τ) z 1 (ownerPiece N α) (edgeAt N τ α).a
      (ownerPiece N β) (edgeAt N τ β).a (st.sx α β)).length = 2 := h2len _ _ _ _ _ _
  have hl1 : (intSignPairRows (N.withRefl τ) z GaussianInt.I (ownerPiece N α) (edgeAt N τ α).a
      (ownerPiece N β) (edgeAt N τ β).a (st.sy α β)).length = 2 := h2len _ _ _ _ _ _
  have hl2 : (intSignPairRows (N.withRefl τ) z (-GaussianInt.I * (z (ownerPiece N β) * (edgeAt N τ β).vec))
      (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).a (st.sPerp α β)).length = 2 :=
    h2len _ _ _ _ _ _
  have hl3 : (intSignPairRows (N.withRefl τ) z (z (ownerPiece N β) * (edgeAt N τ β).vec)
      (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).a (st.sParA α β)).length = 2 :=
    h2len _ _ _ _ _ _
  have hl4 : (intSignPairRows (N.withRefl τ) z (z (ownerPiece N β) * (edgeAt N τ β).vec)
      (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).b (st.sParB α β)).length = 2 :=
    h2len _ _ _ _ _ _
  fin_cases tag <;> dsimp only
  · simp only [Nat.mul_zero, zero_add, ↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1]; omega)]
    rw [List.getElem_append_left (by simp only [hl0]; omega)]
  · simp only [Nat.mul_one, one_ne_zero, ↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1]; omega)]
    rw [List.getElem_append_right (by simp only [hl0]; omega)]
    exact vf_getElem_congr _ _ q.1 _ (by rw [hl1]; exact q.2) (by rw [hl0]; omega)
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
    rw [List.getElem_append_right (by simp only [List.length_append, hl0, hl1]; omega)]
    exact vf_getElem_congr _ _ q.1 _ (by rw [hl2]; exact q.2)
      (by simp only [List.length_append, hl0, hl1]; omega)
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)]
    rw [List.getElem_append_right (by simp only [List.length_append, hl0, hl1, hl2]; omega)]
    exact vf_getElem_congr _ _ q.1 _ (by rw [hl3]; exact q.2)
      (by simp only [List.length_append, hl0, hl1, hl2]; omega)
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [List.getElem_append_right (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)]
    exact vf_getElem_congr _ _ q.1 _ (by rw [hl4]; exact q.2)
      (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega)

lemma refinedIntRows_get_sign (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : ContactTree (N.withRefl τ)) (z : Fin (N.withRefl τ).n → GaussianInt)
    (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
    (α β : Fin N.numEdges) (tag : Fin 5) (q : Fin 2) :
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * tag.1 + q.1 < 10 := by omega
        nlinarith⟩
    (refinedIntRows N τ T z sides st).get ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
      let N_τ := N.withRefl τ
      let iα : Fin N_τ.n := ownerPiece N α
      let iβ : Fin N_τ.n := ownerPiece N β
      let eα := edgeAt N τ α
      let eβ := edgeAt N τ β
      let hβ := z iβ * eβ.vec
      if tag.1 = 0 then
        (intSignPairRows N_τ z 1 iα eα.a iβ eβ.a (st.sx α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 1 then
        (intSignPairRows N_τ z GaussianInt.I iα eα.a iβ eβ.a (st.sy α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 2 then
        (intSignPairRows N_τ z (-GaussianInt.I * hβ) iα eα.a iβ eβ.a (st.sPerp α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 3 then
        (intSignPairRows N_τ z hβ iα eα.a iβ eβ.a (st.sParA α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else
        (intSignPairRows N_τ z hβ iα eα.a iβ eβ.b (st.sParB α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2) := by
  intro r
  have hpoly_len : (intPolytopeRows (N.withRefl τ) T z sides).length = polytopeNumRows N := by
    rw [intPolytopeRows_length', polytopeNumRows, polytopeNumRows,
      NormalizedConnInstance.withRefl_n, N.withRefl_triPairs_length]
  unfold refinedIntRows
  rw [List.get_eq_getElem]
  rw [List.getElem_append_right (by rw [hpoly_len]; dsimp only [r]; omega)]
  have hsub : r.1 - (intPolytopeRows (N.withRefl τ) T z sides).length =
      α.1 * (10 * N.numEdges) + (β.1 * 10 + (2 * tag.1 + q.1)) := by
    rw [hpoly_len]; dsimp only [r]
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    ring
  have hbd_st : α.1 * (10 * N.numEdges) + (β.1 * 10 + (2 * tag.1 + q.1)) <
      (intSignTableRows N τ z st).length := by
    have hfull := refinedIntRows_length N τ T z sides st
    unfold refinedIntRows at hfull
    rw [List.length_append, hpoly_len] at hfull
    unfold refinedNumRows at hfull
    have hlen_st : (intSignTableRows N τ z st).length = 10 * N.numEdges ^ 2 := by omega
    rw [hlen_st, pow_two]
    have := α.2; have := β.2; have := tag.2; have := q.2
    nlinarith
  refine Eq.trans (vf_getElem_congr (intSignTableRows N τ z st) _ _ _ hbd_st hsub) ?_
  exact intSignTableRows_get N τ z st α β tag q hbd_st

/-! ### Formula Component Builders -/

def boolSignFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  (List.finRange (boolVarCount N)).map fun v =>
    .atom (.eqZero [smSq 1 ⟨v.1, lt_of_lt_of_le v.2 (boolVarCount_le_varCount N)⟩, smConst (-1)])

def reflFs (allowRefl : Bool) (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  if allowRefl then []
  else (List.finRange N.n).map fun i => varEqBool (tauVar N i) false

def oneHotFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let parentOH := (List.finRange N.n).map fun j => oneHot (parentVar N j)
  let depthOH := (List.finRange N.n).map fun j => oneHot (depthVar N j)
  let pEdgeOH := (List.finRange N.n).map fun j => oneHot (pEdgeVar N j)
  let cEdgeOH := (List.finRange N.n).map fun j => oneHot (cEdgeVar N j)
  let sideOH := (List.finRange N.triPairs.length).map fun pIdx => oneHot (sideIdxVar N pIdx)
  let signOH := (List.finRange 5).flatMap fun tag =>
    (List.finRange N.numEdges).flatMap fun α =>
      (List.finRange N.numEdges).map fun β => oneHot (signVar N tag α β)
  let selIOH := (List.finRange (2 * N.n - 1)).map fun k => oneHot (selectIVar N k)
  let cycLenOH := [oneHot (cycLenVar N)]
  let cycOH := (List.finRange N.numEdges).map fun k => oneHot (cycVar N k)
  parentOH ++ depthOH ++ pEdgeOH ++ cEdgeOH ++ sideOH ++ signOH ++ selIOH ++ cycLenOH ++ cycOH

def treeFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let rootDepth := [varEqBool (depthVar N ⟨0, N.hn⟩ ⟨0, N.hn⟩) true]
  let nonRootDepth := ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
    (List.finRange N.n).flatMap fun p =>
      (List.finRange N.n).flatMap fun dp =>
        (List.finRange N.n).map fun dj =>
          if dp.1 < dj.1 then .const true
          else imp3 (parentVar N j p) true (depthVar N p dp) true (depthVar N j dj) true (.const false)
  let pEdgeOwn := (List.finRange N.n).flatMap fun j =>
    (List.finRange N.numEdges).map fun α =>
      imp1 (pEdgeVar N j α) true (varEqBool (parentVar N j (ownerPiece N α)) true)
  let cEdgeOwn := (List.finRange N.n).flatMap fun j =>
    (List.finRange N.numEdges).map fun α =>
      if ownerPiece N α = j then .const true else varEqBool (cEdgeVar N j α) false
  rootDepth ++ nonRootDepth ++ pEdgeOwn ++ cEdgeOwn

def zFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let hW := one_le_variantIntWidth N
  let rootZ :=
    [ slotLinEq hW (zReSlot N ⟨0, N.hn⟩) [] 1,
      slotLinEq hW (zImSlot N ⟨0, N.hn⟩) [] 0 ]
  let midZ := ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
    (List.finRange N.numEdges).flatMap fun αp =>
      [false, true].map fun b =>
        let p := ownerPiece N αp
        let eP := condReflectEdge N αp b
        imp2 (pEdgeVar N j αp) true (tauVar N p) b
          (.and
            (slotLinEq hW (zMidReSlot N j) [(eP.vec.re, zReSlot N p), (-eP.vec.im, zImSlot N p)] 0)
            (slotLinEq hW (zMidImSlot N j) [(eP.vec.re, zImSlot N p), (eP.vec.im, zReSlot N p)] 0))
  let stepZ := ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
    (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
      [false, true].map fun b =>
        let αc := globalEdgeIdxC N j kc
        let eC := condReflectEdge N αc b
        let u := -eC.vec.conj
        imp2 (cEdgeVar N j αc) true (tauVar N j) b
          (.and
            (slotLinEq hW (zReSlot N j) [(u.re, zMidReSlot N j), (-u.im, zMidImSlot N j)] 0)
            (slotLinEq hW (zImSlot N j) [(u.re, zMidImSlot N j), (u.im, zMidReSlot N j)] 0))
  let prodZ := (List.finRange N.n).flatMap fun i =>
    (List.finRange N.n).flatMap fun j =>
      let imLhs := polySub
        (polyMul (twoIntPoly hW (zReSlot N i)) (twoIntPoly hW (zImSlot N j)))
        (polyMul (twoIntPoly hW (zImSlot N i)) (twoIntPoly hW (zReSlot N j)))
      let imRhs := polyScale 2 (twoIntPoly hW (zProdImSlot N i j))
      [ intSumMulEq hW [(zReSlot N i, zReSlot N j), (zImSlot N i, zImSlot N j)] true (zProdReSlot N i j),
        .atom (.eqZero (polySub imLhs imRhs)) ]
  let prefBase := [slotLinEq hW (prefNsSlot N 0) [] 1]
  let prefStep := (List.finRange N.n).map fun m =>
    intMulEq hW (prefNsSlot N m.castSucc) (zProdReSlot N m m) (prefNsSlot N m.succ)
  let suffBase := [slotLinEq hW (suffNsSlot N ⟨N.n, Nat.lt_succ_self N.n⟩) [] 1]
  let suffStep := (List.finRange N.n).map fun m =>
    intMulEq hW (zProdReSlot N m m) (suffNsSlot N m.succ) (suffNsSlot N m.castSucc)
  let otherStep := (List.finRange N.n).map fun m =>
    intMulEq hW (prefNsSlot N m.castSucc) (suffNsSlot N m.succ) (otherNsSlot N m)
  rootZ ++ midZ ++ stepZ ++ prodZ ++ prefBase ++ prefStep ++ suffBase ++ suffStep ++ otherStep

def matrixRowsFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let contactFs := (List.finRange (N.n - 1)).flatMap fun idx =>
    let j : Fin N.n := ⟨idx.1 + 1, by omega⟩
    (List.finRange N.numEdges).flatMap fun αp =>
      let p := ownerPiece N αp
      (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
        let αc := globalEdgeIdxC N j kc
        [false, true].flatMap fun bp =>
          [false, true].map fun bc =>
            let eP := condReflectEdge N αp bp
            let eC := condReflectEdge N αc bc
            let r0 : Fin (refinedNumRows N) := ⟨4 * idx.1, by
              unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
            let r1 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 1, by
              unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
            let r2 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 2, by
              unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
            let r3 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 3, by
              unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
            imp4 (pEdgeVar N j αp) true (cEdgeVar N j αc) true (tauVar N p) bp (tauVar N j) bc
              (.and (diffDotRowLinEq N r0 (GaussianInt.I * eP.vec) p p eP.a j eC.a 0)
              (.and (diffDotRowLinEq N r1 (GaussianInt.I * eP.vec) p j eC.a p eP.a 0)
              (.and (diffDotRowLinEq N r2 eP.vec p j eC.a p eP.a (-1))
                    (diffDotRowLinEq N r3 eP.vec p p eP.b j eC.b (-1)))))
  let sepFs := (List.finRange N.triPairs.length).flatMap fun pIdx =>
    let tp := N.triPairs.get pIdx
    [false, true].flatMap fun owner =>
      (List.finRange 3).flatMap fun sideIdx =>
        [false, true].flatMap fun bi =>
          [false, true].map fun bj =>
            let Δi := condReflectTri N tp.i tp.ti bi
            let Δj := condReflectTri N tp.j tp.tj bj
            imp4 (sideOwnerVar N pIdx) owner (sideIdxVar N pIdx sideIdx) true
              (tauVar N tp.i) bi (tauVar N tp.j) bj
              (vfBigAnd ((List.finRange 3).map fun q =>
                let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
                  unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
                if !owner then
                  diffDotRowLinEq N r (-GaussianInt.I * Δi.sideVec sideIdx) tp.i
                    tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
                else
                  diffDotRowLinEq N r (-GaussianInt.I * Δj.sideVec sideIdx) tp.j
                    tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0))
  let hW := one_le_variantIntWidth N
  let d := 2 * N.n - 1
  let rLow : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * N.triPairs.length, by
    unfold refinedNumRows polytopeNumRows; omega⟩
  let rHigh : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * N.triPairs.length + 1, by
    unfold refinedNumRows polytopeNumRows; omega⟩
  let marginLowFs :=
    ((List.finRange d).map fun k =>
      slotLinEq hW (aSlot N rLow k) [] (if k.1 = d - 1 then 1 else 0)) ++
    ((List.finRange N.n).map fun m =>
      slotLinEq hW (bSlot N rLow m) [] 0)
  let marginHighFs :=
    ((List.finRange d).map fun k =>
      slotLinEq hW (aSlot N rHigh k) [] (if k.1 = d - 1 then -1 else 0)) ++
    ((List.finRange N.n).map fun m =>
      if m = ⟨0, N.hn⟩ then slotLinEq hW (bSlot N rHigh m) [(-1, zProdReSlot N m m)] 0
      else slotLinEq hW (bSlot N rHigh m) [] 0)
  let signFs := (List.finRange N.numEdges).flatMap fun α =>
    (List.finRange N.numEdges).flatMap fun β =>
      let iα := ownerPiece N α
      let iβ := ownerPiece N β
      [false, true].flatMap fun bα =>
        [false, true].flatMap fun bβ =>
          let eα := condReflectEdge N α bα
          let eβ := condReflectEdge N β bβ
          (List.finRange 5).flatMap fun tag =>
            (List.finRange 3).flatMap fun sFin =>
              (List.finRange 2).map fun q =>
                let r : Fin (refinedNumRows N) :=
                  ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
                    unfold refinedNumRows
                    have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
                      calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges :=
                            Nat.add_lt_add_left β.2 _
                        _ = (α.1 + 1) * N.numEdges := by ring
                        _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
                    have h2 : 2 * tag.1 + q.1 < 10 := by omega
                    nlinarith⟩
                let s := fin3ToSign3 sFin
                let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
                  match tag with
                  | ⟨4, _⟩ =>
                    match s with
                    | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
                    | .pos  => (iα, eα.a, iβ, eβ.b, -1)
                    | .neg  => (iβ, eβ.b, iα, eα.a, -1)
                  | _ =>
                    match s with
                    | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
                    | .pos  => (iα, eα.a, iβ, eβ.a, -1)
                    | .neg  => (iβ, eβ.a, iα, eα.a, -1)
                let body : QFFormula (varCount N) :=
                  match tag with
                  | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
                  | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
                  | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
                  | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
                imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body
  contactFs ++ sepFs ++ marginLowFs ++ marginHighFs ++ signFs

def certLinearFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let hW := one_le_variantIntWidth N
  let d := 2 * N.n - 1
  let B := refinedMaxEntry N
  let detBnd : ℤ := ((d * B : ℕ) : ℤ) ^ d
  let aiFs := (List.finRange d).flatMap fun k =>
    (List.finRange d).flatMap fun l =>
      (List.finRange (refinedNumRows N)).map fun r =>
        imp1 (selectIVar N k r) true (slotLinEq hW (aiSlot N k l) [(1, aSlot N r l)] 0)
  let biFs := (List.finRange d).flatMap fun k =>
    (List.finRange N.n).flatMap fun m =>
      (List.finRange (refinedNumRows N)).map fun r =>
        imp1 (selectIVar N k r) true (slotLinEq hW (biSlot N k m) [(1, bSlot N r m)] 0)
  let deltaBndF := [intBounds hW 1 detBnd (deltaSlot N)]
  let cBndFs := (List.finRange d).flatMap fun k =>
    (List.finRange d).map fun l => intBounds hW (-detBnd) detBnd (cSlot N k l)
  let cAiFs := (List.finRange d).flatMap fun k =>
    (List.finRange d).map fun l =>
      let pairs := (List.finRange d).map fun s => (cSlot N k s, aiSlot N s l)
      if k = l then intSumMulEq hW pairs true (deltaSlot N)
      else
        let lhs := polySum (pairs.map fun (sA, sB) => polyMul (twoIntPoly hW sA) (twoIntPoly hW sB))
        .atom (.eqZero lhs)
  let cbFs := (List.finRange d).flatMap fun k =>
    (List.finRange N.n).map fun m =>
      let pairs := (List.finRange d).map fun s => (cSlot N k s, biSlot N s m)
      intSumMulEq hW pairs true (cbSlot N k m)
  let xFs := (List.finRange d).flatMap fun k =>
    (List.finRange N.n).map fun m =>
      intMulEq hW (cbSlot N k m) (otherNsSlot N m) (xSlot N k m)
  let dbFs := (List.finRange (refinedNumRows N)).flatMap fun r =>
    (List.finRange N.n).map fun m =>
      intMulEq hW (deltaSlot N) (bSlot N r m) (dbSlot N r m)
  let wFs := (List.finRange (refinedNumRows N)).flatMap fun r =>
    (List.finRange N.n).map fun m =>
      let pairs := (List.finRange d).map fun k => (aSlot N r k, xSlot N k m)
      intSumMulSubProdEq hW pairs (dbSlot N r m) (otherNsSlot N m) (wSlot N r m)
  aiFs ++ biFs ++ deltaBndF ++ cBndFs ++ cAiFs ++ cbFs ++ xFs ++ dbFs ++ wFs

def yTreeFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let nonnegFs := (List.finRange N.n).flatMap fun m =>
    (List.finRange (2 * (N.n - 1))).map fun t =>
      .atom (.geZero [smLinear 1 (yVar N m t)])
  let rootFs := (List.finRange (2 * (N.n - 1))).map fun t =>
    .atom (.eqZero [smLinear 1 (yVar N ⟨0, N.hn⟩ t), smConst (-1)])
  let nonRootFs := ((List.finRange N.n).filter fun m => decide (m.1 ≠ 0)).flatMap fun m =>
    [varEqBool (depthVar N m ⟨0, N.hn⟩) false] ++
    ((List.finRange (N.n - 1)).flatMap fun k =>
      let dFin : Fin N.n := ⟨k.1 + 1, by omega⟩
      let prefixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).flatMap
        fun t => (List.finRange N.n).map fun p =>
          imp2 (depthVar N m dFin) true (parentVar N m p) true
            (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)]))
      let pEdgeFs := (List.finRange N.numEdges).map fun αp =>
        imp2 (depthVar N m dFin) true (pEdgeVar N m αp) true
          (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1, by omega⟩),
            smConst (-((N.edgeVec αp).normSq : ℤ))]))
      let cEdgeFs := (List.finRange N.numEdges).map fun αc =>
        imp2 (depthVar N m dFin) true (cEdgeVar N m αc) true
          (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
            smConst (-((N.edgeVec αc).normSq : ℤ))]))
      let suffixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).map
        fun t => imp1 (depthVar N m dFin) true
          (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)]))
      prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs)
  nonnegFs ++ rootFs ++ nonRootFs

def ineqFs (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  let weakFs := (List.finRange (refinedNumRows N)).map fun r =>
    .atom (.geZero (rowLenProdPoly N (wSlot N r)))
  let strictPoly := rowLenProdPoly N (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩)
  let strictF := .and (.atom (.geZero strictPoly)) (.not (.atom (.eqZero strictPoly)))
  weakFs ++ [strictF]

def signIsF (N : NormalizedConnInstance) (tag : Fin 5) (α β : Fin N.numEdges) (s : Sign3) :
    QFFormula (varCount N) :=
  varEqBool (signVar N tag α β s.toFin3) true

def samePtF (N : NormalizedConnInstance) (α γ : Fin N.numEdges) : QFFormula (varCount N) :=
  .and (signIsF N 0 α γ .zero) (signIsF N 1 α γ .zero)

def onEdgeF (N : NormalizedConnInstance) (α β : Fin N.numEdges) : QFFormula (varCount N) :=
  .and (signIsF N 2 α β .zero)
    (.and (.not (signIsF N 3 α β .neg)) (.not (signIsF N 4 α β .pos)))

def betweenF (N : NormalizedConnInstance) (α γ δ : Fin N.numEdges) : QFFormula (varCount N) :=
  .or
    (.or (.and (signIsF N 0 α γ .neg) (signIsF N 0 γ δ .neg))
         (.and (signIsF N 0 α γ .pos) (signIsF N 0 γ δ .pos)))
    (.and (.and (signIsF N 0 α γ .zero) (signIsF N 0 γ δ .zero))
      (.or (.and (signIsF N 1 α γ .neg) (signIsF N 1 γ δ .neg))
           (.and (signIsF N 1 α γ .pos) (signIsF N 1 γ δ .pos))))

def onEdgeElemF (N : NormalizedConnInstance) (α δ β : Fin N.numEdges) : QFFormula (varCount N) :=
  .and (.not (samePtF N α δ))
    (.and (onEdgeF N α β)
      (.and (onEdgeF N δ β)
        (vfBigAnd ((List.finRange N.numEdges).map fun γ =>
          .not (.and (onEdgeF N γ β) (betweenF N α γ δ))))))

def onPieceElemF (N : NormalizedConnInstance) (α δ : Fin N.numEdges) (i : Fin N.n) :
    QFFormula (varCount N) :=
  vfBigOr (((List.finRange N.numEdges).filter fun β => ownerPiece N β == i).map fun β =>
    onEdgeElemF N α δ β)

def exposedElemF (N : NormalizedConnInstance) (α δ : Fin N.numEdges) : QFFormula (varCount N) :=
  .and
    (vfBigOr ((List.finRange N.n).map fun i => onPieceElemF N α δ i))
    (vfBigAnd ((List.finRange N.n).flatMap fun i₁ =>
      ((List.finRange N.n).filter fun i₂ => decide (i₁.1 < i₂.1)).map fun i₂ =>
        .not (.and (onPieceElemF N α δ i₁) (onPieceElemF N α δ i₂))))

def cycleFs (reqSimple : Bool) (N : NormalizedConnInstance) : List (QFFormula (varCount N)) :=
  if !reqSimple then []
  else
    let lenMin := ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (ℓ.1 < 3)).map fun ℓ =>
      varEqBool (cycLenVar N ℓ) false
    let prefFwd := (List.finRange N.numEdges).map fun k =>
      imp1 (inCycPrefixVar N k) true
        (vfBigOr (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
          varEqBool (cycLenVar N ℓ) true))
    let prefBwd := (List.finRange N.numEdges).flatMap fun k =>
      ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
        imp1 (cycLenVar N ℓ) true (varEqBool (inCycPrefixVar N k) true)
    let distinctFs := (List.finRange N.numEdges).flatMap fun k₁ =>
      ((List.finRange N.numEdges).filter fun k₂ => decide (k₁.1 ≠ k₂.1)).flatMap fun k₂ =>
        (List.finRange N.numEdges).flatMap fun γ₁ =>
          (List.finRange N.numEdges).map fun γ₂ =>
            imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
              (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂))
    let expIffFs := (List.finRange N.numEdges).flatMap fun α =>
      (List.finRange N.numEdges).flatMap fun δ =>
        [ imp1 (expVar N α δ) true (exposedElemF N α δ),
          .or (.not (exposedElemF N α δ)) (varEqBool (expVar N α δ) true) ]
    let adjFwd := (List.finRange N.numEdges).flatMap fun γ₁ =>
      (List.finRange N.numEdges).map fun γ₂ =>
        imp1 (cycAdjVar N γ₁ γ₂) true
          (vfBigOr (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
            ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).map fun k =>
              if hL0 : 0 < ℓ.1 then
                let kNext : Fin N.numEdges :=
                  ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                .and (varEqBool (cycLenVar N ℓ) true)
                  (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
              else .const false))
    let adjBwd := ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
      ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).flatMap fun k =>
        (List.finRange N.numEdges).flatMap fun γ₁ =>
          (List.finRange N.numEdges).map fun γ₂ =>
            if hL0 : 0 < ℓ.1 then
              let kNext : Fin N.numEdges :=
                ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
              imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true (cycVar N kNext γ₂) true
                (varEqBool (cycAdjVar N γ₁ γ₂) true)
            else .const true
    let adjExp := (List.finRange N.numEdges).flatMap fun γ₁ =>
      (List.finRange N.numEdges).map fun γ₂ =>
        imp1 (cycAdjVar N γ₁ γ₂) true (varEqBool (expVar N γ₁ γ₂) true)
    let covFs := (List.finRange N.numEdges).flatMap fun α =>
      (List.finRange N.numEdges).map fun δ =>
        imp1 (expVar N α δ) true
          (vfBigOr ((List.finRange N.numEdges).flatMap fun γ₁ =>
            (List.finRange N.numEdges).map fun γ₂ =>
              .and (varEqBool (cycAdjVar N γ₁ γ₂) true)
                (.or (.and (samePtF N α γ₁) (samePtF N δ γ₂))
                     (.and (samePtF N δ γ₁) (samePtF N α γ₂)))))
    lenMin ++ prefFwd ++ prefBwd ++ distinctFs ++ expIffFs ++ adjFwd ++ adjBwd ++ adjExp ++ covFs

/-- Conjunction of all `QFFormula` blocks for `variantNormToPLLETR`. -/
def variantNormFormula (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) :
    QFFormula (varCount N) :=
  .and (vfBigAnd (boolSignFs N))
  (.and (vfBigAnd (reflFs allowRefl N))
  (.and (vfBigAnd (oneHotFs N))
  (.and (vfBigAnd (treeFs N))
  (.and (vfBigAnd (zFs N))
  (.and (vfBigAnd (matrixRowsFs N))
  (.and (vfBigAnd (certLinearFs N))
  (.and (vfBigAnd (yTreeFs N))
  (.and (vfBigAnd (ineqFs N))
        (vfBigAnd (cycleFs reqSimple N))))))))))

/-- Direct polynomial-size `PLLETRInstance` encoding of `VariantCert` on `NormalizedConnInstance`. -/
def variantNormToPLLETR (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) : PLLETRInstance where
  m := 1 + N.numEdges
  pairs := fun idx =>
    if h : idx.1 = 0 then ⟨1, 0, Or.inl one_ne_zero⟩
    else N.edgeVec ⟨idx.1 - 1, by omega⟩
  n := varCount N
  formula := variantNormFormula allowRefl reqSimple N

/-- Direct polynomial-size `PLLETRInstance` encoding of `VariantAccepted allowRefl reqSimple inst`. -/
def variantToPLLETR (allowRefl reqSimple : Bool) (inst : ConnInstance) : PLLETRInstance :=
  variantNormToPLLETR allowRefl reqSimple (normalizeConn inst)

end FormulaConstruction

/-! ## Section 5: Correctness (`PLLETR.Accepted (variantToPLLETR ...) ↔ VariantAccepted ...`) -/

section Correctness

/-- Certificate predicate identical to `VariantCert`, parameterized over a `NormalizedConnInstance`. -/
def NormVariantCert (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) : Prop :=
  let B := refinedMaxEntry N
  let d := 2 * N.n - 1
  ∃ (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ))
    (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges)
    (I : Fin d → Fin (refinedNumRows N))
    (Δ : ℤ)
    (C : Matrix (Fin d) (Fin d) ℤ),
    (allowRefl = false → ∀ i, τ i = false) ∧
    1 ≤ Δ ∧ Δ ≤ ((d * B : ℕ) : ℤ) ^ d ∧
    (∀ k l, |C k l| ≤ ((d * B : ℕ) : ℤ) ^ d) ∧
    C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1 ∧
    (∀ r : Fin (refinedNumRows N),
      0 ≤ ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m) ∧
    (0 < ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m) ∧
    (reqSimple = true → ∃ (L : ℕ) (cyc : Fin N.numEdges → Fin N.numEdges),
      validExposedCycle N st L cyc = true)

lemma variantCert_eq_normVariantCert (allowRefl reqSimple : Bool) (inst : ConnInstance) :
    VariantCert allowRefl reqSimple inst ↔ NormVariantCert allowRefl reqSimple (normalizeConn inst) :=
  Iff.rfl

private lemma edgeListIdx_nodup (N : NormalizedConnInstance) : (edgeListIdx N).Nodup := by
  unfold edgeListIdx
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange _).map (fun a b h => by
      simpa using (Sigma.ext_iff.mp h).2), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  unfold Function.onFun
  rw [List.disjoint_left]
  intro p hpa hpb
  rw [List.mem_map] at hpa hpb
  obtain ⟨ka, _, rfl⟩ := hpa
  obtain ⟨kb, _, heq⟩ := hpb
  have h1 : ((List.finRange N.n)[a]'ha) = ((List.finRange N.n)[b]'hb) :=
    (Sigma.ext_iff.mp heq).1.symm
  have h2 := List.nodup_iff_injective_getElem.1 (List.nodup_finRange N.n)
    (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h1
  exact hab.ne (congrArg Fin.val h2)

lemma globalEdgeIdxC_owner_local (N : NormalizedConnInstance) (α : Fin N.numEdges) :
    globalEdgeIdxC N (ownerPiece N α) (localEdgeIdx N α) = α := by
  have hnd := edgeListIdx_nodup N
  have hget1 := edgeListIdx_get_globalEdgeIdxC N (ownerPiece N α) (localEdgeIdx N α)
  have hget2 : (edgeListIdx N).get ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩ =
      ⟨ownerPiece N α, localEdgeIdx N α⟩ := rfl
  have heq : (edgeListIdx N)[(globalEdgeIdxC N (ownerPiece N α) (localEdgeIdx N α)).1]'(by
      rw [edgeListIdx_length]; exact (globalEdgeIdxC N (ownerPiece N α) (localEdgeIdx N α)).2) =
      (edgeListIdx N)[α.1]'(by rw [edgeListIdx_length]; exact α.2) :=
    hget1.trans hget2.symm
  have hidx := List.nodup_iff_injective_getElem.1 hnd
    (a₁ := ⟨(globalEdgeIdxC N (ownerPiece N α) (localEdgeIdx N α)).1,
      by rw [edgeListIdx_length]; exact (globalEdgeIdxC N (ownerPiece N α) (localEdgeIdx N α)).2⟩)
    (a₂ := ⟨α.1, by rw [edgeListIdx_length]; exact α.2⟩) heq
  have hv := congrArg Fin.val hidx
  exact Fin.ext hv

lemma globalEdgeIdxC_inj_local (N : NormalizedConnInstance) (i : Fin N.n)
    (k₁ k₂ : Fin (N.pieces i).edges.length)
    (h : globalEdgeIdxC N i k₁ = globalEdgeIdxC N i k₂) : k₁ = k₂ := by
  have hv := congrArg Fin.val h
  simp only [globalEdgeIdxC] at hv
  exact Fin.ext (by omega)

lemma boolSignFs_eval (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ) :
    (vfBigAnd (boolSignFs N)).eval x ↔
      ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1 := by
  rw [vfBigAnd_eval]
  constructor
  · intro h v hv
    have hm := h _ (by unfold boolSignFs; exact List.mem_map.mpr ⟨⟨v.1, hv⟩, List.mem_finRange _, rfl⟩)
    simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one, Int.cast_neg, one_mul] at hm
    have hv_eq : (⟨v.1, lt_of_lt_of_le hv (boolVarCount_le_varCount N)⟩ : Fin (varCount N)) = v :=
      Fin.ext rfl
    rw [hv_eq] at hm
    have hsq : x v ^ 2 = 1 := by linarith
    exact sq_eq_one_iff.mp hsq
  · intro h φ hφ
    unfold boolSignFs at hφ
    rw [List.mem_map] at hφ
    rcases hφ with ⟨v, _, rfl⟩
    simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one, one_mul]
    rcases h ⟨v.1, lt_of_lt_of_le v.2 (boolVarCount_le_varCount N)⟩ v.2 with h1 | h1 <;>
      · rw [h1]; norm_num

private noncomputable def vfBVal {n : ℕ} (x : Fin n → ℝ) (v : Fin n) : Bool :=
  Classical.propDecidable (x v = 1) |> fun _ => decide (x v = 1)

private lemma vfBVal_spec {N : NormalizedConnInstance} (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (v : Fin (varCount N)) (hv : v.1 < boolVarCount N) :
    x v = if vfBVal x v then 1 else -1 := by
  dsimp only [vfBVal]
  rcases hbool v hv with h1 | h1
  · simp [h1]
  · simp [h1, show (-1 : ℝ) ≠ 1 by norm_num]

private lemma vfBVal_varEqBool {N : NormalizedConnInstance} (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (v : Fin (varCount N)) (tgt : Bool) (hv : v.1 < boolVarCount N) :
    (varEqBool v tgt).eval x ↔ vfBVal x v = tgt := by
  rw [varEqBool_eval, vfBVal_spec x hbool v hv]
  cases vfBVal x v <;> cases tgt <;> simp <;> norm_num

private noncomputable def vfSlotVal (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ)
    (slot : Fin (variantIntWidth N) → Fin (varCount N)) : ℤ :=
  twosComplement (fun b => vfBVal x (slot b))

private lemma twoIntPoly_vfSlotVal (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (s : Fin (variantIntWidth N) → Fin (varCount N))
    (hs : ∀ b, (s b).1 < boolVarCount N) :
    (twoIntPoly (one_le_variantIntWidth N) s).eval x =
      2 * (vfSlotVal N x s : ℝ) :=
  twoIntPoly_eval (one_le_variantIntWidth N) s (fun b => vfBVal x (s b)) x
    (fun b => vfBVal_spec x hbool (s b) (hs b))

private lemma vf_decodeOneHot {N : NormalizedConnInstance} {K : ℕ}
    (f : Fin K → Fin (varCount N)) (hf : ∀ q, (f q).1 < boolVarCount N)
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hoh : (oneHot f).eval x) :
    ∃ q₀ : Fin K, ∀ q : Fin K, vfBVal x (f q) = decide (q = q₀) := by
  have h1 := (oneHot_eval_iff f (fun q => vfBVal x (f q)) x
    (fun q => vfBVal_spec x hbool (f q) (hf q))).mp hoh
  rcases h1 with ⟨q₀, hq₀, huniq⟩
  refine ⟨q₀, fun q => ?_⟩
  by_cases hq : q = q₀
  · subst hq; simp [hq₀]
  · simp [hq]
    by_contra ht
    exact hq (huniq q (Bool.eq_true_of_not_eq_false (by simpa using ht)))

private lemma globalEdgeIdxC_congr (N : NormalizedConnInstance)
    {i₁ i₂ : Fin N.n} (hi : i₁ = i₂)
    {k₁ : Fin (N.pieces i₁).edges.length} {k₂ : Fin (N.pieces i₂).edges.length} (hk : k₁.1 = k₂.1) :
    globalEdgeIdxC N i₁ k₁ = globalEdgeIdxC N i₂ k₂ := by
  subst hi; congr 1; exact Fin.ext hk

private lemma withRefl_edge_get_congr (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    {i₁ i₂ : Fin (N.withRefl τ).n} (hi : i₁ = i₂)
    {k₁ : Fin ((N.withRefl τ).pieces i₁).edges.length}
    {k₂ : Fin ((N.withRefl τ).pieces i₂).edges.length} (hk : k₁.1 = k₂.1) :
    ((N.withRefl τ).pieces i₁).edges.get k₁ = ((N.withRefl τ).pieces i₂).edges.get k₂ := by
  subst hi; congr 1; exact Fin.ext hk

private lemma withRefl_tri_get_congr (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    {i₁ i₂ : Fin (N.withRefl τ).n} (hi : i₁ = i₂)
    {t₁ : Fin ((N.withRefl τ).pieces i₁).triangles.length}
    {t₂ : Fin ((N.withRefl τ).pieces i₂).triangles.length} (ht : t₁.1 = t₂.1) :
    ((N.withRefl τ).pieces i₁).triangles.get t₁ = ((N.withRefl τ).pieces i₂).triangles.get t₂ := by
  subst hi; congr 1; exact Fin.ext ht

private lemma yProd_eq_norm_stdZ (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ))
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hyTree : ∀ φ ∈ yTreeFs N, φ.eval x)
    (hdepth : ∀ (m : Fin N.n) (d : Fin N.n),
      vfBVal x (depthVar N m d) = decide (d = T.depth ⟨m.1, m.2⟩))
    (hparent : ∀ (m : Fin N.n) (p : Fin N.n),
      vfBVal x (parentVar N m p) = decide (p = T.parent ⟨m.1, m.2⟩))
    (hpEdge : ∀ (m : Fin N.n) (αp : Fin N.numEdges),
      vfBVal x (pEdgeVar N m αp) = decide (αp = globalEdgeIdxC N (T.parent ⟨m.1, m.2⟩)
        ⟨(T.parentEdge ⟨m.1, m.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨m.1, m.2⟩).2⟩))
    (hcEdge : ∀ (m : Fin N.n) (αc : Fin N.numEdges),
      vfBVal x (cEdgeVar N m αc) = decide (αc = globalEdgeIdxC N m
        ⟨(T.childEdge ⟨m.1, m.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨m.1, m.2⟩).2⟩)) :
    ∀ d : ℕ, ∀ m : Fin N.n, (T.depth ⟨m.1, m.2⟩).1 ≤ d →
      (∀ t : Fin (2 * (N.n - 1)), 2 * (T.depth ⟨m.1, m.2⟩).1 ≤ t.1 → x (yVar N m t) = 1) ∧
      (∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖ := by
  have hyTree_split :
      (∀ m : Fin N.n, ∀ t : Fin (2 * (N.n - 1)),
        (.atom (.geZero [smLinear 1 (yVar N m t)]) : QFFormula (varCount N)).eval x) ∧
      (∀ t : Fin (2 * (N.n - 1)),
        (.atom (.eqZero [smLinear 1 (yVar N ⟨0, N.hn⟩ t), smConst (-1)]) : QFFormula (varCount N)).eval x) ∧
      (∀ m : Fin N.n, m.1 ≠ 0 → ∀ φ ∈ ((List.finRange (N.n - 1)).flatMap fun k =>
          let dFin : Fin N.n := ⟨k.1 + 1, by omega⟩
          let prefixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).flatMap
            fun t => (List.finRange N.n).map fun p =>
              imp2 (depthVar N m dFin) true (parentVar N m p) true
                (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)]))
          let pEdgeFs := (List.finRange N.numEdges).map fun αp =>
            imp2 (depthVar N m dFin) true (pEdgeVar N m αp) true
              (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1, by omega⟩),
                smConst (-((N.edgeVec αp).normSq : ℤ))]))
          let cEdgeFs := (List.finRange N.numEdges).map fun αc =>
            imp2 (depthVar N m dFin) true (cEdgeVar N m αc) true
              (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
                smConst (-((N.edgeVec αc).normSq : ℤ))]))
          let suffixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).map
            fun t => imp1 (depthVar N m dFin) true
              (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)]))
          prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs), φ.eval x) := by
    unfold yTreeFs at hyTree
    obtain ⟨h12, h3⟩ := List.forall_mem_append.mp hyTree
    obtain ⟨h1, h2⟩ := List.forall_mem_append.mp h12
    refine ⟨?_, ?_, ?_⟩
    · intro m t
      exact h1 _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange _, List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩⟩)
    · intro t
      exact h2 _ (List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩)
    · intro m hm0 φ hφ
      have hmem := h3 _ (List.mem_flatMap.mpr ⟨m, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hm0]⟩,
        List.mem_cons.mpr (Or.inr hφ)⟩)
      exact hmem
  have hnonneg : ∀ m : Fin N.n, ∀ t : Fin (2 * (N.n - 1)), 0 ≤ x (yVar N m t) := by
    intro m t
    have hm := hyTree_split.1 m t
    simpa [QFFormula.eval, QFAtom.eval, SparsePoly.eval, smLinear_eval] using hm
  have hroot : ∀ t : Fin (2 * (N.n - 1)), x (yVar N ⟨0, N.hn⟩ t) = 1 := by
    intro t
    have hm := hyTree_split.2.1 t
    simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, Int.cast_one,
      Int.cast_neg, one_mul] at hm
    linarith
  intro d
  induction d with
  | zero =>
    intro m hm0
    have hm_zero : m = ⟨0, N.hn⟩ := by
      by_contra hne
      have hlt := T.depth_parent_lt ⟨m.1, m.2⟩ (fun h => hne (Fin.ext (congrArg Fin.val h)))
      omega
    subst hm_zero
    have hdp0 : (T.depth ⟨0, N.hn⟩).1 = 0 := T.depth_root
    refine ⟨fun t _ => hroot t, ?_⟩
    have hprod1 : (∏ t : Fin (2 * (N.n - 1)), x (yVar N ⟨0, N.hn⟩ t)) = 1 := by
      apply Finset.prod_eq_one
      intro t _; exact hroot t
    rw [hprod1, ContactTree.stdZ_root, GaussianInt.toComplex_one, norm_one]
  | succ d ih =>
    intro m hm_le
    by_cases hm0 : m = ⟨0, N.hn⟩
    · subst hm0
      refine ⟨fun t _ => hroot t, ?_⟩
      have hprod1 : (∏ t : Fin (2 * (N.n - 1)), x (yVar N ⟨0, N.hn⟩ t)) = 1 := by
        apply Finset.prod_eq_one
        intro t _; exact hroot t
      rw [hprod1, ContactTree.stdZ_root, GaussianInt.toComplex_one, norm_one]
    · have hm0' : (⟨m.1, m.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
        fun h => hm0 (Fin.ext (congrArg Fin.val h))
      have hlt_p := T.depth_parent_lt ⟨m.1, m.2⟩ hm0'
      have hp_le : (T.depth (T.parent ⟨m.1, m.2⟩)).1 ≤ d := by omega
      have hih := ih ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩ hp_le
      have hdm_pos : 0 < (T.depth ⟨m.1, m.2⟩).1 := by omega
      let k : Fin (N.n - 1) := ⟨(T.depth ⟨m.1, m.2⟩).1 - 1, by
        have hdn : (T.depth ⟨m.1, m.2⟩).1 < N.n := calc
          (T.depth ⟨m.1, m.2⟩).1 < (N.withRefl τ).n := (T.depth ⟨m.1, m.2⟩).2
          _ = N.n := N.withRefl_n τ
        omega⟩
      let dFin : Fin N.n := ⟨k.1 + 1, by omega⟩
      have hdFin_eq : dFin.1 = (T.depth ⟨m.1, m.2⟩).1 := by
        dsimp only [dFin, k]; omega
      let p : Fin N.n := ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩
      let αp := globalEdgeIdxC N (T.parent ⟨m.1, m.2⟩)
        ⟨(T.parentEdge ⟨m.1, m.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨m.1, m.2⟩).2⟩
      let αc := globalEdgeIdxC N m
        ⟨(T.childEdge ⟨m.1, m.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨m.1, m.2⟩).2⟩
      have hmem_nonroot : ∀ φ ∈ ((List.finRange (N.n - 1)).flatMap fun k' =>
          let dFin' : Fin N.n := ⟨k'.1 + 1, by omega⟩
          let prefixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k'.1)).flatMap
            fun t => (List.finRange N.n).map fun p' =>
              imp2 (depthVar N m dFin') true (parentVar N m p') true
                (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p' t)]))
          let pEdgeFs := (List.finRange N.numEdges).map fun αp' =>
            imp2 (depthVar N m dFin') true (pEdgeVar N m αp') true
              (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k'.1, by omega⟩),
                smConst (-((N.edgeVec αp').normSq : ℤ))]))
          let cEdgeFs := (List.finRange N.numEdges).map fun αc' =>
            imp2 (depthVar N m dFin') true (cEdgeVar N m αc') true
              (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k'.1 + 1, by omega⟩),
                smConst (-((N.edgeVec αc').normSq : ℤ))]))
          let suffixFs := ((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k'.1 + 2 ≤ t.1)).map
            fun t => imp1 (depthVar N m dFin') true
              (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)]))
          prefixFs ++ pEdgeFs ++ cEdgeFs ++ suffixFs), φ.eval x := by
        intro φ hφ
        exact hyTree_split.2.2 m (fun h => hm0 (Fin.ext h)) φ hφ
      have hdm_true : x (depthVar N m dFin) = 1 := by
        have h1 := vfBVal_spec x hbool (depthVar N m dFin) (depthVar_lt N m dFin)
        have h2 : vfBVal x (depthVar N m dFin) = true := by
          rw [hdepth m dFin, decide_eq_true (Fin.ext hdFin_eq)]
        simpa [h2] using h1
      have hpm_true : x (parentVar N m p) = 1 := by
        have h1 := vfBVal_spec x hbool (parentVar N m p) (parentVar_lt N m p)
        have h2 : vfBVal x (parentVar N m p) = true := by
          rw [hparent m p]
          exact decide_eq_true (Fin.ext rfl)
        simpa [h2] using h1
      have hap_true : x (pEdgeVar N m αp) = 1 := by
        have h1 := vfBVal_spec x hbool (pEdgeVar N m αp) (pEdgeVar_lt N m αp)
        have h2 := hpEdge m αp
        rw [decide_eq_true rfl] at h2
        rwa [h2] at h1
      have hac_true : x (cEdgeVar N m αc) = 1 := by
        have h1 := vfBVal_spec x hbool (cEdgeVar N m αc) (cEdgeVar_lt N m αc)
        have h2 := hcEdge m αc
        rw [decide_eq_true rfl] at h2
        rwa [h2] at h1
      have hy_pref : ∀ t : Fin (2 * (N.n - 1)), t.1 < 2 * k.1 → x (yVar N m t) = x (yVar N p t) := by
        intro t ht
        have hev := hmem_nonroot _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [ht]⟩,
              List.mem_map.mpr ⟨p, List.mem_finRange _, rfl⟩⟩))))))⟩)
        rw [imp2_eval] at hev
        have h0 := hev hdm_true hpm_true
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smLinear_eval, Int.cast_one, Int.cast_neg,
          one_mul, neg_one_mul] at h0
        linarith
      have hy_suff : ∀ t : Fin (2 * (N.n - 1)), 2 * k.1 + 2 ≤ t.1 → x (yVar N m t) = 1 := by
        intro t ht
        have hev := hmem_nonroot _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
          List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [ht]⟩, rfl⟩))⟩)
        rw [imp1_eval] at hev
        have h0 := hev hdm_true
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, Int.cast_one,
          Int.cast_neg, one_mul] at h0
        linarith
      have hy_eP : x (yVar N m ⟨2 * k.1, by have := k.2; omega⟩) = (N.edgeVec αp).len := by
        have hev := hmem_nonroot _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨αp, List.mem_finRange _, rfl⟩))))))⟩)
        rw [imp2_eval] at hev
        have h0 := hev hdm_true hap_true
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one,
          Int.cast_neg, one_mul] at h0
        have hsq : x (yVar N m ⟨2 * k.1, by have := k.2; omega⟩) ^ 2 = ((N.edgeVec αp).normSq : ℝ) := by
          push_cast at h0; linarith
        rw [IntVec2.len_eq_sqrt_normSq, ← hsq, Real.sqrt_sq (hnonneg m _)]
      have hy_eC : x (yVar N m ⟨2 * k.1 + 1, by have := k.2; omega⟩) = (N.edgeVec αc).len := by
        have hev := hmem_nonroot _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨αc, List.mem_finRange _, rfl⟩))))⟩)
        rw [imp2_eval] at hev
        have h0 := hev hdm_true hac_true
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one,
          Int.cast_neg, one_mul] at h0
        have hsq : x (yVar N m ⟨2 * k.1 + 1, by have := k.2; omega⟩) ^ 2 = ((N.edgeVec αc).normSq : ℝ) := by
          push_cast at h0; linarith
        rw [IntVec2.len_eq_sqrt_normSq, ← hsq, Real.sqrt_sq (hnonneg m _)]
      refine ⟨fun t ht => hy_suff t (by dsimp only [k] at *; omega), ?_⟩
      let tP : Fin (2 * (N.n - 1)) := ⟨2 * k.1, by have := k.2; omega⟩
      let tC : Fin (2 * (N.n - 1)) := ⟨2 * k.1 + 1, by have := k.2; omega⟩
      have hdp_eq : (T.depth ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩).1 =
          (T.depth (T.parent ⟨m.1, m.2⟩)).1 := congrArg Fin.val (congrArg T.depth (Fin.ext rfl))
      have hterm : ∀ t : Fin (2 * (N.n - 1)),
          x (yVar N m t) =
            x (yVar N p t) *
            (if t = tP then (N.edgeVec αp).len else 1) *
            (if t = tC then (N.edgeVec αc).len else 1) := by
        intro t
        have hpt_gt : 2 * (T.depth (T.parent ⟨m.1, m.2⟩)).1 ≤ 2 * k.1 := by
          dsimp only [k]; omega
        by_cases h1 : t = tP
        · subst h1
          have hne : tP ≠ tC := by intro h; have := congrArg Fin.val h; simp [tP, tC] at this
          have hp1 := hih.1 tP (by dsimp only [tP]; omega)
          rw [if_pos rfl, if_neg hne, hp1, one_mul, mul_one]
          exact hy_eP
        · by_cases h2 : t = tC
          · subst h2
            have hp1 := hih.1 tC (by dsimp only [tC]; omega)
            rw [if_neg h1, if_pos rfl, hp1, one_mul, one_mul]
            exact hy_eC
          · rw [if_neg h1, if_neg h2, mul_one, mul_one]
            have hlt_or_ge : t.1 < 2 * k.1 ∨ 2 * k.1 + 2 ≤ t.1 := by
              have : t.1 ≠ tP.1 := fun h => h1 (Fin.ext h)
              have : t.1 ≠ tC.1 := fun h => h2 (Fin.ext h)
              dsimp only [tP, tC] at *
              omega
            rcases hlt_or_ge with hlt | hge
            · exact hy_pref t hlt
            · rw [hy_suff t hge, hih.1 t (by dsimp only [k] at *; omega)]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      rw [hih.2]
      have hpsi_len : (N.edgeVec αp).len = ‖(T.toContactTree.psiEdge ⟨m.1, m.2⟩).vec.toComplex‖ := by
        rw [← edgeAt_len_eq N τ αp]
        dsimp only [αp]
        rw [edgeAt_globalEdgeIdxC N τ (T.parent ⟨m.1, m.2⟩), IntEdge.toIntVec2,
          GaussianInt.toIntVec2_len]
        rfl
      have hchi_len : (N.edgeVec αc).len = ‖(T.toContactTree.chiEdge ⟨m.1, m.2⟩).vec.toComplex‖ := by
        rw [← edgeAt_len_eq N τ αc]
        dsimp only [αc]
        rw [edgeAt_globalEdgeIdxC N τ m, IntEdge.toIntVec2, GaussianInt.toIntVec2_len]
        rfl
      rw [ContactTree.stdZ_child T.toContactTree ⟨m.1, m.2⟩ hm0', hpsi_len, hchi_len]
      simp only [GaussianInt.toComplex_neg, GaussianInt.toComplex_mul, GaussianInt.toComplex_conj,
        norm_neg, norm_mul, Complex.norm_conj]
      rfl

private lemma countP_eq_one_iff {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).countP (fun i => p i) == 1) = true ↔
      (∃ i : Fin n, p i = true) ∧
      (∀ i₁ i₂ : Fin n, i₁.1 < i₂.1 → ¬(p i₁ = true ∧ p i₂ = true)) := by
  have hcount : (List.finRange n).countP (fun i => p i) =
      (Finset.univ.filter (fun i : Fin n => p i = true)).card := by
    rw [List.countP_eq_length_filter]
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hnd_f : ((List.finRange n).filter (fun i => p i)).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext i
    simp
  rw [beq_iff_eq, hcount, Finset.card_eq_one]
  constructor
  · rintro ⟨i₀, hi₀⟩
    refine ⟨⟨i₀, ?_⟩, ?_⟩
    · have : i₀ ∈ Finset.univ.filter (fun i : Fin n => p i = true) := by rw [hi₀]; simp
      exact (Finset.mem_filter.mp this).2
    · rintro i₁ i₂ hlt ⟨h1, h2⟩
      have hm1 : i₁ ∈ Finset.univ.filter (fun i : Fin n => p i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hm2 : i₂ ∈ Finset.univ.filter (fun i : Fin n => p i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rw [hi₀, Finset.mem_singleton] at hm1 hm2
      omega
  · rintro ⟨⟨i₀, hi₀⟩, huniq⟩
    refine ⟨i₀, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      rcases lt_trichotomy i.1 i₀.1 with hlt | heq | hgt
      · exact absurd ⟨hi, hi₀⟩ (huniq i i₀ hlt)
      · exact Fin.ext heq
      · exact absurd ⟨hi₀, hi⟩ (huniq i₀ i hgt)
    · intro h; subst h; exact hi₀

private lemma cycleFs_eval_iff (N : NormalizedConnInstance) (st : SignTable N.numEdges)
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hsign : ∀ tag : Fin 5, ∀ α β : Fin N.numEdges, ∀ s : Fin 3,
      vfBVal x (signVar N tag α β s) =
        decide (s =
          (match tag with
           | ⟨0, _⟩ => st.sx α β
           | ⟨1, _⟩ => st.sy α β
           | ⟨2, _⟩ => st.sPerp α β
           | ⟨3, _⟩ => st.sParA α β
           | ⟨4, _⟩ => st.sParB α β).toFin3))
    (hcycLenOH : (oneHot (cycLenVar N)).eval x)
    (hcycOH : ∀ k : Fin N.numEdges, (oneHot (cycVar N k)).eval x) :
    (∀ φ ∈ cycleFs true N, φ.eval x) →
      ∃ (L : ℕ) (cyc : Fin N.numEdges → Fin N.numEdges), validExposedCycle N st L cyc = true := by
  intro hcyc
  have hmem : ∀ φ ∈ cycleFs true N, φ.eval x := hcyc
  rcases vf_decodeOneHot (cycLenVar N) (fun ℓ => cycLenVar_lt N ℓ) x hbool
    hcycLenOH with ⟨Lfin, hLfin⟩
  have hcyc_ch : ∀ k : Fin N.numEdges, ∃ c₀ : Fin N.numEdges, ∀ α : Fin N.numEdges,
      vfBVal x (cycVar N k α) = decide (α = c₀) := fun k =>
    vf_decodeOneHot (cycVar N k) (fun α => cycVar_lt N k α) x hbool (hcycOH k)
  let cyc : Fin N.numEdges → Fin N.numEdges := fun k => Classical.choose (hcyc_ch k)
  have hcyc_eq : ∀ k α : Fin N.numEdges, vfBVal x (cycVar N k α) = decide (α = cyc k) :=
    fun k => Classical.choose_spec (hcyc_ch k)
  have hsignIs : ∀ tag α β s, (signIsF N tag α β s).eval x ↔
      (match tag with
       | ⟨0, _⟩ => st.sx α β
       | ⟨1, _⟩ => st.sy α β
       | ⟨2, _⟩ => st.sPerp α β
       | ⟨3, _⟩ => st.sParA α β
       | ⟨4, _⟩ => st.sParB α β) = s := by
    intro tag α β s
    rw [signIsF, vfBVal_varEqBool x hbool _ true (signVar_lt N tag α β s.toFin3), hsign tag α β s.toFin3]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg fin3ToSign3 h
      simpa [fin3ToSign3_toFin3] using this.symm
    · intro h; rw [h]
  have hsame : ∀ α γ, (samePtF N α γ).eval x ↔ samePt st α γ = true := by
    intro α γ
    simp only [samePtF, samePt, QFFormula.eval, hsignIs, Bool.and_eq_true, beq_iff_eq]
  have honEdge : ∀ α β, (onEdgeF N α β).eval x ↔ onEdgeSigma st α β = true := by
    intro α β
    simp only [onEdgeF, onEdgeSigma, QFFormula.eval, hsignIs, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq, ne_eq]
    tauto
  have hbetw : ∀ α γ δ, (betweenF N α γ δ).eval x ↔ betweenSigma st α γ δ = true := by
    intro α γ δ
    simp only [betweenF, betweenSigma, QFFormula.eval, hsignIs, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
  have honEdgeElem : ∀ α δ β, (onEdgeElemF N α δ β).eval x ↔ onEdgeElemSigma N st α δ β = true := by
    intro α δ β
    simp only [onEdgeElemF, onEdgeElemSigma, QFFormula.eval, vfBigAnd_eval, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, QFFormula.eval,
      hsame, honEdge, hbetw, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by simpa using h1, h2⟩, h3⟩, fun γ _ => ?_⟩
      have h4γ := h4 γ
      simp only [Bool.and_eq_false_eq_eq_false_or_eq_false]
      by_contra hcon
      simp only [not_or, Bool.not_eq_false] at hcon
      exact h4γ hcon
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨by simpa using h1, h2, h3, fun γ ⟨ha, hb⟩ => ?_⟩
      have h4γ := h4 γ trivial
      simp [ha, hb] at h4γ
  have honPieceElem : ∀ α δ i, (onPieceElemF N α δ i).eval x ↔ onPieceElemSigma N st α δ i = true := by
    intro α δ i
    rw [onPieceElemF, onPieceElemSigma, vfBigOr_eval, List.any_eq_true]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
      Bool.and_eq_true]
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, he⟩
      exact ⟨β, hβ, (honEdgeElem α δ β).mp he⟩
    · rintro ⟨β, hβ, he⟩
      exact ⟨onEdgeElemF N α δ β, ⟨β, hβ, rfl⟩, (honEdgeElem α δ β).mpr he⟩
  have hexpElem : ∀ α δ, (exposedElemF N α δ).eval x ↔ exposedElemSigma N st α δ = true := by
    intro α δ
    rw [exposedElemF, exposedElemSigma, QFFormula.eval, vfBigOr_eval, vfBigAnd_eval, countP_eq_one_iff]
    simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩, hi⟩, huniq⟩
      refine ⟨⟨i, (honPieceElem α δ i).mp hi⟩, fun i₁ i₂ hlt ⟨h1, h2⟩ => ?_⟩
      have hnot := huniq _ ⟨i₁, i₂, hlt, rfl⟩
      simp only [QFFormula.eval] at hnot
      exact hnot ⟨(honPieceElem α δ i₁).mpr h1, (honPieceElem α δ i₂).mpr h2⟩
    · rintro ⟨⟨i, hi⟩, huniq⟩
      refine ⟨⟨onPieceElemF N α δ i, ⟨i, rfl⟩, (honPieceElem α δ i).mpr hi⟩, ?_⟩
      rintro _ ⟨i₁, i₂, hlt, rfl⟩ ⟨h1, h2⟩
      exact huniq i₁ i₂ hlt ⟨(honPieceElem α δ i₁).mp h1, (honPieceElem α δ i₂).mp h2⟩
  -- Unpack cycleFs sublists from right to left (matching left-associative ++)
  unfold cycleFs at hmem
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
  obtain ⟨hmem, hcov⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hmem, hadjExp⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hmem, hadjBwd⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hmem, hadjFwd⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hmem, hexpIff⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hmem, hdistinct⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hmem, hprefBwd⟩ := List.forall_mem_append.mp hmem
  obtain ⟨hlenMin, hprefFwd⟩ := List.forall_mem_append.mp hmem
  have h3_le_L : 3 ≤ Lfin.1 := by
    by_contra hlt
    have hev := hlenMin _ (List.mem_map.mpr ⟨Lfin, List.mem_filter.mpr ⟨List.mem_finRange _, by simp; omega⟩, rfl⟩)
    rw [vfBVal_varEqBool x hbool _ false (cycLenVar_lt N Lfin), hLfin, decide_eq_true rfl] at hev
    cases hev
  have hL_le : Lfin.1 ≤ N.numEdges := Nat.le_of_lt_succ Lfin.2
  have h0_lt_L : 0 < Lfin.1 := by omega
  have hpref_iff : ∀ k : Fin N.numEdges,
      vfBVal x (inCycPrefixVar N k) = true ↔ k.1 < Lfin.1 := by
    intro k
    constructor
    · intro hk
      have hev := hprefFwd _ (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩)
      rw [imp1_eval] at hev
      have hk1 : x (inCycPrefixVar N k) = 1 := by
        have h1 := vfBVal_spec x hbool (inCycPrefixVar N k) (inCycPrefixVar_lt N k)
        rwa [hk] at h1
      have hOr := hev hk1
      rw [vfBigOr_eval] at hOr
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hOr
      rcases hOr with ⟨_, ⟨ℓ, hℓ, rfl⟩, hℓev⟩
      rw [vfBVal_varEqBool x hbool _ true (cycLenVar_lt N ℓ), hLfin] at hℓev
      have : ℓ = Lfin := by simpa using hℓev
      subst this; exact hℓ
    · intro hk
      have hev := hprefBwd _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
        List.mem_map.mpr ⟨Lfin, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hk]⟩, rfl⟩⟩)
      rw [imp1_eval] at hev
      have hL1 : x (cycLenVar N Lfin) = 1 := by
        have h1 := vfBVal_spec x hbool (cycLenVar N Lfin) (cycLenVar_lt N Lfin)
        have h2 := hLfin Lfin
        rw [decide_eq_true rfl] at h2
        rwa [h2] at h1
      exact (vfBVal_varEqBool x hbool _ true (inCycPrefixVar_lt N k)).mp (hev hL1)
  have hexp_iff : ∀ α δ : Fin N.numEdges,
      vfBVal x (expVar N α δ) = true ↔ exposedElemSigma N st α δ = true := by
    intro α δ
    constructor
    · intro h
      have hev := hexpIff _ (List.mem_flatMap.mpr ⟨α, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨δ, List.mem_finRange _, List.mem_cons_self⟩⟩)
      rw [imp1_eval] at hev
      have h1 : x (expVar N α δ) = 1 := by
        have hv := vfBVal_spec x hbool (expVar N α δ) (expVar_lt N α δ)
        rwa [h] at hv
      exact (hexpElem α δ).mp (hev h1)
    · intro h
      have hev := hexpIff _ (List.mem_flatMap.mpr ⟨α, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨δ, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩⟩)
      simp only [QFFormula.eval] at hev
      rcases hev with hnot | hok
      · exact absurd ((hexpElem α δ).mpr h) hnot
      · exact (vfBVal_varEqBool x hbool _ true (expVar_lt N α δ)).mp hok
  have hadj_iff : ∀ γ₁ γ₂ : Fin N.numEdges,
      vfBVal x (cycAdjVar N γ₁ γ₂) = true ↔
        ∃ (k : Fin N.numEdges), k.1 < Lfin.1 ∧ cyc k = γ₁ ∧
          cyc ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩ = γ₂ := by
    intro γ₁ γ₂
    constructor
    · intro h
      have hev := hadjFwd _ (List.mem_flatMap.mpr ⟨γ₁, List.mem_finRange _,
        List.mem_map.mpr ⟨γ₂, List.mem_finRange _, rfl⟩⟩)
      rw [imp1_eval] at hev
      have h1 : x (cycAdjVar N γ₁ γ₂) = 1 := by
        have hv := vfBVal_spec x hbool (cycAdjVar N γ₁ γ₂) (cycAdjVar_lt N γ₁ γ₂)
        rwa [h] at hv
      have hOr := hev h1
      rw [vfBigOr_eval] at hOr
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hOr
      rcases hOr with ⟨_, ⟨ℓ, hℓ, k, hk, rfl⟩, hev0⟩
      have hℓpos : 0 < ℓ.1 := by omega
      rw [dif_pos hℓpos] at hev0
      simp only [QFFormula.eval] at hev0
      have hL_eq : ℓ = Lfin := by
        have := (vfBVal_varEqBool x hbool _ true (cycLenVar_lt N ℓ)).mp hev0.1
        rw [hLfin] at this; simpa using this
      subst hL_eq
      have hc1 : cyc k = γ₁ := by
        have h0 := (vfBVal_varEqBool x hbool _ true (cycVar_lt N k γ₁)).mp hev0.2.1
        rw [hcyc_eq] at h0
        exact (of_decide_eq_true h0).symm
      have hc2 : cyc ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hℓpos) (Nat.le_of_lt_succ ℓ.2)⟩ = γ₂ := by
        have h0 := (vfBVal_varEqBool x hbool _ true (cycVar_lt N _ γ₂)).mp hev0.2.2
        rw [hcyc_eq] at h0
        exact (of_decide_eq_true h0).symm
      exact ⟨k, hk, hc1, hc2⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      have hev := hadjBwd _ (List.mem_flatMap.mpr ⟨Lfin,
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h3_le_L]⟩,
        List.mem_flatMap.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hk]⟩,
          List.mem_flatMap.mpr ⟨cyc k, List.mem_finRange _,
            List.mem_map.mpr ⟨cyc ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩,
              List.mem_finRange _, rfl⟩⟩⟩⟩)
      rw [dif_pos h0_lt_L, imp3_eval] at hev
      have hL1 : x (cycLenVar N Lfin) = 1 := by
        have hv := vfBVal_spec x hbool (cycLenVar N Lfin) (cycLenVar_lt N Lfin)
        have h2 := hLfin Lfin; rw [decide_eq_true rfl] at h2
        rwa [h2] at hv
      have hc1 : x (cycVar N k (cyc k)) = 1 := by
        have hv := vfBVal_spec x hbool (cycVar N k (cyc k)) (cycVar_lt N k (cyc k))
        have h2 := hcyc_eq k (cyc k); rw [decide_eq_true rfl] at h2
        rwa [h2] at hv
      let kNext : Fin N.numEdges := ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩
      have hc2 : x (cycVar N kNext (cyc kNext)) = 1 := by
        have hv := vfBVal_spec x hbool (cycVar N kNext (cyc kNext)) (cycVar_lt N kNext (cyc kNext))
        have h2 := hcyc_eq kNext (cyc kNext); rw [decide_eq_true rfl] at h2
        rwa [h2] at hv
      exact (vfBVal_varEqBool x hbool _ true (cycAdjVar_lt N (cyc k) (cyc kNext))).mp (hev hL1 hc1 hc2)
  refine ⟨Lfin.1, cyc, ?_⟩
  unfold validExposedCycle
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨⟨⟨⟨h3_le_L, hL_le⟩, ?_⟩, ?_⟩, ?_⟩
  · intro k₁ k₂
    split_ifs with h
    · rcases h with ⟨h1, h2, hne⟩
      have hev := hdistinct _ (List.mem_flatMap.mpr ⟨k₁, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨k₂, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hne]⟩,
          List.mem_flatMap.mpr ⟨cyc k₁, List.mem_finRange _,
            List.mem_map.mpr ⟨cyc k₂, List.mem_finRange _, rfl⟩⟩⟩⟩)
      rw [imp4_eval] at hev
      have hk1 : x (inCycPrefixVar N k₁) = 1 := by
        have hv := vfBVal_spec x hbool (inCycPrefixVar N k₁) (inCycPrefixVar_lt N k₁)
        have hp1 := (hpref_iff k₁).mpr h1
        rwa [hp1] at hv
      have hk2 : x (inCycPrefixVar N k₂) = 1 := by
        have hv := vfBVal_spec x hbool (inCycPrefixVar N k₂) (inCycPrefixVar_lt N k₂)
        have hp2 := (hpref_iff k₂).mpr h2
        rwa [hp2] at hv
      have hc1 : x (cycVar N k₁ (cyc k₁)) = 1 := by
        have hv := vfBVal_spec x hbool (cycVar N k₁ (cyc k₁)) (cycVar_lt N k₁ (cyc k₁))
        have h2' := hcyc_eq k₁ (cyc k₁); rw [decide_eq_true rfl] at h2'
        rwa [h2'] at hv
      have hc2 : x (cycVar N k₂ (cyc k₂)) = 1 := by
        have hv := vfBVal_spec x hbool (cycVar N k₂ (cyc k₂)) (cycVar_lt N k₂ (cyc k₂))
        have h2' := hcyc_eq k₂ (cyc k₂); rw [decide_eq_true rfl] at h2'
        rwa [h2'] at hv
      have hnot := hev hk1 hk2 hc1 hc2
      simp only [QFFormula.eval, hsame] at hnot
      simp [hnot]
    · rfl
  · intro k
    split_ifs with hk
    · have hev := hadjExp _ (List.mem_flatMap.mpr ⟨cyc k, List.mem_finRange _,
        List.mem_map.mpr ⟨cyc ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩,
          List.mem_finRange _, rfl⟩⟩)
      rw [imp1_eval] at hev
      have ha1 : x (cycAdjVar N (cyc k) (cyc ⟨(k.1 + 1) % Lfin.1,
          lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩)) = 1 := by
        have hv := vfBVal_spec x hbool (cycAdjVar N (cyc k) (cyc ⟨(k.1 + 1) % Lfin.1,
            lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩)) (cycAdjVar_lt N _ _)
        have ha := (hadj_iff (cyc k) (cyc ⟨(k.1 + 1) % Lfin.1,
            lt_of_lt_of_le (Nat.mod_lt _ h0_lt_L) hL_le⟩)).mpr ⟨k, hk, rfl, rfl⟩
        rwa [ha] at hv
      exact (hexp_iff _ _).mp ((vfBVal_varEqBool x hbool _ true (expVar_lt N _ _)).mp (hev ha1))
    · rfl
  · intro α δ
    split_ifs with hexp
    · have hev := hcov _ (List.mem_flatMap.mpr ⟨α, List.mem_finRange _,
        List.mem_map.mpr ⟨δ, List.mem_finRange _, rfl⟩⟩)
      rw [imp1_eval] at hev
      have hex1 : x (expVar N α δ) = 1 := by
        have hv := vfBVal_spec x hbool (expVar N α δ) (expVar_lt N α δ)
        have h2 := (hexp_iff α δ).mpr hexp
        rwa [h2] at hv
      have hOr := hev hex1
      rw [vfBigOr_eval] at hOr
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hOr
      rcases hOr with ⟨_, ⟨γ₁, γ₂, rfl⟩, hev0⟩
      simp only [QFFormula.eval, hsame] at hev0
      have hadj0 := (vfBVal_varEqBool x hbool _ true (cycAdjVar_lt N γ₁ γ₂)).mp hev0.1
      rcases (hadj_iff γ₁ γ₂).mp hadj0 with ⟨k, hk, rfl, rfl⟩
      rw [List.any_eq_true]
      refine ⟨k, List.mem_finRange _, ?_⟩
      simp only [hk, ↓reduceIte]
      simpa [Bool.or_eq_true, Bool.and_eq_true] using hev0.2
    · rfl

private lemma condReflectEdge_globalEdgeIdxC_eq_get (N : NormalizedConnInstance)
    (τ : Fin N.n → Bool) (j : Fin N.n) (k : Fin (N.pieces j).edges.length) :
    condReflectEdge N (globalEdgeIdxC N j k) (τ j) =
      ((N.withRefl τ).pieces ⟨j.1, j.2⟩).edges.get
        ⟨k.1, by rw [N.withRefl_pieces_edges_length]; exact k.2⟩ := by
  have hown : ownerPiece N (globalEdgeIdxC N j k) = j := ownerPiece_globalEdgeIdxC N j k
  have hloc := edgeListIdx_get_globalEdgeIdxC N j k
  have h1 : (edgeListIdx N)[(globalEdgeIdxC N j k).1]'(by
      rw [edgeListIdx_length]; exact (globalEdgeIdxC N j k).2) =
      ⟨ownerPiece N (globalEdgeIdxC N j k), localEdgeIdx N (globalEdgeIdxC N j k)⟩ := rfl
  have hpair : (⟨ownerPiece N (globalEdgeIdxC N j k), localEdgeIdx N (globalEdgeIdxC N j k)⟩ :
      Σ i : Fin N.n, Fin (N.pieces i).edges.length) = ⟨j, k⟩ := h1.symm.trans hloc
  have hk_val : (localEdgeIdx N (globalEdgeIdxC N j k)).1 = k.1 :=
    congrArg (fun s : Σ i : Fin N.n, Fin (N.pieces i).edges.length => s.2.1) hpair
  have htau_own : τ j = τ (ownerPiece N (globalEdgeIdxC N j k)) := congrArg τ hown.symm
  rw [htau_own, condReflectEdge_eq_edgeAt N τ (globalEdgeIdxC N j k), edgeAt_globalEdgeIdxC]
  exact @withRefl_edge_get_congr N τ j ⟨j.1, j.2⟩ (Fin.ext rfl) _ _ rfl

private lemma zFs_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hτ : τ = fun i => vfBVal x (tauVar N i))
    (parFn : Fin N.n → Fin N.n) (depFn : Fin N.n → Fin N.n)
    (pEFn cEFn : Fin N.n → Fin N.numEdges)
    (hparT : T.parent = fun j => ⟨(parFn ⟨j.1, j.2⟩).1, (parFn ⟨j.1, j.2⟩).2⟩)
    (hdepT : T.depth = fun j => ⟨(depFn ⟨j.1, j.2⟩).1, (depFn ⟨j.1, j.2⟩).2⟩)
    (hdep_lt : ∀ j : Fin N.n, j ≠ ⟨0, N.hn⟩ → (depFn (parFn j)).1 < (depFn j).1)
    (hpE_eq : ∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j))
    (hcE_eq : ∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j))
    (hp_own_eq : ∀ j : Fin N.n, ownerPiece N (pEFn j) = parFn j)
    (hpEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = pEFn j)
    (hcEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N j
        ⟨(T.childEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩ = cEFn j)
    (hzF : ∀ φ ∈ zFs N, φ.eval x) :
    let vSlot := vfSlotVal N x
    (∀ j : Fin N.n, vSlot (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re) ∧
    (∀ j : Fin N.n, vSlot (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im) ∧
    (∀ i j : Fin N.n, vSlot (zProdReSlot N i j) =
      ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).re) ∧
    (∀ i j : Fin N.n, vSlot (zProdImSlot N i j) =
      ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).im) ∧
    (∀ m : Fin N.n, vSlot (otherNsSlot N m) = (otherNormSq N τ T m : ℤ)) := by
  intro vSlot
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  unfold zFs at hzF
  obtain ⟨hzF, hotherStep⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hzF, hsuffStep⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hzF, hsuffBase⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hzF, hprefStep⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hzF, hprefBase⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hzF, hprodZ⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hzF, hstepZ⟩ := List.forall_mem_append.mp hzF
  obtain ⟨hrootZ, hmidZ⟩ := List.forall_mem_append.mp hzF
  have hz_eq_stdZ : ∀ d : ℕ, ∀ j : Fin N.n, (T.depth ⟨j.1, j.2⟩).1 ≤ d →
      vSlot (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re ∧
      vSlot (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj0 : j = ⟨0, N.hn⟩ := by
        by_contra hne
        have hlt := T.depth_parent_lt ⟨j.1, j.2⟩ (fun h => hne (Fin.ext (congrArg Fin.val h)))
        omega
      subst hj0
      have hre := hrootZ _ List.mem_cons_self
      have him := hrootZ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (zReSlot_lt N _)) vSlot (by simp)] at hre
      rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (zImSlot_lt N _)) vSlot (by simp)] at him
      simp only [List.map_nil, List.sum_nil, zero_add] at hre him
      rw [ContactTree.stdZ_root]
      exact ⟨hre, him⟩
    | succ d ih =>
      intro j hj
      by_cases hj0 : j = ⟨0, N.hn⟩
      · subst hj0
        have hre := hrootZ _ List.mem_cons_self
        have him := hrootZ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (zReSlot_lt N _)) vSlot (by simp)] at hre
        rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (zImSlot_lt N _)) vSlot (by simp)] at him
        simp only [List.map_nil, List.sum_nil, zero_add] at hre him
        rw [ContactTree.stdZ_root]
        exact ⟨hre, him⟩
      · have hj0' : (⟨j.1, j.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
          fun h => hj0 (Fin.ext (congrArg Fin.val h))
        let p := parFn j
        have hp_le : (T.depth ⟨p.1, p.2⟩).1 ≤ d := by
          have hd1 : (depFn j).1 ≤ d + 1 := by
            change (depFn ⟨j.1, j.2⟩).1 ≤ d + 1
            simpa [hdepT] using hj
          have hlt := hdep_lt j hj0
          have hpf : (⟨p.1, p.2⟩ : Fin N.n) = parFn j := rfl
          change (T.depth ⟨p.1, p.2⟩).1 ≤ d
          rw [hdepT]; dsimp only; rw [hpf]; omega
        have hih := ih p hp_le
        let αp := pEFn j
        let αc := cEFn j
        have hown_p : ownerPiece N αp = p := hp_own_eq j
        have hmid_ev := hmidZ _ (List.mem_flatMap.mpr ⟨j,
          List.mem_filter.mpr ⟨List.mem_finRange _, by
            simp only [decide_eq_true_eq]; exact fun h => hj0 (Fin.ext h)⟩,
          List.mem_flatMap.mpr ⟨αp, List.mem_finRange _,
            List.mem_map.mpr ⟨τ p, by cases τ p <;> simp, rfl⟩⟩⟩)
        rw [imp2_eval] at hmid_ev
        have hp_var1 : x (pEdgeVar N j αp) = 1 := by
          have hv := vfBVal_spec x hbool (pEdgeVar N j αp) (pEdgeVar_lt N j αp)
          have hb := hpE_eq j αp; rw [decide_eq_true rfl] at hb
          rwa [hb] at hv
        have htau_p1 : x (tauVar N (ownerPiece N αp)) = if τ (ownerPiece N αp) then 1 else -1 := by
          rw [hτ]; exact vfBVal_spec x hbool (tauVar N (ownerPiece N αp)) (tauVar_lt N _)
        have hmid_body := hmid_ev hp_var1 (by simpa [hown_p] using htau_p1)
        simp only [QFFormula.eval] at hmid_body
        have hmre_ev := (slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _
          (hSlot _ (zMidReSlot_lt N j)) vSlot (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact hSlot _ (zReSlot_lt N _)
            · exact hSlot _ (zImSlot_lt N _))).mp hmid_body.1
        have hmim_ev := (slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _
          (hSlot _ (zMidImSlot_lt N j)) vSlot (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact hSlot _ (zImSlot_lt N _)
            · exact hSlot _ (zReSlot_lt N _))).mp hmid_body.2
        have hTpar_eq : T.parent ⟨j.1, j.2⟩ = ⟨p.1, p.2⟩ := by rw [hparT]
        have hmid_glob : globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
            ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
              rw [← N.withRefl_pieces_edges_length τ]
              exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = αp := hpEFn_global j
        have h_ep : condReflectEdge N αp (τ p) = T.toContactTree.psiEdge ⟨j.1, j.2⟩ := by
          rw [← hown_p, condReflectEdge_eq_edgeAt N τ αp, ← hmid_glob, edgeAt_globalEdgeIdxC]
          exact withRefl_edge_get_congr N τ rfl rfl
        rw [h_ep] at hmre_ev hmim_ev
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmre_ev hmim_ev
        rw [hown_p, hih.1, hih.2] at hmre_ev hmim_ev
        have hTp : T.toContactTree.stdZ (T.parent ⟨j.1, j.2⟩) = T.toContactTree.stdZ ⟨p.1, p.2⟩ :=
          congrArg T.toContactTree.stdZ hTpar_eq
        let zMid : GaussianInt := T.toContactTree.stdZ (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec
        have hzMid_re : vSlot (zMidReSlot N j) = zMid.re := by
          rw [hmre_ev]; dsimp only [zMid]; rw [hTp]; simp [GaussianInt.mul_re]; ring
        have hzMid_im : vSlot (zMidImSlot N j) = zMid.im := by
          rw [hmim_ev]; dsimp only [zMid]; rw [hTp]; simp [GaussianInt.mul_im]; ring
        let kc : Fin (N.pieces j).edges.length :=
          ⟨(T.childEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩
        have hkc_glob : globalEdgeIdxC N j kc = αc := hcEFn_global j
        have hstep_ev := hstepZ _ (List.mem_flatMap.mpr ⟨j,
          List.mem_filter.mpr ⟨List.mem_finRange _, by
            simp only [decide_eq_true_eq]; exact fun h => hj0 (Fin.ext h)⟩,
          List.mem_flatMap.mpr ⟨kc, List.mem_finRange _,
            List.mem_map.mpr ⟨τ j, by cases τ j <;> simp, rfl⟩⟩⟩)
        rw [imp2_eval] at hstep_ev
        have hc_var1 : x (cEdgeVar N j (globalEdgeIdxC N j kc)) = 1 := by
          have hv := vfBVal_spec x hbool (cEdgeVar N j (globalEdgeIdxC N j kc)) (cEdgeVar_lt N j _)
          have hb := hcE_eq j (globalEdgeIdxC N j kc)
          rw [decide_eq_true (hcEFn_global j)] at hb
          rwa [hb] at hv
        have htau_j1 : x (tauVar N j) = if τ j then 1 else -1 := by
          rw [hτ]; exact vfBVal_spec x hbool (tauVar N j) (tauVar_lt N j)
        have hstep_body := hstep_ev hc_var1 htau_j1
        simp only [QFFormula.eval] at hstep_body
        have hsre_ev := (slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _
          (hSlot _ (zReSlot_lt N j)) vSlot (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact hSlot _ (zMidReSlot_lt N j)
            · exact hSlot _ (zMidImSlot_lt N j))).mp hstep_body.1
        have hsim_ev := (slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _
          (hSlot _ (zImSlot_lt N j)) vSlot (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact hSlot _ (zMidImSlot_lt N j)
            · exact hSlot _ (zMidReSlot_lt N j))).mp hstep_body.2
        have hchi_eq : condReflectEdge N (globalEdgeIdxC N j kc) (τ j) =
            T.toContactTree.chiEdge ⟨j.1, j.2⟩ := by
          rw [condReflectEdge_globalEdgeIdxC_eq_get N τ j kc]
          exact withRefl_edge_get_congr N τ rfl rfl
        rw [hchi_eq] at hsre_ev hsim_ev
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hzMid_re, hzMid_im] at hsre_ev hsim_ev
        rw [ContactTree.stdZ_child T.toContactTree ⟨j.1, j.2⟩ hj0']
        refine ⟨?_, ?_⟩
        · rw [hsre_ev]
          change _ = (-(zMid * (T.toContactTree.chiEdge ⟨j.1, j.2⟩).vec.conj)).re
          simp [GaussianInt.mul_re, GaussianInt.neg_re, GaussianInt.neg_im, GaussianInt.conj_re,
            GaussianInt.conj_im]
          ring
        · rw [hsim_ev]
          change _ = (-(zMid * (T.toContactTree.chiEdge ⟨j.1, j.2⟩).vec.conj)).im
          simp [GaussianInt.mul_im, GaussianInt.neg_re, GaussianInt.neg_im, GaussianInt.conj_re,
            GaussianInt.conj_im]
          ring
  have hzRe_eq : ∀ j : Fin N.n, vSlot (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re :=
    fun j => (hz_eq_stdZ (T.depth ⟨j.1, j.2⟩).1 j le_rfl).1
  have hzIm_eq : ∀ j : Fin N.n, vSlot (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im :=
    fun j => (hz_eq_stdZ (T.depth ⟨j.1, j.2⟩).1 j le_rfl).2
  have hzProdRe_eq : ∀ i j : Fin N.n,
      vSlot (zProdReSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).re := by
    intro i j
    have hev := hprodZ _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_cons_self⟩⟩)
    rw [intSumMulEq_eval (one_le_variantIntWidth N) _ true _ x vSlot
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨hSlot _ (zReSlot_lt N i), hSlot _ (zReSlot_lt N j)⟩
        · exact ⟨hSlot _ (zImSlot_lt N i), hSlot _ (zImSlot_lt N j)⟩)
      (hSlot _ (zProdReSlot_lt N i j))] at hev
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ↓reduceIte,
      one_mul, hzRe_eq, hzIm_eq] at hev
    rw [← hev]
    simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im]
  have hzProdIm_eq : ∀ i j : Fin N.n,
      vSlot (zProdImSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).im := by
    intro i j
    have hev := hprodZ _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩⟩)
    simp only [QFFormula.eval, QFAtom.eval] at hev
    rw [polySub_eval, polySub_eval, polyMul_eval, polyMul_eval, polyScale_eval,
      hSlot _ (zReSlot_lt N i), hSlot _ (zImSlot_lt N j),
      hSlot _ (zImSlot_lt N i), hSlot _ (zReSlot_lt N j),
      hSlot _ (zProdImSlot_lt N i j), hzRe_eq, hzRe_eq, hzIm_eq, hzIm_eq] at hev
    push_cast at hev
    have hr : ((vSlot (zProdImSlot N i j) : ℤ) : ℝ) =
        (((T.toContactTree.stdZ ⟨i.1, i.2⟩).re * (T.toContactTree.stdZ ⟨j.1, j.2⟩).im -
          (T.toContactTree.stdZ ⟨i.1, i.2⟩).im * (T.toContactTree.stdZ ⟨j.1, j.2⟩).re : ℤ) : ℝ) := by
      push_cast; linarith
    have hz : vSlot (zProdImSlot N i j) =
        (T.toContactTree.stdZ ⟨i.1, i.2⟩).re * (T.toContactTree.stdZ ⟨j.1, j.2⟩).im -
        (T.toContactTree.stdZ ⟨i.1, i.2⟩).im * (T.toContactTree.stdZ ⟨j.1, j.2⟩).re := by
      exact_mod_cast hr
    rw [hz]
    simp [GaussianInt.mul_im, GaussianInt.conj_re, GaussianInt.conj_im]
    ring
  have hzNormSq_eq : ∀ m : Fin N.n,
      vSlot (zProdReSlot N m m) = ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) := by
    intro m
    rw [hzProdRe_eq m m]
    simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im, GaussianInt.normSq]
    ring
  have hpref_eq : ∀ k : Fin (N.n + 1),
      vSlot (prefNsSlot N k) =
        ∏ m : Fin N.n, if m.1 < k.1 then ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) else 1 := by
    rintro ⟨k, hk⟩
    induction k with
    | zero =>
      have hev := hprefBase _ (List.mem_singleton.mpr rfl)
      rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (prefNsSlot_lt N _)) vSlot (by simp)] at hev
      simp [hev]
    | succ k ih =>
      have hk' : k < N.n := Nat.succ_lt_succ_iff.mp hk
      have hev := hprefStep _ (List.mem_map.mpr ⟨⟨k, hk'⟩, List.mem_finRange _, rfl⟩)
      rw [intMulEq_eval (one_le_variantIntWidth N) _ _ _ x _ _ _
        (hSlot _ (prefNsSlot_lt N _)) (hSlot _ (zProdReSlot_lt N _ _))
        (hSlot _ (prefNsSlot_lt N _))] at hev
      rw [show (⟨k, hk'⟩ : Fin N.n).castSucc = ⟨k, Nat.lt_succ_of_lt hk'⟩ from Fin.ext rfl] at hev
      rw [show prefNsSlot N ⟨k + 1, hk⟩ = prefNsSlot N (Fin.succ ⟨k, hk'⟩) from rfl, ← hev,
        ih (Nat.lt_succ_of_lt hk'), hzNormSq_eq ⟨k, hk'⟩]
      have hsingle : ((T.toContactTree.stdZ ⟨k, hk'⟩).normSq : ℤ) =
          ∏ m : Fin N.n, if m.1 = k then ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) else 1 := by
        rw [Finset.prod_eq_single ⟨k, hk'⟩]
        · simp
        · intro m _ hne; have : m.1 ≠ k := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs =>
        arg 2
        rw [hsingle]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro m _
      by_cases hlt : m.1 < k
      · have hne : m.1 ≠ k := by omega
        have hlt1 : m.1 < k + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : m.1 = k
        · simp [heq]
        · have hnot : ¬ (m.1 < k + 1) := by omega
          simp [hlt, heq, hnot]
  have hsuff_eq : ∀ d : ℕ, ∀ k : Fin (N.n + 1), N.n - k.1 ≤ d →
      vSlot (suffNsSlot N k) =
        ∏ m : Fin N.n, if k.1 ≤ m.1 then ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) else 1 := by
    intro d
    induction d with
    | zero =>
      intro ⟨k, hk⟩ hd
      dsimp only at hd
      have hk_eq : k = N.n := by omega
      subst hk_eq
      have hev := hsuffBase _ (List.mem_singleton.mpr rfl)
      rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (suffNsSlot_lt N _)) vSlot (by simp)] at hev
      simp only [List.map_nil, List.sum_nil, zero_add] at hev
      rw [hev]
      symm
      apply Finset.prod_eq_one
      intro m _
      have hnot : ¬ (N.n ≤ m.1) := by have := m.2; omega
      simp [hnot]
    | succ d ih =>
      intro ⟨k, hk⟩ hd
      by_cases hk_eq : k = N.n
      · subst hk_eq
        have hev := hsuffBase _ (List.mem_singleton.mpr rfl)
        rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (suffNsSlot_lt N _)) vSlot (by simp)] at hev
        simp only [List.map_nil, List.sum_nil, zero_add] at hev
        rw [hev]
        symm
        apply Finset.prod_eq_one
        intro m _
        have hnot : ¬ (N.n ≤ m.1) := by have := m.2; omega
        simp [hnot]
      · have hk' : k < N.n := by omega
        have hev := hsuffStep _ (List.mem_map.mpr ⟨⟨k, hk'⟩, List.mem_finRange _, rfl⟩)
        rw [intMulEq_eval (one_le_variantIntWidth N) _ _ _ x _ _ _
          (hSlot _ (zProdReSlot_lt N _ _)) (hSlot _ (suffNsSlot_lt N _))
          (hSlot _ (suffNsSlot_lt N _))] at hev
        rw [show (⟨k, hk'⟩ : Fin N.n).succ = ⟨k + 1, by omega⟩ from Fin.ext rfl] at hev
        have hih := ih ⟨k + 1, by omega⟩ (by dsimp only at hd ⊢; omega)
        rw [show (suffNsSlot N ⟨k, hk⟩) = suffNsSlot N (Fin.castSucc ⟨k, hk'⟩) from rfl, ← hev,
          hzNormSq_eq ⟨k, hk'⟩, hih]
        have hsingle : ((T.toContactTree.stdZ ⟨k, hk'⟩).normSq : ℤ) =
            ∏ m : Fin N.n, if m.1 = k then ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) else 1 := by
          rw [Finset.prod_eq_single ⟨k, hk'⟩]
          · simp
          · intro m _ hne; have : m.1 ≠ k := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        conv_lhs =>
          arg 1
          rw [hsingle]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro m _
        by_cases heq : m.1 = k
        · simp [heq]
        · by_cases hle1 : k + 1 ≤ m.1
          · have hle : k ≤ m.1 := by omega
            simp [heq, hle, hle1]
          · have hnot : ¬ (k ≤ m.1) := by omega
            simp [heq, hnot, hle1]
  have hotherNs_eq : ∀ m : Fin N.n, vSlot (otherNsSlot N m) = (otherNormSq N τ T m : ℤ) := by
    intro m
    have hev := hotherStep _ (List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩)
    rw [intMulEq_eval (one_le_variantIntWidth N) _ _ _ x _ _ _
      (hSlot _ (prefNsSlot_lt N _)) (hSlot _ (suffNsSlot_lt N _))
      (hSlot _ (otherNsSlot_lt N m))] at hev
    rw [← hev, hpref_eq m.castSucc, hsuff_eq (N.n - m.succ.1) m.succ le_rfl]
    unfold otherNormSq
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m' _
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases heq : m' = m
    · subst heq; simp [show ¬(m'.1 + 1 ≤ m'.1) by omega]
    · have hne : m'.1 ≠ m.1 := fun h => heq (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬(m.1 + 1 ≤ m'.1) := by omega
        simp [heq, hlt, hnot]
      · have hnot : ¬(m'.1 < m.1) := by omega
        have hle : m.1 + 1 ≤ m'.1 := by omega
        simp [heq, hnot, hle]
  exact ⟨hzRe_eq, hzIm_eq, hzProdRe_eq, hzProdIm_eq, hotherNs_eq⟩

private lemma matrixRowsFs_contact_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hτ : τ = fun i => vfBVal x (tauVar N i))
    (pEFn cEFn : Fin N.n → Fin N.numEdges)
    (hpE_eq : ∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j))
    (hcE_eq : ∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j))
    (hp_own_eq : ∀ j : Fin N.n, ownerPiece N (pEFn j) = ⟨(T.parent ⟨j.1, j.2⟩).1, (T.parent ⟨j.1, j.2⟩).2⟩)
    (hpEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = pEFn j)
    (hcEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N j
        ⟨(T.childEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩ = cEFn j)
    (hzRe_eq : ∀ j : Fin N.n, vfSlotVal N x (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzIm_eq : ∀ j : Fin N.n, vfSlotVal N x (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hzProdRe_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdReSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzProdIm_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdImSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hconMat : ∀ φ ∈ (List.finRange (N.n - 1)).flatMap (fun idx =>
      let j : Fin N.n := ⟨idx.1 + 1, by omega⟩
      (List.finRange N.numEdges).flatMap fun αp =>
        let p := ownerPiece N αp
        (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
          let αc := globalEdgeIdxC N j kc
          [false, true].flatMap fun bp =>
            [false, true].map fun bc =>
              let eP := condReflectEdge N αp bp
              let eC := condReflectEdge N αc bc
              let r0 : Fin (refinedNumRows N) := ⟨4 * idx.1, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              let r1 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 1, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              let r2 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 2, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              let r3 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 3, by
                unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
              imp4 (pEdgeVar N j αp) true (cEdgeVar N j αc) true (tauVar N p) bp (tauVar N j) bc
                (.and (diffDotRowLinEq N r0 (GaussianInt.I * eP.vec) p p eP.a j eC.a 0)
                (.and (diffDotRowLinEq N r1 (GaussianInt.I * eP.vec) p j eC.a p eP.a 0)
                (.and (diffDotRowLinEq N r2 eP.vec p j eC.a p eP.a (-1))
                      (diffDotRowLinEq N r3 eP.vec p p eP.b j eC.b (-1)))))), φ.eval x)
    (r : Fin (refinedNumRows N)) (h1 : r.1 < 4 * (N.n - 1)) :
    let vSlot := vfSlotVal N x
    (∀ k : Fin (2 * N.n - 1),
      vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k) ∧
    (∀ m : Fin N.n,
      vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m) := by
  intro vSlot
  have hSlot_eval : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  let idx : Fin (N.n - 1) := ⟨r.1 / 4, by omega⟩
  let q : Fin 4 := ⟨r.1 % 4, Nat.mod_lt _ (by decide)⟩
  have hr_eq : r = ⟨4 * idx.1 + q.1, by
      unfold refinedNumRows polytopeNumRows; have := idx.2; have := q.2; omega⟩ := by
    ext; dsimp only [idx, q]; omega
  let j : Fin N.n := ⟨idx.1 + 1, by omega⟩
  let αp := pEFn j
  let p := ownerPiece N αp
  let kc : Fin (N.pieces j).edges.length :=
    ⟨(T.childEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩
  have hev := hconMat _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨αp, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨kc, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨τ p, by cases τ p <;> simp,
          List.mem_map.mpr ⟨τ j, by cases τ j <;> simp, rfl⟩⟩⟩⟩⟩)
  rw [imp4_eval] at hev
  have hp1 : x (pEdgeVar N j αp) = 1 := by
    have hv := vfBVal_spec x hbool (pEdgeVar N j αp) (pEdgeVar_lt N j αp)
    have hb := hpE_eq j αp; rw [decide_eq_true rfl] at hb
    rwa [hb] at hv
  have hc1 : x (cEdgeVar N j (globalEdgeIdxC N j kc)) = 1 := by
    have hv := vfBVal_spec x hbool (cEdgeVar N j (globalEdgeIdxC N j kc)) (cEdgeVar_lt N j _)
    have hb := hcE_eq j (globalEdgeIdxC N j kc)
    rw [decide_eq_true (hcEFn_global j)] at hb
    rwa [hb] at hv
  have htp1 : x (tauVar N p) = if τ p then 1 else -1 := by
    rw [hτ]; exact vfBVal_spec x hbool (tauVar N p) (tauVar_lt N p)
  have htj1 : x (tauVar N j) = if τ j then 1 else -1 := by
    rw [hτ]; exact vfBVal_spec x hbool (tauVar N j) (tauVar_lt N j)
  have hbody := hev hp1 hc1 htp1 htj1
  simp only [QFFormula.eval] at hbody
  have hp_eq' : (⟨p.1, p.2⟩ : Fin (N.withRefl τ).n) = T.toContactTree.parent ⟨j.1, j.2⟩ := by
    ext; change (ownerPiece N (pEFn j)).1 = (T.parent ⟨j.1, j.2⟩).1
    have := congrArg Fin.val (hp_own_eq j)
    simpa using this
  have hmid_glob : globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
      ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = αp :=
    hpEFn_global j
  have heP_eq : condReflectEdge N αp (τ p) = T.toContactTree.psiEdge ⟨j.1, j.2⟩ := by
    have hown : p = ownerPiece N αp := rfl
    rw [hown, condReflectEdge_eq_edgeAt N τ αp, ← hmid_glob, edgeAt_globalEdgeIdxC]
    exact withRefl_edge_get_congr N τ rfl rfl
  have heC_eq : condReflectEdge N (globalEdgeIdxC N j kc) (τ j) = T.toContactTree.chiEdge ⟨j.1, j.2⟩ := by
    rw [condReflectEdge_globalEdgeIdxC_eq_get N τ j kc]
    exact withRefl_edge_get_congr N τ rfl rfl
  have hget := refinedIntRows_get_contact N τ T.toContactTree T.toContactTree.stdZ sides st idx q
  dsimp only at hget
  have hcon_pair : ∀ k m,
      vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k ∧
      vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m := by
    intro k m
    have hrw_a : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
        ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
    have hrw_b : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
        ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
    have hrv : r.1 = (⟨4 * idx.1 + q.1, by
        unfold refinedNumRows polytopeNumRows; have := idx.2; have := q.2; omega⟩ : Fin (refinedNumRows N)).1 :=
      congrArg Fin.val hr_eq
    have hget_r : (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
        [ intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
            (GaussianInt.I * T.toContactTree.stdZ (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩) *
              (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).vec)
            (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩)
            (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).a
            ⟨idx.1 + 1, by simp; omega⟩
            (T.toContactTree.chiEdge ⟨idx.1 + 1, by simp; omega⟩).a 0,
          intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
            (GaussianInt.I * T.toContactTree.stdZ (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩) *
              (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).vec)
            ⟨idx.1 + 1, by simp; omega⟩
            (T.toContactTree.chiEdge ⟨idx.1 + 1, by simp; omega⟩).a
            (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩)
            (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).a 0,
          intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
            (T.toContactTree.stdZ (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩) *
              (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).vec)
            ⟨idx.1 + 1, by simp; omega⟩
            (T.toContactTree.chiEdge ⟨idx.1 + 1, by simp; omega⟩).a
            (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩)
            (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).a (-1),
          intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
            (T.toContactTree.stdZ (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩) *
              (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).vec)
            (T.toContactTree.parent ⟨idx.1 + 1, by simp; omega⟩)
            (T.toContactTree.psiEdge ⟨idx.1 + 1, by simp; omega⟩).b
            ⟨idx.1 + 1, by simp; omega⟩
            (T.toContactTree.chiEdge ⟨idx.1 + 1, by simp; omega⟩).b (-1) ].get q :=
      (congrArg (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
        (Fin.ext hrv)).trans hget
    rw [hrw_a, hrw_b, hget_r]
    have hq_val : q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2 ∨ q.1 = 3 := by omega
    have hrv_eq : r.1 = 4 * idx.1 + q.1 := congrArg Fin.val hr_eq
    have hp_eq'' : T.toContactTree.parent ⟨j.1, j.2⟩ = p := hp_eq'.symm.trans (Fin.ext rfl)
    have hg_perp : GaussianInt.I * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec * T.toContactTree.stdZ p =
        GaussianInt.I * T.toContactTree.stdZ p * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec := by
      apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
    have hg_par : (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec * T.toContactTree.stdZ p =
        T.toContactTree.stdZ p * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec := by
      apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
    rcases hq_val with hqv | hqv | hqv | hqv
    · have hr_0 : r = ⟨4 * idx.1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
        Fin.ext (hrv_eq.trans (by rw [hqv]; rfl))
      simp only [List.get_eq_getElem, hqv, List.getElem_cons_zero]
      have h0 := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p p _ j _ 0 x vSlot
        hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody.1
      rw [← hr_0] at h0
      rw [h0.1 k, h0.2 m, heP_eq, heC_eq, hp_eq'', hg_perp]
      exact ⟨rfl, rfl⟩
    · have hr_1 : r = ⟨4 * idx.1 + 1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
        Fin.ext (hrv_eq.trans (by rw [hqv]))
      simp only [List.get_eq_getElem, hqv, List.getElem_cons_succ, List.getElem_cons_zero]
      have h1' := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p j _ p _ 0 x vSlot
        hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody.2.1
      rw [← hr_1] at h1'
      rw [h1'.1 k, h1'.2 m, heP_eq, heC_eq, hp_eq'', hg_perp]
      exact ⟨rfl, rfl⟩
    · have hr_2 : r = ⟨4 * idx.1 + 2, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
        Fin.ext (hrv_eq.trans (by rw [hqv]))
      simp only [List.get_eq_getElem, hqv, List.getElem_cons_succ, List.getElem_cons_zero]
      have h2' := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p j _ p _ (-1) x vSlot
        hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody.2.2.1
      rw [← hr_2] at h2'
      rw [h2'.1 k, h2'.2 m, heP_eq, heC_eq, hp_eq'', hg_par]
      exact ⟨rfl, rfl⟩
    · have hr_3 : r = ⟨4 * idx.1 + 3, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
        Fin.ext (hrv_eq.trans (by rw [hqv]))
      simp only [List.get_eq_getElem, hqv, List.getElem_cons_succ, List.getElem_cons_zero]
      have h3' := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p p _ j _ (-1) x vSlot
        hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody.2.2.2
      rw [← hr_3] at h3'
      rw [h3'.1 k, h3'.2 m, heP_eq, heC_eq, hp_eq'', hg_par]
      exact ⟨rfl, rfl⟩
  exact ⟨fun k => (hcon_pair k ⟨0, N.hn⟩).1, fun m => (hcon_pair ⟨0, by have := N.hn; omega⟩ m).2⟩

private lemma matrixRowsFs_sep_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hτ : τ = fun i => vfBVal x (tauVar N i))
    (hsides_own : ∀ pIdx : Fin N.triPairs.length,
      (sides ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩).1 = vfBVal x (sideOwnerVar N pIdx))
    (hsides_idx : ∀ (pIdx : Fin N.triPairs.length) (s : Fin 3),
      vfBVal x (sideIdxVar N pIdx s) =
        decide (s = (sides ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩).2))
    (hzRe_eq : ∀ j : Fin N.n, vfSlotVal N x (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzIm_eq : ∀ j : Fin N.n, vfSlotVal N x (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hzProdRe_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdReSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzProdIm_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdImSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hsepMat : ∀ φ ∈ (List.finRange N.triPairs.length).flatMap (fun pIdx =>
      let tp := N.triPairs.get pIdx
      [false, true].flatMap fun owner =>
        (List.finRange 3).flatMap fun sideIdx =>
          [false, true].flatMap fun bi =>
            [false, true].map fun bj =>
              let Δi := condReflectTri N tp.i tp.ti bi
              let Δj := condReflectTri N tp.j tp.tj bj
              imp4 (sideOwnerVar N pIdx) owner (sideIdxVar N pIdx sideIdx) true
                (tauVar N tp.i) bi (tauVar N tp.j) bj
                (vfBigAnd ((List.finRange 3).map fun q =>
                  let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
                    unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
                  if !owner then
                    diffDotRowLinEq N r (-GaussianInt.I * Δi.sideVec sideIdx) tp.i
                      tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
                  else
                    diffDotRowLinEq N r (-GaussianInt.I * Δj.sideVec sideIdx) tp.j
                      tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0))), φ.eval x)
    (r : Fin (refinedNumRows N)) (h1 : ¬ r.1 < 4 * (N.n - 1))
    (h2 : r.1 < 4 * (N.n - 1) + 3 * N.triPairs.length) :
    let vSlot := vfSlotVal N x
    (∀ k : Fin (2 * N.n - 1),
      vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k) ∧
    (∀ m : Fin N.n,
      vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m) := by
  intro vSlot
  have hSlot_eval : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  let rem := r.1 - 4 * (N.n - 1)
  let pIdx : Fin N.triPairs.length := ⟨rem / 3, by omega⟩
  let q : Fin 3 := ⟨rem % 3, Nat.mod_lt _ (by decide)⟩
  have hr_eq : r = ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
      unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩ := by
    ext; dsimp only [pIdx, q, rem]; omega
  let tp := N.triPairs.get pIdx
  let pIdx' : Fin (N.withRefl τ).triPairs.length :=
    ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩
  let own := (sides pIdx').1
  let sIdx := (sides pIdx').2
  have hev := hsepMat _ (List.mem_flatMap.mpr ⟨pIdx, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨own, by cases own <;> simp,
      List.mem_flatMap.mpr ⟨sIdx, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨τ tp.i, by cases τ tp.i <;> simp,
          List.mem_map.mpr ⟨τ tp.j, by cases τ tp.j <;> simp, rfl⟩⟩⟩⟩⟩)
  rw [imp4_eval] at hev
  have ho1 : x (sideOwnerVar N pIdx) = if own then 1 else -1 := by
    have h1' := vfBVal_spec x hbool (sideOwnerVar N pIdx) (sideOwnerVar_lt N pIdx)
    rwa [← hsides_own pIdx] at h1'
  have hs1 : x (sideIdxVar N pIdx sIdx) = 1 := by
    have hv := vfBVal_spec x hbool (sideIdxVar N pIdx sIdx) (sideIdxVar_lt N pIdx sIdx)
    have hb := hsides_idx pIdx sIdx; rw [decide_eq_true rfl] at hb
    rwa [hb] at hv
  have hti1 : x (tauVar N tp.i) = if τ tp.i then 1 else -1 := by
    rw [hτ]; exact vfBVal_spec x hbool (tauVar N tp.i) (tauVar_lt N tp.i)
  have htj1 : x (tauVar N tp.j) = if τ tp.j then 1 else -1 := by
    rw [hτ]; exact vfBVal_spec x hbool (tauVar N tp.j) (tauVar_lt N tp.j)
  have hbody := (vfBigAnd_eval _ _).mp (hev ho1 hs1 hti1 htj1) _ (List.mem_map.mpr ⟨q, List.mem_finRange _, rfl⟩)
  have htp_get := withRefl_triPairs_get N τ pIdx
  have hΔi_eq : condReflectTri N tp.i tp.ti (τ tp.i) =
      ((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').i).triangles.get
        ((N.withRefl τ).triPairs.get pIdx').ti := by
    rw [condReflectTri_eq_withRefl]
    exact withRefl_tri_get_congr N τ htp_get.1.symm htp_get.2.2.1.symm
  have hΔj_eq : condReflectTri N tp.j tp.tj (τ tp.j) =
      ((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').j).triangles.get
        ((N.withRefl τ).triPairs.get pIdx').tj := by
    rw [condReflectTri_eq_withRefl]
    exact withRefl_tri_get_congr N τ htp_get.2.1.symm htp_get.2.2.2.symm
  have hget := refinedIntRows_get_sep N τ T.toContactTree T.toContactTree.stdZ sides st pIdx q
  dsimp only at hget hbody
  have hsep_pair : ∀ k m,
      vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k ∧
      vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m := by
    intro k m
    have hrw_a : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
        ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
    have hrw_b : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
        ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
    have hrv : r.1 = (⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
        unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩ : Fin (refinedNumRows N)).1 :=
      congrArg Fin.val hr_eq
    have hget_r : (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
        if !(sides pIdx').1 then
          intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
            (-GaussianInt.I * T.toContactTree.stdZ ((N.withRefl τ).triPairs.get pIdx').i *
              (((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').i).triangles.get
                ((N.withRefl τ).triPairs.get pIdx').ti).sideVec (sides pIdx').2)
            ((N.withRefl τ).triPairs.get pIdx').j
            ((((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').j).triangles.get
              ((N.withRefl τ).triPairs.get pIdx').tj).v q)
            ((N.withRefl τ).triPairs.get pIdx').i
            ((((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').i).triangles.get
              ((N.withRefl τ).triPairs.get pIdx').ti).v (sides pIdx').2) 0
        else
          intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
            (-GaussianInt.I * T.toContactTree.stdZ ((N.withRefl τ).triPairs.get pIdx').j *
              (((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').j).triangles.get
                ((N.withRefl τ).triPairs.get pIdx').tj).sideVec (sides pIdx').2)
            ((N.withRefl τ).triPairs.get pIdx').i
            ((((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').i).triangles.get
              ((N.withRefl τ).triPairs.get pIdx').ti).v q)
            ((N.withRefl τ).triPairs.get pIdx').j
            ((((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').j).triangles.get
              ((N.withRefl τ).triPairs.get pIdx').tj).v (sides pIdx').2) 0 :=
      (congrArg (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
        (Fin.ext hrv)).trans hget
    rw [hrw_a, hrw_b, hget_r]
    rcases Bool.dichotomy own with hown | hown
    · rw [hown] at hbody
      rw [show (sides pIdx').1 = false from hown]
      simp only [Bool.not_false, ↓reduceIte] at hbody ⊢
      have hev_lin := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ _ _ _ _ _ 0 x vSlot
        hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
      rw [← hr_eq] at hev_lin
      have hg_eq : -GaussianInt.I * (condReflectTri N tp.i tp.ti (τ tp.i)).sideVec sIdx *
            T.toContactTree.stdZ tp.i =
          -GaussianInt.I * T.toContactTree.stdZ ((N.withRefl τ).triPairs.get pIdx').i *
            (((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').i).triangles.get
              ((N.withRefl τ).triPairs.get pIdx').ti).sideVec (sides pIdx').2 := by
        rw [hΔi_eq]
        have htz : T.toContactTree.stdZ tp.i =
            T.toContactTree.stdZ ((N.withRefl τ).triPairs.get pIdx').i :=
          congrArg T.toContactTree.stdZ htp_get.1.symm
        rw [htz]
        apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im, sIdx] <;> ring
      rw [hev_lin.1 k, hev_lin.2 m]
      change (intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
        (-GaussianInt.I * (condReflectTri N tp.i tp.ti (τ tp.i)).sideVec sIdx *
          T.toContactTree.stdZ tp.i)
        tp.j ((condReflectTri N tp.j tp.tj (τ tp.j)).v q)
        tp.i ((condReflectTri N tp.i tp.ti (τ tp.i)).v sIdx) 0).a ⟨k.1, k.2⟩ = _ ∧
        (intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
        (-GaussianInt.I * (condReflectTri N tp.i tp.ti (τ tp.i)).sideVec sIdx *
          T.toContactTree.stdZ tp.i)
        tp.j ((condReflectTri N tp.j tp.tj (τ tp.j)).v q)
        tp.i ((condReflectTri N tp.i tp.ti (τ tp.i)).v sIdx) 0).bNum ⟨m.1, m.2⟩ = _
      rw [hg_eq, hΔi_eq, hΔj_eq, ← htp_get.1, ← htp_get.2.1]
      exact ⟨rfl, rfl⟩
    · rw [hown] at hbody
      rw [show (sides pIdx').1 = true from hown]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      have hev_lin := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ _ _ _ _ _ 0 x vSlot
        hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
      rw [← hr_eq] at hev_lin
      have hg_eq : -GaussianInt.I * (condReflectTri N tp.j tp.tj (τ tp.j)).sideVec sIdx *
            T.toContactTree.stdZ tp.j =
          -GaussianInt.I * T.toContactTree.stdZ ((N.withRefl τ).triPairs.get pIdx').j *
            (((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').j).triangles.get
              ((N.withRefl τ).triPairs.get pIdx').tj).sideVec (sides pIdx').2 := by
        rw [hΔj_eq]
        have htz : T.toContactTree.stdZ tp.j =
            T.toContactTree.stdZ ((N.withRefl τ).triPairs.get pIdx').j :=
          congrArg T.toContactTree.stdZ htp_get.2.1.symm
        rw [htz]
        apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im, sIdx] <;> ring
      rw [hev_lin.1 k, hev_lin.2 m]
      change (intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
        (-GaussianInt.I * (condReflectTri N tp.j tp.tj (τ tp.j)).sideVec sIdx *
          T.toContactTree.stdZ tp.j)
        tp.i ((condReflectTri N tp.i tp.ti (τ tp.i)).v q)
        tp.j ((condReflectTri N tp.j tp.tj (τ tp.j)).v sIdx) 0).a ⟨k.1, k.2⟩ = _ ∧
        (intDiffDotRow (N.withRefl τ) T.toContactTree.stdZ
        (-GaussianInt.I * (condReflectTri N tp.j tp.tj (τ tp.j)).sideVec sIdx *
          T.toContactTree.stdZ tp.j)
        tp.i ((condReflectTri N tp.i tp.ti (τ tp.i)).v q)
        tp.j ((condReflectTri N tp.j tp.tj (τ tp.j)).v sIdx) 0).bNum ⟨m.1, m.2⟩ = _
      rw [hg_eq, hΔi_eq, hΔj_eq, ← htp_get.1, ← htp_get.2.1]
      exact ⟨rfl, rfl⟩
  exact ⟨fun k => (hsep_pair k ⟨0, N.hn⟩).1, fun m => (hsep_pair ⟨0, by have := N.hn; omega⟩ m).2⟩

private lemma matrixRowsFs_sign_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hτ : τ = fun i => vfBVal x (tauVar N i))
    (hst_match : ∀ tag α β s, vfBVal x (signVar N tag α β s) =
      decide (s =
        (match tag with
         | ⟨0, _⟩ => st.sx α β
         | ⟨1, _⟩ => st.sy α β
         | ⟨2, _⟩ => st.sPerp α β
         | ⟨3, _⟩ => st.sParA α β
         | ⟨4, _⟩ => st.sParB α β).toFin3))
    (hzRe_eq : ∀ j : Fin N.n, vfSlotVal N x (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzIm_eq : ∀ j : Fin N.n, vfSlotVal N x (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hzProdRe_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdReSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzProdIm_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdImSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hsignMat : ∀ φ ∈ (List.finRange N.numEdges).flatMap (fun α =>
      (List.finRange N.numEdges).flatMap fun β =>
        let iα := ownerPiece N α
        let iβ := ownerPiece N β
        [false, true].flatMap fun bα =>
          [false, true].flatMap fun bβ =>
            let eα := condReflectEdge N α bα
            let eβ := condReflectEdge N β bβ
            (List.finRange 5).flatMap fun tag =>
              (List.finRange 3).flatMap fun sFin =>
                (List.finRange 2).map fun q =>
                  let r : Fin (refinedNumRows N) :=
                    ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
                      unfold refinedNumRows
                      have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
                        calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges :=
                              Nat.add_lt_add_left β.2 _
                          _ = (α.1 + 1) * N.numEdges := by ring
                          _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
                      have h2 : 2 * tag.1 + q.1 < 10 := by omega
                      nlinarith⟩
                  let s := fin3ToSign3 sFin
                  let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
                    match tag with
                    | ⟨4, _⟩ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.b, -1)
                      | .neg  => (iβ, eβ.b, iα, eα.a, -1)
                    | _ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
                      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
                  let body : QFFormula (varCount N) :=
                    match tag with
                    | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
                    | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
                    | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
                    | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
                  imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body), φ.eval x)
    (r : Fin (refinedNumRows N)) (h3 : ¬ r.1 < polytopeNumRows N) :
    let vSlot := vfSlotVal N x
    (∀ k : Fin (2 * N.n - 1),
      vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k) ∧
    (∀ m : Fin N.n,
      vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m) := by
  intro vSlot
  have hSlot_eval : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  let srem := r.1 - polytopeNumRows N
  have hsrem_lt : srem < 10 * N.numEdges ^ 2 := by
    have hr2 := r.2
    unfold refinedNumRows polytopeNumRows at hr2
    unfold polytopeNumRows at h3
    dsimp only [srem]; unfold polytopeNumRows; omega
  let pairIdx := srem / 10
  let innerIdx := srem % 10
  let α : Fin N.numEdges := ⟨pairIdx / N.numEdges, by
    have : pairIdx < N.numEdges * N.numEdges := by
      dsimp only [pairIdx]; rw [pow_two] at hsrem_lt; omega
    exact Nat.div_lt_of_lt_mul this⟩
  let β : Fin N.numEdges := ⟨pairIdx % N.numEdges, Nat.mod_lt _ N.numEdges_pos⟩
  let tag : Fin 5 := ⟨innerIdx / 2, by omega⟩
  let q : Fin 2 := ⟨innerIdx % 2, Nat.mod_lt _ (by decide)⟩
  have hbd_r : ∀ t0 q0 : ℕ, t0 < 5 → q0 < 2 →
      polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * t0 + q0) < refinedNumRows N := by
    intro t0 q0 ht0 hq0
    unfold refinedNumRows
    have h1' : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
      calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
        _ = (α.1 + 1) * N.numEdges := by ring
        _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
    nlinarith
  have hr_eq : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1),
      hbd_r tag.1 q.1 tag.2 q.2⟩ := by
    ext; dsimp only [α, β, tag, q, pairIdx, innerIdx, srem]
    have hdiv := Nat.div_add_mod pairIdx N.numEdges
    rw [Nat.mul_comm] at hdiv
    have hdiv2 := Nat.div_add_mod innerIdx 2
    have hdiv3 := Nat.div_add_mod srem 10
    rw [Nat.mul_comm 10 (srem / 10)] at hdiv3
    dsimp only [pairIdx, innerIdx, srem] at hdiv hdiv2 hdiv3
    unfold polytopeNumRows at h3 hdiv hdiv2 hdiv3 ⊢
    omega
  let s := match tag with
    | ⟨0, _⟩ => st.sx α β
    | ⟨1, _⟩ => st.sy α β
    | ⟨2, _⟩ => st.sPerp α β
    | ⟨3, _⟩ => st.sParA α β
    | ⟨4, _⟩ => st.sParB α β
  let iα := ownerPiece N α
  let iβ := ownerPiece N β
  have hev := hsignMat _ (List.mem_flatMap.mpr ⟨α, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨β, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨τ iα, by cases τ iα <;> simp,
        List.mem_flatMap.mpr ⟨τ iβ, by cases τ iβ <;> simp,
          List.mem_flatMap.mpr ⟨tag, List.mem_finRange _,
            List.mem_flatMap.mpr ⟨s.toFin3, List.mem_finRange _,
              List.mem_map.mpr ⟨q, List.mem_finRange _, rfl⟩⟩⟩⟩⟩⟩⟩)
  rw [imp3_eval] at hev
  have hti1 : x (tauVar N iα) = if τ iα then 1 else -1 := by
    rw [hτ]; exact vfBVal_spec x hbool (tauVar N iα) (tauVar_lt N iα)
  have hti2 : x (tauVar N iβ) = if τ iβ then 1 else -1 := by
    rw [hτ]; exact vfBVal_spec x hbool (tauVar N iβ) (tauVar_lt N iβ)
  have hs1 : x (signVar N tag α β s.toFin3) = 1 := by
    have hv := vfBVal_spec x hbool (signVar N tag α β s.toFin3) (signVar_lt N tag α β s.toFin3)
    have hb := hst_match tag α β s.toFin3
    rw [decide_eq_true rfl] at hb
    rwa [hb] at hv
  have hbody := hev hti1 hti2 hs1
  have heα_eq : condReflectEdge N α (τ iα) = edgeAt N τ α := condReflectEdge_eq_edgeAt N τ α
  have heβ_eq : condReflectEdge N β (τ iβ) = edgeAt N τ β := condReflectEdge_eq_edgeAt N τ β
  have hget := refinedIntRows_get_sign N τ T.toContactTree T.toContactTree.stdZ sides st α β tag q
  dsimp only at hget
  have hrv : r.1 = (⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1),
      hbd_r tag.1 q.1 tag.2 q.2⟩ : Fin (refinedNumRows N)).1 := congrArg Fin.val hr_eq
  have hget_r : (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
        ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩ =
      let N_τ := N.withRefl τ
      let iα : Fin N_τ.n := ownerPiece N α
      let iβ : Fin N_τ.n := ownerPiece N β
      let eα := edgeAt N τ α
      let eβ := edgeAt N τ β
      let hβ := T.toContactTree.stdZ iβ * eβ.vec
      if tag.1 = 0 then
        (intSignPairRows N_τ T.toContactTree.stdZ 1 iα eα.a iβ eβ.a (st.sx α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 1 then
        (intSignPairRows N_τ T.toContactTree.stdZ GaussianInt.I iα eα.a iβ eβ.a (st.sy α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 2 then
        (intSignPairRows N_τ T.toContactTree.stdZ (-GaussianInt.I * hβ) iα eα.a iβ eβ.a (st.sPerp α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else if tag.1 = 3 then
        (intSignPairRows N_τ T.toContactTree.stdZ hβ iα eα.a iβ eβ.a (st.sParA α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2)
      else
        (intSignPairRows N_τ T.toContactTree.stdZ hβ iα eα.a iβ eβ.b (st.sParB α β))[q.1]'(by
          rw [intSignPairRows_length]; exact q.2) :=
    (congrArg (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
      (Fin.ext hrv)).trans hget
  have htag_val : tag.1 = 0 ∨ tag.1 = 1 ∨ tag.1 = 2 ∨ tag.1 = 3 ∨ tag.1 = 4 := by omega
  have hq_val : q.1 = 0 ∨ q.1 = 1 := by omega
  have hsign_pair : ∀ k m,
      vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k ∧
      vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m := by
    intro k m
    have hrw_a : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
        ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
    have hrw_b : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
        ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
          ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
    rw [hrw_a, hrw_b, hget_r]
    rcases htag_val with htv | htv | htv | htv | htv
    · have htag_fin : tag = 0 := Fin.ext htv
      dsimp only [s] at hbody
      simp only [htag_fin, fin3ToSign3_toFin3, Fin.val_zero, ↓reduceIte] at hbody ⊢
      cases hs_val : st.sx α β <;> rw [hs_val] at hbody <;>
        (rcases hq_val with hqv | hqv
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 0 + 0),
               hbd_r 0 0 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, ↓reduceIte, intSignPairRows, List.getElem_cons_zero] at hbody ⊢
           have hdc := (diffDotRowConstsEq_eval N τ T.toContactTree.stdZ _ 1 _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq).mp hbody
           rw [← hr_eq'] at hdc
           rw [hdc.1 k, hdc.2 m, heα_eq, heβ_eq]; simp
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 0 + 1),
               hbd_r 0 1 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, one_ne_zero, ↓reduceIte, intSignPairRows, List.getElem_cons_succ,
             List.getElem_cons_zero] at hbody ⊢
           have hdc := (diffDotRowConstsEq_eval N τ T.toContactTree.stdZ _ 1 _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq).mp hbody
           rw [← hr_eq'] at hdc
           rw [hdc.1 k, hdc.2 m, heα_eq, heβ_eq]; simp)
    · have htag_fin : tag = 1 := Fin.ext htv
      dsimp only [s] at hbody
      simp only [htag_fin, fin3ToSign3_toFin3, Fin.val_one, one_ne_zero, ↓reduceIte] at hbody ⊢
      cases hs_val : st.sy α β <;> rw [hs_val] at hbody <;>
        (rcases hq_val with hqv | hqv
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 1 + 0),
               hbd_r 1 0 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, ↓reduceIte, intSignPairRows, List.getElem_cons_zero] at hbody ⊢
           have hdc := (diffDotRowConstsEq_eval N τ T.toContactTree.stdZ _ GaussianInt.I _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq).mp hbody
           rw [← hr_eq'] at hdc
           rw [hdc.1 k, hdc.2 m, heα_eq, heβ_eq]; simp
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 1 + 1),
               hbd_r 1 1 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, one_ne_zero, ↓reduceIte, intSignPairRows, List.getElem_cons_succ,
             List.getElem_cons_zero] at hbody ⊢
           have hdc := (diffDotRowConstsEq_eval N τ T.toContactTree.stdZ _ GaussianInt.I _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq).mp hbody
           rw [← hr_eq'] at hdc
           rw [hdc.1 k, hdc.2 m, heα_eq, heβ_eq]; simp)
    · have htag_fin : tag = 2 := Fin.ext htv
      dsimp only [s] at hbody
      simp only [htag_fin, fin3ToSign3_toFin3, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        ↓reduceIte] at hbody ⊢
      have hg_comm : -GaussianInt.I * (edgeAt N τ β).vec * T.toContactTree.stdZ iβ =
          -GaussianInt.I * (T.toContactTree.stdZ iβ * (edgeAt N τ β).vec) := by
        apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
      cases hs_val : st.sPerp α β <;> rw [hs_val] at hbody <;>
        (rcases hq_val with hqv | hqv
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 2 + 0),
               hbd_r 2 0 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, ↓reduceIte, intSignPairRows, List.getElem_cons_zero] at hbody ⊢
           have hdl := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
           rw [← hr_eq'] at hdl
           rw [hdl.1 k, hdl.2 m, heα_eq, heβ_eq, hg_comm]; exact ⟨rfl, rfl⟩
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 2 + 1),
               hbd_r 2 1 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, one_ne_zero, ↓reduceIte, intSignPairRows, List.getElem_cons_succ,
             List.getElem_cons_zero] at hbody ⊢
           have hdl := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
           rw [← hr_eq'] at hdl
           rw [hdl.1 k, hdl.2 m, heα_eq, heβ_eq, hg_comm]; exact ⟨rfl, rfl⟩)
    · have htag_fin : tag = 3 := Fin.ext htv
      have h3val : ((3 : Fin 5) : ℕ) = 3 := rfl
      dsimp only [s] at hbody
      simp only [htag_fin, h3val, fin3ToSign3_toFin3, Nat.reduceEqDiff, ↓reduceIte] at hbody ⊢
      have hg_comm : (edgeAt N τ β).vec * T.toContactTree.stdZ iβ =
          T.toContactTree.stdZ iβ * (edgeAt N τ β).vec := by
        apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
      cases hs_val : st.sParA α β <;> rw [hs_val] at hbody <;>
        (rcases hq_val with hqv | hqv
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 3 + 0),
               hbd_r 3 0 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, ↓reduceIte, intSignPairRows, List.getElem_cons_zero] at hbody ⊢
           have hdl := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
           rw [← hr_eq'] at hdl
           rw [hdl.1 k, hdl.2 m, heα_eq, heβ_eq, hg_comm]; exact ⟨rfl, rfl⟩
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 3 + 1),
               hbd_r 3 1 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, one_ne_zero, ↓reduceIte, intSignPairRows, List.getElem_cons_succ,
             List.getElem_cons_zero] at hbody ⊢
           have hdl := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
           rw [← hr_eq'] at hdl
           rw [hdl.1 k, hdl.2 m, heα_eq, heβ_eq, hg_comm]; exact ⟨rfl, rfl⟩)
    · have htag_fin : tag = 4 := Fin.ext htv
      have h4val : ((4 : Fin 5) : ℕ) = 4 := rfl
      dsimp only [s] at hbody
      simp only [htag_fin, h4val, fin3ToSign3_toFin3, Nat.reduceEqDiff, ↓reduceIte] at hbody ⊢
      have hg_comm : (edgeAt N τ β).vec * T.toContactTree.stdZ iβ =
          T.toContactTree.stdZ iβ * (edgeAt N τ β).vec := by
        apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
      cases hs_val : st.sParB α β <;> rw [hs_val] at hbody <;>
        (rcases hq_val with hqv | hqv
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 4 + 0),
               hbd_r 4 0 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, ↓reduceIte, intSignPairRows, List.getElem_cons_zero] at hbody ⊢
           have hdl := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
           rw [← hr_eq'] at hdl
           rw [hdl.1 k, hdl.2 m, heα_eq, heβ_eq, hg_comm]; exact ⟨rfl, rfl⟩
         · have hr_eq' : r = ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * 4 + 1),
               hbd_r 4 1 (by decide) (by decide)⟩ :=
             Fin.ext ((congrArg Fin.val hr_eq).trans (by dsimp only; rw [htv, hqv]))
           simp only [hqv, one_ne_zero, ↓reduceIte, intSignPairRows, List.getElem_cons_succ,
             List.getElem_cons_zero] at hbody ⊢
           have hdl := (diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x vSlot
             hSlot_eval hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq).mp hbody
           rw [← hr_eq'] at hdl
           rw [hdl.1 k, hdl.2 m, heα_eq, heβ_eq, hg_comm]; exact ⟨rfl, rfl⟩)
  exact ⟨fun k => (hsign_pair k ⟨0, N.hn⟩).1, fun m => (hsign_pair ⟨0, by have := N.hn; omega⟩ m).2⟩

private lemma matrixRowsFs_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hτ : τ = fun i => vfBVal x (tauVar N i))
    (pEFn cEFn : Fin N.n → Fin N.numEdges)
    (hpE_eq : ∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j))
    (hcE_eq : ∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j))
    (hp_own_eq : ∀ j : Fin N.n, ownerPiece N (pEFn j) = ⟨(T.parent ⟨j.1, j.2⟩).1, (T.parent ⟨j.1, j.2⟩).2⟩)
    (hpEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = pEFn j)
    (hcEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N j
        ⟨(T.childEdge ⟨j.1, j.2⟩).1, by rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩ = cEFn j)
    (hsides_own : ∀ pIdx : Fin N.triPairs.length,
      (sides ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩).1 = vfBVal x (sideOwnerVar N pIdx))
    (hsides_idx : ∀ (pIdx : Fin N.triPairs.length) (s : Fin 3),
      vfBVal x (sideIdxVar N pIdx s) =
        decide (s = (sides ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩).2))
    (hst_match : ∀ tag α β s, vfBVal x (signVar N tag α β s) =
      decide (s =
        (match tag with
         | ⟨0, _⟩ => st.sx α β
         | ⟨1, _⟩ => st.sy α β
         | ⟨2, _⟩ => st.sPerp α β
         | ⟨3, _⟩ => st.sParA α β
         | ⟨4, _⟩ => st.sParB α β).toFin3))
    (hzRe_eq : ∀ j : Fin N.n, vfSlotVal N x (zReSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzIm_eq : ∀ j : Fin N.n, vfSlotVal N x (zImSlot N j) = (T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hzProdRe_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdReSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).re)
    (hzProdIm_eq : ∀ i j : Fin N.n,
      vfSlotVal N x (zProdImSlot N i j) =
        ((T.toContactTree.stdZ ⟨i.1, i.2⟩).conj * T.toContactTree.stdZ ⟨j.1, j.2⟩).im)
    (hmatF : ∀ φ ∈ matrixRowsFs N, φ.eval x) :
    let vSlot := vfSlotVal N x
    ∀ r : Fin (refinedNumRows N),
      (∀ k : Fin (2 * N.n - 1),
        vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k) ∧
      (∀ m : Fin N.n,
        vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m) := by
  intro vSlot r
  have hSlot_eval : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  unfold matrixRowsFs at hmatF
  obtain ⟨hmatF, hsignMat⟩ := List.forall_mem_append.mp hmatF
  obtain ⟨hmatF, hhighMat⟩ := List.forall_mem_append.mp hmatF
  obtain ⟨hmatF, hlowMat⟩ := List.forall_mem_append.mp hmatF
  obtain ⟨hconMat, hsepMat⟩ := List.forall_mem_append.mp hmatF
  by_cases h1 : r.1 < 4 * (N.n - 1)
  · exact matrixRowsFs_contact_sound N τ T sides st x hbool hτ pEFn cEFn hpE_eq hcE_eq
      hp_own_eq hpEFn_global hcEFn_global hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq hconMat r h1
  · by_cases h2 : r.1 < 4 * (N.n - 1) + 3 * N.triPairs.length
    · exact matrixRowsFs_sep_sound N τ T sides st x hbool hτ hsides_own hsides_idx
        hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq hsepMat r h1 h2
    · by_cases h3 : r.1 < polytopeNumRows N
      · unfold polytopeNumRows at h3
        have hlow_or_high : r.1 = 4 * (N.n - 1) + 3 * N.triPairs.length ∨
            r.1 = 4 * (N.n - 1) + 3 * N.triPairs.length + 1 := by omega
        rcases hlow_or_high with hlow | hhigh
        · have hr_eq : r = ⟨4 * (N.n - 1) + 3 * N.triPairs.length, by
              unfold refinedNumRows polytopeNumRows; omega⟩ := Fin.ext hlow
          refine ⟨fun k => ?_, fun m => ?_⟩
          · have hev := hlowMat _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩)))
            rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot_eval _ (aSlot_lt N _ k)) vSlot (by simp)] at hev
            simp only [List.map_nil, List.sum_nil, zero_add] at hev
            have hrw_a : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
                ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
                  ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
            rw [hrw_a, hr_eq, refinedIntRows_get_marginLow]
            simp only [intMarginLowRow, marginLowRow, NormalizedConnInstance.withRefl_n]
            rw [hev]; split_ifs with ha hb <;> first | rfl | omega
          · have hev := hlowMat _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩)))
            rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot_eval _ (bSlot_lt N _ m)) vSlot (by simp)] at hev
            simp only [List.map_nil, List.sum_nil, zero_add] at hev
            have hrw_b : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
                ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
                  ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
            rw [hrw_b, hr_eq, refinedIntRows_get_marginLow]
            simpa [intMarginLowRow] using hev
        · have hr_eq : r = ⟨4 * (N.n - 1) + 3 * N.triPairs.length + 1, by
              unfold refinedNumRows polytopeNumRows; omega⟩ := Fin.ext hhigh
          refine ⟨fun k => ?_, fun m => ?_⟩
          · have hev := hhighMat _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩)))
            rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot_eval _ (aSlot_lt N _ k)) vSlot (by simp)] at hev
            simp only [List.map_nil, List.sum_nil, zero_add] at hev
            have hrw_a : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
                ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
                  ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
            rw [hrw_a, hr_eq, refinedIntRows_get_marginHigh]
            simp only [intMarginHighRow, marginHighRow, NormalizedConnInstance.withRefl_n]
            rw [hev]; split_ifs with ha hb <;> first | rfl | omega
          · have hev := hhighMat _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩)))
            have hrw_b : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
                ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
                  ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
            rw [hrw_b, hr_eq, refinedIntRows_get_marginHigh]
            have hzNs : vSlot (zProdReSlot N ⟨0, N.hn⟩ ⟨0, N.hn⟩) =
                ((T.toContactTree.stdZ ⟨0, (N.withRefl τ).hn⟩).normSq : ℤ) := by
              rw [show vSlot (zProdReSlot N ⟨0, N.hn⟩ ⟨0, N.hn⟩) =
                  ((T.toContactTree.stdZ ⟨0, N.hn⟩).conj * T.toContactTree.stdZ ⟨0, N.hn⟩).re from
                  hzProdRe_eq ⟨0, N.hn⟩ ⟨0, N.hn⟩]
              simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im, GaussianInt.normSq]
              ring
            by_cases hm0 : m = ⟨0, N.hn⟩
            · subst hm0
              rw [if_pos rfl] at hev
              rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot_eval _ (bSlot_lt N _ _)) vSlot
                (fun q hq => by
                  simp only [List.mem_singleton] at hq
                  rw [hq]; exact hSlot_eval _ (zProdReSlot_lt N _ _))] at hev
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                neg_one_mul, hzNs] at hev
              simpa [intMarginHighRow, hr_eq] using hev
            · have hm0' : (⟨m.1, m.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
                fun h => hm0 (Fin.ext (congrArg Fin.val h))
              rw [if_neg hm0] at hev
              rw [slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot_eval _ (bSlot_lt N _ m)) vSlot
                (fun _ hq => by cases hq)] at hev
              simp only [List.map_nil, List.sum_nil, add_zero] at hev
              rw [hr_eq]
              simp only [intMarginHighRow, if_neg hm0']
              exact hev
      · exact matrixRowsFs_sign_sound N τ T sides st x hbool hτ hst_match
          hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq hsignMat r h3

private lemma certLinearFs_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hselI_eq : ∀ k r, vfBVal x (selectIVar N k r) = decide (r = I k))
    (ha_eq : ∀ r k, vfSlotVal N x (aSlot N r k) =
      refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k)
    (hb_eq : ∀ r m, vfSlotVal N x (bSlot N r m) =
      refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m)
    (hotherNs_eq : ∀ m : Fin N.n, vfSlotVal N x (otherNsSlot N m) = (otherNormSq N τ T m : ℤ))
    (hcertF : ∀ φ ∈ certLinearFs N, φ.eval x) :
    let vSlot := vfSlotVal N x
    let Δ : ℤ := vSlot (deltaSlot N)
    let C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ :=
      Matrix.of fun k l => vSlot (cSlot N k l)
    1 ≤ Δ ∧ Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1) ∧
    (∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) ∧
    C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1 ∧
    (∀ k m, vSlot (xSlot N k m) = refinedXNumerator N τ T sides st I C k m) ∧
    (∀ r m, vSlot (wSlot N r m) =
      (∑ k : Fin (2 * N.n - 1),
          refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k *
            refinedXNumerator N τ T sides st I C k m) -
        Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m *
          (otherNormSq N τ T m : ℤ)) := by
  intro vSlot Δ C
  have ha_eq' : ∀ r k, vSlot (aSlot N r k) =
      refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k := ha_eq
  have hb_eq' : ∀ r m, vSlot (bSlot N r m) =
      refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m := hb_eq
  have hotherNs_eq' : ∀ m : Fin N.n, vSlot (otherNsSlot N m) = (otherNormSq N τ T m : ℤ) :=
    hotherNs_eq
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  unfold certLinearFs at hcertF
  obtain ⟨hcertF, hwF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨hcertF, hdbF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨hcertF, hxF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨hcertF, hcbF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨hcertF, hcAiF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨hcertF, hcBndF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨hcertF, hdelF⟩ := List.forall_mem_append.mp hcertF
  obtain ⟨haiF, hbiF⟩ := List.forall_mem_append.mp hcertF
  have hΔ_bnd : 1 ≤ Δ ∧ Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1) := by
    have hev := hdelF _ (List.mem_singleton.mpr rfl)
    exact (intBounds_eval (one_le_variantIntWidth N) _ _ _ x Δ (hSlot _ (deltaSlot_lt N))).mp hev
  have hC_bnd : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1) := by
    intro k l
    have hev := hcBndF _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _, List.mem_map.mpr ⟨l, List.mem_finRange _, rfl⟩⟩)
    have hb := (intBounds_eval (one_le_variantIntWidth N) _ _ _ x (C k l) (hSlot _ (cSlot_lt N k l))).mp hev
    exact abs_le.mpr hb
  have hai_eq : ∀ k l : Fin (2 * N.n - 1),
      vSlot (aiSlot N k l) = refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I k) l := by
    intro k l
    have hev := haiF _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨l, List.mem_finRange _, List.mem_map.mpr ⟨I k, List.mem_finRange _, rfl⟩⟩⟩)
    rw [imp1_eval] at hev
    have h1 : x (selectIVar N k (I k)) = 1 := by
      have hv := vfBVal_spec x hbool (selectIVar N k (I k)) (selectIVar_lt N k (I k))
      have hb := hselI_eq k (I k); rw [decide_eq_true rfl] at hb
      rwa [hb] at hv
    have hlin := (slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (aiSlot_lt N k l)) vSlot
      (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hSlot _ (aSlot_lt N (I k) l))).mp (hev h1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] at hlin
    rw [hlin, ha_eq' (I k) l]
  have hbi_eq : ∀ k : Fin (2 * N.n - 1), ∀ m : Fin N.n,
      vSlot (biSlot N k m) = refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st (I k) m := by
    intro k m
    have hev := hbiF _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨m, List.mem_finRange _, List.mem_map.mpr ⟨I k, List.mem_finRange _, rfl⟩⟩⟩)
    rw [imp1_eval] at hev
    have h1 : x (selectIVar N k (I k)) = 1 := by
      have hv := vfBVal_spec x hbool (selectIVar N k (I k)) (selectIVar_lt N k (I k))
      have hb := hselI_eq k (I k); rw [decide_eq_true rfl] at hb
      rwa [hb] at hv
    have hlin := (slotLinEq_eval (one_le_variantIntWidth N) _ _ _ x _ (hSlot _ (biSlot_lt N k m)) vSlot
      (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hSlot _ (bSlot_lt N (I k) m))).mp (hev h1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] at hlin
    rw [hlin, hb_eq' (I k) m]
  have hmul : C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    simp_rw [refinedRows_a_eq N τ T.toContactTree T.toContactTree.stdZ
      (T.toContactTree.stdZ_ne_zero _) sides st]
    have hev := hcAiF _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _, List.mem_map.mpr ⟨l, List.mem_finRange _, rfl⟩⟩)
    by_cases hkl : k = l
    · rw [if_pos hkl] at hev ⊢
      have hm := (intSumMulEq_eval (one_le_variantIntWidth N) _ true _ x vSlot
        (fun p hp => by
          rw [List.mem_map] at hp; rcases hp with ⟨s, _, rfl⟩
          exact ⟨hSlot _ (cSlot_lt N k s), hSlot _ (aiSlot_lt N s l)⟩)
        (hSlot _ (deltaSlot_lt N))).mp hev
      simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def, ↓reduceIte, one_mul] at hm
      rw [show Δ = vSlot (deltaSlot N) from rfl, ← hm, mul_one]
      apply Finset.sum_congr rfl
      intro s _; rw [hai_eq s l]; rfl
    · rw [if_neg hkl] at hev ⊢
      simp only [QFFormula.eval, QFAtom.eval] at hev
      rw [polySum_eval] at hev
      have hsum : (((((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l)).map
          fun p => polyMul (twoIntPoly (one_le_variantIntWidth N) p.1)
            (twoIntPoly (one_le_variantIntWidth N) p.2)).map fun q => q.eval x).sum) =
          4 * ((∑ s : Fin (2 * N.n - 1), C k s *
            refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l : ℤ) : ℝ) := by
        rw [List.map_map, List.map_map]
        have hcongr : ((List.finRange (2 * N.n - 1)).map fun s =>
            (polyMul (twoIntPoly (one_le_variantIntWidth N) (cSlot N k s))
              (twoIntPoly (one_le_variantIntWidth N) (aiSlot N s l))).eval x) =
            (List.finRange (2 * N.n - 1)).map fun s =>
              4 * ((C k s * refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l : ℤ) : ℝ) := by
          apply List.map_congr_left
          intro s _
          rw [polyMul_eval, hSlot _ (cSlot_lt N k s), hSlot _ (aiSlot_lt N s l), hai_eq s l]
          push_cast; dsimp only [C, Matrix.of_apply]; ring
        change (((List.finRange (2 * N.n - 1)).map fun s =>
              (polyMul (twoIntPoly (one_le_variantIntWidth N) (cSlot N k s))
                (twoIntPoly (one_le_variantIntWidth N) (aiSlot N s l))).eval x).sum) = _
        rw [hcongr, ← Fin.sum_univ_def, ← Finset.mul_sum]
        push_cast; rfl
      rw [hsum] at hev
      have hr : ((∑ s : Fin (2 * N.n - 1), C k s *
          refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l : ℤ) : ℝ) = 0 := by linarith
      have hz : ∑ s : Fin (2 * N.n - 1), C k s *
          refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l = 0 := by exact_mod_cast hr
      simpa [mul_zero] using hz
  have hcb_eq : ∀ k : Fin (2 * N.n - 1), ∀ m : Fin N.n,
      vSlot (cbSlot N k m) =
        ∑ s : Fin (2 * N.n - 1), C k s * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st (I s) m := by
    intro k m
    have hev := hcbF _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _, List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩⟩)
    have hm := (intSumMulEq_eval (one_le_variantIntWidth N) _ true _ x vSlot
      (fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨s, _, rfl⟩
        exact ⟨hSlot _ (cSlot_lt N k s), hSlot _ (biSlot_lt N s m)⟩)
      (hSlot _ (cbSlot_lt N k m))).mp hev
    simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def, ↓reduceIte, one_mul] at hm
    rw [← hm]
    apply Finset.sum_congr rfl
    intro s _; rw [hbi_eq s m]; rfl
  have hxNum_eq : ∀ k : Fin (2 * N.n - 1), ∀ m : Fin N.n,
      vSlot (xSlot N k m) = refinedXNumerator N τ T sides st I C k m := by
    intro k m
    have hev := hxF _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _, List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩⟩)
    have hm := (intMulEq_eval (one_le_variantIntWidth N) _ _ _ x _ _ _
      (hSlot _ (cbSlot_lt N k m)) (hSlot _ (otherNsSlot_lt N m)) (hSlot _ (xSlot_lt N k m))).mp hev
    rw [← hm, hcb_eq k m, hotherNs_eq' m]
    rfl
  have hdb_eq : ∀ r : Fin (refinedNumRows N), ∀ m : Fin N.n,
      vSlot (dbSlot N r m) = Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m := by
    intro r m
    have hev := hdbF _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩⟩)
    have hm := (intMulEq_eval (one_le_variantIntWidth N) _ _ _ x _ _ _
      (hSlot _ (deltaSlot_lt N)) (hSlot _ (bSlot_lt N r m)) (hSlot _ (dbSlot_lt N r m))).mp hev
    rw [← hm, hb_eq' r m]
  have hw_eq : ∀ r : Fin (refinedNumRows N), ∀ m : Fin N.n,
      vSlot (wSlot N r m) =
        (∑ k : Fin (2 * N.n - 1),
            refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k *
              refinedXNumerator N τ T sides st I C k m) -
          Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m *
            (otherNormSq N τ T m : ℤ) := by
    intro r m
    have hev := hwF _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩⟩)
    have hm := (intSumMulSubProdEq_eval (one_le_variantIntWidth N) _ _ _ _ x vSlot
      (fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨k, _, rfl⟩
        exact ⟨hSlot _ (aSlot_lt N r k), hSlot _ (xSlot_lt N k m)⟩)
      (hSlot _ (dbSlot_lt N r m)) (hSlot _ (otherNsSlot_lt N m)) (hSlot _ (wSlot_lt N r m))).mp hev
    rw [← hm]
    simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    refine congrArg₂ (· - ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro k _; rw [ha_eq' r k, hxNum_eq k m]
    · rw [hdb_eq r m, hotherNs_eq' m]
  exact ⟨hΔ_bnd.1, hΔ_bnd.2, hC_bnd, hmul, hxNum_eq, hw_eq⟩

private lemma variantNormFormula_iff (allowRefl reqSimple : Bool)
    (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ) :
    (variantNormFormula allowRefl reqSimple N).eval x ↔
      (∀ φ ∈ boolSignFs N, φ.eval x) ∧
      (∀ φ ∈ reflFs allowRefl N, φ.eval x) ∧
      (∀ φ ∈ oneHotFs N, φ.eval x) ∧
      (∀ φ ∈ treeFs N, φ.eval x) ∧
      (∀ φ ∈ zFs N, φ.eval x) ∧
      (∀ φ ∈ matrixRowsFs N, φ.eval x) ∧
      (∀ φ ∈ certLinearFs N, φ.eval x) ∧
      (∀ φ ∈ yTreeFs N, φ.eval x) ∧
      (∀ φ ∈ ineqFs N, φ.eval x) ∧
      (∀ φ ∈ cycleFs reqSimple N, φ.eval x) := by
  dsimp only [variantNormFormula, QFFormula.eval]
  simp only [vfBigAnd_eval]

private lemma extract_tree_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hparOH : ∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (parentVar N j)), φ.eval x)
    (hdepOH : ∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (depthVar N j)), φ.eval x)
    (hpEdgeOH : ∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (pEdgeVar N j)), φ.eval x)
    (hcEdgeOH : ∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (cEdgeVar N j)), φ.eval x)
    (htreeF : ∀ φ ∈ treeFs N, φ.eval x) :
    ∃ (parFn depFn : Fin N.n → Fin N.n) (pEFn cEFn : Fin N.n → Fin N.numEdges)
      (T : BoundedContactTree (N.withRefl τ)),
      (∀ j p, vfBVal x (parentVar N j p) = decide (p = parFn j)) ∧
      (∀ j d, vfBVal x (depthVar N j d) = decide (d = depFn j)) ∧
      (∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j)) ∧
      (∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j)) ∧
      (T.parent = fun j => ⟨(parFn ⟨j.1, j.2⟩).1, (parFn ⟨j.1, j.2⟩).2⟩) ∧
      (T.depth = fun j => ⟨(depFn ⟨j.1, j.2⟩).1, (depFn ⟨j.1, j.2⟩).2⟩) ∧
      (∀ j : Fin N.n, j ≠ ⟨0, N.hn⟩ → (depFn (parFn j)).1 < (depFn j).1) ∧
      (∀ j : Fin N.n, ownerPiece N (pEFn j) = parFn j) ∧
      (∀ j : Fin N.n,
        globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
          ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
            rw [← N.withRefl_pieces_edges_length τ]
            exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = pEFn j) ∧
      (∀ j : Fin N.n,
        globalEdgeIdxC N j
          ⟨(T.childEdge ⟨j.1, j.2⟩).1, by
            rw [← N.withRefl_pieces_edges_length τ]
            exact (T.childEdge ⟨j.1, j.2⟩).2⟩ = cEFn j) := by
  have hpar_ch : ∀ j : Fin N.n, ∃ p₀ : Fin N.n, ∀ p, vfBVal x (parentVar N j p) = decide (p = p₀) :=
    fun j => vf_decodeOneHot (parentVar N j) (fun p => parentVar_lt N j p) x hbool
      (hparOH _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
  let parFn : Fin N.n → Fin N.n := fun j => Classical.choose (hpar_ch j)
  have hpar_eq : ∀ j p, vfBVal x (parentVar N j p) = decide (p = parFn j) :=
    fun j => Classical.choose_spec (hpar_ch j)
  have hdep_ch : ∀ j : Fin N.n, ∃ d₀ : Fin N.n, ∀ d, vfBVal x (depthVar N j d) = decide (d = d₀) :=
    fun j => vf_decodeOneHot (depthVar N j) (fun d => depthVar_lt N j d) x hbool
      (hdepOH _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
  let depFn : Fin N.n → Fin N.n := fun j => Classical.choose (hdep_ch j)
  have hdep_eq : ∀ j d, vfBVal x (depthVar N j d) = decide (d = depFn j) :=
    fun j => Classical.choose_spec (hdep_ch j)
  have hpE_ch : ∀ j : Fin N.n, ∃ α₀ : Fin N.numEdges, ∀ α, vfBVal x (pEdgeVar N j α) = decide (α = α₀) :=
    fun j => vf_decodeOneHot (pEdgeVar N j) (fun α => pEdgeVar_lt N j α) x hbool
      (hpEdgeOH _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
  let pEFn : Fin N.n → Fin N.numEdges := fun j => Classical.choose (hpE_ch j)
  have hpE_eq : ∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j) :=
    fun j => Classical.choose_spec (hpE_ch j)
  have hcE_ch : ∀ j : Fin N.n, ∃ α₀ : Fin N.numEdges, ∀ α, vfBVal x (cEdgeVar N j α) = decide (α = α₀) :=
    fun j => vf_decodeOneHot (cEdgeVar N j) (fun α => cEdgeVar_lt N j α) x hbool
      (hcEdgeOH _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
  let cEFn : Fin N.n → Fin N.numEdges := fun j => Classical.choose (hcE_ch j)
  have hcE_eq : ∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j) :=
    fun j => Classical.choose_spec (hcE_ch j)
  unfold treeFs at htreeF
  obtain ⟨htreeF, hcOwn⟩ := List.forall_mem_append.mp htreeF
  obtain ⟨htreeF, hpOwn⟩ := List.forall_mem_append.mp htreeF
  obtain ⟨hrootDep, hnonRootDep⟩ := List.forall_mem_append.mp htreeF
  have hdep_root : (depFn ⟨0, N.hn⟩).1 = 0 := by
    have hev := hrootDep _ (List.mem_singleton.mpr rfl)
    have hb := (vfBVal_varEqBool x hbool _ true (depthVar_lt N _ _)).mp hev
    rw [hdep_eq] at hb
    exact congrArg Fin.val (of_decide_eq_true hb).symm
  have hdep_lt : ∀ j : Fin N.n, j ≠ ⟨0, N.hn⟩ → (depFn (parFn j)).1 < (depFn j).1 := by
    intro j hj
    by_contra hnot
    have hev := hnonRootDep _ (List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _,
        by simp only [decide_eq_true_eq]; exact fun h => hj (Fin.ext h)⟩,
      List.mem_flatMap.mpr ⟨parFn j, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨depFn (parFn j), List.mem_finRange _,
          List.mem_map.mpr ⟨depFn j, List.mem_finRange _, rfl⟩⟩⟩⟩)
    rw [if_neg hnot, imp3_eval] at hev
    have h1 : x (parentVar N j (parFn j)) = 1 := by
      have hv := vfBVal_spec x hbool (parentVar N j (parFn j)) (parentVar_lt N j (parFn j))
      have hb := hpar_eq j (parFn j); rw [decide_eq_true rfl] at hb
      rwa [hb] at hv
    have h2 : x (depthVar N (parFn j) (depFn (parFn j))) = 1 := by
      have hv := vfBVal_spec x hbool (depthVar N (parFn j) (depFn (parFn j))) (depthVar_lt N _ _)
      have hb := hdep_eq (parFn j) (depFn (parFn j)); rw [decide_eq_true rfl] at hb
      rwa [hb] at hv
    have h3 : x (depthVar N j (depFn j)) = 1 := by
      have hv := vfBVal_spec x hbool (depthVar N j (depFn j)) (depthVar_lt N j (depFn j))
      have hb := hdep_eq j (depFn j); rw [decide_eq_true rfl] at hb
      rwa [hb] at hv
    exact Bool.false_ne_true (hev h1 h2 h3)
  have hp_own_eq : ∀ j : Fin N.n, ownerPiece N (pEFn j) = parFn j := by
    intro j
    have hev := hpOwn _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_map.mpr ⟨pEFn j, List.mem_finRange _, rfl⟩⟩)
    rw [imp1_eval] at hev
    have h1 : x (pEdgeVar N j (pEFn j)) = 1 := by
      have hv := vfBVal_spec x hbool (pEdgeVar N j (pEFn j)) (pEdgeVar_lt N j (pEFn j))
      have hb := hpE_eq j (pEFn j); rw [decide_eq_true rfl] at hb
      rwa [hb] at hv
    have hb := (vfBVal_varEqBool x hbool _ true (parentVar_lt N j _)).mp (hev h1)
    rw [hpar_eq] at hb
    exact of_decide_eq_true hb
  have hc_own_eq : ∀ j : Fin N.n, ownerPiece N (cEFn j) = j := by
    intro j
    by_contra hne
    have hev := hcOwn _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_map.mpr ⟨cEFn j, List.mem_finRange _, rfl⟩⟩)
    rw [if_neg hne] at hev
    have hb := (vfBVal_varEqBool x hbool _ false (cEdgeVar_lt N j (cEFn j))).mp hev
    rw [hcE_eq, decide_eq_true rfl] at hb
    cases hb
  let T : BoundedContactTree (N.withRefl τ) := {
    parent := fun j => ⟨(parFn ⟨j.1, j.2⟩).1, (parFn ⟨j.1, j.2⟩).2⟩
    depth := fun j => ⟨(depFn ⟨j.1, j.2⟩).1, (depFn ⟨j.1, j.2⟩).2⟩
    depth_root := hdep_root
    depth_parent_lt := fun j hj => hdep_lt ⟨j.1, j.2⟩ (fun h => hj (Fin.ext (congrArg Fin.val h)))
    parentEdge := fun j =>
      let αp := pEFn ⟨j.1, j.2⟩
      ⟨(localEdgeIdx N αp).1, by
        have hown := hp_own_eq ⟨j.1, j.2⟩
        have hlen : ((N.withRefl τ).pieces ⟨(parFn ⟨j.1, j.2⟩).1, (parFn ⟨j.1, j.2⟩).2⟩).edges.length =
            (N.pieces (ownerPiece N αp)).edges.length := by
          rw [N.withRefl_pieces_edges_length τ]
          rw [hown]
          rfl
        rw [hlen]
        exact (localEdgeIdx N αp).2⟩
    childEdge := fun j =>
      let αc := cEFn ⟨j.1, j.2⟩
      ⟨(localEdgeIdx N αc).1, by
        have hown := hc_own_eq ⟨j.1, j.2⟩
        have hlen1 : ((N.withRefl τ).pieces j).edges.length = (N.pieces ⟨j.1, j.2⟩).edges.length :=
          N.withRefl_pieces_edges_length τ j
        have hlen2 : (N.pieces (ownerPiece N αc)).edges.length = (N.pieces ⟨j.1, j.2⟩).edges.length := by
          rw [hown]
        rw [hlen1, ← hlen2]
        exact (localEdgeIdx N αc).2⟩
  }
  refine ⟨parFn, depFn, pEFn, cEFn, T, hpar_eq, hdep_eq, hpE_eq, hcE_eq, rfl, rfl,
    hdep_lt, hp_own_eq, ?_, ?_⟩
  · intro j
    have hown := hp_own_eq j
    have hglob := globalEdgeIdxC_owner_local N (pEFn j)
    exact (globalEdgeIdxC_congr N hown.symm rfl).trans hglob
  · intro j
    have hown := hc_own_eq j
    have hglob := globalEdgeIdxC_owner_local N (cEFn j)
    exact (globalEdgeIdxC_congr N hown.symm rfl).trans hglob

private lemma extract_cert_linear_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hτ : τ = fun i => vfBVal x (tauVar N i))
    (parFn depFn : Fin N.n → Fin N.n) (pEFn cEFn : Fin N.n → Fin N.numEdges)
    (hparT : T.parent = fun j => ⟨(parFn ⟨j.1, j.2⟩).1, (parFn ⟨j.1, j.2⟩).2⟩)
    (hdepT : T.depth = fun j => ⟨(depFn ⟨j.1, j.2⟩).1, (depFn ⟨j.1, j.2⟩).2⟩)
    (hdep_lt : ∀ j : Fin N.n, j ≠ ⟨0, N.hn⟩ → (depFn (parFn j)).1 < (depFn j).1)
    (hpE_eq : ∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j))
    (hcE_eq : ∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j))
    (hp_own_eq : ∀ j : Fin N.n, ownerPiece N (pEFn j) = parFn j)
    (hpEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]
          exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ = pEFn j)
    (hcEFn_global : ∀ j : Fin N.n,
      globalEdgeIdxC N j
        ⟨(T.childEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]
          exact (T.childEdge ⟨j.1, j.2⟩).2⟩ = cEFn j)
    (hsideOH : ∀ φ ∈ (List.finRange N.triPairs.length).map (fun pIdx => oneHot (sideIdxVar N pIdx)), φ.eval x)
    (hsignOH : ∀ φ ∈ (List.finRange 5).flatMap (fun tag => (List.finRange N.numEdges).flatMap
      (fun α => (List.finRange N.numEdges).map fun β => oneHot (signVar N tag α β))), φ.eval x)
    (hselIOH : ∀ φ ∈ (List.finRange (2 * N.n - 1)).map (fun k => oneHot (selectIVar N k)), φ.eval x)
    (hzF : ∀ φ ∈ zFs N, φ.eval x)
    (hmatF : ∀ φ ∈ matrixRowsFs N, φ.eval x)
    (hcertF : ∀ φ ∈ certLinearFs N, φ.eval x) :
    let vSlot := vfSlotVal N x
    let Δ : ℤ := vSlot (deltaSlot N)
    let C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ :=
      Matrix.of fun k l => vSlot (cSlot N k l)
    ∃ (sides : ChoiceOfSides (N.withRefl τ)) (st : SignTable N.numEdges)
      (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N)),
      (∀ tag α β s, vfBVal x (signVar N tag α β s) =
        decide (s =
          (match tag with
           | ⟨0, _⟩ => st.sx α β
           | ⟨1, _⟩ => st.sy α β
           | ⟨2, _⟩ => st.sPerp α β
           | ⟨3, _⟩ => st.sParA α β
           | ⟨4, _⟩ => st.sParB α β).toFin3)) ∧
      1 ≤ Δ ∧ Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1) ∧
      (∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) ∧
      C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1 ∧
      (∀ k m, vSlot (xSlot N k m) = refinedXNumerator N τ T sides st I C k m) ∧
      (∀ r m, vSlot (wSlot N r m) =
        (∑ k : Fin (2 * N.n - 1),
            refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k *
              refinedXNumerator N τ T sides st I C k m) -
          Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m *
            (otherNormSq N τ T m : ℤ)) := by
  have hside_ch : ∀ pIdx : Fin N.triPairs.length,
      ∃ s₀ : Fin 3, ∀ s, vfBVal x (sideIdxVar N pIdx s) = decide (s = s₀) := fun pIdx =>
    vf_decodeOneHot (sideIdxVar N pIdx) (fun s => sideIdxVar_lt N pIdx s) x hbool
      (hsideOH _ (List.mem_map.mpr ⟨pIdx, List.mem_finRange _, rfl⟩))
  let sideIdxFn : Fin N.triPairs.length → Fin 3 := fun pIdx => Classical.choose (hside_ch pIdx)
  have hside_eq : ∀ pIdx s, vfBVal x (sideIdxVar N pIdx s) = decide (s = sideIdxFn pIdx) :=
    fun pIdx => Classical.choose_spec (hside_ch pIdx)
  let sides : ChoiceOfSides (N.withRefl τ) := fun pIdx' =>
    let pIdx : Fin N.triPairs.length := ⟨pIdx'.1, by rw [← N.withRefl_triPairs_length τ]; exact pIdx'.2⟩
    (vfBVal x (sideOwnerVar N pIdx), sideIdxFn pIdx)
  have hsign_ch : ∀ (tag : Fin 5) (α β : Fin N.numEdges),
      ∃ s₀ : Fin 3, ∀ s, vfBVal x (signVar N tag α β s) = decide (s = s₀) := fun tag α β =>
    vf_decodeOneHot (signVar N tag α β) (fun s => signVar_lt N tag α β s) x hbool
      (hsignOH _ (List.mem_flatMap.mpr ⟨tag, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨α, List.mem_finRange _, List.mem_map.mpr ⟨β, List.mem_finRange _, rfl⟩⟩⟩))
  let signFn : Fin 5 → Fin N.numEdges → Fin N.numEdges → Fin 3 :=
    fun tag α β => Classical.choose (hsign_ch tag α β)
  have hsign_eq : ∀ tag α β s, vfBVal x (signVar N tag α β s) = decide (s = signFn tag α β) :=
    fun tag α β => Classical.choose_spec (hsign_ch tag α β)
  let st : SignTable N.numEdges := {
    sx := fun α β => fin3ToSign3 (signFn 0 α β)
    sy := fun α β => fin3ToSign3 (signFn 1 α β)
    sPerp := fun α β => fin3ToSign3 (signFn 2 α β)
    sParA := fun α β => fin3ToSign3 (signFn 3 α β)
    sParB := fun α β => fin3ToSign3 (signFn 4 α β)
  }
  have hst_match : ∀ tag α β s, vfBVal x (signVar N tag α β s) =
      decide (s =
        (match tag with
         | ⟨0, _⟩ => st.sx α β
         | ⟨1, _⟩ => st.sy α β
         | ⟨2, _⟩ => st.sPerp α β
         | ⟨3, _⟩ => st.sParA α β
         | ⟨4, _⟩ => st.sParB α β).toFin3) := by
    intro tag α β s
    rw [hsign_eq]
    fin_cases tag <;> simp [st, toFin3_fin3ToSign3]
  have hselI_ch : ∀ k : Fin (2 * N.n - 1),
      ∃ r₀ : Fin (refinedNumRows N), ∀ r, vfBVal x (selectIVar N k r) = decide (r = r₀) := fun k =>
    vf_decodeOneHot (selectIVar N k) (fun r => selectIVar_lt N k r) x hbool
      (hselIOH _ (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩))
  let I : Fin (2 * N.n - 1) → Fin (refinedNumRows N) := fun k => Classical.choose (hselI_ch k)
  have hselI_eq : ∀ k r, vfBVal x (selectIVar N k r) = decide (r = I k) :=
    fun k => Classical.choose_spec (hselI_ch k)
  obtain ⟨hzRe_eq, hzIm_eq, hzProdRe_eq, hzProdIm_eq, hotherNs_eq⟩ :=
    zFs_sound N τ T x hbool hτ parFn depFn pEFn cEFn hparT hdepT hdep_lt hpE_eq hcE_eq
      hp_own_eq hpEFn_global hcEFn_global hzF
  have hmat := matrixRowsFs_sound N τ T sides st x hbool hτ pEFn cEFn hpE_eq hcE_eq
    (fun j => (hp_own_eq j).trans (Fin.ext (congrArg Fin.val (congrFun hparT ⟨j.1, j.2⟩).symm)))
    hpEFn_global hcEFn_global
    (fun pIdx => rfl) (fun pIdx s => hside_eq pIdx s) hst_match
    hzRe_eq hzIm_eq hzProdRe_eq hzProdIm_eq hmatF
  obtain ⟨hΔ_ge1, hΔ_le, hC_bnd, hmul, hxNum_eq, hw_eq⟩ :=
    certLinearFs_sound N τ T sides st I x hbool hselI_eq
      (fun r => (hmat r).1) (fun r => (hmat r).2) hotherNs_eq hcertF
  exact ⟨sides, st, I, hst_match, hΔ_ge1, hΔ_le, hC_bnd, hmul, hxNum_eq, hw_eq⟩

private lemma vf_norm_stdZ_eq_kappa_edgeLenProd (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) :
    ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖ =
      (kappaC T.toContactTree ⟨m.1, m.2⟩ : ℝ) * edgeLenProd N τ T m := by
  rw [lemma_2_9_lengthsC T.toContactTree ⟨m.1, m.2⟩]
  congr 1
  unfold edgeLenProd
  refine Finset.prod_bij (fun e _ => ⟨e.1, by rw [← N.withRefl_numEdges τ]; exact e.2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ _ e₂ _ h
    exact Fin.ext (congrArg (fun x : Fin N.numEdges => x.1) h)
  · intro b _; exact ⟨⟨b.1, by rw [N.withRefl_numEdges τ]; exact b.2⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro e _
    split_ifs <;> [exact edgeVec_withRefl_len N τ e; rfl]

private lemma ineqFs_sound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hy_prod : ∀ m : Fin N.n,
      (∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖)
    (hxNum_eq : ∀ k m, vfSlotVal N x (xSlot N k m) = refinedXNumerator N τ T sides st I
      (Matrix.of fun k l => vfSlotVal N x (cSlot N k l)) k m)
    (hw_eq : ∀ r m, vfSlotVal N x (wSlot N r m) =
      (∑ k : Fin (2 * N.n - 1),
          refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k *
            refinedXNumerator N τ T sides st I (Matrix.of fun k l => vfSlotVal N x (cSlot N k l)) k m) -
        vfSlotVal N x (deltaSlot N) *
          refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m *
          (otherNormSq N τ T m : ℤ))
    (hineqF : ∀ φ ∈ ineqFs N, φ.eval x) :
    let vSlot := vfSlotVal N x
    let Δ : ℤ := vSlot (deltaSlot N)
    let C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ :=
      Matrix.of fun k l => vSlot (cSlot N k l)
    (∀ r : Fin (refinedNumRows N),
      0 ≤ ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m) ∧
    (0 < ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m) := by
  intro vSlot Δ C
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vSlot s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  unfold ineqFs at hineqF
  obtain ⟨hweakF, hstrictF⟩ := List.forall_mem_append.mp hineqF
  refine ⟨?_, ?_⟩
  · intro r
    have hev := hweakF _ (List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩)
    simp only [QFFormula.eval, QFAtom.eval] at hev
    rw [rowLenProdPoly_eval N (wSlot N r) x (fun m => vSlot (wSlot N r m))
      (fun m => hSlot _ (wSlot_lt N r m))] at hev
    have hsum_eq : (∑ m : Fin N.n, (vSlot (wSlot N r m) : ℝ) * ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m := by
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [vSlot]
      rw [hw_eq r m, hy_prod m, vf_norm_stdZ_eq_kappa_edgeLenProd N τ T m]
      unfold refinedWeakCoeff
      push_cast; ring
    rw [hsum_eq] at hev
    linarith
  · have hev := hstrictF _ (List.mem_singleton.mpr rfl)
    simp only [QFFormula.eval, QFAtom.eval] at hev
    rw [rowLenProdPoly_eval N (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩) x
      (fun m => vSlot (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩ m))
      (fun m => hSlot _ (xSlot_lt N _ m))] at hev
    have hsum_eq : (∑ m : Fin N.n, (vSlot (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩ m) : ℝ) *
          ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m := by
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [vSlot]
      rw [hxNum_eq ⟨2 * N.n - 2, by have := N.hn; omega⟩ m, hy_prod m,
        vf_norm_stdZ_eq_kappa_edgeLenProd N τ T m]
      unfold refinedStrictCoeff
      push_cast; ring
    rw [hsum_eq] at hev
    rcases hev with ⟨hge, hne⟩
    have hpos2 : 0 < 2 * ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m :=
      lt_of_le_of_ne hge (Ne.symm hne)
    linarith

private lemma unpack_oneHotFs (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ)
    (honeHotF : ∀ φ ∈ oneHotFs N, φ.eval x) :
    (∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (parentVar N j)), φ.eval x) ∧
    (∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (depthVar N j)), φ.eval x) ∧
    (∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (pEdgeVar N j)), φ.eval x) ∧
    (∀ φ ∈ (List.finRange N.n).map (fun j => oneHot (cEdgeVar N j)), φ.eval x) ∧
    (∀ φ ∈ (List.finRange N.triPairs.length).map (fun pIdx => oneHot (sideIdxVar N pIdx)), φ.eval x) ∧
    (∀ φ ∈ (List.finRange 5).flatMap (fun tag => (List.finRange N.numEdges).flatMap
      (fun α => (List.finRange N.numEdges).map fun β => oneHot (signVar N tag α β))), φ.eval x) ∧
    (∀ φ ∈ (List.finRange (2 * N.n - 1)).map (fun k => oneHot (selectIVar N k)), φ.eval x) ∧
    (∀ φ ∈ [oneHot (cycLenVar N)], φ.eval x) ∧
    (∀ φ ∈ (List.finRange N.numEdges).map (fun k => oneHot (cycVar N k)), φ.eval x) := by
  unfold oneHotFs at honeHotF
  obtain ⟨honeHotF, hcycOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨honeHotF, hcycLenOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨honeHotF, hselIOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨honeHotF, hsignOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨honeHotF, hsideOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨honeHotF, hcEdgeOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨honeHotF, hpEdgeOH⟩ := List.forall_mem_append.mp honeHotF
  obtain ⟨hparOH, hdepOH⟩ := List.forall_mem_append.mp honeHotF
  exact ⟨hparOH, hdepOH, hpEdgeOH, hcEdgeOH, hsideOH, hsignOH, hselIOH, hcycLenOH, hcycOH⟩

private lemma variantNormToPLLETR_sound_aux (allowRefl reqSimple : Bool)
    (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (τ : Fin N.n → Bool) (hτ : τ = fun i => vfBVal x (tauVar N i))
    (hreflF : ∀ φ ∈ reflFs allowRefl N, φ.eval x)
    (honeHotF : ∀ φ ∈ oneHotFs N, φ.eval x)
    (htreeF : ∀ φ ∈ treeFs N, φ.eval x)
    (hzF : ∀ φ ∈ zFs N, φ.eval x)
    (hmatF : ∀ φ ∈ matrixRowsFs N, φ.eval x)
    (hcertF : ∀ φ ∈ certLinearFs N, φ.eval x)
    (hyTreeF : ∀ φ ∈ yTreeFs N, φ.eval x)
    (hineqF : ∀ φ ∈ ineqFs N, φ.eval x)
    (hcycleF : ∀ φ ∈ cycleFs reqSimple N, φ.eval x) :
    NormVariantCert allowRefl reqSimple N := by
  obtain ⟨hparOH, hdepOH, hpEdgeOH, hcEdgeOH, hsideOH, hsignOH, hselIOH, hcycLenOH, hcycOH⟩ :=
    unpack_oneHotFs N x honeHotF
  have hrefl_cond : allowRefl = false → ∀ i, τ i = false := by
    intro hallow i
    unfold reflFs at hreflF
    rw [if_neg (by simp [hallow])] at hreflF
    have hev := hreflF _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
    rw [hτ]
    exact (vfBVal_varEqBool x hbool _ false (tauVar_lt N i)).mp hev
  obtain ⟨parFn, depFn, pEFn, cEFn, T, hpar_eq, hdep_eq, hpE_eq, hcE_eq,
      hparT, hdepT, hdep_lt, hp_own_eq, hpEFn_global, hcEFn_global⟩ :=
    extract_tree_sound N τ x hbool hparOH hdepOH hpEdgeOH hcEdgeOH htreeF
  obtain ⟨sides, st, I, hst_match, hΔ_ge1, hΔ_le, hC_bnd, hmul, hxNum_eq, hw_eq⟩ :=
    extract_cert_linear_sound N τ T x hbool hτ parFn depFn pEFn cEFn hparT hdepT
      hdep_lt hpE_eq hcE_eq hp_own_eq hpEFn_global hcEFn_global
      hsideOH hsignOH hselIOH hzF hmatF hcertF
  have hy_prod : ∀ m : Fin N.n,
      (∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖ := fun m =>
    (yProd_eq_norm_stdZ N τ T x hbool hyTreeF
      (fun m' d => by rw [hdep_eq m' d, hdepT]; rfl)
      (fun m' p => by rw [hpar_eq m' p, hparT]; rfl)
      (fun m' αp => by rw [hpE_eq m' αp, hpEFn_global m'])
      (fun m' αc => by rw [hcE_eq m' αc, hcEFn_global m'])
      (T.depth ⟨m.1, m.2⟩).1 m le_rfl).2
  obtain ⟨hweak, hstrict⟩ :=
    ineqFs_sound N τ T sides st I x hbool hy_prod hxNum_eq hw_eq hineqF
  have hcyc_cond : reqSimple = true → ∃ (L : ℕ) (cyc : Fin N.numEdges → Fin N.numEdges),
      validExposedCycle N st L cyc = true := by
    intro hrs
    rw [hrs] at hcycleF
    exact cycleFs_eval_iff N st x hbool hst_match
      (hcycLenOH _ (List.mem_singleton.mpr rfl))
      (fun k => hcycOH _ (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩)) hcycleF
  dsimp only [NormVariantCert]
  refine ⟨τ, T, sides, st, I, vfSlotVal N x (deltaSlot N),
    Matrix.of (fun k l => vfSlotVal N x (cSlot N k l)),
    hrefl_cond, ?_, ?_, ?_, ?_, ?_, ?_, hcyc_cond⟩
  · exact hΔ_ge1
  · exact hΔ_le
  · exact hC_bnd
  · exact hmul
  · exact hweak
  · exact hstrict

private lemma boolSignFs_mem_eval (N : NormalizedConnInstance) (x : Fin (varCount N) → ℝ)
    (hboolF : ∀ φ ∈ boolSignFs N, φ.eval x) :
    ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1 := by
  intro v hv
  have hm := hboolF _ (by unfold boolSignFs; exact List.mem_map.mpr ⟨⟨v.1, hv⟩, List.mem_finRange _, rfl⟩)
  simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one, Int.cast_neg, one_mul] at hm
  have hv_eq : (⟨v.1, lt_of_lt_of_le hv (boolVarCount_le_varCount N)⟩ : Fin (varCount N)) = v :=
    Fin.ext rfl
  rw [hv_eq] at hm
  exact sq_eq_one_iff.mp (by linarith)

lemma variantNormToPLLETR_sound (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) :
    PLLETR.Accepted (variantNormToPLLETR allowRefl reqSimple N) →
      NormVariantCert allowRefl reqSimple N := by
  intro hacc
  dsimp only [PLLETR.Accepted, variantNormToPLLETR] at hacc
  cases hacc with
  | intro x hx =>
    have hf := (variantNormFormula_iff allowRefl reqSimple N x).mp hx.2
    exact variantNormToPLLETR_sound_aux allowRefl reqSimple N x
      (boolSignFs_mem_eval N x hf.1) (fun i => vfBVal x (tauVar N i)) rfl
      hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
      hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2

/-! ### Section 5C: Completeness (`NormVariantCert → PLLETR.Accepted`) -/

private def lookupPrefix {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) :
    (m : ℕ) → m ≤ K → ℕ → ℝ
  | 0, _, _ => 1
  | m + 1, hm, v =>
    let b : Fin K := ⟨m, hm⟩
    let off := ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum
    if _ : off ≤ v then
      if hlt : v - off < sz b then valFn b ⟨v - off, hlt⟩ else 1
    else lookupPrefix sz valFn m (by omega) v

private lemma lookupPrefix_mkVar {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ K) (b : Fin K) (_ : b.1 < m) (idx : Fin (sz b)),
      lookupPrefix sz valFn m hm (blockOffset sz b + idx.1) = valFn b idx
  | 0, _, _, hb, _ => by omega
  | m + 1, hm, b, hb, idx => by
    unfold lookupPrefix
    dsimp only
    by_cases hlt : b.1 < m
    · have hbd := blockOffset_add_sz_le_prefix sz m (by omega) b hlt
      have hnot : ¬ (((List.finRange m).map fun i =>
          sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum ≤ blockOffset sz b + idx.1) := by
        have := idx.2; omega
      rw [dif_neg hnot]
      exact lookupPrefix_mkVar sz valFn m (by omega) b hlt idx
    · have hbm : b.1 = m := by omega
      have hbeq : b = ⟨m, hm⟩ := Fin.ext hbm
      subst hbeq
      have hoff : ((List.finRange m).map fun i =>
          sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum = blockOffset sz ⟨m, hm⟩ := rfl
      rw [hoff]
      have hge : blockOffset sz ⟨m, hm⟩ ≤ blockOffset sz ⟨m, hm⟩ + idx.1 := Nat.le_add_right _ _
      rw [dif_pos hge]
      have hsub : blockOffset sz ⟨m, hm⟩ + idx.1 - blockOffset sz ⟨m, hm⟩ = idx.1 :=
        Nat.add_sub_cancel_left _ _
      rw [dif_pos (by rw [hsub]; exact idx.2)]
      congr 1
      exact Fin.ext hsub

private lemma lookupPrefix_range {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ K) (v : ℕ),
      v < ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).sum →
      ∃ (b : Fin K) (idx : Fin (sz b)), b.1 < m ∧ lookupPrefix sz valFn m hm v = valFn b idx
  | 0, _, v, hv => by simp at hv
  | m + 1, hm, v, hv => by
    have hsplit : ((List.finRange (m + 1)).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
        ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩) ++
          [sz ⟨m, hm⟩] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_map, List.length_finRange] at hi1
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi])]; simp
        · have hieq : i = m := by omega
          subst hieq; rw [List.getElem_append_right (by simp)]; simp
    rw [hsplit, List.sum_append, List.sum_singleton] at hv
    unfold lookupPrefix
    dsimp only
    by_cases hge : ((List.finRange m).map fun i =>
        sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum ≤ v
    · rw [dif_pos hge]
      have hlt : v - ((List.finRange m).map fun i =>
          sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum < sz ⟨m, hm⟩ := by omega
      rw [dif_pos hlt]
      exact ⟨⟨m, hm⟩, ⟨_, hlt⟩, Nat.lt_succ_self m, rfl⟩
    · rw [dif_neg hge]
      have hv' : v < ((List.finRange m).map fun i =>
          sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩).sum := by omega
      rcases lookupPrefix_range sz valFn m (by omega) v hv' with ⟨b, idx, hb, heq⟩
      exact ⟨b, idx, Nat.lt_succ_of_lt hb, heq⟩

private def flatAssign {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) : Fin (totalVars sz) → ℝ :=
  fun v => lookupPrefix sz valFn K le_rfl v.1

private lemma flatAssign_mkVar {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) (b : Fin K) (idx : Fin (sz b)) :
    flatAssign sz valFn (mkVar sz b idx) = valFn b idx :=
  lookupPrefix_mkVar sz valFn K le_rfl b b.2 idx

private lemma flatAssign_range {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) (v : Fin (totalVars sz)) :
    ∃ (b : Fin K) (idx : Fin (sz b)), flatAssign sz valFn v = valFn b idx := by
  have hv : v.1 < ((List.finRange K).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩).sum := by
    have h2 := v.2
    simp only [totalVars, Fin.eta] at h2 ⊢
    exact h2
  rcases lookupPrefix_range sz valFn K le_rfl v.1 hv with ⟨b, idx, _, heq⟩
  exact ⟨b, idx, heq⟩

private lemma prefixSum_mono {K : ℕ} (sz : Fin K → ℕ) :
    ∀ {m n : ℕ} (hm : m ≤ K) (hn : n ≤ K), m ≤ n →
      ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).sum ≤
      ((List.finRange n).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩).sum := by
  intro m n hm hn hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hsp : ((List.finRange (k + 1)).map fun i =>
        sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩) =
        ((List.finRange k).map fun i =>
          sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩) ++ [sz ⟨k, hn⟩] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_map, List.length_finRange] at hi1
        by_cases hi : i < k
        · rw [List.getElem_append_left (by simp [hi])]; simp
        · have hieq : i = k := by omega
          subst hieq; rw [List.getElem_append_right (by simp)]; simp
    rw [hsp, List.sum_append]
    exact le_trans (ih (Nat.le_of_succ_le hn)) (Nat.le_add_right _ _)

private lemma lookupPrefix_lt_eq {K : ℕ} (sz : Fin K → ℕ)
    (valFn : (b : Fin K) → Fin (sz b) → ℝ) :
    ∀ (m n : ℕ) (hm : m ≤ K) (hn : n ≤ K) (_ : m ≤ n) (v : ℕ),
      v < ((List.finRange m).map fun i => sz ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).sum →
      lookupPrefix sz valFn n hn v = lookupPrefix sz valFn m hm v := by
  intro m n hm hn hmn v hv
  induction n generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hle : m = n + 1
    · subst hle; rfl
    · have hmn' : m ≤ n := by omega
      have hle_sum := prefixSum_mono sz hm (Nat.le_of_succ_le hn) hmn'
      have hv_n : v < ((List.finRange n).map fun i =>
          sz ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩).sum := lt_of_lt_of_le hv hle_sum
      conv_lhs => unfold lookupPrefix; rw [dif_neg (by omega)]
      exact ih m hm (Nat.le_of_succ_le hn) hmn' hv

private lemma flatAssign_lt_boolVarCount (N : NormalizedConnInstance)
    (valFn : (b : Fin numVarBlocks) → Fin (varBlockSizes N b) → ℝ)
    (v : Fin (varCount N)) (hv : v.1 < boolVarCount N) :
    ∃ (b : Fin numVarBlocks) (idx : Fin (varBlockSizes N b)),
      b.1 < 33 ∧ flatAssign (varBlockSizes N) valFn v = valFn b idx := by
  have hv' : v.1 < ((List.finRange 33).map fun i =>
      varBlockSizes N ⟨i.1, Nat.lt_of_lt_of_le i.2 (by decide)⟩).sum := hv
  have heq := lookupPrefix_lt_eq (varBlockSizes N) valFn 33 numVarBlocks (by decide) le_rfl
    (by decide) v.1 hv'
  rcases lookupPrefix_range (varBlockSizes N) valFn 33 (by decide) v.1 hv' with
    ⟨b, idx, hb, hval⟩
  exact ⟨b, idx, hb, heq.trans hval⟩

private def finUnpair {a b : ℕ} (hb : 0 < b) (idx : Fin (a * b)) : Fin a × Fin b :=
  (⟨idx.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (mul_comm a b))⟩,
   ⟨idx.1 % b, Nat.mod_lt _ hb⟩)

private lemma finUnpair_finPair {a b : ℕ} (hb : 0 < b) (i : Fin a) (j : Fin b) :
    finUnpair hb (finPair i j) = (i, j) := by
  apply Prod.ext <;> apply Fin.ext
  · change (i.1 * b + j.1) / b = i.1
    rw [mul_comm i.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, add_zero]
  · change (i.1 * b + j.1) % b = j.1
    rw [mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

private noncomputable def yWitnessAux (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) : ℕ → Fin N.n → Fin (2 * (N.n - 1)) → ℝ
  | 0, _, _ => 1
  | d + 1, m, t =>
    if _ : m = ⟨0, N.hn⟩ then 1
    else
      let dm := (T.depth ⟨m.1, m.2⟩).1
      if t.1 < 2 * dm then
        let k := dm - 1
        if t.1 < 2 * k then
          yWitnessAux N τ T d ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩ t
        else if t.1 = 2 * k then
          let αp := globalEdgeIdxC N (T.parent ⟨m.1, m.2⟩)
            ⟨(T.parentEdge ⟨m.1, m.2⟩).1, by
              rw [← N.withRefl_pieces_edges_length τ]
              exact (T.parentEdge ⟨m.1, m.2⟩).2⟩
          (N.edgeVec αp).len
        else
          let αc := globalEdgeIdxC N m
            ⟨(T.childEdge ⟨m.1, m.2⟩).1, by
              rw [← N.withRefl_pieces_edges_length τ]
              exact (T.childEdge ⟨m.1, m.2⟩).2⟩
          (N.edgeVec αc).len
      else 1

private noncomputable def yWitness (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) (t : Fin (2 * (N.n - 1))) : ℝ :=
  yWitnessAux N τ T N.n m t

private lemma yWitnessAux_indep (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) :
    ∀ (d₁ d₂ : ℕ) (m : Fin N.n) (t : Fin (2 * (N.n - 1))),
      (T.depth ⟨m.1, m.2⟩).1 ≤ d₁ → (T.depth ⟨m.1, m.2⟩).1 ≤ d₂ →
      yWitnessAux N τ T d₁ m t = yWitnessAux N τ T d₂ m t
  | 0, d₂, m, t, h1, _ => by
    by_cases hm0 : m = ⟨0, N.hn⟩
    · subst hm0; cases d₂ <;> simp [yWitnessAux]
    · have hlt := T.depth_parent_lt ⟨m.1, m.2⟩ (fun h => hm0 (Fin.ext (congrArg Fin.val h)))
      omega
  | d₁ + 1, 0, m, t, _, h2 => by
    by_cases hm0 : m = ⟨0, N.hn⟩
    · subst hm0; simp [yWitnessAux]
    · have hlt := T.depth_parent_lt ⟨m.1, m.2⟩ (fun h => hm0 (Fin.ext (congrArg Fin.val h)))
      omega
  | d₁ + 1, d₂ + 1, m, t, h1, h2 => by
    unfold yWitnessAux
    by_cases hm0 : m = ⟨0, N.hn⟩
    · simp [hm0]
    · simp only [dif_neg hm0]
      split_ifs with hlen hlt
      · have hm0' : (⟨m.1, m.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
          fun h => hm0 (Fin.ext (congrArg Fin.val h))
        have hp := T.depth_parent_lt ⟨m.1, m.2⟩ hm0'
        have hp_eq : (T.depth ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩).1 =
            (T.depth (T.parent ⟨m.1, m.2⟩)).1 := congrArg Fin.val (congrArg T.depth (Fin.ext rfl))
        have hd1 : (T.depth ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩).1 ≤ d₁ := by
          rw [hp_eq]; omega
        have hd2 : (T.depth ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩).1 ≤ d₂ := by
          rw [hp_eq]; omega
        exact yWitnessAux_indep N τ T d₁ d₂ ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩ t
          hd1 hd2
      · rfl
      · rfl
      · rfl

private lemma yWitness_root (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (t : Fin (2 * (N.n - 1))) :
    yWitness N τ T ⟨0, N.hn⟩ t = 1 := by
  have hn1 : N.n = (N.n - 1) + 1 := by have := N.hn; omega
  unfold yWitness
  rw [yWitnessAux_indep N τ T N.n 1 ⟨0, N.hn⟩ t (by rw [T.depth_root]; omega)
    (by rw [T.depth_root]; omega)]
  simp [yWitnessAux]

private lemma yWitness_step (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) (hm0 : m ≠ ⟨0, N.hn⟩)
    (t : Fin (2 * (N.n - 1))) :
    let dm := (T.depth ⟨m.1, m.2⟩).1
    let k := dm - 1
    let p : Fin N.n := ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩
    let αp := globalEdgeIdxC N (T.parent ⟨m.1, m.2⟩)
      ⟨(T.parentEdge ⟨m.1, m.2⟩).1, by
        rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨m.1, m.2⟩).2⟩
    let αc := globalEdgeIdxC N m
      ⟨(T.childEdge ⟨m.1, m.2⟩).1, by
        rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨m.1, m.2⟩).2⟩
    (t.1 < 2 * k → yWitness N τ T m t = yWitness N τ T p t) ∧
    (t.1 = 2 * k → yWitness N τ T m t = (N.edgeVec αp).len) ∧
    (t.1 = 2 * k + 1 → yWitness N τ T m t = (N.edgeVec αc).len) ∧
    (2 * k + 2 ≤ t.1 → yWitness N τ T m t = 1) := by
  have hm0' : (⟨m.1, m.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
    fun h => hm0 (Fin.ext (congrArg Fin.val h))
  have hlt := T.depth_parent_lt ⟨m.1, m.2⟩ hm0'
  have hdn : (T.depth ⟨m.1, m.2⟩).1 < N.n :=
    lt_of_lt_of_eq (T.depth ⟨m.1, m.2⟩).2 (N.withRefl_n τ)
  have hn1 : 1 ≤ N.n := N.hn
  have heq : yWitness N τ T m t = yWitnessAux N τ T ((N.n - 1) + 1) m t := by
    unfold yWitness
    exact yWitnessAux_indep N τ T N.n ((N.n - 1) + 1) m t (by omega) (by omega)
  have hp_val : (T.depth ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩).1 =
      (T.depth (T.parent ⟨m.1, m.2⟩)).1 := congrArg Fin.val (congrArg T.depth (Fin.ext rfl))
  have hp_eq : yWitnessAux N τ T (N.n - 1) ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩ t =
      yWitness N τ T ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩ t := by
    unfold yWitness
    exact yWitnessAux_indep N τ T (N.n - 1) N.n _ t (by rw [hp_val]; omega) (by rw [hp_val]; omega)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ht
    rw [heq]; dsimp only [yWitnessAux]; rw [dif_neg hm0, if_pos (by omega), if_pos ht, hp_eq]
  · intro ht
    rw [heq]; dsimp only [yWitnessAux]; rw [dif_neg hm0, if_pos (by omega), if_neg (by omega), if_pos ht]
  · intro ht
    rw [heq]; dsimp only [yWitnessAux]
    rw [dif_neg hm0, if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  · intro ht
    rw [heq]; dsimp only [yWitnessAux]; rw [dif_neg hm0, if_neg (by omega)]

private lemma yWitness_inDomain (allowRefl reqSimple : Bool) (N : NormalizedConnInstance)
    (τ : Fin N.n → Bool) (T : BoundedContactTree (N.withRefl τ))
    (m : Fin N.n) (t : Fin (2 * (N.n - 1))) :
    (variantNormToPLLETR allowRefl reqSimple N).inDomain (yWitness N τ T m t) := by
  have hin0 : (variantNormToPLLETR allowRefl reqSimple N).inDomain (1 : ℝ) := by
    refine ⟨⟨0, by dsimp [variantNormToPLLETR]; omega⟩, true, ?_⟩
    simp [variantNormToPLLETR, IntVec2.len]
  have hinEdge : ∀ α : Fin N.numEdges,
      (variantNormToPLLETR allowRefl reqSimple N).inDomain (N.edgeVec α).len := by
    intro α
    refine ⟨⟨α.1 + 1, by dsimp [variantNormToPLLETR]; omega⟩, true, ?_⟩
    simp [variantNormToPLLETR]
  by_cases hm0 : m = ⟨0, N.hn⟩
  · subst hm0; rw [yWitness_root]; exact hin0
  · have hs := yWitness_step N τ T m hm0 t
    dsimp only at hs
    have hd_cases : ∀ (d : ℕ) (m' : Fin N.n), (T.depth ⟨m'.1, m'.2⟩).1 ≤ d →
        (variantNormToPLLETR allowRefl reqSimple N).inDomain (yWitness N τ T m' t) := by
      intro d
      induction d with
      | zero =>
        intro m' hm'
        have hm0' : m' = ⟨0, N.hn⟩ := by
          by_contra hne
          have := T.depth_parent_lt ⟨m'.1, m'.2⟩ (fun h => hne (Fin.ext (congrArg Fin.val h)))
          omega
        subst hm0'; rw [yWitness_root]; exact hin0
      | succ d ih =>
        intro m' hm'
        by_cases hm0' : m' = ⟨0, N.hn⟩
        · subst hm0'; rw [yWitness_root]; exact hin0
        · have hs' := yWitness_step N τ T m' hm0' t
          dsimp only at hs'
          set k' := (T.depth ⟨m'.1, m'.2⟩).1 - 1
          by_cases h1 : t.1 < 2 * k'
          · rw [hs'.1 h1]
            have hlt' := T.depth_parent_lt ⟨m'.1, m'.2⟩ (fun h => hm0' (Fin.ext (congrArg Fin.val h)))
            exact ih _ (by change (T.depth (T.parent ⟨m'.1, m'.2⟩)).1 ≤ d; omega)
          · by_cases h2 : t.1 = 2 * k'
            · rw [hs'.2.1 h2]; exact hinEdge _
            · by_cases h3 : t.1 = 2 * k' + 1
              · rw [hs'.2.2.1 h3]; exact hinEdge _
              · rw [hs'.2.2.2 (by omega)]; exact hin0
    exact hd_cases N.n m (le_of_lt (lt_of_lt_of_eq (T.depth ⟨m.1, m.2⟩).2 (N.withRefl_n τ)))

private lemma bool_inDomain (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) (b : Bool) :
    (variantNormToPLLETR allowRefl reqSimple N).inDomain (if b then (1 : ℝ) else -1) := by
  refine ⟨⟨0, by dsimp [variantNormToPLLETR]; omega⟩, b, ?_⟩
  simp [variantNormToPLLETR, IntVec2.len]

private lemma gaussianInt_conj_abs_le {x : GaussianInt} {B : ℕ}
    (hx : x.re.natAbs ≤ B ∧ x.im.natAbs ≤ B) :
    x.conj.re.natAbs ≤ B ∧ x.conj.im.natAbs ≤ B := by
  simpa [GaussianInt.conj, Int.natAbs_neg] using hx

private lemma gaussianInt_mul_abs_le' (x y : GaussianInt) {Bx By : ℕ}
    (hx : x.re.natAbs ≤ Bx ∧ x.im.natAbs ≤ Bx)
    (hy : y.re.natAbs ≤ By ∧ y.im.natAbs ≤ By) :
    (x * y).re.natAbs ≤ 2 * Bx * By ∧ (x * y).im.natAbs ≤ 2 * Bx * By := by
  have hre : (x * y).re.natAbs ≤ Bx * By + Bx * By := by
    calc (x.re * y.re - x.im * y.im).natAbs
        ≤ (x.re * y.re).natAbs + (x.im * y.im).natAbs := Int.natAbs_sub_le _ _
      _ = x.re.natAbs * y.re.natAbs + x.im.natAbs * y.im.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ Bx * By + Bx * By :=
          Nat.add_le_add (Nat.mul_le_mul hx.1 hy.1) (Nat.mul_le_mul hx.2 hy.2)
  have him : (x * y).im.natAbs ≤ Bx * By + Bx * By := by
    calc (x.re * y.im + x.im * y.re).natAbs
        ≤ (x.re * y.im).natAbs + (x.im * y.re).natAbs := Int.natAbs_add_le _ _
      _ = x.re.natAbs * y.im.natAbs + x.im.natAbs * y.re.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ Bx * By + Bx * By :=
          Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  have h2mul : Bx * By + Bx * By = 2 * Bx * By := by ring
  exact ⟨le_trans hre (le_of_eq h2mul), le_trans him (le_of_eq h2mul)⟩

private lemma intDiffDotRow_bNum_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz : ∀ i, (z i).re.natAbs ≤ (4 * geomBound N ^ 2) ^ N.n ∧
      (z i).im.natAbs ≤ (4 * geomBound N ^ 2) ^ N.n)
    (g : GaussianInt)
    (hg : g.re.natAbs ≤ 2 * (4 * geomBound N ^ 2) ^ N.n * geomBound N ∧
      g.im.natAbs ≤ 2 * (4 * geomBound N ^ 2) ^ N.n * geomBound N)
    (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
    (hp₁ : p₁.re.natAbs ≤ vertBound N ∧ p₁.im.natAbs ≤ vertBound N)
    (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt)
    (hp₂ : p₂.re.natAbs ≤ vertBound N ∧ p₂.im.natAbs ≤ vertBound N)
    (cζ : ℤ) (m : Fin (N.withRefl τ).n) :
    ((intDiffDotRow (N.withRefl τ) z g i₁ p₁ i₂ p₂ cζ).bNum m).natAbs ≤
      16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N := by
  set Zb := (4 * geomBound N ^ 2) ^ N.n
  set G := geomBound N
  set V := vertBound N
  have hterm : ∀ (i : Fin (N.withRefl τ).n) (p : GaussianInt),
      p.re.natAbs ≤ V → p.im.natAbs ≤ V →
      (g.conj * z i * p).re.natAbs ≤ 8 * Zb ^ 2 * G * V := by
    intro i p hp1 hp2
    have h1 := gaussianInt_mul_abs_le' g.conj (z i) (gaussianInt_conj_abs_le hg) (hz i)
    have h2 := gaussianInt_mul_abs_le' (g.conj * z i) p h1 ⟨hp1, hp2⟩
    have heq : 2 * (2 * (2 * Zb * G) * Zb) * V = 8 * Zb ^ 2 * G * V := by ring
    exact le_trans h2.1 (le_of_eq heq)
  have ht2 : (if m = i₂ then (g.conj * z i₂ * p₂).re else 0).natAbs ≤ 8 * Zb ^ 2 * G * V := by
    split_ifs
    · exact hterm i₂ p₂ hp₂.1 hp₂.2
    · exact Nat.zero_le _
  have ht1 : (if m = i₁ then (g.conj * z i₁ * p₁).re else 0).natAbs ≤ 8 * Zb ^ 2 * G * V := by
    split_ifs
    · exact hterm i₁ p₁ hp₁.1 hp₁.2
    · exact Nat.zero_le _
  have hsub := Int.natAbs_sub_le
    (if m = i₂ then (g.conj * z i₂ * p₂).re else 0)
    (if m = i₁ then (g.conj * z i₁ * p₁).re else 0)
  have hsum : (if m = i₂ then (g.conj * z i₂ * p₂).re else 0).natAbs +
      (if m = i₁ then (g.conj * z i₁ * p₁).re else 0).natAbs ≤ 16 * Zb ^ 2 * G * V := by
    calc (if m = i₂ then (g.conj * z i₂ * p₂).re else 0).natAbs +
          (if m = i₁ then (g.conj * z i₁ * p₁).re else 0).natAbs
        ≤ 8 * Zb ^ 2 * G * V + 8 * Zb ^ 2 * G * V := Nat.add_le_add ht2 ht1
      _ = 16 * Zb ^ 2 * G * V := by ring
  exact le_trans hsub hsum

private lemma vf_edge_vec_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin (N.withRefl τ).n) (e : IntEdge) (he : e ∈ ((N.withRefl τ).pieces i).edges) :
    e.vec.re.natAbs ≤ geomBound N ∧ e.vec.im.natAbs ≤ geomBound N := by
  have hmem0 : ∃ e₀ ∈ (N.pieces i).edges,
      e.vec.re.natAbs = e₀.vec.re.natAbs ∧ e.vec.im.natAbs = e₀.vec.im.natAbs := by
    dsimp only [NormalizedConnInstance.withRefl] at he
    split_ifs at he
    · simp only [NormalizedPolygon.reflectY, List.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, he₀, by simp [IntEdge.reflectY_vec], by simp [IntEdge.reflectY_vec]⟩
    · exact ⟨e, he, rfl, rfl⟩
  rcases hmem0 with ⟨e₀, he₀, hre, him⟩
  have hle : max e₀.vec.re.natAbs e₀.vec.im.natAbs ≤ geomBound N := by
    have hmemL : max e₀.vec.re.natAbs e₀.vec.im.natAbs ∈
        ((List.finRange N.n).flatMap fun j =>
          (N.pieces j).edges.map fun e => max e.vec.re.natAbs e.vec.im.natAbs) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
    unfold geomBound
    exact le_trans (vf_list_le_foldr_max _ hmemL) (le_trans (Nat.le_add_left _ 1) (le_max_left _ _))
  rw [hre, him]
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

private lemma vf_tri_sideVec_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (i : Fin (N.withRefl τ).n) (Δ : IntTriangle) (hΔ : Δ ∈ ((N.withRefl τ).pieces i).triangles)
    (s : Fin 3) :
    (Δ.sideVec s).re.natAbs ≤ geomBound N ∧ (Δ.sideVec s).im.natAbs ≤ geomBound N := by
  have hmem0 : ∃ Δ₀ ∈ (N.pieces i).triangles, ∃ s₀ : Fin 3,
      (Δ.sideVec s).re.natAbs = (Δ₀.sideVec s₀).re.natAbs ∧
      (Δ.sideVec s).im.natAbs = (Δ₀.sideVec s₀).im.natAbs := by
    dsimp only [NormalizedConnInstance.withRefl] at hΔ
    split_ifs at hΔ
    · simp only [NormalizedPolygon.reflectY, List.mem_map] at hΔ
      rcases hΔ with ⟨Δ₀, hΔ₀, rfl⟩
      fin_cases s
      · refine ⟨Δ₀, hΔ₀, 2, ?_, ?_⟩
        · rw [← Int.natAbs_neg]; congr 1
          simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]
        · congr 1
          simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]; ring
      · refine ⟨Δ₀, hΔ₀, 1, ?_, ?_⟩
        · rw [← Int.natAbs_neg]; congr 1
          simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]
        · congr 1
          simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]; ring
      · refine ⟨Δ₀, hΔ₀, 0, ?_, ?_⟩
        · rw [← Int.natAbs_neg]; congr 1
          simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]
        · congr 1
          simp [IntTriangle.sideVec, IntTriangle.reflectY, GaussianInt.conj]; ring
    · exact ⟨Δ, hΔ, s, rfl, rfl⟩
  rcases hmem0 with ⟨Δ₀, hΔ₀, s₀, hre, him⟩
  have hle : max (Δ₀.sideVec s₀).re.natAbs (Δ₀.sideVec s₀).im.natAbs ≤ geomBound N := by
    have hmemL : max (Δ₀.sideVec s₀).re.natAbs (Δ₀.sideVec s₀).im.natAbs ∈
        ((List.finRange N.n).flatMap fun j =>
          (N.pieces j).triangles.flatMap fun Δ' =>
            (List.finRange 3).map fun s' => max (Δ'.sideVec s').re.natAbs (Δ'.sideVec s').im.natAbs) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_flatMap.mpr ⟨Δ₀, hΔ₀, List.mem_map.mpr ⟨s₀, List.mem_finRange s₀, rfl⟩⟩⟩
    unfold geomBound
    exact le_trans (vf_list_le_foldr_max _ hmemL) (le_trans (Nat.le_add_left _ 1) (le_max_right _ _))
  rw [hre, him]
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

private lemma vf_mul_I_abs_le {x : GaussianInt} {B : ℕ}
    (hx : x.re.natAbs ≤ B ∧ x.im.natAbs ≤ B) :
    (GaussianInt.I * x).re.natAbs ≤ B ∧ (GaussianInt.I * x).im.natAbs ≤ B := by
  have hre : (GaussianInt.I * x).re = -x.im := by simp [GaussianInt.I]
  have him : (GaussianInt.I * x).im = x.re := by simp [GaussianInt.I]
  rw [hre, him, Int.natAbs_neg]
  exact ⟨hx.2, hx.1⟩

private lemma vf_neg_mul_I_abs_le {x : GaussianInt} {B : ℕ}
    (hx : x.re.natAbs ≤ B ∧ x.im.natAbs ≤ B) :
    (-GaussianInt.I * x).re.natAbs ≤ B ∧ (-GaussianInt.I * x).im.natAbs ≤ B := by
  have hre : (-GaussianInt.I * x).re = x.im := by simp [GaussianInt.I]
  have him : (-GaussianInt.I * x).im = -x.re := by simp [GaussianInt.I]
  rw [hre, him, Int.natAbs_neg]
  exact ⟨hx.2, hx.1⟩

private lemma refinedRowBNum_polytope_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (m : Fin N.n) (row : IntPolytopeRow (N.withRefl τ).n)
    (hpoly : row ∈ intPolytopeRows (N.withRefl τ) T.toContactTree T.toContactTree.stdZ sides) :
    (row.bNum ⟨m.1, m.2⟩).natAbs ≤
      16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N := by
  let z := T.toContactTree.stdZ
  let Zb := (4 * geomBound N ^ 2) ^ N.n
  let G := geomBound N
  let V := vertBound N
  let Bg := 2 * Zb * G
  have hz_all : ∀ i, (z i).re.natAbs ≤ Zb ∧ (z i).im.natAbs ≤ Zb := stdZ_bound N τ T
  have h1_le_G : 1 ≤ G := one_le_geomBound N
  have h1_le_V : 1 ≤ V := one_le_vertBound N
  unfold intPolytopeRows at hpoly
  dsimp only at hpoly
  rw [List.mem_append, List.mem_append] at hpoly
  rcases hpoly with (hc | hs) | hm
  · rw [List.mem_flatMap] at hc
    rcases hc with ⟨idx, _, hmem⟩
    let j : Fin (N.withRefl τ).n := ⟨idx.1 + 1, by have := idx.2; have := (N.withRefl τ).hn; omega⟩
    let i : Fin (N.withRefl τ).n := T.toContactTree.parent j
    let eP := T.toContactTree.psiEdge j
    let eC := T.toContactTree.chiEdge j
    have heP_vec := vf_edge_vec_bound N τ i eP (List.get_mem _ _)
    have heP_v := edge_vert_bound N τ i eP (List.get_mem _ _)
    have heC_v := edge_vert_bound N τ j eC (List.get_mem _ _)
    have hgPar : (z i * eP.vec).re.natAbs ≤ Bg ∧ (z i * eP.vec).im.natAbs ≤ Bg :=
      gaussianInt_mul_abs_le' _ _ (hz_all i) heP_vec
    have hgPerp : (GaussianInt.I * z i * eP.vec).re.natAbs ≤ Bg ∧
        (GaussianInt.I * z i * eP.vec).im.natAbs ≤ Bg := by
      have hmul : GaussianInt.I * z i * eP.vec = GaussianInt.I * (z i * eP.vec) := by
        apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
      rw [hmul]
      exact vf_mul_I_abs_le hgPar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> rw [h]
    · exact intDiffDotRow_bNum_bound N τ z hz_all _ hgPerp i eP.a ⟨heP_v.1, heP_v.2.1⟩
        j eC.a ⟨heC_v.1, heC_v.2.1⟩ 0 ⟨m.1, m.2⟩
    · exact intDiffDotRow_bNum_bound N τ z hz_all _ hgPerp j eC.a ⟨heC_v.1, heC_v.2.1⟩
        i eP.a ⟨heP_v.1, heP_v.2.1⟩ 0 ⟨m.1, m.2⟩
    · exact intDiffDotRow_bNum_bound N τ z hz_all _ hgPar j eC.a ⟨heC_v.1, heC_v.2.1⟩
        i eP.a ⟨heP_v.1, heP_v.2.1⟩ (-1) ⟨m.1, m.2⟩
    · exact intDiffDotRow_bNum_bound N τ z hz_all _ hgPar i eP.b heP_v.2.2
        j eC.b heC_v.2.2 (-1) ⟨m.1, m.2⟩
  · rw [List.mem_flatMap] at hs
    rcases hs with ⟨pIdx, _, hmem⟩
    let tp := (N.withRefl τ).triPairs.get pIdx
    let Δi := ((N.withRefl τ).pieces tp.i).triangles.get tp.ti
    let Δj := ((N.withRefl τ).pieces tp.j).triangles.get tp.tj
    split_ifs at hmem with hown
    · rw [List.mem_map] at hmem; rcases hmem with ⟨q, _, hrow_eq⟩; rw [← hrow_eq]
      have hside := vf_tri_sideVec_bound N τ tp.i Δi (List.get_mem _ _) (sides pIdx).2
      have hg_mul := gaussianInt_mul_abs_le' _ _ (hz_all tp.i) hside
      have hg : (-GaussianInt.I * z tp.i * Δi.sideVec (sides pIdx).2).re.natAbs ≤ Bg ∧
          (-GaussianInt.I * z tp.i * Δi.sideVec (sides pIdx).2).im.natAbs ≤ Bg := by
        have hmul : -GaussianInt.I * z tp.i * Δi.sideVec (sides pIdx).2 =
            -GaussianInt.I * (z tp.i * Δi.sideVec (sides pIdx).2) := by
          apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
        rw [hmul]
        exact vf_neg_mul_I_abs_le hg_mul
      exact intDiffDotRow_bNum_bound N τ z hz_all _ hg
        tp.j (Δj.v q) (tri_vert_bound N τ tp.j Δj (List.get_mem _ _) q)
        tp.i (Δi.v (sides pIdx).2) (tri_vert_bound N τ tp.i Δi (List.get_mem _ _) _) 0 ⟨m.1, m.2⟩
    · rw [List.mem_map] at hmem; rcases hmem with ⟨q, _, hrow_eq⟩; rw [← hrow_eq]
      have hside := vf_tri_sideVec_bound N τ tp.j Δj (List.get_mem _ _) (sides pIdx).2
      have hg_mul := gaussianInt_mul_abs_le' _ _ (hz_all tp.j) hside
      have hg : (-GaussianInt.I * z tp.j * Δj.sideVec (sides pIdx).2).re.natAbs ≤ Bg ∧
          (-GaussianInt.I * z tp.j * Δj.sideVec (sides pIdx).2).im.natAbs ≤ Bg := by
        have hmul : -GaussianInt.I * z tp.j * Δj.sideVec (sides pIdx).2 =
            -GaussianInt.I * (z tp.j * Δj.sideVec (sides pIdx).2) := by
          apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
        rw [hmul]
        exact vf_neg_mul_I_abs_le hg_mul
      exact intDiffDotRow_bNum_bound N τ z hz_all _ hg
        tp.i (Δi.v q) (tri_vert_bound N τ tp.i Δi (List.get_mem _ _) q)
        tp.j (Δj.v (sides pIdx).2) (tri_vert_bound N τ tp.j Δj (List.get_mem _ _) _) 0 ⟨m.1, m.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> rw [h]
    · simp [intMarginLowRow]
    · simp only [intMarginHighRow]
      split_ifs
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
        have hz0 := hz_all ⟨0, (N.withRefl τ).hn⟩
        have hns : (z ⟨0, (N.withRefl τ).hn⟩).normSq ≤ 2 * Zb ^ 2 := by
          unfold GaussianInt.normSq
          have hr := Nat.mul_le_mul hz0.1 hz0.1
          have hi := Nat.mul_le_mul hz0.2 hz0.2
          nlinarith
        have hGV : 1 ≤ G * V := Nat.mul_pos h1_le_G h1_le_V
        have h2 : 2 * Zb ^ 2 ≤ 16 * Zb ^ 2 * G * V := by
          calc 2 * Zb ^ 2 = 2 * Zb ^ 2 * 1 := by ring
            _ ≤ 16 * Zb ^ 2 * (G * V) := by nlinarith [Nat.mul_le_mul_left (Zb ^ 2) hGV]
            _ = 16 * Zb ^ 2 * G * V := by ring
        exact le_trans hns h2
      · simp

private lemma intSignPairRows_bNum_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (z : Fin (N.withRefl τ).n → GaussianInt)
    (hz : ∀ i, (z i).re.natAbs ≤ (4 * geomBound N ^ 2) ^ N.n ∧
      (z i).im.natAbs ≤ (4 * geomBound N ^ 2) ^ N.n)
    (g : GaussianInt)
    (hg : g.re.natAbs ≤ 2 * (4 * geomBound N ^ 2) ^ N.n * geomBound N ∧
      g.im.natAbs ≤ 2 * (4 * geomBound N ^ 2) ^ N.n * geomBound N)
    (i₁ : Fin (N.withRefl τ).n) (p₁ : GaussianInt)
    (hp₁ : p₁.re.natAbs ≤ vertBound N ∧ p₁.im.natAbs ≤ vertBound N)
    (i₂ : Fin (N.withRefl τ).n) (p₂ : GaussianInt)
    (hp₂ : p₂.re.natAbs ≤ vertBound N ∧ p₂.im.natAbs ≤ vertBound N)
    (s : Sign3) (row : IntPolytopeRow (N.withRefl τ).n)
    (hrow : row ∈ intSignPairRows (N.withRefl τ) z g i₁ p₁ i₂ p₂ s)
    (m : Fin N.n) :
    (row.bNum ⟨m.1, m.2⟩).natAbs ≤
      16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N := by
  cases s <;> simp only [intSignPairRows, List.mem_cons, List.not_mem_nil, or_false] at hrow <;>
    rcases hrow with rfl | rfl
  · exact intDiffDotRow_bNum_bound N τ z hz g hg i₂ p₂ hp₂ i₁ p₁ hp₁ (-1) ⟨m.1, m.2⟩
  · exact intDiffDotRow_bNum_bound N τ z hz g hg i₂ p₂ hp₂ i₁ p₁ hp₁ (-1) ⟨m.1, m.2⟩
  · exact intDiffDotRow_bNum_bound N τ z hz g hg i₁ p₁ hp₁ i₂ p₂ hp₂ 0 ⟨m.1, m.2⟩
  · exact intDiffDotRow_bNum_bound N τ z hz g hg i₂ p₂ hp₂ i₁ p₁ hp₁ 0 ⟨m.1, m.2⟩
  · exact intDiffDotRow_bNum_bound N τ z hz g hg i₁ p₁ hp₁ i₂ p₂ hp₂ (-1) ⟨m.1, m.2⟩
  · exact intDiffDotRow_bNum_bound N τ z hz g hg i₁ p₁ hp₁ i₂ p₂ hp₂ (-1) ⟨m.1, m.2⟩

private lemma refinedRowBNum_signTable_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (st : SignTable N.numEdges)
    (m : Fin N.n) (row : IntPolytopeRow (N.withRefl τ).n)
    (hsign : row ∈ intSignTableRows N τ T.toContactTree.stdZ st) :
    (row.bNum ⟨m.1, m.2⟩).natAbs ≤
      16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N := by
  let z := T.toContactTree.stdZ
  let Zb := (4 * geomBound N ^ 2) ^ N.n
  let G := geomBound N
  let Bg := 2 * Zb * G
  have hz_all : ∀ i, (z i).re.natAbs ≤ Zb ∧ (z i).im.natAbs ≤ Zb := stdZ_bound N τ T
  have h1_le_G : 1 ≤ G := one_le_geomBound N
  have h1_le_Zb : 1 ≤ Zb := Nat.one_le_pow _ _ (by nlinarith)
  have h1_le_Bg : 1 ≤ Bg := by dsimp only [Bg]; nlinarith
  unfold intSignTableRows at hsign
  rw [List.mem_flatMap] at hsign; rcases hsign with ⟨α, _, hsign⟩
  rw [List.mem_flatMap] at hsign; rcases hsign with ⟨β, _, hcell⟩
  let iα : Fin (N.withRefl τ).n := ownerPiece N α
  let iβ : Fin (N.withRefl τ).n := ownerPiece N β
  let eα := edgeAt N τ α
  let eβ := edgeAt N τ β
  have heα_v := edge_vert_bound N τ iα eα (List.get_mem _ _)
  have heβ_v := edge_vert_bound N τ iβ eβ (List.get_mem _ _)
  have hg1 : (1 : GaussianInt).re.natAbs ≤ Bg ∧ (1 : GaussianInt).im.natAbs ≤ Bg := by
    simp [h1_le_Bg]
  have hgI : GaussianInt.I.re.natAbs ≤ Bg ∧ GaussianInt.I.im.natAbs ≤ Bg := by
    simp [h1_le_Bg]
  have heβ_vec := vf_edge_vec_bound N τ iβ eβ (List.get_mem _ _)
  have hhβ : (z iβ * eβ.vec).re.natAbs ≤ Bg ∧ (z iβ * eβ.vec).im.natAbs ≤ Bg :=
    gaussianInt_mul_abs_le' _ _ (hz_all iβ) heβ_vec
  have hperp : (-GaussianInt.I * (z iβ * eβ.vec)).re.natAbs ≤ Bg ∧
      (-GaussianInt.I * (z iβ * eβ.vec)).im.natAbs ≤ Bg :=
    vf_neg_mul_I_abs_le hhβ
  unfold intSignCellRows at hcell
  dsimp only at hcell
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hcell
  rcases hcell with (((h | h) | h) | h) | h
  · exact intSignPairRows_bNum_bound N τ z hz_all 1 hg1 iα eα.a ⟨heα_v.1, heα_v.2.1⟩
      iβ eβ.a ⟨heβ_v.1, heβ_v.2.1⟩ (st.sx α β) row h m
  · exact intSignPairRows_bNum_bound N τ z hz_all GaussianInt.I hgI iα eα.a ⟨heα_v.1, heα_v.2.1⟩
      iβ eβ.a ⟨heβ_v.1, heβ_v.2.1⟩ (st.sy α β) row h m
  · exact intSignPairRows_bNum_bound N τ z hz_all _ hperp iα eα.a ⟨heα_v.1, heα_v.2.1⟩
      iβ eβ.a ⟨heβ_v.1, heβ_v.2.1⟩ (st.sPerp α β) row h m
  · exact intSignPairRows_bNum_bound N τ z hz_all _ hhβ iα eα.a ⟨heα_v.1, heα_v.2.1⟩
      iβ eβ.a ⟨heβ_v.1, heβ_v.2.1⟩ (st.sParA α β) row h m
  · exact intSignPairRows_bNum_bound N τ z hz_all _ hhβ iα eα.a ⟨heα_v.1, heα_v.2.1⟩
      iβ eβ.b heβ_v.2.2 (st.sParB α β) row h m

private lemma refinedRowBNum_entry_bound (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (r : Fin (refinedNumRows N)) (m : Fin N.n) :
    (refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m).natAbs ≤
      16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N := by
  have hrow_mem : ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
      ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩) ∈
      refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st := List.get_mem _ _
  unfold refinedIntRows at hrow_mem
  rw [List.mem_append] at hrow_mem
  rcases hrow_mem with hpoly | hsign
  · exact refinedRowBNum_polytope_bound N τ T sides m _ hpoly
  · exact refinedRowBNum_signTable_bound N τ T st m _ hsign

private lemma variant_twosComp_id (N : NormalizedConnInstance) {z : ℤ}
    (hz : z.natAbs ≤
      ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
        ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) *
        (16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N) *
        (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n) :
    twosComplement (intToTwosComp (variantIntWidth N) z) = z := by
  have hlt := lt_of_le_of_lt hz (variantIntWidth_master_bound N)
  have hbd := signed_lt_of_natAbs_lt hlt
  exact twosComplement_intToTwosComp (one_le_variantIntWidth N) hbd.1 hbd.2

private lemma stdZ_normSq_le (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin (N.withRefl τ).n) :
    (T.toContactTree.stdZ m).normSq ≤ 2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 := by
  have h := stdZ_bound N τ T m
  unfold GaussianInt.normSq
  have h1 := Nat.mul_le_mul h.1 h.1
  have h2 := Nat.mul_le_mul h.2 h.2
  nlinarith

private lemma otherNormSq_le (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) :
    otherNormSq N τ T m ≤ (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n := by
  unfold otherNormSq
  have h1 : 1 ≤ 2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 := by
    have : 1 ≤ (4 * geomBound N ^ 2) ^ N.n :=
      Nat.one_le_pow _ _ (by have := one_le_geomBound N; nlinarith)
    nlinarith
  have hle : (∏ m' : Fin N.n, if m' = m then 1 else (T.toContactTree.stdZ ⟨m'.1, m'.2⟩).normSq) ≤
      ∏ _m' : Fin N.n, (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) := by
    refine Finset.prod_le_prod' fun m' _ => ?_
    split_ifs
    · exact h1
    · exact stdZ_normSq_le N τ T ⟨m'.1, m'.2⟩
  simpa using hle

private def witBoolVal {K : ℕ} (b : Fin K → Bool) (q : Fin K) : ℝ :=
  if b q then 1 else -1

private def witIntVal (W : ℕ) (z : ℤ) (b : Fin W) : ℝ :=
  if intToTwosComp W z b then 1 else -1

private lemma witBoolVal_sign (b : Bool) :
    (if b then (1 : ℝ) else -1) = 1 ∨ (if b then (1 : ℝ) else -1) = -1 := by
  cases b <;> simp

private lemma witIntVal_slot (N : NormalizedConnInstance)
    (slot : Fin (variantIntWidth N) → Fin (varCount N))
    (x : Fin (varCount N) → ℝ) (z : ℤ)
    (hx : ∀ b : Fin (variantIntWidth N), x (slot b) = witIntVal (variantIntWidth N) z b)
    (hz : z.natAbs ≤
      ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
        ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) *
        (16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N) *
        (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n) :
    (twoIntPoly (one_le_variantIntWidth N) slot).eval x = 2 * (z : ℝ) := by
  have h2 := twoIntPoly_eval (one_le_variantIntWidth N) slot (intToTwosComp (variantIntWidth N) z)
    x (fun b => hx b)
  rw [h2, variant_twosComp_id N hz]

private lemma two_n_sub_one_pos (N : NormalizedConnInstance) : 0 < 2 * N.n - 1 := by
  have := N.hn; omega

private lemma natAbs_le_of_abs_le {z : ℤ} {n : ℕ} (h : |z| ≤ (n : ℤ)) : z.natAbs ≤ n := by
  exact_mod_cast (by simpa [Int.natCast_natAbs] using h : (z.natAbs : ℤ) ≤ (n : ℤ))

private lemma yWitness_nonneg (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) :
    ∀ (d : ℕ) (m : Fin N.n) (t : Fin (2 * (N.n - 1))), 0 ≤ yWitnessAux N τ T d m t
  | 0, _, _ => by simp [yWitnessAux]
  | d + 1, m, t => by
    unfold yWitnessAux
    dsimp only
    split_ifs
    · norm_num
    · exact yWitness_nonneg N τ T d _ t
    · rw [IntVec2.len_eq_sqrt_normSq]; exact Real.sqrt_nonneg _
    · rw [IntVec2.len_eq_sqrt_normSq]; exact Real.sqrt_nonneg _
    · norm_num

private lemma yWitness_nonneg' (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (m : Fin N.n) (t : Fin (2 * (N.n - 1))) :
    0 ≤ yWitness N τ T m t :=
  yWitness_nonneg N τ T N.n m t

private lemma refinedRowA_natAbs_le (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (r : Fin (refinedNumRows N)) (k : Fin (2 * N.n - 1)) :
    (refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k).natAbs ≤ refinedMaxEntry N := by
  rw [← refinedRows_a_eq N τ T.toContactTree T.toContactTree.stdZ
    (T.toContactTree.stdZ_ne_zero _) sides st r k]
  exact natAbs_le_of_abs_le (refinedPolytopeA_entry_bound N τ T sides st r k)

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).natAbs ≤ B) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    have ha_le := hf a (Finset.mem_insert_self a s)
    have hs_le := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact le_trans (Int.natAbs_add_le _ _) (by omega)

private lemma masterBound_parts (N : NormalizedConnInstance) :
    let d := 2 * N.n - 1
    let G := geomBound N
    let V := vertBound N
    let B := refinedMaxEntry N
    let Zb := (4 * G ^ 2) ^ N.n
    let Bnum := 16 * Zb ^ 2 * G * V
    let Ns := (2 * Zb ^ 2) ^ N.n
    1 ≤ d ∧ 1 ≤ G ∧ 1 ≤ V ∧ 1 ≤ B ∧ 1 ≤ Zb ∧ 1 ≤ Bnum ∧ 1 ≤ Ns ∧
    1 ≤ (d * B) ^ d ∧ 1 ≤ (d * B + 1) ^ 2 := by
  intro d G V B Zb Bnum Ns
  have hd : 1 ≤ d := two_n_sub_one_pos N
  have hG : 1 ≤ G := one_le_geomBound N
  have hV : 1 ≤ V := one_le_vertBound N
  have hB : 1 ≤ B := one_le_refinedMaxEntry N
  have hZb : 1 ≤ Zb := Nat.one_le_pow _ _ (by nlinarith)
  have hGV : 1 ≤ G * V := Nat.mul_pos hG hV
  have hZb2 : 1 ≤ Zb ^ 2 := Nat.pow_pos hZb
  have hBnum : 1 ≤ Bnum := by
    dsimp only [Bnum]
    have h1 := Nat.mul_pos hZb2 hGV
    calc 1 ≤ 16 * (Zb ^ 2 * (G * V)) := by omega
      _ = 16 * Zb ^ 2 * G * V := by ring
  have hNs : 1 ≤ Ns := Nat.one_le_pow _ _ (by omega)
  have hdB : 1 ≤ (d * B) ^ d := Nat.one_le_pow _ _ (Nat.mul_pos hd hB)
  have hdB2 : 1 ≤ (d * B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact ⟨hd, hG, hV, hB, hZb, hBnum, hNs, hdB, hdB2⟩

private lemma masterBound_le_of_mul_le (N : NormalizedConnInstance) {a b c : ℕ}
    (ha : a ≤ ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
      ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1))
    (hb : b ≤ 16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N)
    (hc : c ≤ (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n) :
    a * b * c ≤
      ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
        ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) *
        (16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N) *
        (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n := by
  have hab : a * b ≤ ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
      ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) *
      (16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N) :=
    Nat.mul_le_mul ha hb
  exact Nat.mul_le_mul hab hc

private lemma int_bounds_for_master (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) :
    let d := 2 * N.n - 1
    let G := geomBound N
    let V := vertBound N
    let B := refinedMaxEntry N
    let Zb := (4 * G ^ 2) ^ N.n
    let Bnum := 16 * Zb ^ 2 * G * V
    let M := (d * B + 1) ^ 2 * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n
    let z := T.toContactTree.stdZ
    (∀ j : Fin N.n, (z ⟨j.1, j.2⟩).re.natAbs ≤ M ∧ (z ⟨j.1, j.2⟩).im.natAbs ≤ M) ∧
    (∀ j : Fin N.n,
      (z (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec).re.natAbs ≤ M ∧
      (z (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec).im.natAbs ≤ M) ∧
    (∀ i j : Fin N.n,
      ((z ⟨i.1, i.2⟩).conj * z ⟨j.1, j.2⟩).re.natAbs ≤ M ∧
      ((z ⟨i.1, i.2⟩).conj * z ⟨j.1, j.2⟩).im.natAbs ≤ M) ∧
    (∀ k : Fin (N.n + 1),
      (∏ m : Fin N.n, if m.1 < k.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1).natAbs ≤ M) ∧
    (∀ k : Fin (N.n + 1),
      (∏ m : Fin N.n, if k.1 ≤ m.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1).natAbs ≤ M) ∧
    (∀ m : Fin N.n, (otherNormSq N τ T m : ℤ).natAbs ≤ M) ∧
    (∀ r k, (refinedRowA N τ T.toContactTree z sides st r k).natAbs ≤ M) ∧
    (∀ r m, (refinedRowBNum N τ T.toContactTree z sides st r m).natAbs ≤ M) ∧
    Δ.natAbs ≤ M ∧
    (∀ k l, (C k l).natAbs ≤ M) ∧
    (∀ k m, (∑ s : Fin d, C k s * refinedRowBNum N τ T.toContactTree z sides st (I s) m).natAbs ≤ M) ∧
    (∀ k m, (refinedXNumerator N τ T sides st I C k m).natAbs ≤ M) ∧
    (∀ r m, (Δ * refinedRowBNum N τ T.toContactTree z sides st r m).natAbs ≤ M) ∧
    (∀ r m, ((∑ k : Fin d,
        refinedRowA N τ T.toContactTree z sides st r k *
          refinedXNumerator N τ T sides st I C k m) -
      Δ * refinedRowBNum N τ T.toContactTree z sides st r m *
        (otherNormSq N τ T m : ℤ)).natAbs ≤ M) := by
  intro d G V B Zb Bnum M z
  obtain ⟨hd, hG, hV, hB, hZb, hBnum, hNs, hdBd, hdB1⟩ := masterBound_parts N
  have h1_le_A : 1 ≤ (d * B + 1) ^ 2 * (d * B) ^ d := Nat.mul_pos hdB1 hdBd
  have hBnum_le_M : Bnum ≤ M := by
    have := masterBound_le_of_mul_le N h1_le_A (le_refl Bnum) hNs
    simpa [M] using this
  have hNs_le_M : (2 * Zb ^ 2) ^ N.n ≤ M := by
    have := masterBound_le_of_mul_le N h1_le_A hBnum (le_refl ((2 * Zb ^ 2) ^ N.n))
    simpa [M] using this
  have hdBd_le_M : (d * B) ^ d ≤ M := by
    have ha : (d * B) ^ d ≤ (d * B + 1) ^ 2 * (d * B) ^ d := Nat.le_mul_of_pos_left _ hdB1
    have := masterBound_le_of_mul_le N ha hBnum hNs
    simpa [M] using this
  have hz_all := stdZ_bound N τ T
  have hz_M : ∀ j : Fin N.n, (z ⟨j.1, j.2⟩).re.natAbs ≤ M ∧ (z ⟨j.1, j.2⟩).im.natAbs ≤ M := by
    intro j
    have h0 := hz_all ⟨j.1, j.2⟩
    have hZb_le : Zb ≤ Bnum := by
      have h1 : Zb ≤ Zb ^ 2 := by nlinarith
      have hGV : 1 ≤ G * V := Nat.mul_pos hG hV
      dsimp only [Bnum]; nlinarith
    exact ⟨le_trans h0.1 (le_trans hZb_le hBnum_le_M),
           le_trans h0.2 (le_trans hZb_le hBnum_le_M)⟩
  have hzMid_M : ∀ j : Fin N.n,
      (z (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec).re.natAbs ≤ M ∧
      (z (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec).im.natAbs ≤ M := by
    intro j
    have hev := vf_edge_vec_bound N τ (T.parent ⟨j.1, j.2⟩) (T.toContactTree.psiEdge ⟨j.1, j.2⟩)
      (List.get_mem _ _)
    have hm := gaussianInt_mul_abs_le' _ _ (hz_all (T.parent ⟨j.1, j.2⟩)) hev
    have h2 : 2 * Zb * G ≤ Bnum := by
      have h1 : Zb ≤ Zb ^ 2 := by nlinarith
      have hV1 : 2 * Zb ^ 2 * G * 1 ≤ 2 * Zb ^ 2 * G * V := Nat.mul_le_mul_left _ hV
      have hGV2 : 2 * (Zb ^ 2 * G * V) ≤ 16 * (Zb ^ 2 * G * V) :=
        Nat.mul_le_mul_right _ (by decide)
      dsimp only [Bnum]
      calc 2 * Zb * G ≤ 2 * Zb ^ 2 * G * 1 := by nlinarith
        _ ≤ 2 * Zb ^ 2 * G * V := hV1
        _ = 2 * (Zb ^ 2 * G * V) := by ring
        _ ≤ 16 * (Zb ^ 2 * G * V) := hGV2
        _ = 16 * Zb ^ 2 * G * V := by ring
    exact ⟨le_trans hm.1 (le_trans h2 hBnum_le_M), le_trans hm.2 (le_trans h2 hBnum_le_M)⟩
  have hzProd_M : ∀ i j : Fin N.n,
      ((z ⟨i.1, i.2⟩).conj * z ⟨j.1, j.2⟩).re.natAbs ≤ M ∧
      ((z ⟨i.1, i.2⟩).conj * z ⟨j.1, j.2⟩).im.natAbs ≤ M := by
    intro i j
    have hm := gaussianInt_mul_abs_le' _ _
      (gaussianInt_conj_abs_le (hz_all ⟨i.1, i.2⟩)) (hz_all ⟨j.1, j.2⟩)
    have h2 : 2 * Zb * Zb ≤ Bnum := by
      have hGV : 1 ≤ G * V := Nat.mul_pos hG hV
      dsimp only [Bnum]
      calc 2 * Zb * Zb = 2 * Zb ^ 2 * 1 := by ring
        _ ≤ 16 * Zb ^ 2 * (G * V) := by nlinarith [Nat.mul_le_mul_left (Zb ^ 2) hGV]
        _ = 16 * Zb ^ 2 * G * V := by ring
    exact ⟨le_trans hm.1 (le_trans h2 hBnum_le_M), le_trans hm.2 (le_trans h2 hBnum_le_M)⟩
  have h1_le_2Z2 : 1 ≤ 2 * Zb ^ 2 := by
    have : 1 ≤ Zb ^ 2 := Nat.pow_pos hZb
    omega
  have hpref_M : ∀ k : Fin (N.n + 1),
      (∏ m : Fin N.n, if m.1 < k.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1).natAbs ≤ M := by
    intro k
    have heq : (∏ m : Fin N.n, if m.1 < k.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1) =
        ((∏ m : Fin N.n, if m.1 < k.1 then (z ⟨m.1, m.2⟩).normSq else 1 : ℕ) : ℤ) := by
      push_cast; apply Finset.prod_congr rfl; intro m _; split_ifs <;> simp
    rw [heq, Int.natAbs_natCast]
    have hle : (∏ m : Fin N.n, if m.1 < k.1 then (z ⟨m.1, m.2⟩).normSq else 1) ≤ (2 * Zb ^ 2) ^ N.n := by
      calc (∏ m : Fin N.n, if m.1 < k.1 then (z ⟨m.1, m.2⟩).normSq else 1)
          ≤ ∏ _m : Fin N.n, (2 * Zb ^ 2) := by
            refine Finset.prod_le_prod' fun m _ => ?_
            split_ifs
            · exact stdZ_normSq_le N τ T ⟨m.1, m.2⟩
            · exact h1_le_2Z2
        _ = (2 * Zb ^ 2) ^ N.n := by simp
    exact le_trans hle hNs_le_M
  have hsuff_M : ∀ k : Fin (N.n + 1),
      (∏ m : Fin N.n, if k.1 ≤ m.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1).natAbs ≤ M := by
    intro k
    have heq : (∏ m : Fin N.n, if k.1 ≤ m.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1) =
        ((∏ m : Fin N.n, if k.1 ≤ m.1 then (z ⟨m.1, m.2⟩).normSq else 1 : ℕ) : ℤ) := by
      push_cast; apply Finset.prod_congr rfl; intro m _; split_ifs <;> simp
    rw [heq, Int.natAbs_natCast]
    have hle : (∏ m : Fin N.n, if k.1 ≤ m.1 then (z ⟨m.1, m.2⟩).normSq else 1) ≤ (2 * Zb ^ 2) ^ N.n := by
      calc (∏ m : Fin N.n, if k.1 ≤ m.1 then (z ⟨m.1, m.2⟩).normSq else 1)
          ≤ ∏ _m : Fin N.n, (2 * Zb ^ 2) := by
            refine Finset.prod_le_prod' fun m _ => ?_
            split_ifs
            · exact stdZ_normSq_le N τ T ⟨m.1, m.2⟩
            · exact h1_le_2Z2
        _ = (2 * Zb ^ 2) ^ N.n := by simp
    exact le_trans hle hNs_le_M
  have hother_M : ∀ m : Fin N.n, (otherNormSq N τ T m : ℤ).natAbs ≤ M := fun m => by
    rw [Int.natAbs_natCast]
    exact le_trans (otherNormSq_le N τ T m) hNs_le_M
  have hA_M : ∀ r k, (refinedRowA N τ T.toContactTree z sides st r k).natAbs ≤ M := fun r k => by
    have h1 : (refinedRowA N τ T.toContactTree z sides st r k).natAbs ≤ B :=
      refinedRowA_natAbs_le N τ T sides st r k
    have h2 : B ≤ (d * B) ^ d := by
      calc B = (1 * B) ^ 1 := by ring
        _ ≤ (d * B) ^ 1 := by nlinarith
        _ ≤ (d * B) ^ d := Nat.pow_le_pow_right (Nat.mul_pos hd hB) hd
    exact le_trans h1 (le_trans h2 hdBd_le_M)
  have hB_M : ∀ r m, (refinedRowBNum N τ T.toContactTree z sides st r m).natAbs ≤ M := fun r m =>
    le_trans (refinedRowBNum_entry_bound N τ T sides st r m) hBnum_le_M
  have hΔ_nat : Δ.natAbs ≤ (d * B) ^ d := by
    have h1 : |Δ| ≤ (((d * B) ^ d : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by omega)]; simpa [Int.cast_pow] using hΔ2
    exact natAbs_le_of_abs_le (by exact_mod_cast h1)
  have hC_nat : ∀ k l, (C k l).natAbs ≤ (d * B) ^ d := fun k l =>
    natAbs_le_of_abs_le (by simpa [Int.cast_pow] using hC k l)
  have hCB_nat : ∀ k m,
      (∑ s : Fin d, C k s * refinedRowBNum N τ T.toContactTree z sides st (I s) m).natAbs ≤
        d * (d * B) ^ d * Bnum := by
    intro k m
    have hsum := natAbs_finset_sum_le (Finset.univ : Finset (Fin d))
      (fun s => C k s * refinedRowBNum N τ T.toContactTree z sides st (I s) m)
      ((d * B) ^ d * Bnum) fun s _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hC_nat k s) (refinedRowBNum_entry_bound N τ T sides st (I s) m)
    simpa [Finset.card_univ, Fintype.card_fin, mul_assoc] using hsum
  have hd_le_sq : d ≤ (d * B + 1) ^ 2 := by
    have hdB_le : d ≤ d * B := Nat.le_mul_of_pos_right d hB
    calc d ≤ d * B + 1 := by omega
      _ = (d * B + 1) ^ 1 := by ring
      _ ≤ (d * B + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hCB_M : ∀ k m,
      (∑ s : Fin d, C k s * refinedRowBNum N τ T.toContactTree z sides st (I s) m).natAbs ≤ M := by
    intro k m
    have ha : d * (d * B) ^ d ≤ (d * B + 1) ^ 2 * (d * B) ^ d := Nat.mul_le_mul_right _ hd_le_sq
    have h1 : d * (d * B) ^ d * Bnum ≤ (d * (d * B) ^ d) * Bnum * 1 := by omega
    exact le_trans (hCB_nat k m) (le_trans h1 (masterBound_le_of_mul_le N ha (le_refl Bnum) hNs))
  have hX_nat : ∀ k m, (refinedXNumerator N τ T sides st I C k m).natAbs ≤
      d * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n := by
    intro k m
    unfold refinedXNumerator
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hCB_nat k m) (otherNormSq_le N τ T m)
  have hX_M : ∀ k m, (refinedXNumerator N τ T sides st I C k m).natAbs ≤ M := by
    intro k m
    have ha : d * (d * B) ^ d ≤ (d * B + 1) ^ 2 * (d * B) ^ d := Nat.mul_le_mul_right _ hd_le_sq
    exact le_trans (hX_nat k m) (masterBound_le_of_mul_le N ha (le_refl Bnum) (le_refl _))
  have hDB_M : ∀ r m, (Δ * refinedRowBNum N τ T.toContactTree z sides st r m).natAbs ≤ M := by
    intro r m
    rw [Int.natAbs_mul]
    have ha : Δ.natAbs ≤ (d * B + 1) ^ 2 * (d * B) ^ d :=
      le_trans hΔ_nat (Nat.le_mul_of_pos_left _ hdB1)
    have h1 : Δ.natAbs * (refinedRowBNum N τ T.toContactTree z sides st r m).natAbs ≤
        Δ.natAbs * (refinedRowBNum N τ T.toContactTree z sides st r m).natAbs * 1 := by omega
    exact le_trans h1 (masterBound_le_of_mul_le N ha (refinedRowBNum_entry_bound N τ T sides st r m) hNs)
  have hW_M : ∀ r m, ((∑ k : Fin d,
        refinedRowA N τ T.toContactTree z sides st r k *
          refinedXNumerator N τ T sides st I C k m) -
      Δ * refinedRowBNum N τ T.toContactTree z sides st r m *
        (otherNormSq N τ T m : ℤ)).natAbs ≤ M := by
    intro r m
    have hsum := natAbs_finset_sum_le (Finset.univ : Finset (Fin d))
      (fun k => refinedRowA N τ T.toContactTree z sides st r k *
        refinedXNumerator N τ T sides st I C k m)
      (B * (d * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n)) fun k _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (refinedRowA_natAbs_le N τ T sides st r k) (hX_nat k m)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hsub2 : (Δ * refinedRowBNum N τ T.toContactTree z sides st r m *
        (otherNormSq N τ T m : ℤ)).natAbs ≤ (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.mul_le_mul hΔ_nat (refinedRowBNum_entry_bound N τ T sides st r m))
        (otherNormSq_le N τ T m)
    have htot := le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add hsum hsub2)
    have hrhs : d * (B * (d * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n)) +
        (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n =
        (d ^ 2 * B + 1) * (d * B) ^ d * Bnum * (2 * Zb ^ 2) ^ N.n := by ring
    have hd2B : d ^ 2 * B + 1 ≤ (d * B + 1) ^ 2 := by
      have h1 : d ^ 2 * B ≤ d ^ 2 * B ^ 2 := by
        have : B ≤ B ^ 2 := by nlinarith
        exact Nat.mul_le_mul_left (d ^ 2) this
      have h2 : d ^ 2 * B ^ 2 + 1 ≤ (d * B + 1) ^ 2 := by
        have hsq : (d * B + 1) ^ 2 = d ^ 2 * B ^ 2 + 2 * d * B + 1 := by ring
        omega
      omega
    rw [hrhs] at htot
    exact le_trans htot (masterBound_le_of_mul_le N (Nat.mul_le_mul_right _ hd2B) (le_refl Bnum) (le_refl _))
  exact ⟨hz_M, hzMid_M, hzProd_M, hpref_M, hsuff_M, hother_M, hA_M, hB_M,
    le_trans hΔ_nat hdBd_le_M, fun k l => le_trans (hC_nat k l) hdBd_le_M,
    hCB_M, hX_M, hDB_M, hW_M⟩

private noncomputable def cycAdjWitBool (N : NormalizedConnInstance)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (γ₁ γ₂ : Fin N.numEdges) : Bool :=
  (List.finRange N.numEdges).any fun k =>
    decide (k.1 < Lfin.1) && (cyc k == γ₁) &&
    (if h0 : 0 < Lfin.1 then
      cyc ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ h0) (Nat.le_of_lt_succ Lfin.2)⟩ == γ₂
     else false)

private noncomputable def pEdgeWitFn (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (j : Fin N.n) : Fin N.numEdges :=
  globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
    ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
      rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩

private noncomputable def cEdgeWitFn (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (j : Fin N.n) : Fin N.numEdges :=
  globalEdgeIdxC N j
    ⟨(T.childEdge ⟨j.1, j.2⟩).1, by
      rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩

private noncomputable def zWitFn (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (j : Fin N.n) : GaussianInt :=
  T.toContactTree.stdZ ⟨j.1, j.2⟩

private noncomputable def zMidWitFn (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (j : Fin N.n) : GaussianInt :=
  T.toContactTree.stdZ (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec

private noncomputable def normWitnessValFn (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges) :
    (b : Fin numVarBlocks) → Fin (varBlockSizes N b) → ℝ
  | ⟨0, _⟩, idx => if τ idx then 1 else -1
  | ⟨1, _⟩, idx =>
      let p := finUnpair N.hn idx
      if decide (p.2 = ⟨(T.parent ⟨p.1.1, p.1.2⟩).1, (T.parent ⟨p.1.1, p.1.2⟩).2⟩) then 1 else -1
  | ⟨2, _⟩, idx =>
      let p := finUnpair N.hn idx
      if decide (p.2 = ⟨(T.depth ⟨p.1.1, p.1.2⟩).1, (T.depth ⟨p.1.1, p.1.2⟩).2⟩) then 1 else -1
  | ⟨3, _⟩, idx =>
      let p := finUnpair N.numEdges_pos idx
      if decide (p.2 = pEdgeWitFn N τ T p.1) then 1 else -1
  | ⟨4, _⟩, idx =>
      let p := finUnpair N.numEdges_pos idx
      if decide (p.2 = cEdgeWitFn N τ T p.1) then 1 else -1
  | ⟨5, _⟩, idx =>
      let own := (sides ⟨idx.1, by rw [N.withRefl_triPairs_length]; exact idx.2⟩).1
      if own then 1 else -1
  | ⟨6, _⟩, idx =>
      let p := finUnpair (by decide : 0 < 3) idx
      let sd := (sides ⟨p.1.1, by rw [N.withRefl_triPairs_length]; exact p.1.2⟩).2
      if decide (p.2 = sd) then 1 else -1
  | ⟨7, _⟩, idx =>
      let p1 := finUnpair (by decide : 0 < 3) idx
      let p2 := finUnpair N.numEdges_pos p1.1
      let p3 := finUnpair N.numEdges_pos p2.1
      let s0 : Sign3 := match p3.1 with
        | ⟨0, _⟩ => st.sx p3.2 p2.2
        | ⟨1, _⟩ => st.sy p3.2 p2.2
        | ⟨2, _⟩ => st.sPerp p3.2 p2.2
        | ⟨3, _⟩ => st.sParA p3.2 p2.2
        | ⟨4, _⟩ => st.sParB p3.2 p2.2
      if decide (p1.2 = s0.toFin3) then 1 else -1
  | ⟨8, _⟩, idx =>
      let p := finUnpair (refinedNumRows_pos N) idx
      if decide (p.2 = I p.1) then 1 else -1
  | ⟨9, _⟩, idx =>
      if decide (idx = Lfin) then 1 else -1
  | ⟨10, _⟩, idx =>
      let p := finUnpair N.numEdges_pos idx
      if decide (p.2 = cyc p.1) then 1 else -1
  | ⟨11, _⟩, idx =>
      if decide (idx.1 < Lfin.1) then 1 else -1
  | ⟨12, _⟩, idx =>
      let p := finUnpair N.numEdges_pos idx
      if exposedElemSigma N st p.1 p.2 then 1 else -1
  | ⟨13, _⟩, idx =>
      let p := finUnpair N.numEdges_pos idx
      if cycAdjWitBool N Lfin cyc p.1 p.2 then 1 else -1
  | ⟨14, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N) (zWitFn N τ T p.1).re p.2
  | ⟨15, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N) (zWitFn N τ T p.1).im p.2
  | ⟨16, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N) (zMidWitFn N τ T p.1).re p.2
  | ⟨17, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N) (zMidWitFn N τ T p.1).im p.2
  | ⟨18, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        ((zWitFn N τ T p2.1).conj * zWitFn N τ T p2.2).re p1.2
  | ⟨19, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        ((zWitFn N τ T p2.1).conj * zWitFn N τ T p2.2).im p1.2
  | ⟨20, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N)
        (∏ m : Fin N.n, if m.1 < p.1.1 then
          ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) else 1) p.2
  | ⟨21, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N)
        (∏ m : Fin N.n, if p.1.1 ≤ m.1 then
          ((T.toContactTree.stdZ ⟨m.1, m.2⟩).normSq : ℤ) else 1) p.2
  | ⟨22, _⟩, idx =>
      let p := finUnpair (one_le_variantIntWidth N) idx
      witIntVal (variantIntWidth N) (otherNormSq N τ T p.1 : ℤ) p.2
  | ⟨23, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair (two_n_sub_one_pos N) p1.1
      witIntVal (variantIntWidth N)
        (refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st p2.1 p2.2) p1.2
  | ⟨24, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        (refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st p2.1 p2.2) p1.2
  | ⟨25, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair (two_n_sub_one_pos N) p1.1
      witIntVal (variantIntWidth N)
        (refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I p2.1) p2.2) p1.2
  | ⟨26, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        (refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st (I p2.1) p2.2) p1.2
  | ⟨27, _⟩, idx =>
      witIntVal (variantIntWidth N) Δ idx
  | ⟨28, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair (two_n_sub_one_pos N) p1.1
      witIntVal (variantIntWidth N) (C p2.1 p2.2) p1.2
  | ⟨29, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        (∑ s : Fin (2 * N.n - 1),
          C p2.1 s * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st (I s) p2.2) p1.2
  | ⟨30, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N) (refinedXNumerator N τ T sides st I C p2.1 p2.2) p1.2
  | ⟨31, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        (Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st p2.1 p2.2) p1.2
  | ⟨32, _⟩, idx =>
      let p1 := finUnpair (one_le_variantIntWidth N) idx
      let p2 := finUnpair N.hn p1.1
      witIntVal (variantIntWidth N)
        ((∑ k : Fin (2 * N.n - 1),
            refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st p2.1 k *
              refinedXNumerator N τ T sides st I C k p2.2) -
          Δ * refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st p2.1 p2.2 *
            (otherNormSq N τ T p2.2 : ℤ)) p1.2
  | ⟨33, _⟩, idx =>
      if h2 : 0 < 2 * (N.n - 1) then
        let p := finUnpair h2 idx
        yWitness N τ T p.1 p.2
      else 1
  | ⟨_ + 34, hlt⟩, _ => False.elim (by dsimp only [numVarBlocks] at hlt; omega)

private noncomputable def normWitnessAssign (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges) :
    Fin (varCount N) → ℝ :=
  flatAssign (varBlockSizes N) (normWitnessValFn N τ T sides st I Δ C Lfin cyc)

private lemma normWitnessValFn_bool (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (b : Fin numVarBlocks) (hb : b.1 < 33) (idx : Fin (varBlockSizes N b)) :
    normWitnessValFn N τ T sides st I Δ C Lfin cyc b idx = 1 ∨
      normWitnessValFn N τ T sides st I Δ C Lfin cyc b idx = -1 := by
  fin_cases b
  all_goals
    first
    | (exfalso; revert hb; decide)
    | (dsimp only [normWitnessValFn, witIntVal]; exact witBoolVal_sign _)

private lemma normWitnessValFn_inDomain (allowRefl reqSimple : Bool)
    (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (b : Fin numVarBlocks) (idx : Fin (varBlockSizes N b)) :
    (variantNormToPLLETR allowRefl reqSimple N).inDomain
      (normWitnessValFn N τ T sides st I Δ C Lfin cyc b idx) := by
  by_cases hb : b.1 < 33
  · rcases normWitnessValFn_bool N τ T sides st I Δ C Lfin cyc b hb idx with h1 | h1
    · rw [h1]; exact bool_inDomain allowRefl reqSimple N true
    · rw [h1]; exact bool_inDomain allowRefl reqSimple N false
  · have hb33 : b = ⟨33, by decide⟩ := by
      apply Fin.ext
      have hlt : b.1 < 34 := b.2
      change b.1 = 33
      omega
    subst hb33
    dsimp only [normWitnessValFn]
    split_ifs
    · exact yWitness_inDomain allowRefl reqSimple N τ T _ _
    · exact bool_inDomain allowRefl reqSimple N true

private lemma normWitnessAssign_inDomain (allowRefl reqSimple : Bool)
    (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (v : Fin (varCount N)) :
    (variantNormToPLLETR allowRefl reqSimple N).inDomain
      (normWitnessAssign N τ T sides st I Δ C Lfin cyc v) := by
  rcases flatAssign_range (varBlockSizes N) (normWitnessValFn N τ T sides st I Δ C Lfin cyc) v with
    ⟨b, idx, heq⟩
  rw [normWitnessAssign, heq]
  exact normWitnessValFn_inDomain allowRefl reqSimple N τ T sides st I Δ C Lfin cyc b idx

private lemma normWitnessAssign_bool (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (v : Fin (varCount N)) (hv : v.1 < boolVarCount N) :
    normWitnessAssign N τ T sides st I Δ C Lfin cyc v = 1 ∨
      normWitnessAssign N τ T sides st I Δ C Lfin cyc v = -1 := by
  rcases flatAssign_lt_boolVarCount N (normWitnessValFn N τ T sides st I Δ C Lfin cyc) v hv with
    ⟨b, idx, hb, heq⟩
  rw [normWitnessAssign, heq]
  exact normWitnessValFn_bool N τ T sides st I Δ C Lfin cyc b hb idx

private lemma vfBVal_eq_of_ite {n : ℕ} (x : Fin n → ℝ) (v : Fin n) (b : Bool)
    (hx : x v = if b then 1 else -1) : vfBVal x v = b := by
  dsimp only [vfBVal]
  cases b <;> simp [hx, show (-1 : ℝ) ≠ 1 by norm_num]

private lemma vfSlotVal_eq_of_witIntVal (N : NormalizedConnInstance)
    (slot : Fin (variantIntWidth N) → Fin (varCount N))
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hslot : ∀ b, (slot b).1 < boolVarCount N)
    (z : ℤ)
    (hx : ∀ b : Fin (variantIntWidth N), x (slot b) = witIntVal (variantIntWidth N) z b)
    (hz : z.natAbs ≤
      ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
        ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) *
        (16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N) *
        (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n) :
    vfSlotVal N x slot = z := by
  have h1 := twoIntPoly_vfSlotVal N x hbool slot hslot
  have h2 := witIntVal_slot N slot x z hx hz
  have hr : (vfSlotVal N x slot : ℝ) = (z : ℝ) := by linarith
  exact_mod_cast hr

private lemma normWitnessAssign_yVar (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (m : Fin N.n) (t : Fin (2 * (N.n - 1))) :
    normWitnessAssign N τ T sides st I Δ C Lfin cyc (yVar N m t) = yWitness N τ T m t := by
  have h2 : 0 < 2 * (N.n - 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) t.2
  dsimp only [normWitnessAssign, yVar]
  rw [flatAssign_mkVar]
  dsimp only [normWitnessValFn]
  rw [dif_pos h2, finUnpair_finPair h2 m t]

private lemma normWitnessAssign_boolVals (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let pEFn : Fin N.n → Fin N.numEdges := fun j =>
      globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩
    let cEFn : Fin N.n → Fin N.numEdges := fun j =>
      globalEdgeIdxC N j
        ⟨(T.childEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩
    (∀ i, vfBVal x (tauVar N i) = τ i) ∧
    (∀ j p, vfBVal x (parentVar N j p) = decide (p = T.parent ⟨j.1, j.2⟩)) ∧
    (∀ j d, vfBVal x (depthVar N j d) = decide (d = T.depth ⟨j.1, j.2⟩)) ∧
    (∀ j α, vfBVal x (pEdgeVar N j α) = decide (α = pEFn j)) ∧
    (∀ j α, vfBVal x (cEdgeVar N j α) = decide (α = cEFn j)) ∧
    (∀ pIdx, vfBVal x (sideOwnerVar N pIdx) =
      (sides ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩).1) ∧
    (∀ pIdx s, vfBVal x (sideIdxVar N pIdx s) =
      decide (s = (sides ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩).2)) ∧
    (∀ tag α β s, vfBVal x (signVar N tag α β s) =
      decide (s =
        (match tag with
         | ⟨0, _⟩ => st.sx α β
         | ⟨1, _⟩ => st.sy α β
         | ⟨2, _⟩ => st.sPerp α β
         | ⟨3, _⟩ => st.sParA α β
         | ⟨4, _⟩ => st.sParB α β).toFin3)) ∧
    (∀ k r, vfBVal x (selectIVar N k r) = decide (r = I k)) ∧
    (∀ ℓ, vfBVal x (cycLenVar N ℓ) = decide (ℓ = Lfin)) ∧
    (∀ k α, vfBVal x (cycVar N k α) = decide (α = cyc k)) ∧
    (∀ k, vfBVal x (inCycPrefixVar N k) = decide (k.1 < Lfin.1)) ∧
    (∀ α δ, vfBVal x (expVar N α δ) = exposedElemSigma N st α δ) ∧
    (∀ γ₁ γ₂, vfBVal x (cycAdjVar N γ₁ γ₂) = cycAdjWitBool N Lfin cyc γ₁ γ₂) := by
  intro x pEFn cEFn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, tauVar]
    rw [flatAssign_mkVar]; rfl
  · intro j p; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, parentVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; simp only [finUnpair_finPair N.hn j p]; rfl
  · intro j d; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, depthVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; simp only [finUnpair_finPair N.hn j d]; rfl
  · intro j α; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, pEdgeVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; rw [finUnpair_finPair N.numEdges_pos j α]; rfl
  · intro j α; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, cEdgeVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; rw [finUnpair_finPair N.numEdges_pos j α]; rfl
  · intro pIdx; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, sideOwnerVar]
    rw [flatAssign_mkVar]; rfl
  · intro pIdx s; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, sideIdxVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    simp only [finUnpair_finPair (by decide : 0 < 3) pIdx s]
  · intro tag α β s; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, signVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    simp only [finUnpair_finPair (by decide : 0 < 3), finUnpair_finPair N.numEdges_pos]
  · intro k r; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, selectIVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; rw [finUnpair_finPair (refinedNumRows_pos N) k r]
  · intro ℓ; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, cycLenVar]
    rw [flatAssign_mkVar]; rfl
  · intro k α; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, cycVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; rw [finUnpair_finPair N.numEdges_pos k α]
  · intro k; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, inCycPrefixVar]
    rw [flatAssign_mkVar]; rfl
  · intro α δ; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, expVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; rw [finUnpair_finPair N.numEdges_pos α δ]
  · intro γ₁ γ₂; apply vfBVal_eq_of_ite; dsimp only [x, normWitnessAssign, cycAdjVar]
    rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]; rw [finUnpair_finPair N.numEdges_pos γ₁ γ₂]

private lemma normWitnessAssign_intVals (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) :
    let vSlot := vfSlotVal N (normWitnessAssign N τ T sides st I Δ C Lfin cyc)
    let z := T.toContactTree.stdZ
    (∀ j, vSlot (zReSlot N j) = (z ⟨j.1, j.2⟩).re) ∧
    (∀ j, vSlot (zImSlot N j) = (z ⟨j.1, j.2⟩).im) ∧
    (∀ j, vSlot (zMidReSlot N j) =
      (z (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec).re) ∧
    (∀ j, vSlot (zMidImSlot N j) =
      (z (T.parent ⟨j.1, j.2⟩) * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec).im) ∧
    (∀ i j, vSlot (zProdReSlot N i j) = ((z ⟨i.1, i.2⟩).conj * z ⟨j.1, j.2⟩).re) ∧
    (∀ i j, vSlot (zProdImSlot N i j) = ((z ⟨i.1, i.2⟩).conj * z ⟨j.1, j.2⟩).im) ∧
    (∀ k, vSlot (prefNsSlot N k) =
      ∏ m : Fin N.n, if m.1 < k.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1) ∧
    (∀ k, vSlot (suffNsSlot N k) =
      ∏ m : Fin N.n, if k.1 ≤ m.1 then ((z ⟨m.1, m.2⟩).normSq : ℤ) else 1) ∧
    (∀ m, vSlot (otherNsSlot N m) = (otherNormSq N τ T m : ℤ)) ∧
    (∀ r k, vSlot (aSlot N r k) = refinedRowA N τ T.toContactTree z sides st r k) ∧
    (∀ r m, vSlot (bSlot N r m) = refinedRowBNum N τ T.toContactTree z sides st r m) ∧
    (∀ k l, vSlot (aiSlot N k l) = refinedRowA N τ T.toContactTree z sides st (I k) l) ∧
    (∀ k m, vSlot (biSlot N k m) = refinedRowBNum N τ T.toContactTree z sides st (I k) m) ∧
    vSlot (deltaSlot N) = Δ ∧
    (∀ k l, vSlot (cSlot N k l) = C k l) ∧
    (∀ k m, vSlot (cbSlot N k m) =
      ∑ s : Fin (2 * N.n - 1), C k s * refinedRowBNum N τ T.toContactTree z sides st (I s) m) ∧
    (∀ k m, vSlot (xSlot N k m) = refinedXNumerator N τ T sides st I C k m) ∧
    (∀ r m, vSlot (dbSlot N r m) = Δ * refinedRowBNum N τ T.toContactTree z sides st r m) ∧
    (∀ r m, vSlot (wSlot N r m) =
      (∑ k : Fin (2 * N.n - 1),
          refinedRowA N τ T.toContactTree z sides st r k *
            refinedXNumerator N τ T sides st I C k m) -
        Δ * refinedRowBNum N τ T.toContactTree z sides st r m * (otherNormSq N τ T m : ℤ)) := by
  intro vSlot z
  set x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  obtain ⟨hz_M, hzMid_M, hzProd_M, hpref_M, hsuff_M, hother_M, hA_M, hB_M,
    hΔ_M, hC_M, hCB_M, hX_M, hDB_M, hW_M⟩ :=
    int_bounds_for_master N τ T sides st I Δ C hΔ1 hΔ2 hC
  have hW_pos : 0 < variantIntWidth N := one_le_variantIntWidth N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; refine vfSlotVal_eq_of_witIntVal N _ x hbool (zReSlot_lt N j) _ (fun b => ?_) (hz_M j).1
    dsimp only [x, normWitnessAssign, zReSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos j b]; rfl
  · intro j; refine vfSlotVal_eq_of_witIntVal N _ x hbool (zImSlot_lt N j) _ (fun b => ?_) (hz_M j).2
    dsimp only [x, normWitnessAssign, zImSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos j b]; rfl
  · intro j; refine vfSlotVal_eq_of_witIntVal N _ x hbool (zMidReSlot_lt N j) _ (fun b => ?_) (hzMid_M j).1
    dsimp only [x, normWitnessAssign, zMidReSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos j b]; rfl
  · intro j; refine vfSlotVal_eq_of_witIntVal N _ x hbool (zMidImSlot_lt N j) _ (fun b => ?_) (hzMid_M j).2
    dsimp only [x, normWitnessAssign, zMidImSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos j b]; rfl
  · intro i j; refine vfSlotVal_eq_of_witIntVal N _ x hbool (zProdReSlot_lt N i j) _ (fun b => ?_) (hzProd_M i j).1
    dsimp only [x, normWitnessAssign, zProdReSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn i j]; rfl
  · intro i j; refine vfSlotVal_eq_of_witIntVal N _ x hbool (zProdImSlot_lt N i j) _ (fun b => ?_) (hzProd_M i j).2
    dsimp only [x, normWitnessAssign, zProdImSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn i j]; rfl
  · intro k; refine vfSlotVal_eq_of_witIntVal N _ x hbool (prefNsSlot_lt N k) _ (fun b => ?_) (hpref_M k)
    dsimp only [x, normWitnessAssign, prefNsSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos k b]
  · intro k; refine vfSlotVal_eq_of_witIntVal N _ x hbool (suffNsSlot_lt N k) _ (fun b => ?_) (hsuff_M k)
    dsimp only [x, normWitnessAssign, suffNsSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos k b]
  · intro m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (otherNsSlot_lt N m) _ (fun b => ?_) (hother_M m)
    dsimp only [x, normWitnessAssign, otherNsSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos m b]
  · intro r k; refine vfSlotVal_eq_of_witIntVal N _ x hbool (aSlot_lt N r k) _ (fun b => ?_) (hA_M r k)
    dsimp only [x, normWitnessAssign, aSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair (two_n_sub_one_pos N) r k]
  · intro r m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (bSlot_lt N r m) _ (fun b => ?_) (hB_M r m)
    dsimp only [x, normWitnessAssign, bSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn r m]
  · intro k l; refine vfSlotVal_eq_of_witIntVal N _ x hbool (aiSlot_lt N k l) _ (fun b => ?_) (hA_M (I k) l)
    dsimp only [x, normWitnessAssign, aiSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair (two_n_sub_one_pos N) k l]
  · intro k m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (biSlot_lt N k m) _ (fun b => ?_) (hB_M (I k) m)
    dsimp only [x, normWitnessAssign, biSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn k m]
  · refine vfSlotVal_eq_of_witIntVal N _ x hbool (deltaSlot_lt N) _ (fun b => ?_) hΔ_M
    dsimp only [x, normWitnessAssign, deltaSlot]; rw [flatAssign_mkVar]; rfl
  · intro k l; refine vfSlotVal_eq_of_witIntVal N _ x hbool (cSlot_lt N k l) _ (fun b => ?_) (hC_M k l)
    dsimp only [x, normWitnessAssign, cSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair (two_n_sub_one_pos N) k l]
  · intro k m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (cbSlot_lt N k m) _ (fun b => ?_) (hCB_M k m)
    dsimp only [x, normWitnessAssign, cbSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn k m]
  · intro k m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (xSlot_lt N k m) _ (fun b => ?_) (hX_M k m)
    dsimp only [x, normWitnessAssign, xSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn k m]
  · intro r m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (dbSlot_lt N r m) _ (fun b => ?_) (hDB_M r m)
    dsimp only [x, normWitnessAssign, dbSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn r m]
  · intro r m; refine vfSlotVal_eq_of_witIntVal N _ x hbool (wSlot_lt N r m) _ (fun b => ?_) (hW_M r m)
    dsimp only [x, normWitnessAssign, wSlot]; rw [flatAssign_mkVar]; dsimp only [normWitnessValFn]
    rw [finUnpair_finPair hW_pos, finUnpair_finPair N.hn r m]

private lemma complete_oneHotFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ oneHotFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨_, hpar, hdep, hpE, hcE, _, hside, hsign, hselI, hcycL, hcyc, _, _, _⟩ := hvals
  have hOH : ∀ {K : ℕ} (f : Fin K → Fin (varCount N)) (hf : ∀ q, (f q).1 < boolVarCount N)
      (q₀ : Fin K), (∀ q, vfBVal x (f q) = decide (q = q₀)) → (oneHot f).eval x := by
    intro K f hf q₀ hq
    rw [oneHot_eval_iff f (fun q => vfBVal x (f q)) x (fun q => vfBVal_spec x hbool (f q) (hf q))]
    refine ⟨q₀, by dsimp only; rw [hq q₀]; simp, fun q h => ?_⟩
    dsimp only at h
    rw [hq q] at h
    exact of_decide_eq_true h
  unfold oneHotFs at hφ
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_singleton] at hφ
  rcases hφ with ((((((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨pIdx, rfl⟩) |
    ⟨tag, α, β, rfl⟩) | ⟨k, rfl⟩) | rfl) | ⟨k, rfl⟩)
  · exact hOH _ (parentVar_lt N j) _ (hpar j)
  · exact hOH _ (depthVar_lt N j) _ (hdep j)
  · exact hOH _ (pEdgeVar_lt N j) _ (hpE j)
  · exact hOH _ (cEdgeVar_lt N j) _ (hcE j)
  · exact hOH _ (sideIdxVar_lt N pIdx) _ (hside pIdx)
  · exact hOH _ (signVar_lt N tag α β) _ (hsign tag α β)
  · exact hOH _ (selectIVar_lt N k) _ (hselI k)
  · exact hOH _ (cycLenVar_lt N) _ hcycL
  · exact hOH _ (cycVar_lt N k) _ (hcyc k)

private lemma complete_treeFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ treeFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨_, hpar, hdep, hpE, hcE, _, _, _, _, _, _, _, _, _⟩ := hvals
  unfold treeFs at hφ
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, List.mem_map, decide_eq_true_eq] at hφ
  rcases hφ with ((rfl | ⟨j, hj0, p, dp, dj, rfl⟩) | ⟨j, α, rfl⟩) | ⟨j, α, rfl⟩
  · rw [vfBVal_varEqBool x hbool _ true (depthVar_lt N _ _), hdep, decide_eq_true_iff]
    exact Fin.ext T.depth_root.symm
  · split_ifs with hlt
    · simp [QFFormula.eval]
    · rw [imp3_eval]
      intro h1 h2 h3
      have hp_eq := of_decide_eq_true (by
        have := (vfBVal_varEqBool x hbool _ true (parentVar_lt N j p)).mp
          (by simpa [vfBVal_varEqBool x hbool _ true (parentVar_lt N j p)] using varEqBool_eval _ true x |>.mpr h1)
        rwa [hpar] at this)
      have hdp_eq := of_decide_eq_true (by
        have := (vfBVal_varEqBool x hbool _ true (depthVar_lt N p dp)).mp
          (by simpa [vfBVal_varEqBool x hbool _ true (depthVar_lt N p dp)] using varEqBool_eval _ true x |>.mpr h2)
        rwa [hdep] at this)
      have hdj_eq := of_decide_eq_true (by
        have := (vfBVal_varEqBool x hbool _ true (depthVar_lt N j dj)).mp
          (by simpa [vfBVal_varEqBool x hbool _ true (depthVar_lt N j dj)] using varEqBool_eval _ true x |>.mpr h3)
        rwa [hdep] at this)
      have hj0' : (⟨j.1, j.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
        fun h => hj0 (congrArg Fin.val h)
      have hdlt := T.depth_parent_lt ⟨j.1, j.2⟩ hj0'
      have hdp' : dp = T.depth (T.parent ⟨j.1, j.2⟩) := by rw [hdp_eq, hp_eq]
      have hdp_val : dp.1 = (T.depth (T.parent ⟨j.1, j.2⟩)).1 := congrArg Fin.val hdp'
      have hdj_val : dj.1 = (T.depth ⟨j.1, j.2⟩).1 := congrArg Fin.val hdj_eq
      omega
  · rw [imp1_eval]
    intro h1
    have hα : α = globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ := by
      have hb := (vfBVal_varEqBool x hbool _ true (pEdgeVar_lt N j α)).mp
        ((varEqBool_eval _ true x).mpr h1)
      rw [hpE] at hb
      exact of_decide_eq_true hb
    rw [vfBVal_varEqBool x hbool _ true (parentVar_lt N j _), hpar, decide_eq_true_iff]
    rw [hα, ownerPiece_globalEdgeIdxC]
  · split_ifs with hown
    · simp [QFFormula.eval]
    · rw [vfBVal_varEqBool x hbool _ false (cEdgeVar_lt N j α), hcE]
      simp only [decide_eq_false_iff_not]
      intro heq
      apply hown
      rw [heq, ownerPiece_globalEdgeIdxC]

private lemma complete_zFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ zFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, hpE, hcE, _, _, _, _, _, _, _, _, _⟩ := hvals
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, hzMidRe, hzMidIm, hzProdRe, hzProdIm, hpref, hsuff, hother,
    _, _, _, _, _, _, _, _, _, _⟩ := hiv
  set vSlot := vfSlotVal N x
  set z := T.toContactTree.stdZ
  unfold zFs at hφ
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_flatMap,
    List.mem_filter, List.mem_finRange, true_and, List.mem_map, decide_eq_true_eq] at hφ
  rcases hφ with ((((((((rfl | rfl) | ⟨j, hj0, αp, b, _, rfl⟩) | ⟨j, hj0, kc, b, _, rfl⟩) |
    ⟨i, j, rfl | rfl⟩) | rfl) | ⟨m, rfl⟩) | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (zReSlot_lt N _)) vSlot (by simp)]
    simp only [List.map_nil, List.sum_nil, zero_add]
    rw [hzRe ⟨0, N.hn⟩]; dsimp only [z]; rw [ContactTree.stdZ_root]; rfl
  · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (zImSlot_lt N _)) vSlot (by simp)]
    simp only [List.map_nil, List.sum_nil, zero_add]
    rw [hzIm ⟨0, N.hn⟩]; dsimp only [z]; rw [ContactTree.stdZ_root]; rfl
  · rw [imp2_eval]
    intro h1 h2
    have hα : αp = globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
        ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ := by
      have hb := (vfBVal_varEqBool x hbool _ true (pEdgeVar_lt N j αp)).mp
        ((varEqBool_eval _ true x).mpr h1)
      rw [hpE] at hb
      exact of_decide_eq_true hb
    have hb_eq : τ (ownerPiece N αp) = b := by
      have hb := (vfBVal_varEqBool x hbool _ b (tauVar_lt N (ownerPiece N αp))).mp
        ((varEqBool_eval _ b x).mpr h2)
      rwa [hτ] at hb
    have hown : ownerPiece N αp = ⟨(T.parent ⟨j.1, j.2⟩).1, (T.parent ⟨j.1, j.2⟩).2⟩ := by
      rw [hα, ownerPiece_globalEdgeIdxC]; rfl
    have heP : condReflectEdge N αp b = T.toContactTree.psiEdge ⟨j.1, j.2⟩ := by
      rw [← hb_eq, condReflectEdge_eq_edgeAt N τ αp, hα, edgeAt_globalEdgeIdxC]
      exact withRefl_edge_get_congr N τ rfl rfl
    simp only [QFFormula.eval]
    constructor
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (zMidReSlot_lt N j)) vSlot (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hSlot _ (zReSlot_lt N _)
        · exact hSlot _ (zImSlot_lt N _))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hzMidRe j, hzRe, hzIm, heP, hown]
      simp [GaussianInt.mul_re]; ring
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (zMidImSlot_lt N j)) vSlot (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hSlot _ (zImSlot_lt N _)
        · exact hSlot _ (zReSlot_lt N _))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hzMidIm j, hzRe, hzIm, heP, hown]
      simp [GaussianInt.mul_im]; ring
  · rw [imp2_eval]
    intro h1 h2
    have hkc : globalEdgeIdxC N j kc = globalEdgeIdxC N j
        ⟨(T.childEdge ⟨j.1, j.2⟩).1, by
          rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩ := by
      have hb := (vfBVal_varEqBool x hbool _ true (cEdgeVar_lt N j _)).mp
        ((varEqBool_eval _ true x).mpr h1)
      rw [hcE] at hb
      exact of_decide_eq_true hb
    have hkc' : kc.1 = (T.childEdge ⟨j.1, j.2⟩).1 :=
      congrArg Fin.val (globalEdgeIdxC_inj_local N j _ _ hkc)
    have hb_eq : τ j = b := by
      have hb := (vfBVal_varEqBool x hbool _ b (tauVar_lt N j)).mp ((varEqBool_eval _ b x).mpr h2)
      rwa [hτ] at hb
    have heC : condReflectEdge N (globalEdgeIdxC N j kc) b = T.toContactTree.chiEdge ⟨j.1, j.2⟩ := by
      rw [← hb_eq, condReflectEdge_globalEdgeIdxC_eq_get N τ j kc]
      exact withRefl_edge_get_congr N τ rfl hkc'
    have hj0' : (⟨j.1, j.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
      fun h => hj0 (congrArg Fin.val h)
    have hpeq : T.toContactTree.parent ⟨j.1, j.2⟩ = T.parent ⟨j.1, j.2⟩ := rfl
    simp only [QFFormula.eval]
    constructor
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (zReSlot_lt N j)) vSlot (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hSlot _ (zMidReSlot_lt N j)
        · exact hSlot _ (zMidImSlot_lt N j))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hzRe j, hzMidRe j, hzMidIm j, heC]
      dsimp only [z]
      rw [ContactTree.stdZ_child T.toContactTree ⟨j.1, j.2⟩ hj0', hpeq]
      simp [GaussianInt.mul_re, GaussianInt.neg_re, GaussianInt.neg_im,
        GaussianInt.conj_re, GaussianInt.conj_im]
      ring
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (zImSlot_lt N j)) vSlot (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hSlot _ (zMidImSlot_lt N j)
        · exact hSlot _ (zMidReSlot_lt N j))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hzIm j, hzMidRe j, hzMidIm j, heC]
      dsimp only [z]
      rw [ContactTree.stdZ_child T.toContactTree ⟨j.1, j.2⟩ hj0', hpeq]
      simp [GaussianInt.mul_im, GaussianInt.neg_re, GaussianInt.neg_im,
        GaussianInt.conj_re, GaussianInt.conj_im]
      ring
  · rw [intSumMulEq_eval _ _ true _ x vSlot (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨hSlot _ (zReSlot_lt N i), hSlot _ (zReSlot_lt N j)⟩
      · exact ⟨hSlot _ (zImSlot_lt N i), hSlot _ (zImSlot_lt N j)⟩)
      (hSlot _ (zProdReSlot_lt N i j))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ↓reduceIte,
      one_mul, hzRe, hzIm, hzProdRe]
    simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im]
  · simp only [QFFormula.eval, QFAtom.eval]
    rw [polySub_eval, polySub_eval, polyMul_eval, polyMul_eval, polyScale_eval,
      hSlot _ (zReSlot_lt N i), hSlot _ (zImSlot_lt N j),
      hSlot _ (zImSlot_lt N i), hSlot _ (zReSlot_lt N j),
      hSlot _ (zProdImSlot_lt N i j), hzRe, hzRe, hzIm, hzIm, hzProdIm]
    simp [GaussianInt.mul_im, GaussianInt.conj_re, GaussianInt.conj_im]
    ring
  · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (prefNsSlot_lt N 0)) vSlot (by simp)]
    simp [hpref]
  · rw [intMulEq_eval _ _ _ _ x _ _ _ (hSlot _ (prefNsSlot_lt N _))
      (hSlot _ (zProdReSlot_lt N m m)) (hSlot _ (prefNsSlot_lt N _))]
    rw [hpref, hzProdRe, hpref]
    have hns : ((z ⟨m.1, m.2⟩).conj * z ⟨m.1, m.2⟩).re = ((z ⟨m.1, m.2⟩).normSq : ℤ) := by
      simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im, GaussianInt.normSq]; ring
    rw [hns]
    have hsingle : ((z ⟨m.1, m.2⟩).normSq : ℤ) =
        ∏ m' : Fin N.n, if m'.1 = m.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1 := by
      rw [Finset.prod_eq_single m]
      · simp
      · intro m' _ hne; have : m'.1 ≠ m.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => arg 2; rw [hsingle]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m' _
    change (if m'.1 < m.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1) *
        (if m'.1 = m.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1) =
      if m'.1 < m.1 + 1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1
    by_cases h1 : m'.1 < m.1
    · have h2 : m'.1 ≠ m.1 := by omega
      have h3 : m'.1 < m.1 + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : m'.1 = m.1
      · simp [h2]
      · have h3 : ¬ (m'.1 < m.1 + 1) := by omega
        simp [h1, h2, h3]
  · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (suffNsSlot_lt N _)) vSlot (by simp)]
    simp only [List.map_nil, List.sum_nil, zero_add, hsuff]
    refine Finset.prod_eq_one fun m _ => ?_
    have : ¬ (N.n ≤ m.1) := by have := m.2; omega
    simp [this]
  · rw [intMulEq_eval _ _ _ _ x _ _ _ (hSlot _ (zProdReSlot_lt N m m))
      (hSlot _ (suffNsSlot_lt N _)) (hSlot _ (suffNsSlot_lt N _))]
    rw [hzProdRe, hsuff, hsuff]
    have hns : ((z ⟨m.1, m.2⟩).conj * z ⟨m.1, m.2⟩).re = ((z ⟨m.1, m.2⟩).normSq : ℤ) := by
      simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im, GaussianInt.normSq]; ring
    rw [hns]
    have hsingle : ((z ⟨m.1, m.2⟩).normSq : ℤ) =
        ∏ m' : Fin N.n, if m'.1 = m.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1 := by
      rw [Finset.prod_eq_single m]
      · simp
      · intro m' _ hne; have : m'.1 ≠ m.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => arg 1; rw [hsingle]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m' _
    change (if m'.1 = m.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1) *
        (if m.1 + 1 ≤ m'.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1) =
      if m.1 ≤ m'.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1
    by_cases h1 : m'.1 = m.1
    · simp [h1]
    · by_cases h2 : m.1 + 1 ≤ m'.1
      · have h3 : m.1 ≤ m'.1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (m.1 ≤ m'.1) := by omega
        simp [h1, h2, h3]
  · rw [intMulEq_eval _ _ _ _ x _ _ _ (hSlot _ (prefNsSlot_lt N _))
      (hSlot _ (suffNsSlot_lt N _)) (hSlot _ (otherNsSlot_lt N m))]
    rw [hpref, hsuff, hother]
    unfold otherNormSq
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m' _
    change (if m'.1 < m.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1) *
        (if m.1 + 1 ≤ m'.1 then ((z ⟨m'.1, m'.2⟩).normSq : ℤ) else 1) =
      if m' = m then 1 else ((z ⟨m'.1, m'.2⟩).normSq : ℤ)
    by_cases heq : m' = m
    · subst heq; simp
    · have hne : m'.1 ≠ m.1 := fun h => heq (Fin.ext h)
      have hlt_or : m'.1 < m.1 ∨ m.1 + 1 ≤ m'.1 := by omega
      rcases hlt_or with hlt | hgt
      · have hnot : ¬ (m.1 + 1 ≤ m'.1) := by omega
        simp [heq, hlt, hnot]
      · have hnot : ¬ (m'.1 < m.1) := by omega
        simp [heq, hnot, hgt]

private lemma complete_matrixRowsFs_contact (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ idx : Fin (N.n - 1), ∀ αp : Fin N.numEdges,
      ∀ kc : Fin (N.pieces ⟨idx.1 + 1, by omega⟩).edges.length, ∀ bp bc : Bool,
      let j : Fin N.n := ⟨idx.1 + 1, by omega⟩
      let p := ownerPiece N αp
      let αc := globalEdgeIdxC N j kc
      let eP := condReflectEdge N αp bp
      let eC := condReflectEdge N αc bc
      let r0 : Fin (refinedNumRows N) := ⟨4 * idx.1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
      let r1 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
      let r2 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 2, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
      let r3 : Fin (refinedNumRows N) := ⟨4 * idx.1 + 3, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
      (imp4 (pEdgeVar N j αp) true (cEdgeVar N j αc) true (tauVar N p) bp (tauVar N j) bc
        (.and (diffDotRowLinEq N r0 (GaussianInt.I * eP.vec) p p eP.a j eC.a 0)
        (.and (diffDotRowLinEq N r1 (GaussianInt.I * eP.vec) p j eC.a p eP.a 0)
        (.and (diffDotRowLinEq N r2 eP.vec p j eC.a p eP.a (-1))
              (diffDotRowLinEq N r3 eP.vec p p eP.b j eC.b (-1)))))).eval x := by
  intro x idx αp kc bp bc j p αc eP eC r0 r1 r2 r3
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, hpE, hcE, _, _, _, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, hzProdRe, hzProdIm, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  rw [imp4_eval]
  intro h1 h2 h3 h4
  have hαp : αp = globalEdgeIdxC N (T.parent ⟨j.1, j.2⟩)
      ⟨(T.parentEdge ⟨j.1, j.2⟩).1, by
        rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨j.1, j.2⟩).2⟩ := by
    have hb := vfBVal_eq_of_ite x _ true h1
    rw [hpE] at hb
    exact of_decide_eq_true hb
  have hαc : αc = globalEdgeIdxC N j
      ⟨(T.childEdge ⟨j.1, j.2⟩).1, by
        rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨j.1, j.2⟩).2⟩ := by
    have hb := vfBVal_eq_of_ite x _ true h2
    rw [hcE] at hb
    exact of_decide_eq_true hb
  have hp_eq : p = ⟨(T.parent ⟨j.1, j.2⟩).1, (T.parent ⟨j.1, j.2⟩).2⟩ := by
    dsimp only [p]; rw [hαp, ownerPiece_globalEdgeIdxC]; rfl
  have hbp : bp = τ p := ((hτ p).symm.trans (vfBVal_eq_of_ite x _ bp h3)).symm
  have hbc : bc = τ j := ((hτ j).symm.trans (vfBVal_eq_of_ite x _ bc h4)).symm
  have heP_eq : eP = T.toContactTree.psiEdge ⟨j.1, j.2⟩ := by
    dsimp only [eP]; rw [hbp, condReflectEdge_eq_edgeAt N τ αp, hαp, edgeAt_globalEdgeIdxC]
    exact withRefl_edge_get_congr N τ rfl rfl
  have hkc_eq : kc.1 = (T.childEdge ⟨j.1, j.2⟩).1 :=
    congrArg Fin.val (globalEdgeIdxC_inj_local N j _ _ hαc)
  have heC_eq : eC = T.toContactTree.chiEdge ⟨j.1, j.2⟩ := by
    dsimp only [eC, αc]; rw [hbc, condReflectEdge_globalEdgeIdxC_eq_get N τ j kc]
    exact withRefl_edge_get_congr N τ rfl hkc_eq
  have hget0 := refinedIntRows_get_contact N τ T.toContactTree T.toContactTree.stdZ sides st idx 0
  have hget1 := refinedIntRows_get_contact N τ T.toContactTree T.toContactTree.stdZ sides st idx 1
  have hget2 := refinedIntRows_get_contact N τ T.toContactTree T.toContactTree.stdZ sides st idx 2
  have hget3 := refinedIntRows_get_contact N τ T.toContactTree T.toContactTree.stdZ sides st idx 3
  have hgI_assoc : ∀ z0 : GaussianInt,
      (GaussianInt.I * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec) * z0 =
        GaussianInt.I * z0 * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec := fun z0 => by
    apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
  have hg_comm : ∀ z0 : GaussianInt,
      (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec * z0 =
        z0 * (T.toContactTree.psiEdge ⟨j.1, j.2⟩).vec := fun z0 => by
    apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
  have hrw0 : (⟨r0.1, by rw [refinedIntRows_length]; exact r0.2⟩ :
      Fin (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).length) =
      ⟨(4 * idx.1 + (0 : Fin 4).1), by rw [refinedIntRows_length]; unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
    Fin.ext (by simp [r0])
  have hrw1 : (⟨r1.1, by rw [refinedIntRows_length]; exact r1.2⟩ :
      Fin (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).length) =
      ⟨(4 * idx.1 + (1 : Fin 4).1), by rw [refinedIntRows_length]; unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
    Fin.ext (by simp [r1])
  have hrw2 : (⟨r2.1, by rw [refinedIntRows_length]; exact r2.2⟩ :
      Fin (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).length) =
      ⟨(4 * idx.1 + (2 : Fin 4).1), by rw [refinedIntRows_length]; unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
    Fin.ext (by simp [r2])
  have hrw3 : (⟨r3.1, by rw [refinedIntRows_length]; exact r3.2⟩ :
      Fin (refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).length) =
      ⟨(4 * idx.1 + (3 : Fin 4).1), by rw [refinedIntRows_length]; unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩ :=
    Fin.ext (by simp [r3])
  simp only [QFFormula.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p _ _ _ _ _ x (vfSlotVal N x)
      hSlot hzRe hzIm hzProdRe hzProdIm]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [ha_eq r0 k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r0 k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r0.1, by rw [refinedIntRows_length]; exact r0.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hrw0, hget0]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hgI_assoc]; rfl
    · rw [hb_eq r0 m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r0 m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r0.1, by rw [refinedIntRows_length]; exact r0.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hrw0, hget0]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hgI_assoc]; rfl
  · rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p _ _ _ _ _ x (vfSlotVal N x)
      hSlot hzRe hzIm hzProdRe hzProdIm]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [ha_eq r1 k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r1 k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r1.1, by rw [refinedIntRows_length]; exact r1.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hrw1, hget1]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hgI_assoc]; rfl
    · rw [hb_eq r1 m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r1 m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r1.1, by rw [refinedIntRows_length]; exact r1.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hrw1, hget1]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hgI_assoc]; rfl
  · rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p _ _ _ _ _ x (vfSlotVal N x)
      hSlot hzRe hzIm hzProdRe hzProdIm]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [ha_eq r2 k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r2 k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r2.1, by rw [refinedIntRows_length]; exact r2.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hrw2, hget2]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hg_comm]; rfl
    · rw [hb_eq r2 m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r2 m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r2.1, by rw [refinedIntRows_length]; exact r2.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hrw2, hget2]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hg_comm]; rfl
  · rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ p _ _ _ _ _ x (vfSlotVal N x)
      hSlot hzRe hzIm hzProdRe hzProdIm]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [ha_eq r3 k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r3 k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r3.1, by rw [refinedIntRows_length]; exact r3.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hrw3, hget3]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hg_comm]; rfl
    · rw [hb_eq r3 m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r3 m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r3.1, by rw [refinedIntRows_length]; exact r3.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hrw3, hget3]; simp only [List.get_eq_getElem]
      rw [heP_eq, heC_eq, hp_eq, hg_comm]; rfl

private lemma complete_matrixRowsFs_sep (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ pIdx : Fin N.triPairs.length, ∀ owner : Bool, ∀ sideIdx : Fin 3, ∀ bi bj : Bool,
      let tp := N.triPairs.get pIdx
      let Δi := condReflectTri N tp.i tp.ti bi
      let Δj := condReflectTri N tp.j tp.tj bj
      (imp4 (sideOwnerVar N pIdx) owner (sideIdxVar N pIdx sideIdx) true
        (tauVar N tp.i) bi (tauVar N tp.j) bj
        (vfBigAnd ((List.finRange 3).map fun q =>
          let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
            unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
          if !owner then
            diffDotRowLinEq N r (-GaussianInt.I * Δi.sideVec sideIdx) tp.i
              tp.j (Δj.v q) tp.i (Δi.v sideIdx) 0
          else
            diffDotRowLinEq N r (-GaussianInt.I * Δj.sideVec sideIdx) tp.j
              tp.i (Δi.v q) tp.j (Δj.v sideIdx) 0))).eval x := by
  intro x pIdx owner sideIdx bi bj tp Δi Δj
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, _, _, hsown, hsidx, _, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, hzProdRe, hzProdIm, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  rw [imp4_eval]
  intro h1 h2 h3 h4
  let pIdx' : Fin (N.withRefl τ).triPairs.length :=
    ⟨pIdx.1, by rw [N.withRefl_triPairs_length]; exact pIdx.2⟩
  have hown : owner = (sides pIdx').1 := by
    have hb := vfBVal_eq_of_ite x _ owner h1
    rw [hsown] at hb
    exact hb.symm
  have hside : sideIdx = (sides pIdx').2 := by
    have hb := vfBVal_eq_of_ite x _ true h2
    rw [hsidx] at hb
    exact of_decide_eq_true hb
  have hbi : bi = τ tp.i := ((hτ tp.i).symm.trans (vfBVal_eq_of_ite x _ bi h3)).symm
  have hbj : bj = τ tp.j := ((hτ tp.j).symm.trans (vfBVal_eq_of_ite x _ bj h4)).symm
  have htp_get := withRefl_triPairs_get N τ pIdx
  dsimp only at htp_get
  have hΔi_eq : Δi = ((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').i).triangles.get
      ((N.withRefl τ).triPairs.get pIdx').ti := by
    dsimp only [Δi, tp]
    rw [hbi, condReflectTri_eq_withRefl N τ]
    exact withRefl_tri_get_congr N τ htp_get.1.symm htp_get.2.2.1.symm
  have hΔj_eq : Δj = ((N.withRefl τ).pieces ((N.withRefl τ).triPairs.get pIdx').j).triangles.get
      ((N.withRefl τ).triPairs.get pIdx').tj := by
    dsimp only [Δj, tp]
    rw [hbj, condReflectTri_eq_withRefl N τ]
    exact withRefl_tri_get_congr N τ htp_get.2.1.symm htp_get.2.2.2.symm
  rw [vfBigAnd_eval]
  intro φ hφ
  rw [List.mem_map] at hφ
  rcases hφ with ⟨q, _, rfl⟩
  let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
    unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
  have hget := refinedIntRows_get_sep N τ T.toContactTree T.toContactTree.stdZ sides st pIdx q
  dsimp only at hget
  have hg_assoc : ∀ (v : GaussianInt) (z0 : GaussianInt),
      (-GaussianInt.I * v) * z0 = -GaussianInt.I * z0 * v := fun v z0 => by
    apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
  cases h_own_val : (sides pIdx').1
  · have hno : (!owner) = true := by rw [hown, h_own_val]; rfl
    rw [if_pos hno]
    rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ tp.i _ _ _ _ _ x (vfSlotVal N x)
      hSlot hzRe hzIm hzProdRe hzProdIm]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [ha_eq r k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hget, h_own_val]
      rw [← hside, ← hΔi_eq, ← hΔj_eq, ← htp_get.1, ← htp_get.2.1, hg_assoc]
      rfl
    · rw [hb_eq r m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hget, h_own_val]
      rw [← hside, ← hΔi_eq, ← hΔj_eq, ← htp_get.1, ← htp_get.2.1, hg_assoc]
      rfl
  · have hno : ¬((!owner) = true) := by rw [hown, h_own_val]; decide
    rw [if_neg hno]
    rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ tp.j _ _ _ _ _ x (vfSlotVal N x)
      hSlot hzRe hzIm hzProdRe hzProdIm]
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [ha_eq r k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st r k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hget, h_own_val]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← hside, ← hΔi_eq, ← hΔj_eq, ← htp_get.1, ← htp_get.2.1, hg_assoc]
      rfl
    · rw [hb_eq r m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st r m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨r.1, by rw [refinedIntRows_length]; exact r.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hget, h_own_val]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← hside, ← hΔi_eq, ← hΔj_eq, ← htp_get.1, ← htp_get.2.1, hg_assoc]
      rfl

private lemma complete_sign_cell_0 (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (α β : Fin N.numEdges) (bα bβ : Bool) (sFin : Fin 3) (q : Fin 2) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * (0 : Fin 5).1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * (0 : Fin 5).1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match s with
      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
    (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N 0 α β sFin) true
      (diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ)).eval x := by
  intro x iα iβ eα eβ r s
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, _, _, _, _, hsign, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, _, _, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  dsimp only
  rw [imp3_eval]
  intro h1 h2 h3
  have hbα : bα = τ iα := ((hτ iα).symm.trans (vfBVal_eq_of_ite x _ bα h1)).symm
  have hbβ : bβ = τ iβ := ((hτ iβ).symm.trans (vfBVal_eq_of_ite x _ bβ h2)).symm
  have hs_eq : fin3ToSign3 sFin = st.sx α β := by
    have hb := vfBVal_eq_of_ite x _ true h3
    rw [hsign] at hb
    exact (congrArg fin3ToSign3 (of_decide_eq_true hb)).trans (fin3ToSign3_toFin3 _)
  have heα_eq : eα = edgeAt N τ α := by
    dsimp only [eα]; rw [hbα]; exact condReflectEdge_eq_edgeAt N τ α
  have heβ_eq : eβ = edgeAt N τ β := by
    dsimp only [eβ]; rw [hbβ]; exact condReflectEdge_eq_edgeAt N τ β
  have hget := refinedIntRows_get_sign N τ T.toContactTree T.toContactTree.stdZ sides st α β 0 q
  dsimp only at hget
  simp only [Fin.val_zero, ↓reduceIte] at hget
  have hrw_get : ∀ k m,
      vfSlotVal N x (aSlot N r k) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ 1 (ownerPiece N α) (edgeAt N τ α).a
          (ownerPiece N β) (edgeAt N τ β).a (st.sx α β))[q.1]'(by
            rw [intSignPairRows_length]; exact q.2)).a ⟨k.1, k.2⟩ ∧
      vfSlotVal N x (bSlot N r m) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ 1 (ownerPiece N α) (edgeAt N τ α).a
          (ownerPiece N β) (edgeAt N τ β).a (st.sx α β))[q.1]'(by
            rw [intSignPairRows_length]; exact q.2)).bNum ⟨m.1, m.2⟩ := fun k m =>
    ⟨(ha_eq r k).trans (congrArg (fun row => IntPolytopeRow.a row ⟨k.1, k.2⟩) hget),
     (hb_eq r m).trans (congrArg (fun row => IntPolytopeRow.bNum row ⟨m.1, m.2⟩) hget)⟩
  dsimp only [s]
  rw [diffDotRowConstsEq_eval N τ T.toContactTree.stdZ _ 1 _ _ _ _ _ x (vfSlotVal N x) hSlot hzRe hzIm, hs_eq]
  cases hsv : st.sx α β <;> fin_cases q <;> constructor
  all_goals
    first
    | (intro k; have hg := (hrw_get k ⟨0, N.hn⟩).1;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq]; exact hg)
    | (intro m; have hg := (hrw_get ⟨0, two_n_sub_one_pos N⟩ m).2;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq]; exact hg)

private lemma complete_sign_cell_1 (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (α β : Fin N.numEdges) (bα bβ : Bool) (sFin : Fin 3) (q : Fin 2) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * (1 : Fin 5).1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * (1 : Fin 5).1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match s with
      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
    (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N 1 α β sFin) true
      (diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ)).eval x := by
  intro x iα iβ eα eβ r s
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, _, _, _, _, hsign, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, _, _, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  dsimp only
  rw [imp3_eval]
  intro h1 h2 h3
  have hbα : bα = τ iα := ((hτ iα).symm.trans (vfBVal_eq_of_ite x _ bα h1)).symm
  have hbβ : bβ = τ iβ := ((hτ iβ).symm.trans (vfBVal_eq_of_ite x _ bβ h2)).symm
  have hs_eq : fin3ToSign3 sFin = st.sy α β := by
    have hb := vfBVal_eq_of_ite x _ true h3
    rw [hsign] at hb
    exact (congrArg fin3ToSign3 (of_decide_eq_true hb)).trans (fin3ToSign3_toFin3 _)
  have heα_eq : eα = edgeAt N τ α := by
    dsimp only [eα]; rw [hbα]; exact condReflectEdge_eq_edgeAt N τ α
  have heβ_eq : eβ = edgeAt N τ β := by
    dsimp only [eβ]; rw [hbβ]; exact condReflectEdge_eq_edgeAt N τ β
  have hget := refinedIntRows_get_sign N τ T.toContactTree T.toContactTree.stdZ sides st α β 1 q
  dsimp only at hget
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hget
  have hrw_get : ∀ k m,
      vfSlotVal N x (aSlot N r k) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ GaussianInt.I (ownerPiece N α) (edgeAt N τ α).a
          (ownerPiece N β) (edgeAt N τ β).a (st.sy α β))[q.1]'(by
            rw [intSignPairRows_length]; exact q.2)).a ⟨k.1, k.2⟩ ∧
      vfSlotVal N x (bSlot N r m) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ GaussianInt.I (ownerPiece N α) (edgeAt N τ α).a
          (ownerPiece N β) (edgeAt N τ β).a (st.sy α β))[q.1]'(by
            rw [intSignPairRows_length]; exact q.2)).bNum ⟨m.1, m.2⟩ := fun k m =>
    ⟨(ha_eq r k).trans (congrArg (fun row => IntPolytopeRow.a row ⟨k.1, k.2⟩) hget),
     (hb_eq r m).trans (congrArg (fun row => IntPolytopeRow.bNum row ⟨m.1, m.2⟩) hget)⟩
  dsimp only [s]
  rw [diffDotRowConstsEq_eval N τ T.toContactTree.stdZ _ GaussianInt.I _ _ _ _ _ x (vfSlotVal N x) hSlot hzRe hzIm, hs_eq]
  cases hsv : st.sy α β <;> fin_cases q <;> constructor
  all_goals
    first
    | (intro k; have hg := (hrw_get k ⟨0, N.hn⟩).1;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq]; exact hg)
    | (intro m; have hg := (hrw_get ⟨0, two_n_sub_one_pos N⟩ m).2;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq]; exact hg)

private lemma complete_sign_cell_2 (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (α β : Fin N.numEdges) (bα bβ : Bool) (sFin : Fin 3) (q : Fin 2) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * (2 : Fin 5).1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * (2 : Fin 5).1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match s with
      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
    (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N 2 α β sFin) true
      (diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ)).eval x := by
  intro x iα iβ eα eβ r s
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, _, _, _, _, hsign, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, hzProdRe, hzProdIm, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  dsimp only
  rw [imp3_eval]
  intro h1 h2 h3
  have hbα : bα = τ iα := ((hτ iα).symm.trans (vfBVal_eq_of_ite x _ bα h1)).symm
  have hbβ : bβ = τ iβ := ((hτ iβ).symm.trans (vfBVal_eq_of_ite x _ bβ h2)).symm
  have hs_eq : fin3ToSign3 sFin = st.sPerp α β := by
    have hb := vfBVal_eq_of_ite x _ true h3
    rw [hsign] at hb
    exact (congrArg fin3ToSign3 (of_decide_eq_true hb)).trans (fin3ToSign3_toFin3 _)
  have heα_eq : eα = edgeAt N τ α := by
    dsimp only [eα]; rw [hbα]; exact condReflectEdge_eq_edgeAt N τ α
  have heβ_eq : eβ = edgeAt N τ β := by
    dsimp only [eβ]; rw [hbβ]; exact condReflectEdge_eq_edgeAt N τ β
  have hget := refinedIntRows_get_sign N τ T.toContactTree T.toContactTree.stdZ sides st α β 2 q
  dsimp only at hget
  simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hget
  have hrw_get : ∀ k m,
      vfSlotVal N x (aSlot N r k) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ
          (-GaussianInt.I * (T.toContactTree.stdZ (ownerPiece N β) * (edgeAt N τ β).vec))
          (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).a
          (st.sPerp α β))[q.1]'(by rw [intSignPairRows_length]; exact q.2)).a ⟨k.1, k.2⟩ ∧
      vfSlotVal N x (bSlot N r m) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ
          (-GaussianInt.I * (T.toContactTree.stdZ (ownerPiece N β) * (edgeAt N τ β).vec))
          (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).a
          (st.sPerp α β))[q.1]'(by rw [intSignPairRows_length]; exact q.2)).bNum ⟨m.1, m.2⟩ := fun k m =>
    ⟨(ha_eq r k).trans (congrArg (fun row => IntPolytopeRow.a row ⟨k.1, k.2⟩) hget),
     (hb_eq r m).trans (congrArg (fun row => IntPolytopeRow.bNum row ⟨m.1, m.2⟩) hget)⟩
  have hg_comm : -GaussianInt.I * (edgeAt N τ β).vec * T.toContactTree.stdZ iβ =
      -GaussianInt.I * (T.toContactTree.stdZ iβ * (edgeAt N τ β).vec) := by
    apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
  dsimp only [s]
  rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x (vfSlotVal N x)
    hSlot hzRe hzIm hzProdRe hzProdIm, hs_eq]
  cases hsv : st.sPerp α β <;> fin_cases q <;> constructor
  all_goals
    first
    | (intro k; have hg := (hrw_get k ⟨0, N.hn⟩).1;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq, hg_comm]; exact hg)
    | (intro m; have hg := (hrw_get ⟨0, two_n_sub_one_pos N⟩ m).2;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq, hg_comm]; exact hg)

private lemma complete_sign_cell_3 (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (α β : Fin N.numEdges) (bα bβ : Bool) (sFin : Fin 3) (q : Fin 2) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * (3 : Fin 5).1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * (3 : Fin 5).1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match s with
      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
    (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N 3 α β sFin) true
      (diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ)).eval x := by
  intro x iα iβ eα eβ r s
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, _, _, _, _, hsign, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, hzProdRe, hzProdIm, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  dsimp only
  rw [imp3_eval]
  intro h1 h2 h3
  have hbα : bα = τ iα := ((hτ iα).symm.trans (vfBVal_eq_of_ite x _ bα h1)).symm
  have hbβ : bβ = τ iβ := ((hτ iβ).symm.trans (vfBVal_eq_of_ite x _ bβ h2)).symm
  have hs_eq : fin3ToSign3 sFin = st.sParA α β := by
    have hb := vfBVal_eq_of_ite x _ true h3
    rw [hsign] at hb
    exact (congrArg fin3ToSign3 (of_decide_eq_true hb)).trans (fin3ToSign3_toFin3 _)
  have heα_eq : eα = edgeAt N τ α := by
    dsimp only [eα]; rw [hbα]; exact condReflectEdge_eq_edgeAt N τ α
  have heβ_eq : eβ = edgeAt N τ β := by
    dsimp only [eβ]; rw [hbβ]; exact condReflectEdge_eq_edgeAt N τ β
  have hget := refinedIntRows_get_sign N τ T.toContactTree T.toContactTree.stdZ sides st α β 3 q
  dsimp only at hget
  have h3val : ((3 : Fin 5) : ℕ) = 3 := rfl
  simp only [h3val, Nat.reduceEqDiff, ↓reduceIte] at hget
  have hrw_get : ∀ k m,
      vfSlotVal N x (aSlot N r k) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ
          (T.toContactTree.stdZ (ownerPiece N β) * (edgeAt N τ β).vec)
          (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).a
          (st.sParA α β))[q.1]'(by rw [intSignPairRows_length]; exact q.2)).a ⟨k.1, k.2⟩ ∧
      vfSlotVal N x (bSlot N r m) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ
          (T.toContactTree.stdZ (ownerPiece N β) * (edgeAt N τ β).vec)
          (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).a
          (st.sParA α β))[q.1]'(by rw [intSignPairRows_length]; exact q.2)).bNum ⟨m.1, m.2⟩ := fun k m =>
    ⟨(ha_eq r k).trans (congrArg (fun row => IntPolytopeRow.a row ⟨k.1, k.2⟩) hget),
     (hb_eq r m).trans (congrArg (fun row => IntPolytopeRow.bNum row ⟨m.1, m.2⟩) hget)⟩
  have hg_comm : (edgeAt N τ β).vec * T.toContactTree.stdZ iβ =
      T.toContactTree.stdZ iβ * (edgeAt N τ β).vec := by
    apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
  dsimp only [s]
  rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x (vfSlotVal N x)
    hSlot hzRe hzIm hzProdRe hzProdIm, hs_eq]
  cases hsv : st.sParA α β <;> fin_cases q <;> constructor
  all_goals
    first
    | (intro k; have hg := (hrw_get k ⟨0, N.hn⟩).1;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq, hg_comm]; exact hg)
    | (intro m; have hg := (hrw_get ⟨0, two_n_sub_one_pos N⟩ m).2;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq, hg_comm]; exact hg)

private lemma complete_sign_cell_4 (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (α β : Fin N.numEdges) (bα bβ : Bool) (sFin : Fin 3) (q : Fin 2) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * (4 : Fin 5).1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * (4 : Fin 5).1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match s with
      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
      | .pos  => (iα, eα.a, iβ, eβ.b, -1)
      | .neg  => (iβ, eβ.b, iα, eα.a, -1)
    (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N 4 α β sFin) true
      (diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ)).eval x := by
  intro x iα iβ eα eβ r s
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨hτ, _, _, _, _, _, _, hsign, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨hzRe, hzIm, _, _, hzProdRe, hzProdIm, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  dsimp only
  rw [imp3_eval]
  intro h1 h2 h3
  have hbα : bα = τ iα := ((hτ iα).symm.trans (vfBVal_eq_of_ite x _ bα h1)).symm
  have hbβ : bβ = τ iβ := ((hτ iβ).symm.trans (vfBVal_eq_of_ite x _ bβ h2)).symm
  have hs_eq : fin3ToSign3 sFin = st.sParB α β := by
    have hb := vfBVal_eq_of_ite x _ true h3
    rw [hsign] at hb
    exact (congrArg fin3ToSign3 (of_decide_eq_true hb)).trans (fin3ToSign3_toFin3 _)
  have heα_eq : eα = edgeAt N τ α := by
    dsimp only [eα]; rw [hbα]; exact condReflectEdge_eq_edgeAt N τ α
  have heβ_eq : eβ = edgeAt N τ β := by
    dsimp only [eβ]; rw [hbβ]; exact condReflectEdge_eq_edgeAt N τ β
  have hget := refinedIntRows_get_sign N τ T.toContactTree T.toContactTree.stdZ sides st α β 4 q
  dsimp only at hget
  have h4val : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [h4val, Nat.reduceEqDiff, ↓reduceIte] at hget
  have hrw_get : ∀ k m,
      vfSlotVal N x (aSlot N r k) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ
          (T.toContactTree.stdZ (ownerPiece N β) * (edgeAt N τ β).vec)
          (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).b
          (st.sParB α β))[q.1]'(by rw [intSignPairRows_length]; exact q.2)).a ⟨k.1, k.2⟩ ∧
      vfSlotVal N x (bSlot N r m) =
        ((intSignPairRows (N.withRefl τ) T.toContactTree.stdZ
          (T.toContactTree.stdZ (ownerPiece N β) * (edgeAt N τ β).vec)
          (ownerPiece N α) (edgeAt N τ α).a (ownerPiece N β) (edgeAt N τ β).b
          (st.sParB α β))[q.1]'(by rw [intSignPairRows_length]; exact q.2)).bNum ⟨m.1, m.2⟩ := fun k m =>
    ⟨(ha_eq r k).trans (congrArg (fun row => IntPolytopeRow.a row ⟨k.1, k.2⟩) hget),
     (hb_eq r m).trans (congrArg (fun row => IntPolytopeRow.bNum row ⟨m.1, m.2⟩) hget)⟩
  have hg_comm : (edgeAt N τ β).vec * T.toContactTree.stdZ iβ =
      T.toContactTree.stdZ iβ * (edgeAt N τ β).vec := by
    apply GaussianInt.ext <;> simp [GaussianInt.mul_re, GaussianInt.mul_im] <;> ring
  dsimp only [s]
  rw [diffDotRowLinEq_eval N τ T.toContactTree.stdZ _ _ iβ _ _ _ _ _ x (vfSlotVal N x)
    hSlot hzRe hzIm hzProdRe hzProdIm, hs_eq]
  cases hsv : st.sParB α β <;> fin_cases q <;> constructor
  all_goals
    first
    | (intro k; have hg := (hrw_get k ⟨0, N.hn⟩).1;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq, hg_comm]; exact hg)
    | (intro m; have hg := (hrw_get ⟨0, two_n_sub_one_pos N⟩ m).2;
       simp only [hsv, intSignPairRows, List.getElem_cons_zero, List.getElem_cons_succ] at hg;
       rw [heα_eq, heβ_eq, hg_comm]; exact hg)

private lemma complete_matrixRowsFs_sign_cell (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (α β : Fin N.numEdges) (bα bβ : Bool) (tag : Fin 5) (sFin : Fin 3) (q : Fin 2) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    let iα := ownerPiece N α
    let iβ := ownerPiece N β
    let eα := condReflectEdge N α bα
    let eβ := condReflectEdge N β bβ
    let r : Fin (refinedNumRows N) :=
      ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
        unfold refinedNumRows
        have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
          calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges := Nat.add_lt_add_left β.2 _
            _ = (α.1 + 1) * N.numEdges := by ring
            _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
        have h2 : 2 * tag.1 + q.1 < 10 := by omega
        nlinarith⟩
    let s := fin3ToSign3 sFin
    let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
      match tag with
      | ⟨4, _⟩ =>
        match s with
        | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
        | .pos  => (iα, eα.a, iβ, eβ.b, -1)
        | .neg  => (iβ, eβ.b, iα, eα.a, -1)
      | _ =>
        match s with
        | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
        | .pos  => (iα, eα.a, iβ, eβ.a, -1)
        | .neg  => (iβ, eβ.a, iα, eα.a, -1)
    let body : QFFormula (varCount N) :=
      match tag with
      | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
      | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
      | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
      | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
    (imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body).eval x := by
  fin_cases tag
  · exact complete_sign_cell_0 N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC α β bα bβ sFin q
  · exact complete_sign_cell_1 N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC α β bα bβ sFin q
  · exact complete_sign_cell_2 N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC α β bα bβ sFin q
  · exact complete_sign_cell_3 N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC α β bα bβ sFin q
  · exact complete_sign_cell_4 N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC α β bα bβ sFin q

private lemma complete_matrixRowsFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ matrixRowsFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨_, _, _, _, hzProdRe, _, _, _, _, ha_eq, hb_eq, _, _, _, _, _, _, _, _⟩ := hiv
  unfold matrixRowsFs at hφ
  dsimp only at hφ
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hφ
  rcases hφ with (((hc | hs) | hlow) | hhigh) | hsign
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨idx, αp, kc, bp, _, bc, _, rfl⟩
    exact complete_matrixRowsFs_contact N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC idx αp kc bp bc
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with ⟨pIdx, owner, _, sideIdx, bi, _, bj, _, rfl⟩
    exact complete_matrixRowsFs_sep N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC pIdx owner sideIdx bi bj
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hlow
    let rLow : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * N.triPairs.length, by
      unfold refinedNumRows polytopeNumRows; omega⟩
    have hget := refinedIntRows_get_marginLow N τ T.toContactTree T.toContactTree.stdZ sides st
    dsimp only at hget
    rcases hlow with ⟨k, rfl⟩ | ⟨m, rfl⟩
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (aSlot_lt N rLow k)) (vfSlotVal N x) (by simp)]
      simp only [List.map_nil, List.sum_nil, zero_add]
      rw [ha_eq rLow k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st rLow k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨rLow.1, by rw [refinedIntRows_length]; exact rLow.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hget]
      simp only [intMarginLowRow, marginLowRow, NormalizedConnInstance.withRefl_n]
      split_ifs with ha hb <;> first | rfl | omega
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (bSlot_lt N rLow m)) (vfSlotVal N x) (by simp)]
      simp only [List.map_nil, List.sum_nil, zero_add]
      rw [hb_eq rLow m]
      have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st rLow m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨rLow.1, by rw [refinedIntRows_length]; exact rLow.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      rw [hr, hget]
      simp [intMarginLowRow]
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hhigh
    let rHigh : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * N.triPairs.length + 1, by
      unfold refinedNumRows polytopeNumRows; omega⟩
    have hget := refinedIntRows_get_marginHigh N τ T.toContactTree T.toContactTree.stdZ sides st
    dsimp only at hget
    rcases hhigh with ⟨k, rfl⟩ | ⟨m, rfl⟩
    · rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (aSlot_lt N rHigh k)) (vfSlotVal N x) (by simp)]
      simp only [List.map_nil, List.sum_nil, zero_add]
      rw [ha_eq rHigh k]
      have hr : refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st rHigh k =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨rHigh.1, by rw [refinedIntRows_length]; exact rHigh.2⟩).a ⟨k.1, k.2⟩ := rfl
      rw [hr, hget]
      simp only [intMarginHighRow, marginHighRow, NormalizedConnInstance.withRefl_n]
      split_ifs with ha hb <;> first | rfl | omega
    · have hr : refinedRowBNum N τ T.toContactTree T.toContactTree.stdZ sides st rHigh m =
          ((refinedIntRows N τ T.toContactTree T.toContactTree.stdZ sides st).get
            ⟨rHigh.1, by rw [refinedIntRows_length]; exact rHigh.2⟩).bNum ⟨m.1, m.2⟩ := rfl
      by_cases hm0 : m = ⟨0, N.hn⟩
      · subst hm0
        rw [if_pos rfl]
        rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (bSlot_lt N rHigh _)) (vfSlotVal N x) (fun q hq => by
          simp only [List.mem_singleton] at hq; rw [hq]; exact hSlot _ (zProdReSlot_lt N _ _))]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_one_mul]
        rw [hb_eq rHigh _, hzProdRe, hr, hget]
        simp only [intMarginHighRow, ↓reduceIte, neg_inj]
        simp [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im, GaussianInt.normSq]; ring
      · have hm0' : (⟨m.1, m.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
          fun h => hm0 (Fin.ext (congrArg Fin.val h))
        rw [if_neg hm0]
        rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (bSlot_lt N rHigh m)) (vfSlotVal N x) (by simp)]
        simp only [List.map_nil, List.sum_nil, zero_add]
        rw [hb_eq rHigh m, hr, hget]
        dsimp only [intMarginHighRow]
        rw [if_neg hm0']
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hsign
    rcases hsign with ⟨α, β, bα, _, bβ, _, tag, sFin, q, rfl⟩
    exact complete_matrixRowsFs_sign_cell N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
      α β bα bβ tag sFin q

private lemma complete_certLinearFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hmul : C * (refinedPolytopeA N τ T.toContactTree T.toContactTree.stdZ sides st).submatrix I id = Δ • 1) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ certLinearFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨_, _, _, _, _, _, _, _, hselI, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨_, _, _, _, _, _, _, _, hother, ha, hb, hai, hbi, hΔv, hCv, hcb, hxNum, hdb, hw⟩ := hiv
  set vSlot := vfSlotVal N x
  unfold certLinearFs at hφ
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_singleton] at hφ
  rcases hφ with ((((((((⟨k, l, r, rfl⟩ | ⟨k, m, r, rfl⟩) | rfl) | ⟨k, l, rfl⟩) |
    ⟨k, l, rfl⟩) | ⟨k, m, rfl⟩) | ⟨k, m, rfl⟩) | ⟨r, m, rfl⟩) | ⟨r, m, rfl⟩)
  · rw [imp1_eval]
    intro h1
    have hr : r = I k := by
      have hb' := vfBVal_eq_of_ite x _ true h1
      rw [hselI] at hb'
      exact of_decide_eq_true hb'
    rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (aiSlot_lt N k l)) vSlot (fun q hq => by
      simp only [List.mem_singleton] at hq; rw [hq]; exact hSlot _ (aSlot_lt N r l))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hai k l, ha r l, hr]
  · rw [imp1_eval]
    intro h1
    have hr : r = I k := by
      have hb' := vfBVal_eq_of_ite x _ true h1
      rw [hselI] at hb'
      exact of_decide_eq_true hb'
    rw [slotLinEq_eval _ _ _ _ x _ (hSlot _ (biSlot_lt N k m)) vSlot (fun q hq => by
      simp only [List.mem_singleton] at hq; rw [hq]; exact hSlot _ (bSlot_lt N r m))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hbi k m, hb r m, hr]
  · rw [intBounds_eval _ _ _ _ x _ (hSlot _ (deltaSlot_lt N)), hΔv]
    exact ⟨hΔ1, hΔ2⟩
  · rw [intBounds_eval _ _ _ _ x _ (hSlot _ (cSlot_lt N k l)), hCv]
    exact abs_le.mp (hC k l)
  · have hkl_mul := congrArg (fun M => M k l) hmul
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hkl_mul
    simp_rw [refinedRows_a_eq N τ T.toContactTree T.toContactTree.stdZ
      (T.toContactTree.stdZ_ne_zero _) sides st] at hkl_mul
    by_cases hkl : k = l
    · rw [if_pos hkl] at hkl_mul ⊢
      rw [intSumMulEq_eval _ _ true _ x vSlot (fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨s, _, rfl⟩
        exact ⟨hSlot _ (cSlot_lt N k s), hSlot _ (aiSlot_lt N s l)⟩) (hSlot _ (deltaSlot_lt N))]
      simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def, ↓reduceIte, one_mul]
      rw [hΔv, ← mul_one Δ, ← hkl_mul]
      apply Finset.sum_congr rfl
      intro s _; rw [hCv, hai]
    · rw [if_neg hkl] at hkl_mul ⊢
      simp only [QFFormula.eval, QFAtom.eval, polySum_eval]
      have hcongr : (((((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l)).map
          fun p => polyMul (twoIntPoly (one_le_variantIntWidth N) p.1)
            (twoIntPoly (one_le_variantIntWidth N) p.2)).map fun q => q.eval x).sum) =
          4 * ((∑ s : Fin (2 * N.n - 1), C k s *
            refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l : ℤ) : ℝ) := by
        rw [List.map_map, List.map_map]
        have hmap : ((List.finRange (2 * N.n - 1)).map fun s =>
            (polyMul (twoIntPoly (one_le_variantIntWidth N) (cSlot N k s))
              (twoIntPoly (one_le_variantIntWidth N) (aiSlot N s l))).eval x) =
            (List.finRange (2 * N.n - 1)).map fun s =>
              4 * ((C k s * refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l : ℤ) : ℝ) := by
          apply List.map_congr_left
          intro s _
          rw [polyMul_eval, hSlot _ (cSlot_lt N k s), hSlot _ (aiSlot_lt N s l), hCv, hai]
          push_cast; ring
        change (((List.finRange (2 * N.n - 1)).map fun s =>
            (polyMul (twoIntPoly (one_le_variantIntWidth N) (cSlot N k s))
              (twoIntPoly (one_le_variantIntWidth N) (aiSlot N s l))).eval x).sum) = _
        rw [hmap, ← Fin.sum_univ_def, ← Finset.mul_sum]
        push_cast; rfl
      rw [hcongr]
      have h0 : ∑ s : Fin (2 * N.n - 1), C k s *
          refinedRowA N τ T.toContactTree T.toContactTree.stdZ sides st (I s) l = 0 := by
        simpa [mul_zero] using hkl_mul
      simp [h0]
  · rw [intSumMulEq_eval _ _ true _ x vSlot (fun p hp => by
      rw [List.mem_map] at hp; rcases hp with ⟨s, _, rfl⟩
      exact ⟨hSlot _ (cSlot_lt N k s), hSlot _ (biSlot_lt N s m)⟩) (hSlot _ (cbSlot_lt N k m))]
    simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def, ↓reduceIte, one_mul, hcb]
    apply Finset.sum_congr rfl
    intro s _; rw [hCv, hbi]
  · rw [intMulEq_eval _ _ _ _ x _ _ _ (hSlot _ (cbSlot_lt N k m))
      (hSlot _ (otherNsSlot_lt N m)) (hSlot _ (xSlot_lt N k m))]
    rw [hcb, hother, hxNum]
    rfl
  · rw [intMulEq_eval _ _ _ _ x _ _ _ (hSlot _ (deltaSlot_lt N))
      (hSlot _ (bSlot_lt N r m)) (hSlot _ (dbSlot_lt N r m))]
    rw [hΔv, hb, hdb]
  · rw [intSumMulSubProdEq_eval _ _ _ _ _ x vSlot (fun p hp => by
      rw [List.mem_map] at hp; rcases hp with ⟨k, _, rfl⟩
      exact ⟨hSlot _ (aSlot_lt N r k), hSlot _ (xSlot_lt N k m)⟩)
      (hSlot _ (dbSlot_lt N r m)) (hSlot _ (otherNsSlot_lt N m)) (hSlot _ (wSlot_lt N r m))]
    simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    rw [hdb, hother, hw]
    refine congrArg₂ (· - ·) ?_ rfl
    apply Finset.sum_congr rfl
    intro k _; rw [ha, hxNum]

private lemma complete_yTreeFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ yTreeFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨_, hpar, hdep, hpE, hcE, _, _, _, _, _, _, _, _, _⟩ := hvals
  unfold yTreeFs at hφ
  rw [List.mem_append, List.mem_append] at hφ
  rcases hφ with (hnn | hr) | hnr
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hnn
    rcases hnn with ⟨m, t, rfl⟩
    simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, smLinear_eval, Int.cast_one, one_mul]
    dsimp only [x]
    rw [normWitnessAssign_yVar]
    exact yWitness_nonneg' N τ T m t
  · simp only [List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨t, rfl⟩
    simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, Int.cast_one,
      Int.cast_neg, one_mul]
    dsimp only [x]
    rw [normWitnessAssign_yVar, yWitness_root]
    ring
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hnr
    rcases hnr with ⟨m, hm0, hmem⟩
    have hm_ne : m ≠ ⟨0, N.hn⟩ := fun h => hm0 (congrArg Fin.val h)
    have hm_ne' : (⟨m.1, m.2⟩ : Fin (N.withRefl τ).n) ≠ ⟨0, (N.withRefl τ).hn⟩ :=
      fun h => hm0 (congrArg Fin.val h)
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with rfl | hmem
    · rw [vfBVal_varEqBool x hbool _ false (depthVar_lt N m _), hdep]
      simp only [decide_eq_false_iff_not]
      intro h0
      have hlt := T.depth_parent_lt ⟨m.1, m.2⟩ hm_ne'
      have hdv : (T.depth ⟨m.1, m.2⟩).1 = 0 := congrArg Fin.val h0.symm
      omega
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨k, hmem⟩
      rw [List.mem_append, List.mem_append, List.mem_append] at hmem
      rcases hmem with ((hpref | hpE_mem) | hcE_mem) | hsuff
      · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, List.mem_map] at hpref
        rcases hpref with ⟨t, ht, p, rfl⟩
        rw [imp2_eval]
        intro h1 h2
        have hd_eq : (T.depth ⟨m.1, m.2⟩).1 = k.1 + 1 := by
          have hb := vfBVal_eq_of_ite x _ true h1
          rw [hdep] at hb
          exact congrArg Fin.val (of_decide_eq_true hb).symm
        have hp_eq : p = ⟨(T.parent ⟨m.1, m.2⟩).1, (T.parent ⟨m.1, m.2⟩).2⟩ := by
          have hb := vfBVal_eq_of_ite x _ true h2
          rw [hpar] at hb
          exact of_decide_eq_true hb
        have hk_lt : t.1 < 2 * ((T.depth ⟨m.1, m.2⟩).1 - 1) := by
          omega
        have hs := (yWitness_step N τ T m hm_ne t).1 hk_lt
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smLinear_eval, Int.cast_one, Int.cast_neg,
          one_mul, neg_one_mul]
        dsimp only [x]
        rw [normWitnessAssign_yVar, normWitnessAssign_yVar, hs, hp_eq]
        ring
      · simp only [List.mem_map, List.mem_finRange, true_and] at hpE_mem
        rcases hpE_mem with ⟨αp, rfl⟩
        rw [imp2_eval]
        intro h1 h2
        have hd_eq : (T.depth ⟨m.1, m.2⟩).1 = k.1 + 1 := by
          have hb := vfBVal_eq_of_ite x _ true h1
          rw [hdep] at hb
          exact congrArg Fin.val (of_decide_eq_true hb).symm
        have hαp : αp = globalEdgeIdxC N (T.parent ⟨m.1, m.2⟩)
            ⟨(T.parentEdge ⟨m.1, m.2⟩).1, by
              rw [← N.withRefl_pieces_edges_length τ]; exact (T.parentEdge ⟨m.1, m.2⟩).2⟩ := by
          have hb := vfBVal_eq_of_ite x _ true h2
          rw [hpE] at hb
          exact of_decide_eq_true hb
        have hk_eq : (⟨2 * k.1, by omega⟩ : Fin (2 * (N.n - 1))).1 = 2 * ((T.depth ⟨m.1, m.2⟩).1 - 1) := by
          dsimp only; omega
        have hs := (yWitness_step N τ T m hm_ne ⟨2 * k.1, by omega⟩).2.1 hk_eq
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one,
          Int.cast_neg, one_mul]
        dsimp only [x]
        rw [normWitnessAssign_yVar, hs, ← hαp, IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
        push_cast; ring
      · simp only [List.mem_map, List.mem_finRange, true_and] at hcE_mem
        rcases hcE_mem with ⟨αc, rfl⟩
        rw [imp2_eval]
        intro h1 h2
        have hd_eq : (T.depth ⟨m.1, m.2⟩).1 = k.1 + 1 := by
          have hb := vfBVal_eq_of_ite x _ true h1
          rw [hdep] at hb
          exact congrArg Fin.val (of_decide_eq_true hb).symm
        have hαc : αc = globalEdgeIdxC N m
            ⟨(T.childEdge ⟨m.1, m.2⟩).1, by
              rw [← N.withRefl_pieces_edges_length τ]; exact (T.childEdge ⟨m.1, m.2⟩).2⟩ := by
          have hb := vfBVal_eq_of_ite x _ true h2
          rw [hcE] at hb
          exact of_decide_eq_true hb
        have hk_eq : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * (N.n - 1))).1 = 2 * ((T.depth ⟨m.1, m.2⟩).1 - 1) + 1 := by
          dsimp only; omega
        have hs := (yWitness_step N τ T m hm_ne ⟨2 * k.1 + 1, by omega⟩).2.2.1 hk_eq
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smSq_eval, smConst_eval, Int.cast_one,
          Int.cast_neg, one_mul]
        dsimp only [x]
        rw [normWitnessAssign_yVar, hs, ← hαc, IntVec2.len_eq_sqrt_normSq, Real.sq_sqrt (Nat.cast_nonneg _)]
        push_cast; ring
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hsuff
        rcases hsuff with ⟨t, ht, rfl⟩
        rw [imp1_eval]
        intro h1
        have hd_eq : (T.depth ⟨m.1, m.2⟩).1 = k.1 + 1 := by
          have hb := vfBVal_eq_of_ite x _ true h1
          rw [hdep] at hb
          exact congrArg Fin.val (of_decide_eq_true hb).symm
        have hk_le : 2 * ((T.depth ⟨m.1, m.2⟩).1 - 1) + 2 ≤ t.1 := by
          omega
        have hs := (yWitness_step N τ T m hm_ne t).2.2.2 hk_le
        simp only [QFFormula.eval, QFAtom.eval, SparsePoly.eval, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, smLinear_eval, smConst_eval, Int.cast_one,
          Int.cast_neg, one_mul]
        dsimp only [x]
        rw [normWitnessAssign_yVar, hs]
        ring

private lemma complete_ineqFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hC : ∀ k l, |C k l| ≤ (((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
    (hweak : ∀ r : Fin (refinedNumRows N),
      0 ≤ ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m)
    (hstrict : 0 < ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ ineqFs N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hSlot : ∀ s : Fin (variantIntWidth N) → Fin (varCount N),
      (∀ b, (s b).1 < boolVarCount N) →
      (twoIntPoly (one_le_variantIntWidth N) s).eval x = 2 * (vfSlotVal N x s : ℝ) :=
    fun s hs => twoIntPoly_vfSlotVal N x hbool s hs
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨_, hpar, hdep, hpE, hcE, _, _, _, _, _, _, _, _, _⟩ := hvals
  have hiv := normWitnessAssign_intVals N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  dsimp only at hiv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hxNum, _, hw⟩ := hiv
  have hyTree := complete_yTreeFs N τ T sides st I Δ C Lfin cyc
  have hy_prod : ∀ m : Fin N.n,
      (∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ‖(T.toContactTree.stdZ ⟨m.1, m.2⟩).toComplex‖ := fun m =>
    (yProd_eq_norm_stdZ N τ T x hbool hyTree hdep hpar hpE hcE (T.depth ⟨m.1, m.2⟩).1 m le_rfl).2
  unfold ineqFs at hφ
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hφ
  rcases hφ with ⟨r, rfl⟩ | rfl
  · simp only [QFFormula.eval, QFAtom.eval]
    rw [rowLenProdPoly_eval N (wSlot N r) x (fun m => vfSlotVal N x (wSlot N r m))
      (fun m => hSlot _ (wSlot_lt N r m))]
    have hsum_eq : (∑ m : Fin N.n, (vfSlotVal N x (wSlot N r m) : ℝ) *
          ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ∑ m : Fin N.n, (refinedWeakCoeff N τ T sides st I C Δ r m : ℝ) * edgeLenProd N τ T m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [hw r m, hy_prod m, vf_norm_stdZ_eq_kappa_edgeLenProd N τ T m]
      unfold refinedWeakCoeff
      push_cast; ring
    rw [hsum_eq]
    have hr := hweak r
    linarith
  · simp only [QFFormula.eval, QFAtom.eval]
    rw [rowLenProdPoly_eval N (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩) x
      (fun m => vfSlotVal N x (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩ m))
      (fun m => hSlot _ (xSlot_lt N _ m))]
    have hsum_eq : (∑ m : Fin N.n, (vfSlotVal N x (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩ m) : ℝ) *
          ∏ t : Fin (2 * (N.n - 1)), x (yVar N m t)) =
        ∑ m : Fin N.n, (refinedStrictCoeff N τ T sides st I C m : ℝ) * edgeLenProd N τ T m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [hxNum _ m, hy_prod m, vf_norm_stdZ_eq_kappa_edgeLenProd N τ T m]
      unfold refinedStrictCoeff
      push_cast; ring
    rw [hsum_eq]
    exact ⟨by linarith, by linarith⟩

private lemma exposedElemF_eval_of_sign (N : NormalizedConnInstance) (st : SignTable N.numEdges)
    (x : Fin (varCount N) → ℝ)
    (hbool : ∀ v : Fin (varCount N), v.1 < boolVarCount N → x v = 1 ∨ x v = -1)
    (hsign : ∀ tag : Fin 5, ∀ α β : Fin N.numEdges, ∀ s : Fin 3,
      vfBVal x (signVar N tag α β s) =
        decide (s =
          (match tag with
           | ⟨0, _⟩ => st.sx α β
           | ⟨1, _⟩ => st.sy α β
           | ⟨2, _⟩ => st.sPerp α β
           | ⟨3, _⟩ => st.sParA α β
           | ⟨4, _⟩ => st.sParB α β).toFin3))
    (α δ : Fin N.numEdges) :
    (exposedElemF N α δ).eval x ↔ exposedElemSigma N st α δ = true := by
  have hsignIs : ∀ tag α' β' s, (signIsF N tag α' β' s).eval x ↔
      (match tag with
       | ⟨0, _⟩ => st.sx α' β'
       | ⟨1, _⟩ => st.sy α' β'
       | ⟨2, _⟩ => st.sPerp α' β'
       | ⟨3, _⟩ => st.sParA α' β'
       | ⟨4, _⟩ => st.sParB α' β') = s := by
    intro tag α' β' s
    rw [signIsF, vfBVal_varEqBool x hbool _ true (signVar_lt N tag α' β' s.toFin3), hsign tag α' β' s.toFin3]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg fin3ToSign3 h
      simpa [fin3ToSign3_toFin3] using this.symm
    · intro h; rw [h]
  have hsame : ∀ a b, (samePtF N a b).eval x ↔ samePt st a b = true := fun a b => by
    simp only [samePtF, samePt, QFFormula.eval, hsignIs, Bool.and_eq_true, beq_iff_eq]
  have honEdge : ∀ a b, (onEdgeF N a b).eval x ↔ onEdgeSigma st a b = true := fun a b => by
    simp only [onEdgeF, onEdgeSigma, QFFormula.eval, hsignIs, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq, ne_eq]
    tauto
  have hbetw : ∀ a g d, (betweenF N a g d).eval x ↔ betweenSigma st a g d = true := fun a g d => by
    simp only [betweenF, betweenSigma, QFFormula.eval, hsignIs, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
  have honEdgeElem : ∀ a d b, (onEdgeElemF N a d b).eval x ↔ onEdgeElemSigma N st a d b = true := by
    intro a d b
    simp only [onEdgeElemF, onEdgeElemSigma, QFFormula.eval, vfBigAnd_eval, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, QFFormula.eval,
      hsame, honEdge, hbetw, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by simpa using h1, h2⟩, h3⟩, fun γ _ => ?_⟩
      have h4γ := h4 γ
      simp only [Bool.and_eq_false_eq_eq_false_or_eq_false]
      by_contra hcon
      simp only [not_or, Bool.not_eq_false] at hcon
      exact h4γ hcon
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨by simpa using h1, h2, h3, fun γ ⟨ha, hb⟩ => ?_⟩
      have h4γ := h4 γ trivial
      simp [ha, hb] at h4γ
  have honPieceElem : ∀ a d i, (onPieceElemF N a d i).eval x ↔ onPieceElemSigma N st a d i = true := by
    intro a d i
    rw [onPieceElemF, onPieceElemSigma, vfBigOr_eval, List.any_eq_true]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
      Bool.and_eq_true]
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, he⟩
      exact ⟨β, hβ, (honEdgeElem a d β).mp he⟩
    · rintro ⟨β, hβ, he⟩
      exact ⟨onEdgeElemF N a d β, ⟨β, hβ, rfl⟩, (honEdgeElem a d β).mpr he⟩
  rw [exposedElemF, exposedElemSigma, QFFormula.eval, vfBigOr_eval, vfBigAnd_eval, countP_eq_one_iff]
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, ⟨i, rfl⟩, hi⟩, huniq⟩
    refine ⟨⟨i, (honPieceElem α δ i).mp hi⟩, fun i₁ i₂ hlt ⟨h1, h2⟩ => ?_⟩
    have hnot := huniq _ ⟨i₁, i₂, hlt, rfl⟩
    simp only [QFFormula.eval] at hnot
    exact hnot ⟨(honPieceElem α δ i₁).mpr h1, (honPieceElem α δ i₂).mpr h2⟩
  · rintro ⟨⟨i, hi⟩, huniq⟩
    refine ⟨⟨onPieceElemF N α δ i, ⟨i, rfl⟩, (honPieceElem α δ i).mpr hi⟩, ?_⟩
    rintro _ ⟨i₁, i₂, hlt, rfl⟩ ⟨h1, h2⟩
    exact huniq i₁ i₂ hlt ⟨(honPieceElem α δ i₁).mp h1, (honPieceElem α δ i₂).mp h2⟩

private lemma complete_cycleFs (N : NormalizedConnInstance) (τ : Fin N.n → Bool)
    (T : BoundedContactTree (N.withRefl τ)) (sides : ChoiceOfSides (N.withRefl τ))
    (st : SignTable N.numEdges) (I : Fin (2 * N.n - 1) → Fin (refinedNumRows N))
    (Δ : ℤ) (C : Matrix (Fin (2 * N.n - 1)) (Fin (2 * N.n - 1)) ℤ)
    (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges)
    (hvalid : validExposedCycle N st Lfin.1 cyc = true) :
    let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
    ∀ φ ∈ cycleFs true N, φ.eval x := by
  intro x φ hφ
  have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
  dsimp only at hvals
  obtain ⟨_, _, _, _, _, _, _, hsign, _, hcycL, hcyc, hpref, hexp, hadj⟩ := hvals
  unfold validExposedCycle at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hvalid
  obtain ⟨⟨⟨⟨h3_le_L, hL_le⟩, hdist⟩, hadj_valid⟩, hcov_valid⟩ := hvalid
  have hL0 : 0 < Lfin.1 := by omega
  have hexpElem : ∀ α δ, (exposedElemF N α δ).eval x ↔ exposedElemSigma N st α δ = true :=
    exposedElemF_eval_of_sign N st x hbool hsign
  have hsame : ∀ α γ, (samePtF N α γ).eval x ↔ samePt st α γ = true := fun α γ => by
    simp only [samePtF, samePt, signIsF, QFFormula.eval, vfBVal_varEqBool x hbool _ true (signVar_lt N _ _ _ _),
      Bool.and_eq_true, beq_iff_eq]
    rw [hsign, hsign]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [fin3ToSign3_toFin3] using (congrArg fin3ToSign3 h1).symm,
             by simpa [fin3ToSign3_toFin3] using (congrArg fin3ToSign3 h2).symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩
  rw [cycleFs, if_neg (by decide)] at hφ
  dsimp only at hφ
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append,
    List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hφ
  rcases hφ with (((((((hlen | hpf) | hpb) | hds) | heiff) | haf) | hab) | hae) | hc
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hlen
    rcases hlen with ⟨ℓ, hℓ, rfl⟩
    rw [vfBVal_varEqBool x hbool _ false (cycLenVar_lt N ℓ), hcycL]
    simp only [decide_eq_false_iff_not]
    intro heq; subst heq; omega
  · simp only [List.mem_map, List.mem_finRange, true_and] at hpf
    rcases hpf with ⟨k, rfl⟩
    rw [imp1_eval]
    intro hk1
    have hkl : k.1 < Lfin.1 := by
      have hb := vfBVal_eq_of_ite x _ true hk1
      rw [hpref] at hb
      exact of_decide_eq_true hb
    rw [vfBigOr_eval]
    refine ⟨varEqBool (cycLenVar N Lfin) true, List.mem_map.mpr ⟨Lfin,
      List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hkl]⟩, rfl⟩, ?_⟩
    rw [vfBVal_varEqBool x hbool _ true (cycLenVar_lt N Lfin), hcycL]
    simp
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hpb
    rcases hpb with ⟨k, ℓ, hkl, rfl⟩
    rw [imp1_eval]
    intro hℓ1
    have hℓ_eq : ℓ = Lfin := by
      have hb := vfBVal_eq_of_ite x _ true hℓ1
      rw [hcycL] at hb
      exact of_decide_eq_true hb
    subst hℓ_eq
    rw [vfBVal_varEqBool x hbool _ true (inCycPrefixVar_lt N k), hpref]
    exact decide_eq_true hkl
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
      decide_eq_true_eq, List.mem_map] at hds
    rcases hds with ⟨k₁, k₂, hne, γ₁, γ₂, rfl⟩
    rw [imp4_eval]
    intro hk1 hk2 hc1 hc2
    have h1 : k₁.1 < Lfin.1 := by
      have hb := vfBVal_eq_of_ite x _ true hk1; rw [hpref] at hb; exact of_decide_eq_true hb
    have h2 : k₂.1 < Lfin.1 := by
      have hb := vfBVal_eq_of_ite x _ true hk2; rw [hpref] at hb; exact of_decide_eq_true hb
    have hg1 : γ₁ = cyc k₁ := by
      have hb := vfBVal_eq_of_ite x _ true hc1; rw [hcyc] at hb; exact of_decide_eq_true hb
    have hg2 : γ₂ = cyc k₂ := by
      have hb := vfBVal_eq_of_ite x _ true hc2; rw [hcyc] at hb; exact of_decide_eq_true hb
    have hd0 := hdist k₁ k₂
    rw [if_pos ⟨h1, h2, hne⟩, Bool.not_eq_true'] at hd0
    simp only [QFFormula.eval, hsame]
    rw [hg1, hg2, hd0]
    exact Bool.false_ne_true
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at heiff
    rcases heiff with ⟨α, δ, rfl | rfl⟩
    · rw [imp1_eval]
      intro hex1
      have hb : exposedElemSigma N st α δ = true := by
        have hv := vfBVal_eq_of_ite x _ true hex1; rwa [hexp] at hv
      exact (hexpElem α δ).mpr hb
    · simp only [QFFormula.eval, hexpElem]
      by_cases h : exposedElemSigma N st α δ = true
      · right; rw [vfBVal_varEqBool x hbool _ true (expVar_lt N α δ), hexp]; exact h
      · left; exact h
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at haf
    rcases haf with ⟨γ₁, γ₂, rfl⟩
    rw [imp1_eval]
    intro ha1
    have hadj0 : cycAdjWitBool N Lfin cyc γ₁ γ₂ = true := by
      have hv := vfBVal_eq_of_ite x _ true ha1; rwa [hadj] at hv
    unfold cycAdjWitBool at hadj0
    rw [List.any_eq_true] at hadj0
    rcases hadj0 with ⟨k, _, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, dif_pos hL0, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hk, hc1⟩, hc2⟩
    let kNext : Fin N.numEdges :=
      ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ Lfin.2)⟩
    let cand : QFFormula (varCount N) :=
      .and (varEqBool (cycLenVar N Lfin) true)
        (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
    rw [vfBigOr_eval]
    refine ⟨cand, List.mem_flatMap.mpr ⟨Lfin, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h3_le_L]⟩,
      List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hk]⟩, by
        simp only [dif_pos hL0]; rfl⟩⟩, ?_⟩
    dsimp only [cand, QFFormula.eval]
    rw [vfBVal_varEqBool x hbool _ true (cycLenVar_lt N Lfin),
      vfBVal_varEqBool x hbool _ true (cycVar_lt N k γ₁),
      vfBVal_varEqBool x hbool _ true (cycVar_lt N kNext γ₂), hcycL, hcyc, hcyc]
    exact ⟨decide_eq_true rfl, decide_eq_true hc1.symm, decide_eq_true hc2.symm⟩
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_map] at hab
    rcases hab with ⟨ℓ, hℓ3, k, hkℓ, γ₁, γ₂, rfl⟩
    have hℓ0 : 0 < ℓ.1 := by omega
    rw [dif_pos hℓ0, imp3_eval]
    intro h1 h2 h3
    have hℓ_eq : ℓ = Lfin := by
      have hb := vfBVal_eq_of_ite x _ true h1; rw [hcycL] at hb; exact of_decide_eq_true hb
    have hc1 : γ₁ = cyc k := by
      have hb := vfBVal_eq_of_ite x _ true h2; rw [hcyc] at hb; exact of_decide_eq_true hb
    have hc2 : γ₂ = cyc ⟨(k.1 + 1) % ℓ.1,
        lt_of_lt_of_le (Nat.mod_lt _ hℓ0) (Nat.le_of_lt_succ ℓ.2)⟩ := by
      have hb := vfBVal_eq_of_ite x _ true h3; rw [hcyc] at hb; exact of_decide_eq_true hb
    have hkL : k.1 < Lfin.1 := hℓ_eq ▸ hkℓ
    have hL0' : 0 < Lfin.1 := hℓ_eq ▸ hℓ0
    have hfin_eq : (⟨(k.1 + 1) % ℓ.1,
        lt_of_lt_of_le (Nat.mod_lt _ hℓ0) (Nat.le_of_lt_succ ℓ.2)⟩ : Fin N.numEdges) =
        ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ hL0') (Nat.le_of_lt_succ Lfin.2)⟩ :=
      Fin.ext (by simp [hℓ_eq])
    rw [hfin_eq] at hc2
    rw [vfBVal_varEqBool x hbool _ true (cycAdjVar_lt N γ₁ γ₂), hadj]
    unfold cycAdjWitBool
    rw [List.any_eq_true]
    refine ⟨k, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, dif_pos hL0', beq_iff_eq]
    exact ⟨⟨hkL, hc1.symm⟩, hc2.symm⟩
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hae
    rcases hae with ⟨γ₁, γ₂, rfl⟩
    rw [imp1_eval]
    intro ha1
    have hadj0 : cycAdjWitBool N Lfin cyc γ₁ γ₂ = true := by
      have hv := vfBVal_eq_of_ite x _ true ha1; rwa [hadj] at hv
    unfold cycAdjWitBool at hadj0
    rw [List.any_eq_true] at hadj0
    rcases hadj0 with ⟨k, _, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, dif_pos hL0, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hk, rfl⟩, rfl⟩
    have hadjv := hadj_valid k
    simp only [hk, ↓reduceIte, dif_pos hL0, dif_pos hL_le] at hadjv
    rw [vfBVal_varEqBool x hbool _ true (expVar_lt N _ _), hexp]
    exact hadjv
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc
    rcases hc with ⟨α, δ, rfl⟩
    rw [imp1_eval]
    intro hex1
    have hb : exposedElemSigma N st α δ = true := by
      have hv := vfBVal_eq_of_ite x _ true hex1; rwa [hexp] at hv
    have hcov0 := hcov_valid α δ
    simp only [hb, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and] at hcov0
    rcases hcov0 with ⟨k, hcond⟩
    split_ifs at hcond with hk
    let kNext : Fin N.numEdges := ⟨(k.1 + 1) % Lfin.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) hL_le⟩
    let cand : QFFormula (varCount N) :=
      .and (varEqBool (cycAdjVar N (cyc k) (cyc kNext)) true)
        (.or (.and (samePtF N α (cyc k)) (samePtF N δ (cyc kNext)))
             (.and (samePtF N δ (cyc k)) (samePtF N α (cyc kNext))))
    rw [vfBigOr_eval]
    refine ⟨cand, List.mem_flatMap.mpr ⟨cyc k, List.mem_finRange _,
      List.mem_map.mpr ⟨cyc kNext, List.mem_finRange _, rfl⟩⟩, ?_⟩
    dsimp only [cand, QFFormula.eval]
    rw [vfBVal_varEqBool x hbool (cycAdjVar N (cyc k) (cyc kNext)) true (cycAdjVar_lt N _ _), hadj]
    simp only [hsame]
    refine ⟨?_, ?_⟩
    · unfold cycAdjWitBool
      rw [List.any_eq_true]
      refine ⟨k, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, dif_pos hL0, beq_iff_eq]
      exact ⟨⟨hk, by simp⟩, by simp [kNext]⟩
    · simpa [Bool.or_eq_true, Bool.and_eq_true] using hcond

lemma variantNormToPLLETR_complete (allowRefl reqSimple : Bool) (N : NormalizedConnInstance) :
    NormVariantCert allowRefl reqSimple N →
      PLLETR.Accepted (variantNormToPLLETR allowRefl reqSimple N) := by
  rintro ⟨τ, T, sides, st, I, Δ, C, hτ_allow, hΔ1, hΔ2, hC, hmul, hweak, hstrict, hcyc_ex⟩
  have hcyc_wit : ∃ (Lfin : Fin (N.numEdges + 1)) (cyc : Fin N.numEdges → Fin N.numEdges),
      reqSimple = true → validExposedCycle N st Lfin.1 cyc = true := by
    by_cases hrs : reqSimple = true
    · rcases hcyc_ex hrs with ⟨L, cyc, hvalid⟩
      have hL_le : L ≤ N.numEdges := by
        unfold validExposedCycle at hvalid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
        exact hvalid.1.1.1.2
      exact ⟨⟨L, Nat.lt_succ_of_le hL_le⟩, cyc, fun _ => hvalid⟩
    · exact ⟨0, fun _ => ⟨0, N.numEdges_pos⟩, fun h => absurd h hrs⟩
  rcases hcyc_wit with ⟨Lfin, cyc, hvalid⟩
  let x := normWitnessAssign N τ T sides st I Δ C Lfin cyc
  refine ⟨x, fun v => normWitnessAssign_inDomain allowRefl reqSimple N τ T sides st I Δ C Lfin cyc v, ?_⟩
  refine (variantNormFormula_iff allowRefl reqSimple N x).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← vfBigAnd_eval, boolSignFs_eval]
    exact normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
  · intro φ hφ
    unfold reflFs at hφ
    split_ifs at hφ with ha
    · cases hφ
    · rw [List.mem_map] at hφ
      rcases hφ with ⟨i, _, rfl⟩
      have hbf : allowRefl = false := by cases allowRefl <;> simp_all
      have hbool := normWitnessAssign_bool N τ T sides st I Δ C Lfin cyc
      have hvals := normWitnessAssign_boolVals N τ T sides st I Δ C Lfin cyc
      dsimp only at hvals
      rw [vfBVal_varEqBool x hbool _ false (tauVar_lt N i), hvals.1 i, hτ_allow hbf i]
  · exact complete_oneHotFs N τ T sides st I Δ C Lfin cyc
  · exact complete_treeFs N τ T sides st I Δ C Lfin cyc
  · exact complete_zFs N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  · exact complete_matrixRowsFs N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC
  · exact complete_certLinearFs N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC hmul
  · exact complete_yTreeFs N τ T sides st I Δ C Lfin cyc
  · exact complete_ineqFs N τ T sides st I Δ C Lfin cyc hΔ1 hΔ2 hC hweak hstrict
  · intro φ hφ
    by_cases hrs : reqSimple = true
    · rw [hrs] at hφ
      exact complete_cycleFs N τ T sides st I Δ C Lfin cyc (hvalid hrs) φ hφ
    · have hrf : reqSimple = false := by cases reqSimple <;> simp_all
      rw [hrf] at hφ
      cases hφ

/-! ### Section 5D: Final Acceptance Equivalences -/

theorem variantNormToPLLETR_accepted_iff (allowRefl reqSimple : Bool)
    (N : NormalizedConnInstance) :
    PLLETR.Accepted (variantNormToPLLETR allowRefl reqSimple N) ↔
      NormVariantCert allowRefl reqSimple N :=
  ⟨variantNormToPLLETR_sound allowRefl reqSimple N,
   variantNormToPLLETR_complete allowRefl reqSimple N⟩

theorem variantToPLLETR_accepted_iff (allowRefl reqSimple : Bool) (inst : ConnInstance) :
    PLLETR.Accepted (variantToPLLETR allowRefl reqSimple inst) ↔
      VariantAccepted allowRefl reqSimple inst := by
  unfold variantToPLLETR
  rw [variantNormToPLLETR_accepted_iff, ← variantCert_eq_normVariantCert,
    ← variantAccepted_iff_cert]

end Correctness

/-! ## Section 6: Polynomial Size Bounds -/

section PolyBounds

private lemma pb_list_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

private lemma pb_list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

private lemma pb_mem_le_sum {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · have := ih ha
      simp only [List.sum_cons]
      omega

private lemma pb_foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma pb_natBitLen_mul_le (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
  have hab_lt : a * b < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 b + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' ha_lt hb_lt
  have hlog : Nat.log 2 (a * b) < Nat.log 2 a + 1 + (Nat.log 2 b + 1) :=
    (Nat.log_lt_iff_lt_pow (by omega) hab).mpr hab_lt
  omega

private lemma pb_natBitLen_le_of_lt_pow {a k : ℕ} (hk : 1 ≤ k) (h : a < 2 ^ k) :
    natBitLen a ≤ k := by
  unfold natBitLen
  by_cases ha : a = 0
  · subst ha; simp [hk]
  have hlog : Nat.log 2 a < k := (Nat.log_lt_iff_lt_pow (by omega) ha).mpr h
  omega

private lemma pb_intBitLen_mul_le (a b : ℤ) : intBitLen (a * b) ≤ intBitLen a + intBitLen b := by
  unfold intBitLen
  rw [Int.natAbs_mul]
  have h := pb_natBitLen_mul_le a.natAbs b.natAbs
  omega

private lemma pb_intBitLen_le_of_lt_pow {z : ℤ} {k : ℕ} (hk : 1 ≤ k) (h : z.natAbs < 2 ^ k) :
    intBitLen z ≤ k + 1 := by
  unfold intBitLen
  have := pb_natBitLen_le_of_lt_pow hk h
  omega

private lemma pb_intBitLen_le_self_add_two (z : ℤ) : intBitLen z ≤ z.natAbs + 2 := by
  unfold intBitLen
  have := vf_natBitLen_le_self_add_one z.natAbs
  omega

private lemma pb_two_le_bitSize (N : NormalizedConnInstance) : 2 ≤ Sized.bitSize N := by
  change 2 ≤ 1 + N.n + ∑ i : Fin N.n, normalizedPolygonBitLen (N.pieces i)
  have := N.hn
  omega

private lemma pb_n_le_bitSize (N : NormalizedConnInstance) : N.n ≤ Sized.bitSize N := by
  change N.n ≤ 1 + N.n + ∑ i : Fin N.n, normalizedPolygonBitLen (N.pieces i)
  omega

private lemma pb_piece_bitSize_le (N : NormalizedConnInstance) (i : Fin N.n) :
    normalizedPolygonBitLen (N.pieces i) ≤ Sized.bitSize N := by
  have h1 := Finset.single_le_sum (f := fun j : Fin N.n => normalizedPolygonBitLen (N.pieces j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change normalizedPolygonBitLen (N.pieces i) ≤ 1 + N.n + ∑ j : Fin N.n, normalizedPolygonBitLen (N.pieces j)
  omega

private lemma pb_numEdges_le_bitSize (N : NormalizedConnInstance) : N.numEdges ≤ Sized.bitSize N := by
  unfold NormalizedConnInstance.numEdges NormalizedConnInstance.allEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  have hle : ∑ i : Fin N.n, (N.pieces i).edges.length ≤
      ∑ i : Fin N.n, normalizedPolygonBitLen (N.pieces i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold normalizedPolygonBitLen
    omega
  change ∑ i : Fin N.n, (N.pieces i).edges.length ≤
    1 + N.n + ∑ i : Fin N.n, normalizedPolygonBitLen (N.pieces i)
  omega

private lemma pb_triPairs_length_le (N : NormalizedConnInstance) :
    N.triPairs.length ≤ Sized.bitSize N ^ 4 := by
  set S := Sized.bitSize N
  have hn : N.n ≤ S := pb_n_le_bitSize N
  have ht : ∀ i : Fin N.n, (N.pieces i).triangles.length ≤ S := fun i => by
    have hp := pb_piece_bitSize_le N i
    unfold normalizedPolygonBitLen at hp
    omega
  unfold NormalizedConnInstance.triPairs
  have h1 : ∀ i j : Fin N.n,
      (if h : i < j then
        (List.finRange (N.pieces i).triangles.length).flatMap fun ti =>
          (List.finRange (N.pieces j).triangles.length).map fun tj =>
            ({ i := i, ti := ti, j := j, tj := tj, hij := h } : TriPair N)
       else []).length ≤ S * S := by
    intro i j
    split_ifs with h
    · have hflat := pb_list_length_flatMap_le (List.finRange (N.pieces i).triangles.length)
        (fun ti => (List.finRange (N.pieces j).triangles.length).map fun tj =>
          ({ i := i, ti := ti, j := j, tj := tj, hij := h } : TriPair N)) S
        (fun _ _ => by simp only [List.length_map, List.length_finRange]; exact ht j)
      simp only [List.length_finRange] at hflat
      exact le_trans hflat (Nat.mul_le_mul_right S (ht i))
    · simp
  have h2 : ∀ i : Fin N.n,
      ((List.finRange N.n).flatMap fun j =>
        if h : i < j then
          (List.finRange (N.pieces i).triangles.length).flatMap fun ti =>
            (List.finRange (N.pieces j).triangles.length).map fun tj =>
              ({ i := i, ti := ti, j := j, tj := tj, hij := h } : TriPair N)
        else []).length ≤ S * (S * S) := by
    intro i
    have hflat := pb_list_length_flatMap_le (List.finRange N.n) _ (S * S) (fun j _ => h1 i j)
    simp only [List.length_finRange] at hflat
    exact le_trans hflat (Nat.mul_le_mul_right _ hn)
  have h3 := pb_list_length_flatMap_le (List.finRange N.n) _ (S * (S * S)) (fun i _ => h2 i)
  simp only [List.length_finRange] at h3
  calc _ ≤ N.n * (S * (S * S)) := h3
    _ ≤ S * (S * (S * S)) := Nat.mul_le_mul_right _ hn
    _ = S ^ 4 := by ring

private lemma pb_edge_coord_lt (N : NormalizedConnInstance) (i : Fin N.n) (e : IntEdge)
    (he : e ∈ (N.pieces i).edges) :
    e.a.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ e.a.im.natAbs < 2 ^ (Sized.bitSize N - 1) ∧
    e.b.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ e.b.im.natAbs < 2 ^ (Sized.bitSize N - 1) := by
  have hp := pb_piece_bitSize_le N i
  have he_le : intEdgeBitLen e ≤ ((N.pieces i).edges.map intEdgeBitLen).sum :=
    pb_mem_le_sum (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hsum : intEdgeBitLen e ≤ Sized.bitSize N := by
    unfold normalizedPolygonBitLen at hp; omega
  unfold intEdgeBitLen gaussianIntBitLen intBitLen at hsum
  have h1 : natBitLen e.a.re.natAbs ≤ Sized.bitSize N - 1 := by omega
  have h2 : natBitLen e.a.im.natAbs ≤ Sized.bitSize N - 1 := by omega
  have h3 : natBitLen e.b.re.natAbs ≤ Sized.bitSize N - 1 := by omega
  have h4 : natBitLen e.b.im.natAbs ≤ Sized.bitSize N - 1 := by omega
  exact ⟨lt_of_lt_of_le (vf_lt_two_pow_natBitLen _) (Nat.pow_le_pow_right (by norm_num) h1),
         lt_of_lt_of_le (vf_lt_two_pow_natBitLen _) (Nat.pow_le_pow_right (by norm_num) h2),
         lt_of_lt_of_le (vf_lt_two_pow_natBitLen _) (Nat.pow_le_pow_right (by norm_num) h3),
         lt_of_lt_of_le (vf_lt_two_pow_natBitLen _) (Nat.pow_le_pow_right (by norm_num) h4)⟩

private lemma pb_tri_coord_lt (N : NormalizedConnInstance) (i : Fin N.n) (Δ : IntTriangle)
    (hΔ : Δ ∈ (N.pieces i).triangles) (q : Fin 3) :
    (Δ.v q).re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧
    (Δ.v q).im.natAbs < 2 ^ (Sized.bitSize N - 1) := by
  have hp := pb_piece_bitSize_le N i
  have hΔ_le : intTriangleBitLen Δ ≤ ((N.pieces i).triangles.map intTriangleBitLen).sum :=
    pb_mem_le_sum (List.mem_map.mpr ⟨Δ, hΔ, rfl⟩)
  have hsum : intTriangleBitLen Δ ≤ Sized.bitSize N := by
    unfold normalizedPolygonBitLen at hp; omega
  have hq : gaussianIntBitLen (Δ.v q) ≤ intTriangleBitLen Δ := by
    unfold intTriangleBitLen
    rcases q with ⟨q, hq3⟩
    rcases q with _ | _ | _ | q
    · change gaussianIntBitLen (Δ.v 0) ≤ _; omega
    · change gaussianIntBitLen (Δ.v 1) ≤ _; omega
    · change gaussianIntBitLen (Δ.v 2) ≤ _; omega
    · omega
  have hq' : intBitLen (Δ.v q).re + intBitLen (Δ.v q).im ≤ Sized.bitSize N := by
    unfold gaussianIntBitLen at hq; omega
  unfold intBitLen at hq'
  have h1 : natBitLen (Δ.v q).re.natAbs ≤ Sized.bitSize N - 1 := by omega
  have h2 : natBitLen (Δ.v q).im.natAbs ≤ Sized.bitSize N - 1 := by omega
  exact ⟨lt_of_lt_of_le (vf_lt_two_pow_natBitLen _) (Nat.pow_le_pow_right (by norm_num) h1),
         lt_of_lt_of_le (vf_lt_two_pow_natBitLen _) (Nat.pow_le_pow_right (by norm_num) h2)⟩

private lemma pb_vertBound_le (N : NormalizedConnInstance) :
    vertBound N ≤ 2 ^ (Sized.bitSize N - 1) := by
  have hpow_pos : 1 ≤ 2 ^ (Sized.bitSize N - 1) := Nat.two_pow_pos _
  have h1 : ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).edges.map fun e =>
        max (max e.a.re.natAbs e.a.im.natAbs) (max e.b.re.natAbs e.b.im.natAbs)).foldr max 0 ≤
      2 ^ (Sized.bitSize N - 1) - 1 := by
    apply pb_foldr_max_le
    intro x hx
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
    rcases hx with ⟨i, e, he, rfl⟩
    have hc := pb_edge_coord_lt N i e he
    omega
  have h2 : ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).triangles.flatMap fun Δ =>
        (List.finRange 3).map fun q =>
          max (Δ.v q).re.natAbs (Δ.v q).im.natAbs).foldr max 0 ≤
      2 ^ (Sized.bitSize N - 1) - 1 := by
    apply pb_foldr_max_le
    intro x hx
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
    rcases hx with ⟨i, Δ, hΔ, q, rfl⟩
    have hc := pb_tri_coord_lt N i Δ hΔ q
    omega
  unfold vertBound
  exact max_le (by omega) (by omega)

private lemma pb_geomBound_le (N : NormalizedConnInstance) :
    geomBound N ≤ 2 ^ Sized.bitSize N := by
  have hS2 : 2 ≤ Sized.bitSize N := pb_two_le_bitSize N
  have hpow_eq : 2 ^ (Sized.bitSize N - 1) + 2 ^ (Sized.bitSize N - 1) = 2 ^ Sized.bitSize N := by
    have hS1 : Sized.bitSize N = (Sized.bitSize N - 1) + 1 := by omega
    conv_rhs => rw [hS1, pow_succ, mul_two]
  have h1 : ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).edges.map fun e => max e.vec.re.natAbs e.vec.im.natAbs).foldr max 0 ≤
      2 ^ Sized.bitSize N - 1 := by
    apply pb_foldr_max_le
    intro x hx
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
    rcases hx with ⟨i, e, he, rfl⟩
    have hc := pb_edge_coord_lt N i e he
    have hre : e.vec.re.natAbs ≤ e.b.re.natAbs + e.a.re.natAbs := by
      change (e.b.re - e.a.re).natAbs ≤ _; omega
    have him : e.vec.im.natAbs ≤ e.b.im.natAbs + e.a.im.natAbs := by
      change (e.b.im - e.a.im).natAbs ≤ _; omega
    omega
  have h2 : ((List.finRange N.n).flatMap fun i =>
      (N.pieces i).triangles.flatMap fun Δ =>
        (List.finRange 3).map fun s => max (Δ.sideVec s).re.natAbs (Δ.sideVec s).im.natAbs).foldr max 0 ≤
      2 ^ Sized.bitSize N - 1 := by
    apply pb_foldr_max_le
    intro x hx
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
    rcases hx with ⟨i, Δ, hΔ, s, rfl⟩
    have hc0 := pb_tri_coord_lt N i Δ hΔ 0
    have hc1 := pb_tri_coord_lt N i Δ hΔ 1
    have hc2 := pb_tri_coord_lt N i Δ hΔ 2
    fin_cases s <;> simp only [IntTriangle.sideVec, GaussianInt.sub_re, GaussianInt.sub_im] <;> omega
  have hpowS : 1 ≤ 2 ^ Sized.bitSize N := Nat.two_pow_pos _
  unfold geomBound
  exact max_le (by omega) (by omega)

private lemma pb_natBitLen_vertBound_le (N : NormalizedConnInstance) :
    natBitLen (vertBound N) ≤ Sized.bitSize N := by
  have hlt : vertBound N < 2 ^ Sized.bitSize N :=
    lt_of_le_of_lt (pb_vertBound_le N)
      (Nat.pow_lt_pow_right (by norm_num) (by have := pb_two_le_bitSize N; omega))
  exact pb_natBitLen_le_of_lt_pow (by have := pb_two_le_bitSize N; omega) hlt

private lemma pb_natBitLen_geomBound_le (N : NormalizedConnInstance) :
    natBitLen (geomBound N) ≤ Sized.bitSize N + 1 := by
  have hlt : geomBound N < 2 ^ (Sized.bitSize N + 1) :=
    lt_of_le_of_lt (pb_geomBound_le N) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  exact pb_natBitLen_le_of_lt_pow (by omega) hlt

private lemma pb_natBitLen_refinedMaxEntry_le (N : NormalizedConnInstance) :
    natBitLen (refinedMaxEntry N) ≤ 2 * Sized.bitSize N ^ 2 + 5 * Sized.bitSize N + 4 := by
  set S := Sized.bitSize N
  have hn : N.n ≤ S := pb_n_le_bitSize N
  have hG : geomBound N ≤ 2 ^ S := pb_geomBound_le N
  have h4G2 : 4 * geomBound N ^ 2 ≤ 2 ^ (2 * S + 2) := by
    have hG2 : geomBound N ^ 2 ≤ 2 ^ (2 * S) := by
      calc geomBound N ^ 2 ≤ (2 ^ S) ^ 2 := Nat.pow_le_pow_left hG 2
        _ = 2 ^ (2 * S) := by rw [← pow_mul]; congr 1; ring
    calc 4 * geomBound N ^ 2 ≤ 2 ^ 2 * 2 ^ (2 * S) := by omega
      _ = 2 ^ (2 * S + 2) := by rw [← pow_add]; congr 1; ring
  have hpow : (4 * geomBound N ^ 2) ^ N.n ≤ 2 ^ (2 * S ^ 2 + 2 * S) := by
    calc (4 * geomBound N ^ 2) ^ N.n ≤ (2 ^ (2 * S + 2)) ^ N.n := Nat.pow_le_pow_left h4G2 _
      _ ≤ (2 ^ (2 * S + 2)) ^ S := Nat.pow_le_pow_right (Nat.two_pow_pos _) hn
      _ = 2 ^ ((2 * S + 2) * S) := by rw [← pow_mul]
      _ = 2 ^ (2 * S ^ 2 + 2 * S) := by congr 1; ring
  have hprod : 4 * (4 * geomBound N ^ 2) ^ N.n * geomBound N ≤ 2 ^ (2 * S ^ 2 + 3 * S + 2) := by
    calc 4 * (4 * geomBound N ^ 2) ^ N.n * geomBound N
        ≤ 2 ^ 2 * 2 ^ (2 * S ^ 2 + 2 * S) * 2 ^ S := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpow) hG
      _ = 2 ^ (2 * S ^ 2 + 3 * S + 2) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hlt : refinedMaxEntry N < 2 ^ (2 * S ^ 2 + 5 * S + 4) := by
    have hexp : 2 ^ (2 * S ^ 2 + 3 * S + 2) < 2 ^ (2 * S ^ 2 + 5 * S + 4) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    calc refinedMaxEntry N = 1 + 4 * (4 * geomBound N ^ 2) ^ N.n * geomBound N := rfl
      _ ≤ 1 + 2 ^ (2 * S ^ 2 + 3 * S + 2) := Nat.add_le_add_left hprod 1
      _ < 2 ^ (2 * S ^ 2 + 5 * S + 4) := by
          have : 1 ≤ 2 ^ (2 * S ^ 2 + 3 * S + 2) := Nat.two_pow_pos _
          have heq : 2 * S ^ 2 + 3 * S + 3 = (2 * S ^ 2 + 3 * S + 2) + 1 := by ring
          have h2 : 2 ^ (2 * S ^ 2 + 3 * S + 2) + 2 ^ (2 * S ^ 2 + 3 * S + 2) =
              2 ^ (2 * S ^ 2 + 3 * S + 3) := by
            conv_rhs => rw [heq, pow_succ, mul_two]
          have h3 : 2 ^ (2 * S ^ 2 + 3 * S + 3) < 2 ^ (2 * S ^ 2 + 5 * S + 4) :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
  exact pb_natBitLen_le_of_lt_pow (by omega) hlt

private def HasPolySize (f : NormalizedConnInstance → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ N : NormalizedConnInstance, f N ≤ C * (Sized.bitSize N + 1) ^ d

private lemma hps_le {f g : NormalizedConnInstance → ℕ} (hle : ∀ N, f N ≤ g N)
    (hg : HasPolySize g) : HasPolySize f := by
  rcases hg with ⟨C, d, h⟩
  exact ⟨C, d, fun N => le_trans (hle N) (h N)⟩

private lemma hps_const (k : ℕ) : HasPolySize (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

private lemma hps_bitSize : HasPolySize Sized.bitSize :=
  ⟨1, 1, fun N => by simp⟩

private lemma hps_add {f g : NormalizedConnInstance → ℕ} (hf : HasPolySize f) (hg : HasPolySize g) :
    HasPolySize (fun N => f N + g N) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ + C₂, max d₁ d₂, fun N => ?_⟩
  have hpow1 := Nat.pow_le_pow_right (Nat.succ_pos (Sized.bitSize N)) (le_max_left d₁ d₂)
  have hpow2 := Nat.pow_le_pow_right (Nat.succ_pos (Sized.bitSize N)) (le_max_right d₁ d₂)
  have hf' := le_trans (h₁ N) (Nat.mul_le_mul_left C₁ hpow1)
  have hg' := le_trans (h₂ N) (Nat.mul_le_mul_left C₂ hpow2)
  rw [add_mul]
  exact Nat.add_le_add hf' hg'

private lemma hps_mul {f g : NormalizedConnInstance → ℕ} (hf : HasPolySize f) (hg : HasPolySize g) :
    HasPolySize (fun N => f N * g N) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ * C₂, d₁ + d₂, fun N => ?_⟩
  calc f N * g N ≤ (C₁ * (Sized.bitSize N + 1) ^ d₁) * (C₂ * (Sized.bitSize N + 1) ^ d₂) :=
        Nat.mul_le_mul (h₁ N) (h₂ N)
    _ = (C₁ * C₂) * (Sized.bitSize N + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

private lemma hps_pow {f : NormalizedConnInstance → ℕ} (hf : HasPolySize f) (k : ℕ) :
    HasPolySize (fun N => f N ^ k) := by
  induction k with
  | zero => simpa using hps_const 1
  | succ k ih => simpa [pow_succ] using hps_mul ih hf

private lemma hps_n : HasPolySize (fun N => N.n) :=
  hps_le pb_n_le_bitSize hps_bitSize

private lemma hps_numEdges : HasPolySize (fun N => N.numEdges) :=
  hps_le pb_numEdges_le_bitSize hps_bitSize

private lemma hps_triPairs_length : HasPolySize (fun N => N.triPairs.length) :=
  hps_le pb_triPairs_length_le (hps_pow hps_bitSize 4)

private lemma hps_refinedNumRows : HasPolySize refinedNumRows := by
  refine hps_le (fun N => ?_) (hps_add (hps_add (hps_add (hps_mul (hps_const 4) hps_n)
    (hps_mul (hps_const 3) hps_triPairs_length)) (hps_const 2))
    (hps_mul (hps_const 10) (hps_pow hps_numEdges 2)))
  unfold refinedNumRows polytopeNumRows
  omega

private lemma hps_variantIntWidth : HasPolySize variantIntWidth := by
  have hbG : HasPolySize (fun N => natBitLen (geomBound N)) :=
    hps_le pb_natBitLen_geomBound_le (hps_add hps_bitSize (hps_const 1))
  have hbV : HasPolySize (fun N => natBitLen (vertBound N)) :=
    hps_le pb_natBitLen_vertBound_le hps_bitSize
  have hbB : HasPolySize (fun N => natBitLen (refinedMaxEntry N)) :=
    hps_le pb_natBitLen_refinedMaxEntry_le
      (hps_add (hps_add (hps_mul (hps_const 2) (hps_pow hps_bitSize 2))
        (hps_mul (hps_const 5) hps_bitSize)) (hps_const 4))
  have hbD : HasPolySize (fun N => natBitLen (2 * N.n - 1)) :=
    hps_le (fun N => by have := vf_natBitLen_le_self_add_one (2 * N.n - 1); omega)
      (hps_add (hps_mul (hps_const 2) hps_n) (hps_const 1))
  have hd : HasPolySize (fun N => 2 * N.n - 1) :=
    hps_le (fun N => Nat.sub_le _ _) (hps_mul (hps_const 2) hps_n)
  unfold variantIntWidth
  refine hps_add (hps_add (hps_add (hps_add (hps_const 10)
    (hps_mul (hps_add hd (hps_const 2)) (hps_add (hps_add hbD hbB) (hps_const 1))))
    (hps_mul (hps_add (hps_mul (hps_const 5) hps_n) (hps_const 4))
      (hps_add (hps_mul hps_n (hps_add hbG (hps_const 1))) (hps_const 1)))) hbG) hbV

private lemma pb_varBlockSizes_le (N : NormalizedConnInstance) (b : Fin numVarBlocks) :
    varBlockSizes N b ≤
      (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
        (2 * N.n + 3) * variantIntWidth N := by
  have hW : 1 ≤ variantIntWidth N := one_le_variantIntWidth N
  have hn : 1 ≤ N.n := N.hn
  have hm : 1 ≤ N.numEdges := N.numEdges_pos
  have hR_ge : 4 * (N.n - 1) + 3 * N.triPairs.length + 2 + 10 * N.numEdges ^ 2 = refinedNumRows N := rfl
  have hm_sq : N.numEdges ≤ N.numEdges ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hm_sq2 : N.numEdges * N.numEdges = N.numEdges ^ 2 := (sq _).symm
  have h5m : 5 * N.numEdges * N.numEdges = 5 * N.numEdges ^ 2 := by ring
  have hK_pos : 1 ≤ 2 * N.n + 3 := by omega
  have hM_pos : 1 ≤ refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1 := by omega
  have hb1 : ∀ {x}, x ≤ refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1 →
      x ≤ (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
        (2 * N.n + 3) * variantIntWidth N := fun hx =>
    le_trans hx (le_trans (Nat.le_mul_of_pos_right _ hK_pos) (Nat.le_mul_of_pos_right _ hW))
  have hb2 : ∀ {x y}, x ≤ refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1 →
      y ≤ 2 * N.n + 3 →
      x * y ≤ (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
        (2 * N.n + 3) * variantIntWidth N := fun hx hy =>
    le_trans (Nat.mul_le_mul hx hy) (Nat.le_mul_of_pos_right _ hW)
  have hbW1 : ∀ {x}, x ≤ refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1 →
      x * variantIntWidth N ≤ (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
        (2 * N.n + 3) * variantIntWidth N := fun hx =>
    Nat.mul_le_mul_right _ (le_trans hx (Nat.le_mul_of_pos_right _ hK_pos))
  have hbW2 : ∀ {x y}, x ≤ refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1 →
      y ≤ 2 * N.n + 3 →
      x * y * variantIntWidth N ≤ (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
        (2 * N.n + 3) * variantIntWidth N := fun hx hy =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)
  fin_cases b <;> dsimp only [varBlockSizes, varBlockSizesList, List.getElem_cons_zero,
    List.getElem_cons_succ]
  · exact hb1 (by omega)
  · exact hb2 (by omega) (by omega)
  · exact hb2 (by omega) (by omega)
  · rw [mul_comm N.n N.numEdges]; exact hb2 (by omega) (by omega)
  · rw [mul_comm N.n N.numEdges]; exact hb2 (by omega) (by omega)
  · exact hb1 (by omega)
  · exact hb2 (by omega) (by omega)
  · rw [h5m]; exact hb2 (by omega) (by omega)
  · rw [mul_comm (2 * N.n - 1) (refinedNumRows N)]; exact hb2 (by omega) (by omega)
  · exact hb1 (by omega)
  · rw [hm_sq2]; exact hb1 (by omega)
  · exact hb1 (by omega)
  · rw [hm_sq2]; exact hb1 (by omega)
  · rw [hm_sq2]; exact hb1 (by omega)
  · exact hbW1 (by omega)
  · exact hbW1 (by omega)
  · exact hbW1 (by omega)
  · exact hbW1 (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW1 (by omega)
  · exact hbW1 (by omega)
  · exact hbW1 (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hM_pos hK_pos)) le_rfl
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hbW2 (by omega) (by omega)
  · exact hb2 (by omega) (by omega)

private lemma hps_varCount : HasPolySize varCount := by
  have hblk : HasPolySize (fun N =>
      (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
        (2 * N.n + 3) * variantIntWidth N) :=
    hps_mul (hps_mul (hps_add (hps_add (hps_add hps_refinedNumRows
      (hps_mul (hps_const 5) (hps_pow hps_numEdges 2))) hps_triPairs_length) (hps_const 1))
      (hps_add (hps_mul (hps_const 2) hps_n) (hps_const 3))) hps_variantIntWidth
  refine hps_le (fun N => ?_) (hps_mul (hps_const numVarBlocks) hblk)
  unfold varCount totalVars
  rw [← Fin.sum_univ_def]
  calc ∑ b : Fin numVarBlocks, varBlockSizes N b
      ≤ ∑ _b : Fin numVarBlocks,
          (refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
            (2 * N.n + 3) * variantIntWidth N :=
        Finset.sum_le_sum fun b _ => pb_varBlockSizes_le N b
    _ = numVarBlocks *
          ((refinedNumRows N + 5 * N.numEdges ^ 2 + N.triPairs.length + 1) *
            (2 * N.n + 3) * variantIntWidth N) := by
        simp [Finset.sum_const]

theorem variantNormToPLLETR_n_bound :
    ∃ C d : ℕ, ∀ allowRefl reqSimple (N : NormalizedConnInstance),
      (variantNormToPLLETR allowRefl reqSimple N).n ≤ C * (Sized.bitSize N + 1) ^ d := by
  rcases hps_varCount with ⟨C, d, h⟩
  exact ⟨C, d, fun _ _ N => h N⟩

private lemma pb_pairs_bitSize_le (N : NormalizedConnInstance) :
    (∑ e : Fin (1 + N.numEdges),
      intVec2BitLen ((variantNormToPLLETR false false N).pairs e)) ≤
      (1 + N.numEdges) * (2 * Sized.bitSize N + 4) := by
  have hS2 : 2 ≤ Sized.bitSize N := pb_two_le_bitSize N
  have h1 : ∀ e : Fin (1 + N.numEdges),
      intVec2BitLen ((variantNormToPLLETR false false N).pairs e) ≤ 2 * Sized.bitSize N + 4 := by
    intro e
    dsimp only [variantNormToPLLETR]
    split_ifs with he0
    · simp [intVec2BitLen, intBitLen, natBitLen]
    · have hlen : e.1 - 1 < N.allEdges.length := by
        change e.1 - 1 < N.numEdges; have := e.2; omega
      have hed : N.edgeVec ⟨e.1 - 1, by have := e.2; omega⟩ =
          (N.allEdges.get ⟨e.1 - 1, hlen⟩).toIntVec2 := rfl
      rw [hed]
      have hmem : N.allEdges.get ⟨e.1 - 1, hlen⟩ ∈ N.allEdges := List.get_mem _ _
      have hmem' : N.allEdges.get ⟨e.1 - 1, hlen⟩ ∈
          (List.finRange N.n).flatMap (fun i => (N.pieces i).edges) := hmem
      rw [List.mem_flatMap] at hmem'
      rcases hmem' with ⟨i, _, he⟩
      have hc := pb_edge_coord_lt N i _ he
      have hre : (N.allEdges.get ⟨e.1 - 1, hlen⟩).vec.re.natAbs < 2 ^ Sized.bitSize N := by
        have hS1 : Sized.bitSize N = (Sized.bitSize N - 1) + 1 := by omega
        rw [hS1, pow_succ, mul_two]
        change ((N.allEdges.get ⟨e.1 - 1, hlen⟩).b.re -
          (N.allEdges.get ⟨e.1 - 1, hlen⟩).a.re).natAbs < _
        omega
      have him : (N.allEdges.get ⟨e.1 - 1, hlen⟩).vec.im.natAbs < 2 ^ Sized.bitSize N := by
        have hS1 : Sized.bitSize N = (Sized.bitSize N - 1) + 1 := by omega
        rw [hS1, pow_succ, mul_two]
        change ((N.allEdges.get ⟨e.1 - 1, hlen⟩).b.im -
          (N.allEdges.get ⟨e.1 - 1, hlen⟩).a.im).natAbs < _
        omega
      have h1' := pb_intBitLen_le_of_lt_pow (by omega) hre
      have h2' := pb_intBitLen_le_of_lt_pow (by omega) him
      simp only [intVec2BitLen, IntEdge.toIntVec2, GaussianInt.toIntVec2]
      omega
  calc ∑ e : Fin (1 + N.numEdges), intVec2BitLen ((variantNormToPLLETR false false N).pairs e)
      ≤ ∑ _e : Fin (1 + N.numEdges), (2 * Sized.bitSize N + 4) := Finset.sum_le_sum fun e _ => h1 e
    _ = (1 + N.numEdges) * (2 * Sized.bitSize N + 4) := by simp [Finset.sum_const]

private lemma pb_sum_exps_smConst {n : ℕ} (c : ℤ) :
    (∑ i : Fin n, (smConst (n := n) c).exps i) = 0 := by
  simp [smConst]

private lemma pb_sum_exps_smLinear {n : ℕ} (c : ℤ) (v : Fin n) :
    (∑ i : Fin n, (smLinear c v).exps i) = 1 := by
  simp [smLinear, Finset.sum_ite_eq']

private lemma pb_sum_exps_smSq {n : ℕ} (c : ℤ) (v : Fin n) :
    (∑ i : Fin n, (smSq c v).exps i) = 2 := by
  simp [smSq, Finset.sum_ite_eq']

private lemma pb_sparsePolySize_le {n : ℕ} (p : SparsePoly n) (L C D : ℕ)
    (hL : p.length ≤ L) (hC : ∀ m ∈ p, intBitLen m.coeff ≤ C)
    (hD : ∀ m ∈ p, (∑ i : Fin n, m.exps i) ≤ D) :
    sparsePolySize p ≤ 1 + L * (C + D + n + 1) := by
  unfold sparsePolySize
  have hs := pb_list_sum_map_le p sparseMonomialSize (C + D + n + 1) fun m hm => by
    unfold sparseMonomialSize
    have h1 := hC m hm
    have h2 := hD m hm
    omega
  have hmul := Nat.mul_le_mul_right (C + D + n + 1) hL
  omega

private lemma pb_qfFormulaSize_vfBigAnd {n : ℕ} (fs : List (QFFormula n)) (B : ℕ)
    (h : ∀ φ ∈ fs, qfFormulaSize φ ≤ B) :
    qfFormulaSize (vfBigAnd fs) ≤ fs.length * (B + 1) + 1 := by
  induction fs with
  | nil => simp [vfBigAnd, qfFormulaSize]
  | cons φ fs ih =>
    simp only [vfBigAnd, qfFormulaSize, List.length_cons]
    have hφ := h φ List.mem_cons_self
    have hfs := ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    nlinarith

private lemma pb_qfFormulaSize_vfBigOr {n : ℕ} (fs : List (QFFormula n)) (B : ℕ)
    (h : ∀ φ ∈ fs, qfFormulaSize φ ≤ B) :
    qfFormulaSize (vfBigOr fs) ≤ fs.length * (B + 1) + 1 := by
  induction fs with
  | nil => simp [vfBigOr, qfFormulaSize]
  | cons φ fs ih =>
    simp only [vfBigOr, qfFormulaSize, List.length_cons]
    have hφ := h φ List.mem_cons_self
    have hfs := ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    nlinarith

private lemma pb_qfFormulaSize_not {n : ℕ} (φ : QFFormula n) :
    qfFormulaSize (.not φ) = 1 + qfFormulaSize φ := rfl

private lemma pb_qfFormulaSize_and {n : ℕ} (φ ψ : QFFormula n) :
    qfFormulaSize (.and φ ψ) = 1 + qfFormulaSize φ + qfFormulaSize ψ := rfl

private lemma pb_qfFormulaSize_or {n : ℕ} (φ ψ : QFFormula n) :
    qfFormulaSize (.or φ ψ) = 1 + qfFormulaSize φ + qfFormulaSize ψ := rfl

private lemma pb_qfFormulaSize_varEqBool {n : ℕ} (v : Fin n) (b : Bool) :
    qfFormulaSize (varEqBool v b) ≤ 2 * n + 10 := by
  unfold varEqBool qfFormulaSize sparsePolySize
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sparseMonomialSize, smLinear, smConst]
  have he1 : (∑ i : Fin n, if i = v then 1 else 0) = 1 := by simp [Finset.sum_ite_eq']
  have he2 : (∑ _i : Fin n, (0 : ℕ)) = 0 := by simp
  have hc1 : intBitLen 1 = 2 := rfl
  have hc2 : intBitLen (if b then (-1 : ℤ) else 1) = 2 := by cases b <;> rfl
  rw [he1, he2, hc1, hc2]
  omega

private lemma pb_qfFormulaSize_imp1 {n : ℕ} (v : Fin n) (b : Bool) (φ : QFFormula n) :
    qfFormulaSize (imp1 v b φ) ≤ qfFormulaSize φ + 2 * n + 12 := by
  rw [imp1, pb_qfFormulaSize_or, pb_qfFormulaSize_not]
  have := pb_qfFormulaSize_varEqBool v b
  omega

private lemma pb_qfFormulaSize_imp2 {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (φ : QFFormula n) :
    qfFormulaSize (imp2 v₁ b₁ v₂ b₂ φ) ≤ qfFormulaSize φ + 4 * n + 24 := by
  unfold imp2
  have := pb_qfFormulaSize_imp1 v₁ b₁ (imp1 v₂ b₂ φ)
  have := pb_qfFormulaSize_imp1 v₂ b₂ φ
  omega

private lemma pb_qfFormulaSize_imp3 {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (φ : QFFormula n) :
    qfFormulaSize (imp3 v₁ b₁ v₂ b₂ v₃ b₃ φ) ≤ qfFormulaSize φ + 6 * n + 36 := by
  unfold imp3
  have := pb_qfFormulaSize_imp1 v₁ b₁ (imp1 v₂ b₂ (imp1 v₃ b₃ φ))
  have := pb_qfFormulaSize_imp1 v₂ b₂ (imp1 v₃ b₃ φ)
  have := pb_qfFormulaSize_imp1 v₃ b₃ φ
  omega

private lemma pb_qfFormulaSize_imp4 {n : ℕ} (v₁ : Fin n) (b₁ : Bool) (v₂ : Fin n) (b₂ : Bool)
    (v₃ : Fin n) (b₃ : Bool) (v₄ : Fin n) (b₄ : Bool) (φ : QFFormula n) :
    qfFormulaSize (imp4 v₁ b₁ v₂ b₂ v₃ b₃ v₄ b₄ φ) ≤ qfFormulaSize φ + 8 * n + 48 := by
  unfold imp4
  have := pb_qfFormulaSize_imp1 v₁ b₁ (imp1 v₂ b₂ (imp1 v₃ b₃ (imp1 v₄ b₄ φ)))
  have := pb_qfFormulaSize_imp1 v₂ b₂ (imp1 v₃ b₃ (imp1 v₄ b₄ φ))
  have := pb_qfFormulaSize_imp1 v₃ b₃ (imp1 v₄ b₄ φ)
  have := pb_qfFormulaSize_imp1 v₄ b₄ φ
  omega

private lemma pb_twoIntPoly_bounds {n W : ℕ} (hW : 1 ≤ W) (slot : Fin W → Fin n) :
    (twoIntPoly hW slot).length = W + 1 ∧
    (∀ m ∈ twoIntPoly hW slot, intBitLen m.coeff ≤ W + 1) ∧
    (∀ m ∈ twoIntPoly hW slot, (∑ i : Fin n, m.exps i) ≤ 1) := by
  unfold twoIntPoly
  refine ⟨by simp; omega, fun m hm => ?_, fun m hm => ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨i, rfl⟩ | (rfl | rfl)
    · have hi : ((2 : ℤ) ^ i.1).natAbs < 2 ^ W := by
        simpa using Nat.pow_lt_pow_right (by norm_num) (by have := i.2; omega : i.1 < W)
      exact pb_intBitLen_le_of_lt_pow hW hi
    · have hi : (-((2 : ℤ) ^ (W - 1))).natAbs < 2 ^ W := by
        simpa using Nat.pow_lt_pow_right (by norm_num) (by omega : W - 1 < W)
      exact pb_intBitLen_le_of_lt_pow hW hi
    · have : intBitLen (smConst (n := n) (-1)).coeff = 2 := rfl
      omega
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨i, rfl⟩ | (rfl | rfl)
    · simp [pb_sum_exps_smLinear]
    · simp [pb_sum_exps_smLinear]
    · simp [pb_sum_exps_smConst]

private lemma pb_polyScale_bounds {n : ℕ} (c : ℤ) (p : SparsePoly n) (L C D : ℕ)
    (hL : p.length ≤ L) (hC : ∀ m ∈ p, intBitLen m.coeff ≤ C)
    (hD : ∀ m ∈ p, (∑ i : Fin n, m.exps i) ≤ D) :
    (polyScale c p).length ≤ L ∧
    (∀ m ∈ polyScale c p, intBitLen m.coeff ≤ intBitLen c + C) ∧
    (∀ m ∈ polyScale c p, (∑ i : Fin n, m.exps i) ≤ D) := by
  refine ⟨by simpa [polyScale] using hL, fun m hm => ?_, fun m hm => ?_⟩
  · rw [polyScale, List.mem_map] at hm
    rcases hm with ⟨m₀, hm₀, rfl⟩
    exact le_trans (pb_intBitLen_mul_le c m₀.coeff) (Nat.add_le_add_left (hC m₀ hm₀) _)
  · rw [polyScale, List.mem_map] at hm
    rcases hm with ⟨m₀, hm₀, rfl⟩
    exact hD m₀ hm₀

private lemma pb_polySub_bounds {n : ℕ} (p q : SparsePoly n) (Lp Lq Cp Cq Dp Dq : ℕ)
    (hLp : p.length ≤ Lp) (hLq : q.length ≤ Lq)
    (hCp : ∀ m ∈ p, intBitLen m.coeff ≤ Cp) (hCq : ∀ m ∈ q, intBitLen m.coeff ≤ Cq)
    (hDp : ∀ m ∈ p, (∑ i : Fin n, m.exps i) ≤ Dp) (hDq : ∀ m ∈ q, (∑ i : Fin n, m.exps i) ≤ Dq) :
    (polySub p q).length ≤ Lp + Lq ∧
    (∀ m ∈ polySub p q, intBitLen m.coeff ≤ max Cp (2 + Cq)) ∧
    (∀ m ∈ polySub p q, (∑ i : Fin n, m.exps i) ≤ max Dp Dq) := by
  have hsc := pb_polyScale_bounds (-1) q Lq Cq Dq hLq hCq hDq
  have hc1 : intBitLen (-1) = 2 := rfl
  rw [hc1] at hsc
  unfold polySub
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add hLp hsc.1, fun m hm => ?_, fun m hm => ?_⟩
  · rw [List.mem_append] at hm
    rcases hm with hm | hm
    · exact le_trans (hCp m hm) (le_max_left _ _)
    · exact le_trans (hsc.2.1 m hm) (le_max_right _ _)
  · rw [List.mem_append] at hm
    rcases hm with hm | hm
    · exact le_trans (hDp m hm) (le_max_left _ _)
    · exact le_trans (hsc.2.2 m hm) (le_max_right _ _)

private lemma pb_polyMul_bounds {n : ℕ} (p q : SparsePoly n) (Lp Lq Cp Cq Dp Dq : ℕ)
    (hLp : p.length ≤ Lp) (hLq : q.length ≤ Lq)
    (hCp : ∀ m ∈ p, intBitLen m.coeff ≤ Cp) (hCq : ∀ m ∈ q, intBitLen m.coeff ≤ Cq)
    (hDp : ∀ m ∈ p, (∑ i : Fin n, m.exps i) ≤ Dp) (hDq : ∀ m ∈ q, (∑ i : Fin n, m.exps i) ≤ Dq) :
    (polyMul p q).length ≤ Lp * Lq ∧
    (∀ m ∈ polyMul p q, intBitLen m.coeff ≤ Cp + Cq) ∧
    (∀ m ∈ polyMul p q, (∑ i : Fin n, m.exps i) ≤ Dp + Dq) := by
  unfold polyMul
  refine ⟨?_, fun m hm => ?_, fun m hm => ?_⟩
  · have h1 := pb_list_length_flatMap_le p (fun m₁ => q.map (mulMon m₁)) Lq (fun _ _ => by simpa)
    exact le_trans h1 (Nat.mul_le_mul_right Lq hLp)
  · simp only [List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    exact le_trans (pb_intBitLen_mul_le m₁.coeff m₂.coeff) (Nat.add_le_add (hCp m₁ hm₁) (hCq m₂ hm₂))
  · simp only [List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    simp only [mulMon, Finset.sum_add_distrib]
    exact Nat.add_le_add (hDp m₁ hm₁) (hDq m₂ hm₂)

private lemma pb_polySum_bounds {n : ℕ} (ps : List (SparsePoly n)) (L C D : ℕ)
    (hL : ∀ p ∈ ps, p.length ≤ L) (hC : ∀ p ∈ ps, ∀ m ∈ p, intBitLen m.coeff ≤ C)
    (hD : ∀ p ∈ ps, ∀ m ∈ p, (∑ i : Fin n, m.exps i) ≤ D) :
    (polySum ps).length ≤ ps.length * L ∧
    (∀ m ∈ polySum ps, intBitLen m.coeff ≤ C) ∧
    (∀ m ∈ polySum ps, (∑ i : Fin n, m.exps i) ≤ D) := by
  unfold polySum
  refine ⟨pb_list_length_flatMap_le ps id L hL, fun m hm => ?_, fun m hm => ?_⟩
  · rw [List.mem_flatMap] at hm
    rcases hm with ⟨p, hp, hm⟩
    exact hC p hp m hm
  · rw [List.mem_flatMap] at hm
    rcases hm with ⟨p, hp, hm⟩
    exact hD p hp m hm

private lemma pb_slotLinEq_size {n W : ℕ} (hW : 1 ≤ W) (lhsSlot : Fin W → Fin n)
    (terms : List (ℤ × (Fin W → Fin n))) (c0 : ℤ) (C_t : ℕ)
    (hTerms : ∀ p ∈ terms, intBitLen p.1 ≤ C_t) (hc0 : intBitLen c0 ≤ C_t) :
    qfFormulaSize (slotLinEq hW lhsSlot terms c0) ≤
      2 + (W + 1 + (terms.length * (W + 1) + 1)) * (W + C_t + n + 9) := by
  have hLHS := pb_twoIntPoly_bounds hW lhsSlot
  have hPS := pb_polySum_bounds (terms.map fun p => polyScale p.1 (twoIntPoly hW p.2))
    (W + 1) (C_t + (W + 1)) 1
    (fun q hq => by
      rw [List.mem_map] at hq
      rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyScale_bounds p.1 _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.2).1)
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.2).2.2).1)
    (fun q hq m hm => by
      rw [List.mem_map] at hq
      rcases hq with ⟨p, hp, rfl⟩
      have hsc := (pb_polyScale_bounds p.1 _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.2).1)
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.2).2.2).2.1 m hm
      exact le_trans hsc (Nat.add_le_add_right (hTerms p hp) _))
    (fun q hq m hm => by
      rw [List.mem_map] at hq
      rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyScale_bounds p.1 _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.2).1)
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.2).2.2).2.2 m hm)
  simp only [List.length_map] at hPS
  let rhs := polySum (terms.map fun p => polyScale p.1 (twoIntPoly hW p.2)) ++ [smConst (2 * c0)]
  have hrhs_L : rhs.length ≤ terms.length * (W + 1) + 1 := by
    dsimp only [rhs]; rw [List.length_append, List.length_singleton]; exact Nat.add_le_add_right hPS.1 1
  have hrhs_C : ∀ m ∈ rhs, intBitLen m.coeff ≤ C_t + (W + 1) + 2 := by
    intro m hm
    dsimp only [rhs] at hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact le_trans (hPS.2.1 m hm) (by omega)
    · have h2 : intBitLen (2 * c0) ≤ intBitLen 2 + intBitLen c0 := pb_intBitLen_mul_le 2 c0
      have h2v : intBitLen 2 = 3 := rfl
      dsimp only [smConst]
      omega
  have hrhs_D : ∀ m ∈ rhs, (∑ i : Fin n, m.exps i) ≤ 1 := by
    intro m hm
    dsimp only [rhs] at hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hPS.2.2 m hm
    · simp [pb_sum_exps_smConst]
  have hSub := pb_polySub_bounds (twoIntPoly hW lhsSlot) rhs (W + 1) (terms.length * (W + 1) + 1)
    (W + 1) (C_t + (W + 1) + 2) 1 1 (le_of_eq hLHS.1) hrhs_L hLHS.2.1 hrhs_C hLHS.2.2 hrhs_D
  simp only [max_self] at hSub
  have hsp := pb_sparsePolySize_le _ _ _ _ hSub.1 hSub.2.1 hSub.2.2
  have hmax : max (W + 1) (2 + (C_t + (W + 1) + 2)) + 1 + n + 1 ≤ W + C_t + n + 9 := by omega
  have hmul := Nat.mul_le_mul_left (W + 1 + (terms.length * (W + 1) + 1)) hmax
  change 1 + sparsePolySize (polySub (twoIntPoly hW lhsSlot) rhs) ≤ _
  omega

private lemma pb_intMulEq_size {n W : ℕ} (hW : 1 ≤ W) (sA sB sC : Fin W → Fin n) :
    qfFormulaSize (intMulEq hW sA sB sC) ≤
      2 + ((W + 1) * (W + 1) + (W + 1)) * (4 * W + 12 + n) := by
  have hA := pb_twoIntPoly_bounds hW sA
  have hB := pb_twoIntPoly_bounds hW sB
  have hC := pb_twoIntPoly_bounds hW sC
  have hM := pb_polyMul_bounds (twoIntPoly hW sA) (twoIntPoly hW sB) (W + 1) (W + 1) (W + 1) (W + 1)
    1 1 (le_of_eq hA.1) (le_of_eq hB.1) hA.2.1 hB.2.1 hA.2.2 hB.2.2
  have hS := pb_polyScale_bounds 2 (twoIntPoly hW sC) (W + 1) (W + 1) 1 (le_of_eq hC.1) hC.2.1 hC.2.2
  have hc2 : intBitLen 2 = 3 := rfl
  rw [hc2] at hS
  have hSub := pb_polySub_bounds _ _ _ _ _ _ _ _ hM.1 hS.1 hM.2.1 hS.2.1 hM.2.2 hS.2.2
  have hsp := pb_sparsePolySize_le _ _ _ _ hSub.1 hSub.2.1 hSub.2.2
  change 1 + sparsePolySize _ ≤ _
  have h1 : max (W + 1 + (W + 1)) (2 + (3 + (W + 1))) ≤ 4 * W + 9 := by omega
  have h2 : max (1 + 1) 1 ≤ 2 := by omega
  nlinarith

private lemma pb_intSumMulEq_size {n W : ℕ} (hW : 1 ≤ W)
    (pairs : List ((Fin W → Fin n) × (Fin W → Fin n))) (posSign : Bool) (rhsSlot : Fin W → Fin n) :
    qfFormulaSize (intSumMulEq hW pairs posSign rhsSlot) ≤
      2 + (pairs.length * ((W + 1) * (W + 1)) + (W + 1)) * (4 * W + 12 + n) := by
  have hPS := pb_polySum_bounds
    (pairs.map fun p => polyMul (twoIntPoly hW p.1) (twoIntPoly hW p.2))
    ((W + 1) * (W + 1)) ((W + 1) + (W + 1)) (1 + 1)
    (fun q hq => by
      rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.1).1)
        (le_of_eq (pb_twoIntPoly_bounds hW p.2).1) (pb_twoIntPoly_bounds hW p.1).2.1
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.1).2.2
        (pb_twoIntPoly_bounds hW p.2).2.2).1)
    (fun q hq m hm => by
      rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.1).1)
        (le_of_eq (pb_twoIntPoly_bounds hW p.2).1) (pb_twoIntPoly_bounds hW p.1).2.1
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.1).2.2
        (pb_twoIntPoly_bounds hW p.2).2.2).2.1 m hm)
    (fun q hq m hm => by
      rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.1).1)
        (le_of_eq (pb_twoIntPoly_bounds hW p.2).1) (pb_twoIntPoly_bounds hW p.1).2.1
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.1).2.2
        (pb_twoIntPoly_bounds hW p.2).2.2).2.2 m hm)
  simp only [List.length_map] at hPS
  have hR := pb_twoIntPoly_bounds hW rhsSlot
  have hS := pb_polyScale_bounds (if posSign then 2 else -2) (twoIntPoly hW rhsSlot)
    (W + 1) (W + 1) 1 (le_of_eq hR.1) hR.2.1 hR.2.2
  have hc2 : intBitLen (if posSign then (2 : ℤ) else -2) = 3 := by cases posSign <;> rfl
  rw [hc2] at hS
  have hSub := pb_polySub_bounds _ _ _ _ _ _ _ _ hPS.1 hS.1 hPS.2.1 hS.2.1 hPS.2.2 hS.2.2
  have hsp := pb_sparsePolySize_le _ _ _ _ hSub.1 hSub.2.1 hSub.2.2
  change 1 + sparsePolySize _ ≤ _
  have h1 : max (W + 1 + (W + 1)) (2 + (3 + (W + 1))) ≤ 4 * W + 9 := by omega
  have h2 : max (1 + 1) 1 ≤ 2 := by omega
  nlinarith

private lemma pb_intSumMulSubProdEq_size {n W : ℕ} (hW : 1 ≤ W)
    (pairs : List ((Fin W → Fin n) × (Fin W → Fin n)))
    (mulA mulB rhsSlot : Fin W → Fin n) :
    qfFormulaSize (intSumMulSubProdEq hW pairs mulA mulB rhsSlot) ≤
      2 + (pairs.length * ((W + 1) * (W + 1)) + ((W + 1) * (W + 1) + (W + 1))) * (4 * W + 12 + n) := by
  have hPS := pb_polySum_bounds
    (pairs.map fun p => polyMul (twoIntPoly hW p.1) (twoIntPoly hW p.2))
    ((W + 1) * (W + 1)) ((W + 1) + (W + 1)) (1 + 1)
    (fun q hq => by
      rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.1).1)
        (le_of_eq (pb_twoIntPoly_bounds hW p.2).1) (pb_twoIntPoly_bounds hW p.1).2.1
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.1).2.2
        (pb_twoIntPoly_bounds hW p.2).2.2).1)
    (fun q hq m hm => by
      rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.1).1)
        (le_of_eq (pb_twoIntPoly_bounds hW p.2).1) (pb_twoIntPoly_bounds hW p.1).2.1
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.1).2.2
        (pb_twoIntPoly_bounds hW p.2).2.2).2.1 m hm)
    (fun q hq m hm => by
      rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
      exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW p.1).1)
        (le_of_eq (pb_twoIntPoly_bounds hW p.2).1) (pb_twoIntPoly_bounds hW p.1).2.1
        (pb_twoIntPoly_bounds hW p.2).2.1 (pb_twoIntPoly_bounds hW p.1).2.2
        (pb_twoIntPoly_bounds hW p.2).2.2).2.2 m hm)
  simp only [List.length_map] at hPS
  have hA := pb_twoIntPoly_bounds hW mulA
  have hB := pb_twoIntPoly_bounds hW mulB
  have hC := pb_twoIntPoly_bounds hW rhsSlot
  have hM := pb_polyMul_bounds (twoIntPoly hW mulA) (twoIntPoly hW mulB) (W + 1) (W + 1) (W + 1) (W + 1)
    1 1 (le_of_eq hA.1) (le_of_eq hB.1) hA.2.1 hB.2.1 hA.2.2 hB.2.2
  have hS := pb_polyScale_bounds 2 (twoIntPoly hW rhsSlot) (W + 1) (W + 1) 1 (le_of_eq hC.1) hC.2.1 hC.2.2
  have hc2 : intBitLen 2 = 3 := rfl
  rw [hc2] at hS
  let rhs := polyMul (twoIntPoly hW mulA) (twoIntPoly hW mulB) ++ polyScale 2 (twoIntPoly hW rhsSlot)
  have hrhs_L : rhs.length ≤ (W + 1) * (W + 1) + (W + 1) := by
    dsimp only [rhs]; rw [List.length_append]; exact Nat.add_le_add hM.1 hS.1
  have hrhs_C : ∀ m ∈ rhs, intBitLen m.coeff ≤ 2 * W + 6 := by
    intro m hm; dsimp only [rhs] at hm; rw [List.mem_append] at hm
    rcases hm with hm | hm
    · exact le_trans (hM.2.1 m hm) (by omega)
    · exact le_trans (hS.2.1 m hm) (by omega)
  have hrhs_D : ∀ m ∈ rhs, (∑ i : Fin n, m.exps i) ≤ 2 := by
    intro m hm; dsimp only [rhs] at hm; rw [List.mem_append] at hm
    rcases hm with hm | hm
    · exact hM.2.2 m hm
    · exact le_trans (hS.2.2 m hm) (by omega)
  have hSub := pb_polySub_bounds _ rhs _ _ _ _ _ _ hPS.1 hrhs_L hPS.2.1 hrhs_C hPS.2.2 hrhs_D
  have hsp := pb_sparsePolySize_le _ _ _ _ hSub.1 hSub.2.1 hSub.2.2
  change 1 + sparsePolySize _ ≤ _
  have h1 : max (W + 1 + (W + 1)) (2 + (2 * W + 6)) ≤ 4 * W + 9 := by omega
  have h2 : max (1 + 1) 2 = 2 := by omega
  nlinarith

private lemma pb_condReflectEdge_coord_lt (N : NormalizedConnInstance) (α : Fin N.numEdges) (b : Bool) :
    (condReflectEdge N α b).a.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧
    (condReflectEdge N α b).a.im.natAbs < 2 ^ (Sized.bitSize N - 1) ∧
    (condReflectEdge N α b).b.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧
    (condReflectEdge N α b).b.im.natAbs < 2 ^ (Sized.bitSize N - 1) := by
  have hmem : N.allEdges.get α ∈ N.allEdges := List.get_mem _ _
  have hmem' : N.allEdges.get α ∈
      (List.finRange N.n).flatMap (fun i => (N.pieces i).edges) := hmem
  rw [List.mem_flatMap] at hmem'
  rcases hmem' with ⟨i, _, he⟩
  have hc := pb_edge_coord_lt N i _ he
  rw [List.get_eq_getElem] at hc
  unfold condReflectEdge
  cases b
  · exact hc
  · exact ⟨by simpa [IntEdge.reflectY, GaussianInt.conj] using hc.2.2.1,
           by simpa [IntEdge.reflectY, GaussianInt.conj] using hc.2.2.2,
           by simpa [IntEdge.reflectY, GaussianInt.conj] using hc.1,
           by simpa [IntEdge.reflectY, GaussianInt.conj] using hc.2.1⟩

private lemma pb_condReflectTri_coord_lt (N : NormalizedConnInstance) (i : Fin N.n)
    (ti : Fin (N.pieces i).triangles.length) (b : Bool) (q : Fin 3) :
    ((condReflectTri N i ti b).v q).re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧
    ((condReflectTri N i ti b).v q).im.natAbs < 2 ^ (Sized.bitSize N - 1) := by
  have hmem : (N.pieces i).triangles.get ti ∈ (N.pieces i).triangles := List.get_mem _ _
  have hc0 := pb_tri_coord_lt N i _ hmem 0
  have hc1 := pb_tri_coord_lt N i _ hmem 1
  have hc2 := pb_tri_coord_lt N i _ hmem 2
  rw [List.get_eq_getElem] at hc0 hc1 hc2
  unfold condReflectTri
  cases b
  · exact pb_tri_coord_lt N i _ hmem q
  · fin_cases q <;> simpa [IntTriangle.reflectY, GaussianInt.conj] using
      (by first | exact hc0 | exact hc1 | exact hc2)

private lemma pb_diffDotRowConstsEq_size (N : NormalizedConnInstance)
    (r : Fin (refinedNumRows N)) (g : GaussianInt) (hg : g.re.natAbs ≤ 1 ∧ g.im.natAbs ≤ 1)
    (i₁ : Fin N.n) (p₁ : GaussianInt) (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) (hcζ : cζ.natAbs ≤ 1)
    (hp₁ : p₁.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₁.im.natAbs < 2 ^ (Sized.bitSize N - 1))
    (hp₂ : p₂.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₂.im.natAbs < 2 ^ (Sized.bitSize N - 1)) :
    qfFormulaSize (diffDotRowConstsEq N r g i₁ p₁ i₂ p₂ cζ) ≤
      (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
        (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1 := by
  have hW := one_le_variantIntWidth N
  have hS2 : 2 ≤ Sized.bitSize N := pb_two_le_bitSize N
  have hc_bnd : ∀ c : ℤ, c.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) + 5 → intBitLen c ≤ Sized.bitSize N + 5 := fun c hc => by
    have hpow : 2 * 2 ^ (Sized.bitSize N - 1) + 5 < 2 ^ (Sized.bitSize N + 3) := by
      have h1 : 2 * 2 ^ (Sized.bitSize N - 1) = 2 ^ Sized.bitSize N := by
        have hS1 : Sized.bitSize N = (Sized.bitSize N - 1) + 1 := by omega
        conv_rhs => rw [hS1, pow_succ, mul_comm]
      have h5 : 5 < 2 ^ 3 := by norm_num
      have h5' : 5 < 2 ^ (Sized.bitSize N + 1) :=
        lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hlt1 : 2 ^ Sized.bitSize N < 2 ^ (Sized.bitSize N + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      have heq : 2 ^ (Sized.bitSize N + 2) = 2 ^ (Sized.bitSize N + 1) + 2 ^ (Sized.bitSize N + 1) := by
        rw [pow_succ, mul_two]
      have hlt : 2 ^ (Sized.bitSize N + 2) < 2 ^ (Sized.bitSize N + 3) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (pb_intBitLen_le_of_lt_pow (by omega) (lt_of_le_of_lt hc hpow)) (by omega)
  unfold diffDotRowConstsEq
  dsimp only
  refine le_trans (pb_qfFormulaSize_vfBigAnd _
    (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
      (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9))
    fun φ hφ => ?_) ?_
  · rw [List.mem_append, List.mem_map] at hφ
    rcases hφ with ⟨k, _, rfl⟩ | hφ
    · refine le_trans (pb_slotLinEq_size hW _ [] _ (Sized.bitSize N + 5) (fun _ h => by cases h) ?_) ?_
      · apply hc_bnd
        have ha0 : (if k.1 = 2 * N.n - 1 - 1 then cζ else 0).natAbs ≤ 1 := by split_ifs <;> simp [hcζ]
        have ha1 : (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then g.re else 0).natAbs ≤ 1 := by split_ifs <;> simp [hg.1]
        have ha2 : (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then g.im else 0).natAbs ≤ 1 := by split_ifs <;> simp [hg.2]
        have ha3 : (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then g.re else 0).natAbs ≤ 1 := by split_ifs <;> simp [hg.1]
        have ha4 : (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then g.im else 0).natAbs ≤ 1 := by split_ifs <;> simp [hg.2]
        have hsum5 : (((((if k.1 = 2 * N.n - 1 - 1 then cζ else 0) +
              if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then g.re else 0) +
              if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then g.im else 0) -
              if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then g.re else 0) -
              if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then g.im else 0).natAbs ≤ 5 := by omega
        exact le_trans hsum5 (Nat.le_add_left 5 _)
      · simp only [List.length_nil, zero_mul, zero_add]
        have hL : variantIntWidth N + 1 + 1 ≤ variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1) := by omega
        have := Nat.mul_le_mul_right (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) hL
        omega
    · rw [List.mem_map] at hφ
      rcases hφ with ⟨m, _, rfl⟩
      have hu1re : (g.conj * p₁).re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) + 5 := by
        simp only [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im]
        have h1 : (g.re * p₁.re).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (g.re * p₁.re).natAbs = g.re.natAbs * p₁.re.natAbs := Int.natAbs_mul _ _
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.1 (le_of_lt hp₁.1)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have h2 : (-g.im * p₁.im).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (-g.im * p₁.im).natAbs = g.im.natAbs * p₁.im.natAbs := by rw [Int.natAbs_mul, Int.natAbs_neg]
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.2 (le_of_lt hp₁.2)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have hsub := Int.natAbs_sub_le (g.re * p₁.re) (-g.im * p₁.im)
        omega
      have hu1im : (g.conj * p₁).im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) + 5 := by
        simp only [GaussianInt.mul_im, GaussianInt.conj_re, GaussianInt.conj_im]
        have h1 : (g.re * p₁.im).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (g.re * p₁.im).natAbs = g.re.natAbs * p₁.im.natAbs := Int.natAbs_mul _ _
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.1 (le_of_lt hp₁.2)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have h2 : (-g.im * p₁.re).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (-g.im * p₁.re).natAbs = g.im.natAbs * p₁.re.natAbs := by rw [Int.natAbs_mul, Int.natAbs_neg]
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.2 (le_of_lt hp₁.1)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have hadd := Int.natAbs_add_le (g.re * p₁.im) (-g.im * p₁.re)
        omega
      have hu2re : (g.conj * p₂).re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) + 5 := by
        simp only [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im]
        have h1 : (g.re * p₂.re).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (g.re * p₂.re).natAbs = g.re.natAbs * p₂.re.natAbs := Int.natAbs_mul _ _
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.1 (le_of_lt hp₂.1)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have h2 : (-g.im * p₂.im).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (-g.im * p₂.im).natAbs = g.im.natAbs * p₂.im.natAbs := by rw [Int.natAbs_mul, Int.natAbs_neg]
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.2 (le_of_lt hp₂.2)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have hsub := Int.natAbs_sub_le (g.re * p₂.re) (-g.im * p₂.im)
        omega
      have hu2im : (g.conj * p₂).im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) + 5 := by
        simp only [GaussianInt.mul_im, GaussianInt.conj_re, GaussianInt.conj_im]
        have h1 : (g.re * p₂.im).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (g.re * p₂.im).natAbs = g.re.natAbs * p₂.im.natAbs := Int.natAbs_mul _ _
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.1 (le_of_lt hp₂.2)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have h2 : (-g.im * p₂.re).natAbs ≤ 2 ^ (Sized.bitSize N - 1) := by
          calc (-g.im * p₂.re).natAbs = g.im.natAbs * p₂.re.natAbs := by rw [Int.natAbs_mul, Int.natAbs_neg]
            _ ≤ 1 * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hg.2 (le_of_lt hp₂.1)
            _ = 2 ^ (Sized.bitSize N - 1) := one_mul _
        have hadd := Int.natAbs_add_le (g.re * p₂.im) (-g.im * p₂.re)
        omega
      have hlen : ((if m = i₂ then [((g.conj * p₂).re, zReSlot N i₂), (-(g.conj * p₂).im, zImSlot N i₂)] else []) ++
          (if m = i₁ then [(-(g.conj * p₁).re, zReSlot N i₁), ((g.conj * p₁).im, zImSlot N i₁)] else [])).length ≤ 4 := by
        rw [List.length_append]; split_ifs <;> simp
      have intBitLen_neg : ∀ z : ℤ, intBitLen (-z) = intBitLen z := fun z => by simp [intBitLen, Int.natAbs_neg]
      refine le_trans (pb_slotLinEq_size hW _ _ 0 (Sized.bitSize N + 5) (fun p hp => ?_) (hc_bnd 0 (by omega))) ?_
      · rw [List.mem_append] at hp
        rcases hp with hp | hp <;> split_ifs at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        all_goals
          first
          | exact False.elim hp
          | (rcases hp with rfl | rfl <;> first
              | exact hc_bnd _ hu2re
              | (rw [intBitLen_neg]; exact hc_bnd _ hu2im)
              | (rw [intBitLen_neg]; exact hc_bnd _ hu1re)
              | exact hc_bnd _ hu1im)
      · have hL : ∀ len ≤ 4, variantIntWidth N + 1 + (len * (variantIntWidth N + 1) + 1) ≤
            variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1) := fun len hl => by
          have := Nat.mul_le_mul_right (variantIntWidth N + 1) hl; omega
        have := Nat.mul_le_mul_right (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) (hL _ hlen)
        omega
  · simp only [List.length_append, List.length_map, List.length_finRange]
    have hl : (2 * N.n - 1) + N.n ≤ 2 * N.n + N.n + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1

private lemma pb_diffDotRowLinEq_size (N : NormalizedConnInstance)
    (r : Fin (refinedNumRows N)) (gc : GaussianInt)
    (hgc : gc.re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) ∧ gc.im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1))
    (ig i₁ : Fin N.n) (p₁ : GaussianInt) (i₂ : Fin N.n) (p₂ : GaussianInt) (cζ : ℤ) (hcζ : cζ.natAbs ≤ 1)
    (hp₁ : p₁.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₁.im.natAbs < 2 ^ (Sized.bitSize N - 1))
    (hp₂ : p₂.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₂.im.natAbs < 2 ^ (Sized.bitSize N - 1)) :
    qfFormulaSize (diffDotRowLinEq N r gc ig i₁ p₁ i₂ p₂ cζ) ≤
      (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
        (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1 := by
  have hW := one_le_variantIntWidth N
  have hS2 : 2 ≤ Sized.bitSize N := pb_two_le_bitSize N
  have hc_bnd : ∀ c : ℤ, c.natAbs ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 + 5 →
      intBitLen c ≤ 2 * Sized.bitSize N + 5 := fun c hc => by
    have hpow : 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 + 5 < 2 ^ (2 * Sized.bitSize N + 4) := by
      have h1 : 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 = 2 ^ (2 * Sized.bitSize N) := by
        calc 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 = 2 ^ 2 * 2 ^ (2 * (Sized.bitSize N - 1)) := by
              rw [← pow_mul, mul_comm (Sized.bitSize N - 1) 2]; rfl
          _ = 2 ^ (2 + 2 * (Sized.bitSize N - 1)) := by rw [← pow_add]
          _ = 2 ^ (2 * Sized.bitSize N) := by congr 1; omega
      have h5 : 5 < 2 ^ 3 := by norm_num
      have h2 : 5 < 2 ^ (2 * Sized.bitSize N) :=
        lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have heq : 2 ^ (2 * Sized.bitSize N + 1) = 2 ^ (2 * Sized.bitSize N) + 2 ^ (2 * Sized.bitSize N) := by
        rw [pow_succ, mul_two]
      have hlt : 2 ^ (2 * Sized.bitSize N + 1) < 2 ^ (2 * Sized.bitSize N + 4) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (pb_intBitLen_le_of_lt_pow (by omega) (lt_of_le_of_lt hc hpow)) (by omega)
  unfold diffDotRowLinEq
  dsimp only
  refine le_trans (pb_qfFormulaSize_vfBigAnd _
    (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
      (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9))
    fun φ hφ => ?_) ?_
  · rw [List.mem_append, List.mem_map] at hφ
    rcases hφ with ⟨k, _, rfl⟩ | hφ
    · have hlen : ((if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)] else []) ++
          (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)] else []) ++
          (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)] else []) ++
          (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)] else [])).length ≤ 8 := by
        simp only [List.length_append]
        have ha : (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) then [(gc.re, zReSlot N ig), (-gc.im, zImSlot N ig)] else []).length ≤ 2 := by
          split_ifs <;> simp
        have hb : (if i₁.1 ≠ 0 ∧ k.1 = 2 * (i₁.1 - 1) + 1 then [(gc.re, zImSlot N ig), (gc.im, zReSlot N ig)] else []).length ≤ 2 := by
          split_ifs <;> simp
        have hc : (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) then [(-gc.re, zReSlot N ig), (gc.im, zImSlot N ig)] else []).length ≤ 2 := by
          split_ifs <;> simp
        have hd : (if i₂.1 ≠ 0 ∧ k.1 = 2 * (i₂.1 - 1) + 1 then [(-gc.re, zImSlot N ig), (-gc.im, zReSlot N ig)] else []).length ≤ 2 := by
          split_ifs <;> simp
        omega
      refine le_trans (pb_slotLinEq_size hW _ _ _ (2 * Sized.bitSize N + 5) (fun p hp => ?_) ?_) ?_
      · have hgc_bnd : ∀ c : ℤ, c = gc.re ∨ c = -gc.re ∨ c = gc.im ∨ c = -gc.im →
            intBitLen c ≤ 2 * Sized.bitSize N + 5 := fun c hc => by
          apply hc_bnd
          have hpow1 : 1 ≤ 2 ^ (Sized.bitSize N - 1) := Nat.two_pow_pos _
          have hsq : 2 * 2 ^ (Sized.bitSize N - 1) ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by nlinarith only [hpow1]
          have hnat : c.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
            rcases hc with rfl | rfl | rfl | rfl <;> try simp only [Int.natAbs_neg]
            · exact hgc.1
            · exact hgc.1
            · exact hgc.2
            · exact hgc.2
          exact le_trans hnat (le_trans hsq (Nat.le_add_right _ 5))
        simp only [List.mem_append] at hp
        rcases hp with ((hp | hp) | hp) | hp <;> split_ifs at hp <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        all_goals
          first
          | exact False.elim hp
          | (rcases hp with rfl | rfl <;>
              [exact hgc_bnd _ (Or.inl rfl); exact hgc_bnd _ (Or.inr (Or.inr (Or.inr rfl)))])
          | (rcases hp with rfl | rfl <;>
              [exact hgc_bnd _ (Or.inl rfl); exact hgc_bnd _ (Or.inr (Or.inr (Or.inl rfl)))])
          | (rcases hp with rfl | rfl <;>
              [exact hgc_bnd _ (Or.inr (Or.inl rfl)); exact hgc_bnd _ (Or.inr (Or.inr (Or.inl rfl)))])
          | (rcases hp with rfl | rfl <;>
              [exact hgc_bnd _ (Or.inr (Or.inl rfl)); exact hgc_bnd _ (Or.inr (Or.inr (Or.inr rfl)))])
      · apply hc_bnd
        split_ifs
        · exact le_trans hcζ (by have := Nat.two_pow_pos (2 * (Sized.bitSize N - 1)); omega)
        · simp
      · have hL : ∀ len ≤ 8, variantIntWidth N + 1 + (len * (variantIntWidth N + 1) + 1) ≤
            variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1) := fun len hl => by
          have := Nat.mul_le_mul_right (variantIntWidth N + 1) hl; omega
        have := Nat.mul_le_mul_right (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) (hL _ hlen)
        omega
    · rw [List.mem_map] at hφ
      rcases hφ with ⟨m, _, rfl⟩
      have hmul_bnd : ∀ p : GaussianInt,
          p.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p.im.natAbs < 2 ^ (Sized.bitSize N - 1) →
          (gc.conj * p).re.natAbs ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 + 5 ∧
          (gc.conj * p).im.natAbs ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 + 5 := fun p hp => by
        constructor
        · simp only [GaussianInt.mul_re, GaussianInt.conj_re, GaussianInt.conj_im]
          have h1 : (gc.re * p.re).natAbs ≤ 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
            calc (gc.re * p.re).natAbs = gc.re.natAbs * p.re.natAbs := Int.natAbs_mul _ _
              _ ≤ (2 * 2 ^ (Sized.bitSize N - 1)) * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hgc.1 (le_of_lt hp.1)
              _ = 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
          have h2 : (-gc.im * p.im).natAbs ≤ 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
            calc (-gc.im * p.im).natAbs = gc.im.natAbs * p.im.natAbs := by rw [Int.natAbs_mul, Int.natAbs_neg]
              _ ≤ (2 * 2 ^ (Sized.bitSize N - 1)) * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hgc.2 (le_of_lt hp.2)
              _ = 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
          have hsub := Int.natAbs_sub_le (gc.re * p.re) (-gc.im * p.im)
          omega
        · simp only [GaussianInt.mul_im, GaussianInt.conj_re, GaussianInt.conj_im]
          have h1 : (gc.re * p.im).natAbs ≤ 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
            calc (gc.re * p.im).natAbs = gc.re.natAbs * p.im.natAbs := Int.natAbs_mul _ _
              _ ≤ (2 * 2 ^ (Sized.bitSize N - 1)) * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hgc.1 (le_of_lt hp.2)
              _ = 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
          have h2 : (-gc.im * p.re).natAbs ≤ 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
            calc (-gc.im * p.re).natAbs = gc.im.natAbs * p.re.natAbs := by rw [Int.natAbs_mul, Int.natAbs_neg]
              _ ≤ (2 * 2 ^ (Sized.bitSize N - 1)) * 2 ^ (Sized.bitSize N - 1) := Nat.mul_le_mul hgc.2 (le_of_lt hp.1)
              _ = 2 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
          have hadd := Int.natAbs_add_le (gc.re * p.im) (-gc.im * p.re)
          omega
      have hu1 := hmul_bnd p₁ hp₁
      have hu2 := hmul_bnd p₂ hp₂
      have hlen : ((if m = i₂ then [((gc.conj * p₂).re, zProdReSlot N ig i₂), (-(gc.conj * p₂).im, zProdImSlot N ig i₂)] else []) ++
          (if m = i₁ then [(-(gc.conj * p₁).re, zProdReSlot N ig i₁), ((gc.conj * p₁).im, zProdImSlot N ig i₁)] else [])).length ≤ 8 := by
        rw [List.length_append]; split_ifs <;> simp
      have intBitLen_neg : ∀ z : ℤ, intBitLen (-z) = intBitLen z := fun z => by simp [intBitLen, Int.natAbs_neg]
      refine le_trans (pb_slotLinEq_size hW _ _ 0 (2 * Sized.bitSize N + 5) (fun p hp => ?_) (hc_bnd 0 (by omega))) ?_
      · rw [List.mem_append] at hp
        rcases hp with hp | hp <;> split_ifs at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        all_goals
          first
          | exact False.elim hp
          | (rcases hp with rfl | rfl <;> first
              | exact hc_bnd _ hu2.1
              | (rw [intBitLen_neg]; exact hc_bnd _ hu2.2)
              | (rw [intBitLen_neg]; exact hc_bnd _ hu1.1)
              | exact hc_bnd _ hu1.2)
      · have hL : ∀ len ≤ 8, variantIntWidth N + 1 + (len * (variantIntWidth N + 1) + 1) ≤
            variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1) := fun len hl => by
          have := Nat.mul_le_mul_right (variantIntWidth N + 1) hl; omega
        have := Nat.mul_le_mul_right (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) (hL _ hlen)
        omega
  · simp only [List.length_append, List.length_map, List.length_finRange]
    have hl : (2 * N.n - 1) + N.n ≤ 2 * N.n + N.n + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1

private lemma pb_hps_list_vfBigAnd {m : NormalizedConnInstance → ℕ}
    {f : ∀ N : NormalizedConnInstance, List (QFFormula (m N))}
    {L B : NormalizedConnInstance → ℕ}
    (hL : HasPolySize L) (hB : HasPolySize B)
    (hlen : ∀ N, (f N).length ≤ L N)
    (helem : ∀ N, ∀ φ ∈ f N, qfFormulaSize φ ≤ B N) :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (f N))) := by
  refine hps_le (fun N => ?_) (hps_add (hps_mul hL (hps_add hB (hps_const 1))) (hps_const 1))
  exact le_trans (pb_qfFormulaSize_vfBigAnd (f N) (B N) (helem N))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hlen N)) 1)

private lemma pb_boolSignFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (boolSignFs N))) := by
  have hB : HasPolySize (fun N => 2 + 2 * (5 + varCount N)) :=
    hps_add (hps_const 2) (hps_mul (hps_const 2) (hps_add (hps_const 5) hps_varCount))
  refine @pb_hps_list_vfBigAnd varCount boolSignFs
    boolVarCount (fun N => 2 + 2 * (5 + varCount N))
    (hps_le boolVarCount_le_varCount hps_varCount) hB
    (fun N => by rw [boolSignFs, List.length_map, List.length_finRange])
    (fun N φ hφ => ?_)
  unfold boolSignFs at hφ
  rw [List.mem_map] at hφ
  rcases hφ with ⟨v, _, rfl⟩
  change 1 + sparsePolySize _ ≤ _
  have hsp := pb_sparsePolySize_le
    [smSq 1 ⟨v.1, lt_of_lt_of_le v.2 (boolVarCount_le_varCount N)⟩, smConst (-1)]
    2 2 2 le_rfl
    (fun m hm => by
      rw [List.mem_cons, List.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact le_rfl
      · exact le_rfl)
    (fun m hm => by
      rw [List.mem_cons, List.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact le_of_eq (pb_sum_exps_smSq _ _)
      · exact le_trans (le_of_eq (pb_sum_exps_smConst _)) (by omega))
  omega

private lemma pb_reflFs_size (allowRefl : Bool) :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (reflFs allowRefl N))) := by
  refine pb_hps_list_vfBigAnd (L := fun N => N.n) (B := fun N => 2 * varCount N + 10)
    hps_n (hps_add (hps_mul (hps_const 2) hps_varCount) (hps_const 10))
    (fun N => by unfold reflFs; split_ifs <;> simp)
    (fun N φ hφ => ?_)
  unfold reflFs at hφ
  split_ifs at hφ
  · cases hφ
  · rw [List.mem_map] at hφ; rcases hφ with ⟨i, _, rfl⟩
    exact pb_qfFormulaSize_varEqBool _ _

private lemma pb_oneHotFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (oneHotFs N))) := by
  have hK : HasPolySize (fun N => refinedNumRows N + N.n + N.numEdges + 4) :=
    hps_add (hps_add (hps_add hps_refinedNumRows hps_n) hps_numEdges) (hps_const 4)
  have hL : HasPolySize (fun N => 4 * N.n + N.triPairs.length + 5 * N.numEdges ^ 2 + 2 * N.n + 1 + N.numEdges) :=
    hps_add (hps_add (hps_add (hps_add (hps_add (hps_mul (hps_const 4) hps_n) hps_triPairs_length)
      (hps_mul (hps_const 5) (hps_pow hps_numEdges 2))) (hps_mul (hps_const 2) hps_n)) (hps_const 1)) hps_numEdges
  have hB : HasPolySize (fun N =>
      2 + (refinedNumRows N + N.n + N.numEdges + 4 + 1) *
        (refinedNumRows N + N.n + N.numEdges + 4 + 6 + varCount N)) :=
    hps_add (hps_const 2) (hps_mul (hps_add hK (hps_const 1))
      (hps_add (hps_add hK (hps_const 6)) hps_varCount))
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · unfold oneHotFs
    simp only [List.length_append, List.length_map, List.length_finRange,
      List.length_cons, List.length_nil]
    have hsign : ((List.finRange 5).flatMap fun tag =>
        (List.finRange N.numEdges).flatMap fun α =>
          (List.finRange N.numEdges).map fun β => oneHot (signVar N tag α β)).length =
        5 * N.numEdges ^ 2 := by
      have h1 : ∀ tag : Fin 5, ((List.finRange N.numEdges).flatMap fun α =>
          (List.finRange N.numEdges).map fun β => oneHot (signVar N tag α β)).length =
          N.numEdges * N.numEdges := fun tag => by
        rw [List.length_flatMap]
        simp [List.map_const']
      rw [List.length_flatMap]
      simp [h1, List.map_const', pow_two]
      ring
    rw [hsign]
    omega
  · have hoh : ∀ {K : ℕ} (f : Fin K → Fin (varCount N)),
        K ≤ refinedNumRows N + N.n + N.numEdges + 4 →
        qfFormulaSize (oneHot f) ≤
          2 + (refinedNumRows N + N.n + N.numEdges + 4 + 1) *
            (refinedNumRows N + N.n + N.numEdges + 4 + 6 + varCount N) := by
      intro K f hKle
      unfold oneHot qfFormulaSize
      have hsp := pb_sparsePolySize_le (((List.finRange K).map fun q => smLinear 1 (f q)) ++ [smConst ((K : ℤ) - 2)])
        (K + 1) (K + 4) 1
        (by simp)
        (fun m hm => by
          rw [List.mem_append, List.mem_map, List.mem_singleton] at hm
          rcases hm with ⟨q, _, rfl⟩ | rfl
          · dsimp only [smLinear]; have : intBitLen 1 = 2 := by unfold intBitLen natBitLen; simp
            omega
          · dsimp only [smConst]
            have hnat : ((K : ℤ) - 2).natAbs ≤ K + 2 := by omega
            exact le_trans (pb_intBitLen_le_self_add_two ((K : ℤ) - 2)) (by omega))
        (fun m hm => by
          rw [List.mem_append, List.mem_map, List.mem_singleton] at hm
          rcases hm with ⟨q, _, rfl⟩ | rfl
          · simp [pb_sum_exps_smLinear]
          · simp [pb_sum_exps_smConst])
      have hmul := Nat.mul_le_mul (by omega : K + 1 ≤ refinedNumRows N + N.n + N.numEdges + 4 + 1)
        (by omega : K + 4 + 1 + varCount N + 1 ≤ refinedNumRows N + N.n + N.numEdges + 4 + 6 + varCount N)
      omega
    unfold oneHotFs at hφ
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_singleton] at hφ
    rcases hφ with ((((((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨pIdx, rfl⟩) |
      ⟨tag, α, β, rfl⟩) | ⟨k, rfl⟩) | rfl) | ⟨k, rfl⟩)
    all_goals refine hoh _ ?_; omega

private lemma pb_treeFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (treeFs N))) := by
  have hL : HasPolySize (fun N => 1 + N.n ^ 4 + 2 * (N.n * N.numEdges)) :=
    hps_add (hps_add (hps_const 1) (hps_pow hps_n 4))
      (hps_mul (hps_const 2) (hps_mul hps_n hps_numEdges))
  have hB : HasPolySize (fun N => 8 * varCount N + 60) :=
    hps_add (hps_mul (hps_const 8) hps_varCount) (hps_const 60)
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · unfold treeFs
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hnonroot : (((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
        (List.finRange N.n).flatMap fun p =>
          (List.finRange N.n).flatMap fun dp =>
            (List.finRange N.n).map fun dj =>
              if dp.1 < dj.1 then QFFormula.const true
              else imp3 (parentVar N j p) true (depthVar N p dp) true (depthVar N j dj) true (.const false)).length ≤
        N.n ^ 4 := by
      have h1 := pb_list_length_flatMap_le ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0))
        (fun j => (List.finRange N.n).flatMap fun p =>
          (List.finRange N.n).flatMap fun dp =>
            (List.finRange N.n).map fun dj =>
              if dp.1 < dj.1 then QFFormula.const true
              else imp3 (parentVar N j p) true (depthVar N p dp) true (depthVar N j dj) true (.const false))
        (N.n * (N.n * N.n))
        (fun j _ => by
          have h2 := pb_list_length_flatMap_le (List.finRange N.n)
            (fun p => (List.finRange N.n).flatMap fun dp =>
              (List.finRange N.n).map fun dj =>
                if dp.1 < dj.1 then QFFormula.const true
                else imp3 (parentVar N j p) true (depthVar N p dp) true (depthVar N j dj) true (.const false))
            (N.n * N.n)
            (fun p _ => by
              have h3 := pb_list_length_flatMap_le (List.finRange N.n)
                (fun dp => (List.finRange N.n).map fun dj =>
                  if dp.1 < dj.1 then QFFormula.const true
                  else imp3 (parentVar N j p) true (depthVar N p dp) true (depthVar N j dj) true (.const false))
                N.n
                (fun dp _ => by simp)
              simp only [List.length_finRange] at h3; exact h3)
          simp only [List.length_finRange] at h2; exact h2)
      have hfilt : ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).length ≤ N.n :=
        le_trans (List.length_filter_le _ _) (by simp)
      calc _ ≤ _ := h1
        _ ≤ N.n * (N.n * (N.n * N.n)) := Nat.mul_le_mul_right _ hfilt
        _ = N.n ^ 4 := by ring
    have hpe : ((List.finRange N.n).flatMap fun j =>
        (List.finRange N.numEdges).map fun α =>
          imp1 (pEdgeVar N j α) true (varEqBool (parentVar N j (ownerPiece N α)) true)).length =
        N.n * N.numEdges := by
      rw [List.length_flatMap]; simp [List.map_const']
    have hce : ((List.finRange N.n).flatMap fun j =>
        (List.finRange N.numEdges).map fun α =>
          if ownerPiece N α = j then .const true else varEqBool (cEdgeVar N j α) false).length =
        N.n * N.numEdges := by
      rw [List.length_flatMap]; simp [List.map_const']
    omega
  · unfold treeFs at hφ
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, List.mem_map] at hφ
    rcases hφ with ((rfl | ⟨j, _, p, dp, dj, rfl⟩) | ⟨j, α, rfl⟩) | ⟨j, α, rfl⟩
    · have := pb_qfFormulaSize_varEqBool (depthVar N ⟨0, N.hn⟩ ⟨0, N.hn⟩) true; omega
    · split_ifs
      · simp [qfFormulaSize]
      · have := pb_qfFormulaSize_imp3 (parentVar N j p) true (depthVar N p dp) true (depthVar N j dj) true
          (QFFormula.const false)
        simp only [qfFormulaSize] at this; omega
    · have := pb_qfFormulaSize_imp1 (pEdgeVar N j α) true (varEqBool (parentVar N j (ownerPiece N α)) true)
      have := pb_qfFormulaSize_varEqBool (parentVar N j (ownerPiece N α)) true
      omega
    · split_ifs
      · simp [qfFormulaSize]
      · have := pb_qfFormulaSize_varEqBool (cEdgeVar N j α) false; omega

private lemma pb_zProdIm_size (N : NormalizedConnInstance) (i j : Fin N.n) :
    qfFormulaSize (.atom (.eqZero (polySub
      (polySub
        (polyMul (twoIntPoly (one_le_variantIntWidth N) (zReSlot N i))
          (twoIntPoly (one_le_variantIntWidth N) (zImSlot N j)))
        (polyMul (twoIntPoly (one_le_variantIntWidth N) (zImSlot N i))
          (twoIntPoly (one_le_variantIntWidth N) (zReSlot N j))))
      (polyScale 2 (twoIntPoly (one_le_variantIntWidth N) (zProdImSlot N i j)))))) ≤
      1 + (1 + (2 * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) + (variantIntWidth N + 1)) *
        (4 * variantIntWidth N + 12 + varCount N)) := by
  have hW1 := one_le_variantIntWidth N
  have hA := pb_twoIntPoly_bounds hW1 (zReSlot N i)
  have hB := pb_twoIntPoly_bounds hW1 (zImSlot N j)
  have hC := pb_twoIntPoly_bounds hW1 (zImSlot N i)
  have hD := pb_twoIntPoly_bounds hW1 (zReSlot N j)
  have hE := pb_twoIntPoly_bounds hW1 (zProdImSlot N i j)
  have hM1 := pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq hA.1) (le_of_eq hB.1) hA.2.1 hB.2.1 hA.2.2 hB.2.2
  have hM2 := pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq hC.1) (le_of_eq hD.1) hC.2.1 hD.2.1 hC.2.2 hD.2.2
  have hSub1 := pb_polySub_bounds _ _ _ _ _ _ _ _ hM1.1 hM2.1 hM1.2.1 hM2.2.1 hM1.2.2 hM2.2.2
  have hSc := pb_polyScale_bounds 2 _ _ _ _ (le_of_eq hE.1) hE.2.1 hE.2.2
  have hc2 : intBitLen 2 = 3 := by decide
  rw [hc2] at hSc
  have hSub2 := pb_polySub_bounds _ _ _ _ _ _ _ _ hSub1.1 hSc.1 hSub1.2.1 hSc.2.1 hSub1.2.2 hSc.2.2
  have hsp := pb_sparsePolySize_le _ _ _ _ hSub2.1 hSub2.2.1 hSub2.2.2
  have hmul := Nat.mul_le_mul
    (by omega : (variantIntWidth N + 1) * (variantIntWidth N + 1) +
        (variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1) ≤
      2 * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) + (variantIntWidth N + 1))
    (by omega : max (max (variantIntWidth N + 1 + (variantIntWidth N + 1))
        (2 + (variantIntWidth N + 1 + (variantIntWidth N + 1)))) (2 + (3 + (variantIntWidth N + 1))) +
      max (max (1 + 1) (1 + 1)) 1 + varCount N + 1 ≤ 4 * variantIntWidth N + 12 + varCount N)
  change 1 + sparsePolySize _ ≤ _
  omega

private lemma pb_zFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (zFs N))) := by
  have hL : HasPolySize (fun N =>
      2 + 2 * (N.n * N.numEdges) + 2 * (N.n * N.numEdges) + 2 * (N.n * N.n) + 1 + N.n + 1 + N.n + N.n) :=
    hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_const 2)
      (hps_mul (hps_const 2) (hps_mul hps_n hps_numEdges)))
      (hps_mul (hps_const 2) (hps_mul hps_n hps_numEdges)))
      (hps_mul (hps_const 2) (hps_mul hps_n hps_n))) (hps_const 1)) hps_n) (hps_const 1)) hps_n) hps_n
  have hB : HasPolySize (fun N =>
      8 * varCount N + 100 +
        2 * (2 + (variantIntWidth N + 1 + (2 * (variantIntWidth N + 1) + 1)) *
          (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9)) +
        (2 + (2 * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) + (variantIntWidth N + 1)) *
          (4 * variantIntWidth N + 12 + varCount N))) :=
    hps_add (hps_add (hps_add (hps_mul (hps_const 8) hps_varCount) (hps_const 100))
      (hps_mul (hps_const 2) (hps_add (hps_const 2)
        (hps_mul (hps_add (hps_add hps_variantIntWidth (hps_const 1))
          (hps_add (hps_mul (hps_const 2) (hps_add hps_variantIntWidth (hps_const 1))) (hps_const 1)))
          (hps_add (hps_add (hps_add hps_variantIntWidth (hps_add hps_bitSize (hps_const 5))) hps_varCount) (hps_const 9))))))
      (hps_add (hps_const 2) (hps_mul (hps_add (hps_mul (hps_const 2)
        (hps_mul (hps_add hps_variantIntWidth (hps_const 1)) (hps_add hps_variantIntWidth (hps_const 1))))
        (hps_add hps_variantIntWidth (hps_const 1)))
        (hps_add (hps_add (hps_mul (hps_const 4) hps_variantIntWidth) (hps_const 12)) hps_varCount)))
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · unfold zFs
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange]
    have hfilt : ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).length ≤ N.n :=
      le_trans (List.length_filter_le _ _) (by simp)
    have hmid : (((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
        (List.finRange N.numEdges).flatMap fun αp =>
          [false, true].map fun b =>
            imp2 (pEdgeVar N j αp) true (tauVar N (ownerPiece N αp)) b
              (.and
                (slotLinEq (one_le_variantIntWidth N) (zMidReSlot N j)
                  [((condReflectEdge N αp b).vec.re, zReSlot N (ownerPiece N αp)),
                   (-(condReflectEdge N αp b).vec.im, zImSlot N (ownerPiece N αp))] 0)
                (slotLinEq (one_le_variantIntWidth N) (zMidImSlot N j)
                  [((condReflectEdge N αp b).vec.re, zImSlot N (ownerPiece N αp)),
                   ((condReflectEdge N αp b).vec.im, zReSlot N (ownerPiece N αp))] 0))).length ≤
        2 * (N.n * N.numEdges) := by
      have h1 := pb_list_length_flatMap_le ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0))
        (fun j => (List.finRange N.numEdges).flatMap fun αp =>
          [false, true].map fun b =>
            imp2 (pEdgeVar N j αp) true (tauVar N (ownerPiece N αp)) b
              (.and
                (slotLinEq (one_le_variantIntWidth N) (zMidReSlot N j)
                  [((condReflectEdge N αp b).vec.re, zReSlot N (ownerPiece N αp)),
                   (-(condReflectEdge N αp b).vec.im, zImSlot N (ownerPiece N αp))] 0)
                (slotLinEq (one_le_variantIntWidth N) (zMidImSlot N j)
                  [((condReflectEdge N αp b).vec.re, zImSlot N (ownerPiece N αp)),
                   ((condReflectEdge N αp b).vec.im, zReSlot N (ownerPiece N αp))] 0)))
        (N.numEdges * 2) (fun j _ => by
          have h2 := pb_list_length_flatMap_le (List.finRange N.numEdges)
            (fun αp => [false, true].map fun b =>
              imp2 (pEdgeVar N j αp) true (tauVar N (ownerPiece N αp)) b
                (.and
                  (slotLinEq (one_le_variantIntWidth N) (zMidReSlot N j)
                    [((condReflectEdge N αp b).vec.re, zReSlot N (ownerPiece N αp)),
                     (-(condReflectEdge N αp b).vec.im, zImSlot N (ownerPiece N αp))] 0)
                  (slotLinEq (one_le_variantIntWidth N) (zMidImSlot N j)
                    [((condReflectEdge N αp b).vec.re, zImSlot N (ownerPiece N αp)),
                     ((condReflectEdge N αp b).vec.im, zReSlot N (ownerPiece N αp))] 0)))
            2 (fun _ _ => by simp)
          simp only [List.length_finRange] at h2; exact h2)
      exact le_trans h1 (by have := Nat.mul_le_mul_right (N.numEdges * 2) hfilt; nlinarith)
    have hstep : (((List.finRange N.n).filter fun j => decide (j.1 ≠ 0)).flatMap fun j =>
        (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
          [false, true].map fun b =>
            imp2 (cEdgeVar N j (globalEdgeIdxC N j kc)) true (tauVar N j) b
              (.and
                (slotLinEq (one_le_variantIntWidth N) (zReSlot N j)
                  [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidReSlot N j),
                   (-(-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidImSlot N j)] 0)
                (slotLinEq (one_le_variantIntWidth N) (zImSlot N j)
                  [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidImSlot N j),
                   ((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidReSlot N j)] 0))).length ≤
        2 * (N.n * N.numEdges) := by
      have h1 := pb_list_length_flatMap_le ((List.finRange N.n).filter fun j => decide (j.1 ≠ 0))
        (fun j => (List.finRange (N.pieces j).edges.length).flatMap fun kc =>
          [false, true].map fun b =>
            imp2 (cEdgeVar N j (globalEdgeIdxC N j kc)) true (tauVar N j) b
              (.and
                (slotLinEq (one_le_variantIntWidth N) (zReSlot N j)
                  [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidReSlot N j),
                   (-(-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidImSlot N j)] 0)
                (slotLinEq (one_le_variantIntWidth N) (zImSlot N j)
                  [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidImSlot N j),
                   ((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidReSlot N j)] 0)))
        (N.numEdges * 2) (fun j _ => by
          have hlen_e : (N.pieces j).edges.length ≤ N.numEdges := by
            have := vfEdgeOffset_add_len_le N j; omega
          have h2 := pb_list_length_flatMap_le (List.finRange (N.pieces j).edges.length)
            (fun kc => [false, true].map fun b =>
              imp2 (cEdgeVar N j (globalEdgeIdxC N j kc)) true (tauVar N j) b
                (.and
                  (slotLinEq (one_le_variantIntWidth N) (zReSlot N j)
                    [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidReSlot N j),
                     (-(-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidImSlot N j)] 0)
                  (slotLinEq (one_le_variantIntWidth N) (zImSlot N j)
                    [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidImSlot N j),
                     ((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidReSlot N j)] 0)))
            2 (fun _ _ => by simp)
          simp only [List.length_finRange] at h2
          exact le_trans h2 (Nat.mul_le_mul_right 2 hlen_e))
      exact le_trans h1 (by have := Nat.mul_le_mul_right (N.numEdges * 2) hfilt; nlinarith)
    have hprod : ((List.finRange N.n).flatMap fun i =>
        (List.finRange N.n).flatMap fun j =>
          [ intSumMulEq (one_le_variantIntWidth N) [(zReSlot N i, zReSlot N j), (zImSlot N i, zImSlot N j)]
              true (zProdReSlot N i j),
            .atom (.eqZero (polySub
              (polySub
                (polyMul (twoIntPoly (one_le_variantIntWidth N) (zReSlot N i))
                  (twoIntPoly (one_le_variantIntWidth N) (zImSlot N j)))
                (polyMul (twoIntPoly (one_le_variantIntWidth N) (zImSlot N i))
                  (twoIntPoly (one_le_variantIntWidth N) (zReSlot N j))))
              (polyScale 2 (twoIntPoly (one_le_variantIntWidth N) (zProdImSlot N i j))))) ]).length =
        2 * (N.n * N.n) := by
      rw [List.length_flatMap]
      have hin : ∀ i : Fin N.n, ((List.finRange N.n).flatMap fun j =>
          [ intSumMulEq (one_le_variantIntWidth N) [(zReSlot N i, zReSlot N j), (zImSlot N i, zImSlot N j)]
              true (zProdReSlot N i j),
            .atom (.eqZero (polySub
              (polySub
                (polyMul (twoIntPoly (one_le_variantIntWidth N) (zReSlot N i))
                  (twoIntPoly (one_le_variantIntWidth N) (zImSlot N j)))
                (polyMul (twoIntPoly (one_le_variantIntWidth N) (zImSlot N i))
                  (twoIntPoly (one_le_variantIntWidth N) (zReSlot N j))))
              (polyScale 2 (twoIntPoly (one_le_variantIntWidth N) (zProdImSlot N i j))))) ]).length =
          2 * N.n := fun i => by
        rw [List.length_flatMap]; simp [List.map_const']; ring
      simp [hin, List.map_const']; ring
    omega
  · have hS2 : 2 ≤ Sized.bitSize N := pb_two_le_bitSize N
    have hW1 := one_le_variantIntWidth N
    have h0_le : intBitLen 0 ≤ Sized.bitSize N + 5 := by
      have h0v : intBitLen 0 = 2 := by decide
      omega
    have h1_le : intBitLen 1 ≤ Sized.bitSize N + 5 := by
      have h1v : intBitLen 1 = 2 := by decide
      omega
    have hc_le_S : ∀ α b : _, ∀ c : ℤ,
        c = (condReflectEdge N α b).vec.re ∨ c = -(condReflectEdge N α b).vec.re ∨
        c = (condReflectEdge N α b).vec.im ∨ c = -(condReflectEdge N α b).vec.im →
        intBitLen c ≤ Sized.bitSize N + 5 := fun α b c hc => by
      have hed := pb_condReflectEdge_coord_lt N α b
      have hnat : c.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
        rcases hc with rfl | rfl | rfl | rfl <;> try simp only [Int.natAbs_neg]
        all_goals
          first
          | (change ((condReflectEdge N α b).b.re - (condReflectEdge N α b).a.re).natAbs ≤ _; omega)
          | (change ((condReflectEdge N α b).b.im - (condReflectEdge N α b).a.im).natAbs ≤ _; omega)
      have hpow : 2 * 2 ^ (Sized.bitSize N - 1) < 2 ^ (Sized.bitSize N + 2) := by
        have h1 : 2 * 2 ^ (Sized.bitSize N - 1) = 2 ^ Sized.bitSize N := by
          have hS1 : Sized.bitSize N = (Sized.bitSize N - 1) + 1 := by omega
          conv_rhs => rw [hS1, pow_succ, mul_comm]
        rw [h1]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact le_trans (pb_intBitLen_le_of_lt_pow (by omega) (lt_of_le_of_lt hnat hpow)) (by omega)
    have hlin2 : ∀ (lhs : Fin (variantIntWidth N) → Fin (varCount N))
        (t : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N)))) (c0 : ℤ),
        t.length ≤ 2 → (∀ p ∈ t, intBitLen p.1 ≤ Sized.bitSize N + 5) →
        intBitLen c0 ≤ Sized.bitSize N + 5 →
        qfFormulaSize (slotLinEq hW1 lhs t c0) ≤
          2 + (variantIntWidth N + 1 + (2 * (variantIntWidth N + 1) + 1)) *
            (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) := by
      intro lhs t c0 ht hts hc0
      have h1 := pb_slotLinEq_size hW1 lhs t c0 (Sized.bitSize N + 5) hts hc0
      have hL : variantIntWidth N + 1 + (t.length * (variantIntWidth N + 1) + 1) ≤
          variantIntWidth N + 1 + (2 * (variantIntWidth N + 1) + 1) := by
        have := Nat.mul_le_mul_right (variantIntWidth N + 1) ht; omega
      have hmul := Nat.mul_le_mul_right (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) hL
      omega
    have hmul_sz : ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
        (4 * variantIntWidth N + 12 + varCount N) ≤
        (2 * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) + (variantIntWidth N + 1)) *
          (4 * variantIntWidth N + 12 + varCount N) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold zFs at hφ
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_map] at hφ
    rcases hφ with ((((((((rfl | rfl) | ⟨j, _, αp, b, _, rfl⟩) | ⟨j, _, kc, b, _, rfl⟩) |
      ⟨i, j, rfl | rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
    · have := hlin2 (zReSlot N ⟨0, N.hn⟩) [] 1 (by simp) (fun _ h => by cases h) h1_le
      omega
    · have := hlin2 (zImSlot N ⟨0, N.hn⟩) [] 0 (by simp) (fun _ h => by cases h) h0_le
      omega
    · refine le_trans (pb_qfFormulaSize_imp2 _ _ _ _ _) ?_
      change 1 + qfFormulaSize _ + qfFormulaSize _ + 4 * varCount N + 24 ≤ _
      have h1 := hlin2 (zMidReSlot N j)
        [((condReflectEdge N αp b).vec.re, zReSlot N (ownerPiece N αp)),
         (-(condReflectEdge N αp b).vec.im, zImSlot N (ownerPiece N αp))]
        0 (by simp) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hc_le_S αp b _ (Or.inl rfl)
          · exact hc_le_S αp b _ (Or.inr (Or.inr (Or.inr rfl)))) h0_le
      have h2 := hlin2 (zMidImSlot N j)
        [((condReflectEdge N αp b).vec.re, zImSlot N (ownerPiece N αp)),
         ((condReflectEdge N αp b).vec.im, zReSlot N (ownerPiece N αp))]
        0 (by simp) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hc_le_S αp b _ (Or.inl rfl)
          · exact hc_le_S αp b _ (Or.inr (Or.inr (Or.inl rfl)))) h0_le
      omega
    · refine le_trans (pb_qfFormulaSize_imp2 _ _ _ _ _) ?_
      change 1 + qfFormulaSize _ + qfFormulaSize _ + 4 * varCount N + 24 ≤ _
      have hu1 : intBitLen (-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re ≤ Sized.bitSize N + 5 := by
        rw [GaussianInt.neg_re, GaussianInt.conj_re]
        exact hc_le_S _ _ _ (Or.inr (Or.inl rfl))
      have hu2 : intBitLen (-(-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im) ≤ Sized.bitSize N + 5 := by
        rw [GaussianInt.neg_im, GaussianInt.conj_im, neg_neg]
        exact hc_le_S _ _ _ (Or.inr (Or.inr (Or.inr rfl)))
      have hu3 : intBitLen (-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im ≤ Sized.bitSize N + 5 := by
        rw [GaussianInt.neg_im, GaussianInt.conj_im, neg_neg]
        exact hc_le_S _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
      have h1 := hlin2 (zReSlot N j)
        [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidReSlot N j),
         (-(-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidImSlot N j)]
        0 (by simp) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hu1
          · exact hu2) h0_le
      have h2 := hlin2 (zImSlot N j)
        [((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).re, zMidImSlot N j),
         ((-(condReflectEdge N (globalEdgeIdxC N j kc) b).vec.conj).im, zMidReSlot N j)]
        0 (by simp) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hu1
          · exact hu3) h0_le
      omega
    · have h1 := pb_intSumMulEq_size hW1 [(zReSlot N i, zReSlot N j), (zImSlot N i, zImSlot N j)] true (zProdReSlot N i j)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
      omega
    · have := pb_zProdIm_size N i j
      omega
    · have := hlin2 (prefNsSlot N 0) [] 1 (by simp) (fun _ h => by cases h) h1_le; omega
    · have := pb_intMulEq_size hW1 (prefNsSlot N m.castSucc) (zProdReSlot N m m) (prefNsSlot N m.succ); omega
    · have := hlin2 (suffNsSlot N ⟨N.n, Nat.lt_succ_self N.n⟩) [] 1 (by simp) (fun _ h => by cases h) h1_le; omega
    · have := pb_intMulEq_size hW1 (zProdReSlot N m m) (suffNsSlot N m.succ) (suffNsSlot N m.castSucc); omega
    · have := pb_intMulEq_size hW1 (prefNsSlot N m.castSucc) (suffNsSlot N m.succ) (otherNsSlot N m); omega

private lemma pb_matrixRowsFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (matrixRowsFs N))) := by
  have hS2 : ∀ N : NormalizedConnInstance, 2 ≤ Sized.bitSize N := pb_two_le_bitSize
  have hElem : ∃ B : NormalizedConnInstance → ℕ, HasPolySize B ∧
      ∀ N, ∀ φ ∈ matrixRowsFs N, qfFormulaSize φ ≤ B N := by
    have hB0_ps : HasPolySize (fun N =>
        (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
          (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) :=
      hps_add (hps_mul (hps_add (hps_add (hps_mul (hps_const 2) hps_n) hps_n) (hps_const 1))
        (hps_add (hps_add (hps_const 2)
          (hps_mul (hps_add (hps_add hps_variantIntWidth (hps_const 1))
            (hps_add (hps_mul (hps_const 4) (hps_add hps_variantIntWidth (hps_const 1))) (hps_const 1)))
            (hps_add (hps_add (hps_add hps_variantIntWidth (hps_add hps_bitSize (hps_const 5)))
              hps_varCount) (hps_const 9)))) (hps_const 1))) (hps_const 1)
    have hB1_ps : HasPolySize (fun N =>
        (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
          (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) :=
      hps_add (hps_mul (hps_add (hps_add (hps_mul (hps_const 2) hps_n) hps_n) (hps_const 1))
        (hps_add (hps_add (hps_const 2)
          (hps_mul (hps_add (hps_add hps_variantIntWidth (hps_const 1))
            (hps_add (hps_mul (hps_const 8) (hps_add hps_variantIntWidth (hps_const 1))) (hps_const 1)))
            (hps_add (hps_add (hps_add hps_variantIntWidth
              (hps_add (hps_mul (hps_const 2) hps_bitSize) (hps_const 5))) hps_varCount) (hps_const 9))))
          (hps_const 1))) (hps_const 1)
    have hB2_ps : HasPolySize (fun N =>
        2 + (variantIntWidth N + 1 + ((variantIntWidth N + 1) + 1)) *
          (variantIntWidth N + 2 + varCount N + 9)) :=
      hps_add (hps_const 2) (hps_mul (hps_add (hps_add hps_variantIntWidth (hps_const 1))
        (hps_add (hps_add hps_variantIntWidth (hps_const 1)) (hps_const 1)))
        (hps_add (hps_add (hps_add hps_variantIntWidth (hps_const 2)) hps_varCount) (hps_const 9)))
    have hB_ps := hps_add (hps_add (hps_mul (hps_const 4) (hps_add hB0_ps hB1_ps))
      (hps_add (hps_mul (hps_const 8) hps_varCount) (hps_const 60))) hB2_ps
    refine ⟨_, hB_ps, fun N φ hφ => ?_⟩
    have hW1 := one_le_variantIntWidth N
    have hedge_vec : ∀ α b, (condReflectEdge N α b).vec.re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) ∧
        (condReflectEdge N α b).vec.im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := fun α b => by
      have hc := pb_condReflectEdge_coord_lt N α b
      constructor <;> [change ((condReflectEdge N α b).b.re - (condReflectEdge N α b).a.re).natAbs ≤ _;
        change ((condReflectEdge N α b).b.im - (condReflectEdge N α b).a.im).natAbs ≤ _] <;> omega
    have hIedge_vec : ∀ α b, (GaussianInt.I * (condReflectEdge N α b).vec).re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) ∧
        (GaussianInt.I * (condReflectEdge N α b).vec).im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := fun α b => by
      have hv := hedge_vec α b
      simp [GaussianInt.mul_re, GaussianInt.mul_im, hv]
    have hmIedge_vec : ∀ α b, (-GaussianInt.I * (condReflectEdge N α b).vec).re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) ∧
        (-GaussianInt.I * (condReflectEdge N α b).vec).im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := fun α b => by
      have hv := hedge_vec α b
      simp [GaussianInt.mul_re, GaussianInt.mul_im, hv]
    have htri_vec : ∀ i ti b s,
        (-GaussianInt.I * (condReflectTri N i ti b).sideVec s).re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) ∧
        (-GaussianInt.I * (condReflectTri N i ti b).sideVec s).im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
      intro i ti b s
      have hc0 := pb_condReflectTri_coord_lt N i ti b 0
      have hc1 := pb_condReflectTri_coord_lt N i ti b 1
      have hc2 := pb_condReflectTri_coord_lt N i ti b 2
      fin_cases s <;>
        simp [IntTriangle.sideVec, GaussianInt.mul_re, GaussianInt.mul_im, GaussianInt.sub_re,
          GaussianInt.sub_im] <;> omega
    unfold matrixRowsFs at hφ
    dsimp only at hφ
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hφ
    rcases hφ with (((hc | hs) | hlow) | hhigh) | hsign
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with ⟨idx, αp, kc, bp, _, bc, _, rfl⟩
      refine le_trans (pb_qfFormulaSize_imp4 _ _ _ _ _ _ _ _ _) ?_
      simp only [pb_qfFormulaSize_and]
      have hle4 : ∀ a b c d : ℕ,
          a ≤ (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
            (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1 →
          b ≤ (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
            (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1 →
          c ≤ (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
            (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1 →
          d ≤ (2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
            (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1 →
          1 + a + (1 + b + (1 + c + d)) + 8 * varCount N + 48 ≤
            4 * (((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) +
              ((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1)) +
              (8 * varCount N + 60) +
              (2 + (variantIntWidth N + 1 + (variantIntWidth N + 1 + 1)) *
                (variantIntWidth N + 2 + varCount N + 9)) := fun _ _ _ _ _ _ _ _ => by omega
      refine hle4 _ _ _ _ ?_ ?_ ?_ ?_
      · exact pb_diffDotRowLinEq_size N _ _ (hIedge_vec αp bp) _ _ _ _ _ _ (by decide)
          ⟨(pb_condReflectEdge_coord_lt N αp bp).1, (pb_condReflectEdge_coord_lt N αp bp).2.1⟩
          ⟨(pb_condReflectEdge_coord_lt N _ bc).1, (pb_condReflectEdge_coord_lt N _ bc).2.1⟩
      · exact pb_diffDotRowLinEq_size N _ _ (hIedge_vec αp bp) _ _ _ _ _ _ (by decide)
          ⟨(pb_condReflectEdge_coord_lt N _ bc).1, (pb_condReflectEdge_coord_lt N _ bc).2.1⟩
          ⟨(pb_condReflectEdge_coord_lt N αp bp).1, (pb_condReflectEdge_coord_lt N αp bp).2.1⟩
      · exact pb_diffDotRowLinEq_size N _ _ (hedge_vec αp bp) _ _ _ _ _ _ (by decide)
          ⟨(pb_condReflectEdge_coord_lt N _ bc).1, (pb_condReflectEdge_coord_lt N _ bc).2.1⟩
          ⟨(pb_condReflectEdge_coord_lt N αp bp).1, (pb_condReflectEdge_coord_lt N αp bp).2.1⟩
      · exact pb_diffDotRowLinEq_size N _ _ (hedge_vec αp bp) _ _ _ _ _ (-1) (by norm_num)
          (pb_condReflectEdge_coord_lt N αp bp).2.2
          (pb_condReflectEdge_coord_lt N _ bc).2.2
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨pIdx, owner, _, sideIdx, bi, _, bj, _, rfl⟩
      refine le_trans (pb_qfFormulaSize_imp4 _ _ _ _ _ _ _ _ _) ?_
      have hbig := pb_qfFormulaSize_vfBigAnd
        ((List.finRange 3).map fun q =>
          let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
            unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
          if !owner then
            diffDotRowLinEq N r (-GaussianInt.I * (condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).sideVec sideIdx)
              (N.triPairs.get pIdx).i (N.triPairs.get pIdx).j ((condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).v q)
              (N.triPairs.get pIdx).i ((condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).v sideIdx) 0
          else
            diffDotRowLinEq N r (-GaussianInt.I * (condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).sideVec sideIdx)
              (N.triPairs.get pIdx).j (N.triPairs.get pIdx).i ((condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).v q)
              (N.triPairs.get pIdx).j ((condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).v sideIdx) 0)
        ((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
          (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1)
        fun φ hφ => by
          rw [List.mem_map] at hφ; rcases hφ with ⟨q, _, rfl⟩
          split_ifs
          · exact pb_diffDotRowLinEq_size N _ _ (htri_vec _ _ _ _) _ _ _ _ _ 0 (by decide)
              (pb_condReflectTri_coord_lt N _ _ _ _) (pb_condReflectTri_coord_lt N _ _ _ _)
          · exact pb_diffDotRowLinEq_size N _ _ (htri_vec _ _ _ _) _ _ _ _ _ 0 (by decide)
              (pb_condReflectTri_coord_lt N _ _ _ _) (pb_condReflectTri_coord_lt N _ _ _ _)
      simp only [List.length_map, List.length_finRange] at hbig
      omega
    · have hlin1 : ∀ lhs (t : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N)))) c0,
          t.length ≤ 1 → (∀ p ∈ t, intBitLen p.1 ≤ 2) → intBitLen c0 ≤ 2 →
          qfFormulaSize (slotLinEq hW1 lhs t c0) ≤
            4 * (((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) +
              ((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1)) +
              (8 * varCount N + 60) +
              (2 + (variantIntWidth N + 1 + (variantIntWidth N + 1 + 1)) *
                (variantIntWidth N + 2 + varCount N + 9)) := fun lhs t c0 ht hts hc0 => by
        have h1 := pb_slotLinEq_size hW1 lhs t c0 2 hts hc0
        have hL : variantIntWidth N + 1 + (t.length * (variantIntWidth N + 1) + 1) ≤
            variantIntWidth N + 1 + ((variantIntWidth N + 1) + 1) := by
          have := Nat.mul_le_mul_right (variantIntWidth N + 1) ht; omega
        have := Nat.mul_le_mul_right (variantIntWidth N + 2 + varCount N + 9) hL
        omega
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hlow
      rcases hlow with ⟨k, rfl⟩ | ⟨m, rfl⟩
      · exact hlin1 _ [] _ (by simp) (by simp) (by split_ifs <;> decide)
      · exact hlin1 _ [] 0 (by simp) (by simp) (by decide)
    · have hlin1 : ∀ lhs (t : List (ℤ × (Fin (variantIntWidth N) → Fin (varCount N)))) c0,
          t.length ≤ 1 → (∀ p ∈ t, intBitLen p.1 ≤ 2) → intBitLen c0 ≤ 2 →
          qfFormulaSize (slotLinEq hW1 lhs t c0) ≤
            4 * (((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) +
              ((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1)) +
              (8 * varCount N + 60) +
              (2 + (variantIntWidth N + 1 + (variantIntWidth N + 1 + 1)) *
                (variantIntWidth N + 2 + varCount N + 9)) := fun lhs t c0 ht hts hc0 => by
        have h1 := pb_slotLinEq_size hW1 lhs t c0 2 hts hc0
        have hL : variantIntWidth N + 1 + (t.length * (variantIntWidth N + 1) + 1) ≤
            variantIntWidth N + 1 + ((variantIntWidth N + 1) + 1) := by
          have := Nat.mul_le_mul_right (variantIntWidth N + 1) ht; omega
        have := Nat.mul_le_mul_right (variantIntWidth N + 2 + varCount N + 9) hL
        omega
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hhigh
      rcases hhigh with ⟨k, rfl⟩ | ⟨m, rfl⟩
      · exact hlin1 _ [] _ (by simp) (by simp) (by split_ifs <;> decide)
      · split_ifs
        · exact hlin1 _ [(-1, zProdReSlot N m m)] 0 (by simp) (fun p hp => by simp at hp; rw [hp]; rfl) (by decide)
        · exact hlin1 _ [] 0 (by simp) (by simp) (by decide)
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hsign
      rcases hsign with ⟨α, β, bα, _, bβ, _, tag, sFin, q, rfl⟩
      refine le_trans (pb_qfFormulaSize_imp3 _ _ _ _ _ _ _) ?_
      have hbαa := pb_condReflectEdge_coord_lt N α bα
      have hbβa := pb_condReflectEdge_coord_lt N β bβ
      have hc1 : (1 : GaussianInt).re.natAbs ≤ 1 ∧ (1 : GaussianInt).im.natAbs ≤ 1 := by decide
      have hcI : GaussianInt.I.re.natAbs ≤ 1 ∧ GaussianInt.I.im.natAbs ≤ 1 := by decide
      have hc_sz : ∀ r g (_ : g.re.natAbs ≤ 1 ∧ g.im.natAbs ≤ 1) i₁ p₁ i₂ p₂ cζ (_ : cζ.natAbs ≤ 1)
          (_ : p₁.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₁.im.natAbs < 2 ^ (Sized.bitSize N - 1))
          (_ : p₂.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₂.im.natAbs < 2 ^ (Sized.bitSize N - 1)),
          qfFormulaSize (diffDotRowConstsEq N r g i₁ p₁ i₂ p₂ cζ) + 6 * varCount N + 36 ≤
            4 * (((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) +
              ((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1)) +
              (8 * varCount N + 60) +
              (2 + (variantIntWidth N + 1 + (variantIntWidth N + 1 + 1)) *
                (variantIntWidth N + 2 + varCount N + 9)) := fun r g hg i₁ p₁ i₂ p₂ cζ hcζ hp₁ hp₂ => by
        have := pb_diffDotRowConstsEq_size N r g hg i₁ p₁ i₂ p₂ cζ hcζ hp₁ hp₂; omega
      have hl_sz : ∀ r gc (_ : gc.re.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) ∧ gc.im.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1))
          ig i₁ p₁ i₂ p₂ cζ (_ : cζ.natAbs ≤ 1)
          (_ : p₁.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₁.im.natAbs < 2 ^ (Sized.bitSize N - 1))
          (_ : p₂.re.natAbs < 2 ^ (Sized.bitSize N - 1) ∧ p₂.im.natAbs < 2 ^ (Sized.bitSize N - 1)),
          qfFormulaSize (diffDotRowLinEq N r gc ig i₁ p₁ i₂ p₂ cζ) + 6 * varCount N + 36 ≤
            4 * (((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (4 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (Sized.bitSize N + 5) + varCount N + 9) + 1) + 1) +
              ((2 * N.n + N.n + 1) * (2 + (variantIntWidth N + 1 + (8 * (variantIntWidth N + 1) + 1)) *
                (variantIntWidth N + (2 * Sized.bitSize N + 5) + varCount N + 9) + 1) + 1)) +
              (8 * varCount N + 60) +
              (2 + (variantIntWidth N + 1 + (variantIntWidth N + 1 + 1)) *
                (variantIntWidth N + 2 + varCount N + 9)) := fun r gc hgc ig i₁ p₁ i₂ p₂ cζ hcζ hp₁ hp₂ => by
        have := pb_diffDotRowLinEq_size N r gc hgc ig i₁ p₁ i₂ p₂ cζ hcζ hp₁ hp₂; omega
      fin_cases tag <;> dsimp only
      · fin_cases sFin <;> dsimp only [fin3ToSign3] <;> try split_ifs
        all_goals
          refine hc_sz _ 1 hc1 _ _ _ _ _ ?_ ?_ ?_
        all_goals first | (norm_num; done) | exact ⟨hbαa.1, hbαa.2.1⟩ | exact ⟨hbβa.1, hbβa.2.1⟩
      · fin_cases sFin <;> dsimp only [fin3ToSign3] <;> try split_ifs
        all_goals
          refine hc_sz _ GaussianInt.I hcI _ _ _ _ _ ?_ ?_ ?_
        all_goals first | (norm_num; done) | exact ⟨hbαa.1, hbαa.2.1⟩ | exact ⟨hbβa.1, hbβa.2.1⟩
      · fin_cases sFin <;> dsimp only [fin3ToSign3] <;> try split_ifs
        all_goals
          refine hl_sz _ _ (hmIedge_vec β bβ) _ _ _ _ _ _ ?_ ?_ ?_
        all_goals first | (norm_num; done) | exact ⟨hbαa.1, hbαa.2.1⟩ | exact ⟨hbβa.1, hbβa.2.1⟩
      · fin_cases sFin <;> dsimp only [fin3ToSign3] <;> try split_ifs
        all_goals
          refine hl_sz _ _ (hedge_vec β bβ) _ _ _ _ _ _ ?_ ?_ ?_
        all_goals first | (norm_num; done) | exact ⟨hbαa.1, hbαa.2.1⟩ | exact ⟨hbβa.1, hbβa.2.1⟩
      · fin_cases sFin <;> dsimp only [fin3ToSign3] <;> try split_ifs
        all_goals
          refine hl_sz _ _ (hedge_vec β bβ) _ _ _ _ _ _ ?_ ?_ ?_
        all_goals first | (norm_num; done) | exact ⟨hbαa.1, hbαa.2.1⟩ | exact hbβa.2.2
  rcases hElem with ⟨B, hB_ps, hB⟩
  have hL : HasPolySize (fun N =>
      4 * N.n * N.numEdges * N.numEdges + 48 * N.triPairs.length + 2 * N.n + N.n + 2 * N.n + N.n +
        120 * N.numEdges ^ 2) :=
    hps_add (hps_add (hps_add (hps_add (hps_add (hps_add
      (hps_mul (hps_mul (hps_mul (hps_const 4) hps_n) hps_numEdges) hps_numEdges)
      (hps_mul (hps_const 48) hps_triPairs_length))
      (hps_mul (hps_const 2) hps_n)) hps_n) (hps_mul (hps_const 2) hps_n)) hps_n)
      (hps_mul (hps_const 120) (hps_pow hps_numEdges 2))
  refine pb_hps_list_vfBigAnd hL hB_ps (fun N => ?_) hB
  unfold matrixRowsFs
  dsimp only
  simp only [List.length_append, List.length_map, List.length_finRange]
  have hc : ((List.finRange (N.n - 1)).flatMap fun idx =>
      (List.finRange N.numEdges).flatMap fun αp =>
        (List.finRange (N.pieces ⟨idx.1 + 1, by omega⟩).edges.length).flatMap fun kc =>
          [false, true].flatMap fun bp => [false, true].map fun bc =>
            imp4 (pEdgeVar N ⟨idx.1 + 1, by omega⟩ αp) true
              (cEdgeVar N ⟨idx.1 + 1, by omega⟩ (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc)) true
              (tauVar N (ownerPiece N αp)) bp (tauVar N ⟨idx.1 + 1, by omega⟩) bc
              (.and (diffDotRowLinEq N ⟨4 * idx.1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) (ownerPiece N αp)
                  (condReflectEdge N αp bp).a ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a 0)
              (.and (diffDotRowLinEq N ⟨4 * idx.1 + 1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                  (condReflectEdge N αp bp).a 0)
              (.and (diffDotRowLinEq N ⟨4 * idx.1 + 2, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (condReflectEdge N αp bp).vec (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                  (condReflectEdge N αp bp).a (-1))
                    (diffDotRowLinEq N ⟨4 * idx.1 + 3, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (condReflectEdge N αp bp).vec (ownerPiece N αp) (ownerPiece N αp)
                  (condReflectEdge N αp bp).b ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).b (-1)))))).length ≤
      4 * N.n * N.numEdges * N.numEdges := by
    have h1 := pb_list_length_flatMap_le (List.finRange (N.n - 1))
      (fun idx => (List.finRange N.numEdges).flatMap fun αp =>
        (List.finRange (N.pieces ⟨idx.1 + 1, by omega⟩).edges.length).flatMap fun kc =>
          [false, true].flatMap fun bp => [false, true].map fun bc =>
            imp4 (pEdgeVar N ⟨idx.1 + 1, by omega⟩ αp) true
              (cEdgeVar N ⟨idx.1 + 1, by omega⟩ (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc)) true
              (tauVar N (ownerPiece N αp)) bp (tauVar N ⟨idx.1 + 1, by omega⟩) bc
              (.and (diffDotRowLinEq N ⟨4 * idx.1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) (ownerPiece N αp)
                  (condReflectEdge N αp bp).a ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a 0)
              (.and (diffDotRowLinEq N ⟨4 * idx.1 + 1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                  (condReflectEdge N αp bp).a 0)
              (.and (diffDotRowLinEq N ⟨4 * idx.1 + 2, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (condReflectEdge N αp bp).vec (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                  (condReflectEdge N αp bp).a (-1))
                    (diffDotRowLinEq N ⟨4 * idx.1 + 3, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                  (condReflectEdge N αp bp).vec (ownerPiece N αp) (ownerPiece N αp)
                  (condReflectEdge N αp bp).b ⟨idx.1 + 1, by omega⟩
                  (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).b (-1))))))
      (4 * N.numEdges * N.numEdges) (fun idx _ => by
        have h2 := pb_list_length_flatMap_le (List.finRange N.numEdges)
          (fun αp => (List.finRange (N.pieces ⟨idx.1 + 1, by omega⟩).edges.length).flatMap fun kc =>
            [false, true].flatMap fun bp => [false, true].map fun bc =>
              imp4 (pEdgeVar N ⟨idx.1 + 1, by omega⟩ αp) true
                (cEdgeVar N ⟨idx.1 + 1, by omega⟩ (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc)) true
                (tauVar N (ownerPiece N αp)) bp (tauVar N ⟨idx.1 + 1, by omega⟩) bc
                (.and (diffDotRowLinEq N ⟨4 * idx.1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                    (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) (ownerPiece N αp)
                    (condReflectEdge N αp bp).a ⟨idx.1 + 1, by omega⟩
                    (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a 0)
                (.and (diffDotRowLinEq N ⟨4 * idx.1 + 1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                    (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                    (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                    (condReflectEdge N αp bp).a 0)
                (.and (diffDotRowLinEq N ⟨4 * idx.1 + 2, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                    (condReflectEdge N αp bp).vec (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                    (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                    (condReflectEdge N αp bp).a (-1))
                      (diffDotRowLinEq N ⟨4 * idx.1 + 3, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                    (condReflectEdge N αp bp).vec (ownerPiece N αp) (ownerPiece N αp)
                    (condReflectEdge N αp bp).b ⟨idx.1 + 1, by omega⟩
                    (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).b (-1))))))
          (4 * N.numEdges) (fun αp _ => by
            have hlen_e : (N.pieces ⟨idx.1 + 1, by omega⟩).edges.length ≤ N.numEdges := by
              have := vfEdgeOffset_add_len_le N ⟨idx.1 + 1, by omega⟩; omega
            have h3 := pb_list_length_flatMap_le (List.finRange (N.pieces ⟨idx.1 + 1, by omega⟩).edges.length)
              (fun kc => [false, true].flatMap fun bp => [false, true].map fun bc =>
                imp4 (pEdgeVar N ⟨idx.1 + 1, by omega⟩ αp) true
                  (cEdgeVar N ⟨idx.1 + 1, by omega⟩ (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc)) true
                  (tauVar N (ownerPiece N αp)) bp (tauVar N ⟨idx.1 + 1, by omega⟩) bc
                  (.and (diffDotRowLinEq N ⟨4 * idx.1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                      (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) (ownerPiece N αp)
                      (condReflectEdge N αp bp).a ⟨idx.1 + 1, by omega⟩
                      (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a 0)
                  (.and (diffDotRowLinEq N ⟨4 * idx.1 + 1, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                      (GaussianInt.I * (condReflectEdge N αp bp).vec) (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                      (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                      (condReflectEdge N αp bp).a 0)
                  (.and (diffDotRowLinEq N ⟨4 * idx.1 + 2, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                      (condReflectEdge N αp bp).vec (ownerPiece N αp) ⟨idx.1 + 1, by omega⟩
                      (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).a (ownerPiece N αp)
                      (condReflectEdge N αp bp).a (-1))
                        (diffDotRowLinEq N ⟨4 * idx.1 + 3, by unfold refinedNumRows polytopeNumRows; have := idx.2; omega⟩
                      (condReflectEdge N αp bp).vec (ownerPiece N αp) (ownerPiece N αp)
                      (condReflectEdge N αp bp).b ⟨idx.1 + 1, by omega⟩
                      (condReflectEdge N (globalEdgeIdxC N ⟨idx.1 + 1, by omega⟩ kc) bc).b (-1))))))
              4 (fun _ _ => by simp)
            simp only [List.length_finRange] at h3
            exact le_trans h3 (by nlinarith))
        simp only [List.length_finRange] at h2
        exact le_trans h2 (by nlinarith))
    simp only [List.length_finRange] at h1
    have hn1 : N.n - 1 ≤ N.n := by omega
    have hmul : (N.n - 1) * (4 * N.numEdges * N.numEdges) ≤ N.n * (4 * N.numEdges * N.numEdges) :=
      Nat.mul_le_mul_right _ hn1
    have hassoc : N.n * (4 * N.numEdges * N.numEdges) = 4 * N.n * N.numEdges * N.numEdges := by ring
    omega
  have hs : ((List.finRange N.triPairs.length).flatMap fun pIdx =>
      [false, true].flatMap fun owner =>
        (List.finRange 3).flatMap fun sideIdx =>
          [false, true].flatMap fun bi => [false, true].map fun bj =>
            imp4 (sideOwnerVar N pIdx) owner (sideIdxVar N pIdx sideIdx) true
              (tauVar N (N.triPairs.get pIdx).i) bi (tauVar N (N.triPairs.get pIdx).j) bj
              (vfBigAnd ((List.finRange 3).map fun q =>
                let r : Fin (refinedNumRows N) := ⟨4 * (N.n - 1) + 3 * pIdx.1 + q.1, by
                  unfold refinedNumRows polytopeNumRows; have := pIdx.2; have := q.2; omega⟩
                if !owner then
                  diffDotRowLinEq N r (-GaussianInt.I * (condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).sideVec sideIdx)
                    (N.triPairs.get pIdx).i (N.triPairs.get pIdx).j ((condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).v q)
                    (N.triPairs.get pIdx).i ((condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).v sideIdx) 0
                else
                  diffDotRowLinEq N r (-GaussianInt.I * (condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).sideVec sideIdx)
                    (N.triPairs.get pIdx).j (N.triPairs.get pIdx).i ((condReflectTri N (N.triPairs.get pIdx).i (N.triPairs.get pIdx).ti bi).v q)
                    (N.triPairs.get pIdx).j ((condReflectTri N (N.triPairs.get pIdx).j (N.triPairs.get pIdx).tj bj).v sideIdx) 0))).length =
      24 * N.triPairs.length := by
    rw [List.length_flatMap]
    simp [List.map_const', mul_comm]
  have hst : ((List.finRange N.numEdges).flatMap fun α =>
      (List.finRange N.numEdges).flatMap fun β =>
        [false, true].flatMap fun bα =>
          [false, true].flatMap fun bβ =>
            (List.finRange 5).flatMap fun tag =>
              (List.finRange 3).flatMap fun sFin =>
                (List.finRange 2).map fun q =>
                  let iα := ownerPiece N α
                  let iβ := ownerPiece N β
                  let eα := condReflectEdge N α bα
                  let eβ := condReflectEdge N β bβ
                  let r : Fin (refinedNumRows N) :=
                    ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
                      unfold refinedNumRows
                      have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
                        calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges :=
                              Nat.add_lt_add_left β.2 _
                          _ = (α.1 + 1) * N.numEdges := by ring
                          _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
                      have h2 : 2 * tag.1 + q.1 < 10 := by omega
                      nlinarith⟩
                  let s := fin3ToSign3 sFin
                  let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
                    match tag with
                    | ⟨4, _⟩ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.b, -1)
                      | .neg  => (iβ, eβ.b, iα, eα.a, -1)
                    | _ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
                      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
                  let body : QFFormula (varCount N) :=
                    match tag with
                    | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
                    | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
                    | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
                    | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
                  imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body).length =
      120 * N.numEdges ^ 2 := by
    rw [List.length_flatMap]
    have hinner : ∀ α : Fin N.numEdges, ((List.finRange N.numEdges).flatMap fun β =>
        [false, true].flatMap fun bα =>
          [false, true].flatMap fun bβ =>
            (List.finRange 5).flatMap fun tag =>
              (List.finRange 3).flatMap fun sFin =>
                (List.finRange 2).map fun q =>
                  let iα := ownerPiece N α
                  let iβ := ownerPiece N β
                  let eα := condReflectEdge N α bα
                  let eβ := condReflectEdge N β bβ
                  let r : Fin (refinedNumRows N) :=
                    ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
                      unfold refinedNumRows
                      have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
                        calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges :=
                              Nat.add_lt_add_left β.2 _
                          _ = (α.1 + 1) * N.numEdges := by ring
                          _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
                      have h2 : 2 * tag.1 + q.1 < 10 := by omega
                      nlinarith⟩
                  let s := fin3ToSign3 sFin
                  let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
                    match tag with
                    | ⟨4, _⟩ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.b, -1)
                      | .neg  => (iβ, eβ.b, iα, eα.a, -1)
                    | _ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
                      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
                  let body : QFFormula (varCount N) :=
                    match tag with
                    | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
                    | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
                    | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
                    | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
                  imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body).length =
        120 * N.numEdges := fun α => by
      rw [List.length_flatMap]
      have hb : ∀ β : Fin N.numEdges, ([false, true].flatMap fun bα =>
          [false, true].flatMap fun bβ =>
            (List.finRange 5).flatMap fun tag =>
              (List.finRange 3).flatMap fun sFin =>
                (List.finRange 2).map fun q =>
                  let iα := ownerPiece N α
                  let iβ := ownerPiece N β
                  let eα := condReflectEdge N α bα
                  let eβ := condReflectEdge N β bβ
                  let r : Fin (refinedNumRows N) :=
                    ⟨polytopeNumRows N + 10 * (α.1 * N.numEdges + β.1) + (2 * tag.1 + q.1), by
                      unfold refinedNumRows
                      have h1 : α.1 * N.numEdges + β.1 < N.numEdges * N.numEdges := by
                        calc α.1 * N.numEdges + β.1 < α.1 * N.numEdges + N.numEdges :=
                              Nat.add_lt_add_left β.2 _
                          _ = (α.1 + 1) * N.numEdges := by ring
                          _ ≤ N.numEdges * N.numEdges := Nat.mul_le_mul_right _ α.2
                      have h2 : 2 * tag.1 + q.1 < 10 := by omega
                      nlinarith⟩
                  let s := fin3ToSign3 sFin
                  let (j₁, p₁, j₂, p₂, cζ) : Fin N.n × GaussianInt × Fin N.n × GaussianInt × ℤ :=
                    match tag with
                    | ⟨4, _⟩ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.b, 0) else (iβ, eβ.b, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.b, -1)
                      | .neg  => (iβ, eβ.b, iα, eα.a, -1)
                    | _ =>
                      match s with
                      | .zero => if q.1 = 0 then (iα, eα.a, iβ, eβ.a, 0) else (iβ, eβ.a, iα, eα.a, 0)
                      | .pos  => (iα, eα.a, iβ, eβ.a, -1)
                      | .neg  => (iβ, eβ.a, iα, eα.a, -1)
                  let body : QFFormula (varCount N) :=
                    match tag with
                    | ⟨0, _⟩ => diffDotRowConstsEq N r 1 j₁ p₁ j₂ p₂ cζ
                    | ⟨1, _⟩ => diffDotRowConstsEq N r GaussianInt.I j₁ p₁ j₂ p₂ cζ
                    | ⟨2, _⟩ => diffDotRowLinEq N r (-GaussianInt.I * eβ.vec) iβ j₁ p₁ j₂ p₂ cζ
                    | _      => diffDotRowLinEq N r eβ.vec iβ j₁ p₁ j₂ p₂ cζ
                  imp3 (tauVar N iα) bα (tauVar N iβ) bβ (signVar N tag α β sFin) true body).length = 120 := fun β => by
        simp [List.length_flatMap, List.map_const']
      simp [List.map_const', mul_comm]
    simp [List.map_const', pow_two, mul_left_comm, mul_comm]
  dsimp only at hc hs hst
  omega

private lemma pb_certLinearFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (certLinearFs N))) := by
  have hL : HasPolySize (fun N =>
      (2 * N.n) * (2 * N.n) * refinedNumRows N + (2 * N.n) * N.n * refinedNumRows N + 1 +
        (2 * N.n) * (2 * N.n) + (2 * N.n) * (2 * N.n) + (2 * N.n) * N.n + (2 * N.n) * N.n +
        refinedNumRows N * N.n + refinedNumRows N * N.n) := by
    refine hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add
      (hps_mul (hps_mul (hps_mul (hps_const 2) hps_n) (hps_mul (hps_const 2) hps_n)) hps_refinedNumRows)
      (hps_mul (hps_mul (hps_mul (hps_const 2) hps_n) hps_n) hps_refinedNumRows))
      (hps_const 1))
      (hps_mul (hps_mul (hps_const 2) hps_n) (hps_mul (hps_const 2) hps_n)))
      (hps_mul (hps_mul (hps_const 2) hps_n) (hps_mul (hps_const 2) hps_n)))
      (hps_mul (hps_mul (hps_const 2) hps_n) hps_n))
      (hps_mul (hps_mul (hps_const 2) hps_n) hps_n))
      (hps_mul hps_refinedNumRows hps_n))
      (hps_mul hps_refinedNumRows hps_n)
  have hB : HasPolySize (fun N =>
      2 * varCount N + 30 +
        (2 + ((2 * N.n) * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1))) *
          (4 * variantIntWidth N + 12 + varCount N))) :=
    hps_add (hps_add (hps_mul (hps_const 2) hps_varCount) (hps_const 30))
      (hps_add (hps_const 2) (hps_mul (hps_add (hps_mul (hps_mul (hps_const 2) hps_n)
        (hps_mul (hps_add hps_variantIntWidth (hps_const 1)) (hps_add hps_variantIntWidth (hps_const 1))))
        (hps_add (hps_mul (hps_add hps_variantIntWidth (hps_const 1)) (hps_add hps_variantIntWidth (hps_const 1)))
          (hps_add hps_variantIntWidth (hps_const 1))))
        (hps_add (hps_add (hps_mul (hps_const 4) hps_variantIntWidth) (hps_const 12)) hps_varCount)))
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · unfold certLinearFs
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hfl : ∀ {α β : Type} (l : List α) (f : α → List β) B,
        (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B :=
      fun l f B h => pb_list_length_flatMap_le l f B h
    have h1 : ((List.finRange (2 * N.n - 1)).flatMap fun k =>
        (List.finRange (2 * N.n - 1)).flatMap fun l =>
          (List.finRange (refinedNumRows N)).map fun r =>
            imp1 (selectIVar N k r) true
              (slotLinEq (one_le_variantIntWidth N) (aiSlot N k l) [(1, aSlot N r l)] 0)).length ≤
        (2 * N.n) * (2 * N.n) * refinedNumRows N := by
      have ha := hfl (List.finRange (2 * N.n - 1))
        (fun k => (List.finRange (2 * N.n - 1)).flatMap fun l =>
          (List.finRange (refinedNumRows N)).map fun r =>
            imp1 (selectIVar N k r) true
              (slotLinEq (one_le_variantIntWidth N) (aiSlot N k l) [(1, aSlot N r l)] 0))
        ((2 * N.n - 1) * refinedNumRows N) fun k _ => by
        have hb := hfl (List.finRange (2 * N.n - 1))
          (fun l => (List.finRange (refinedNumRows N)).map fun r =>
            imp1 (selectIVar N k r) true
              (slotLinEq (one_le_variantIntWidth N) (aiSlot N k l) [(1, aSlot N r l)] 0))
          (refinedNumRows N) fun l _ => by simp
        simp only [List.length_finRange] at hb; exact hb
      simp only [List.length_finRange] at ha
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      have h12 : (2 * N.n - 1) * ((2 * N.n - 1) * refinedNumRows N) ≤ (2 * N.n) * ((2 * N.n) * refinedNumRows N) :=
        Nat.mul_le_mul hdn (Nat.mul_le_mul_right _ hdn)
      calc _ ≤ _ := ha
        _ ≤ _ := h12
        _ = (2 * N.n) * (2 * N.n) * refinedNumRows N := by ring
    have h2 : ((List.finRange (2 * N.n - 1)).flatMap fun k =>
        (List.finRange N.n).flatMap fun m =>
          (List.finRange (refinedNumRows N)).map fun r =>
            imp1 (selectIVar N k r) true
              (slotLinEq (one_le_variantIntWidth N) (biSlot N k m) [(1, bSlot N r m)] 0)).length ≤
        (2 * N.n) * N.n * refinedNumRows N := by
      have ha := hfl (List.finRange (2 * N.n - 1))
        (fun k => (List.finRange N.n).flatMap fun m =>
          (List.finRange (refinedNumRows N)).map fun r =>
            imp1 (selectIVar N k r) true
              (slotLinEq (one_le_variantIntWidth N) (biSlot N k m) [(1, bSlot N r m)] 0))
        (N.n * refinedNumRows N) fun k _ => by
        have hb := hfl (List.finRange N.n)
          (fun m => (List.finRange (refinedNumRows N)).map fun r =>
            imp1 (selectIVar N k r) true
              (slotLinEq (one_le_variantIntWidth N) (biSlot N k m) [(1, bSlot N r m)] 0))
          (refinedNumRows N) fun m _ => by simp
        simp only [List.length_finRange] at hb; exact hb
      simp only [List.length_finRange] at ha
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      calc _ ≤ _ := ha
        _ ≤ (2 * N.n) * (N.n * refinedNumRows N) := Nat.mul_le_mul_right _ hdn
        _ = (2 * N.n) * N.n * refinedNumRows N := by ring
    have h3 : ((List.finRange (2 * N.n - 1)).flatMap fun k =>
        (List.finRange (2 * N.n - 1)).map fun l =>
          intBounds (one_le_variantIntWidth N)
            (-(((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
            ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
            (cSlot N k l)).length ≤ (2 * N.n) * (2 * N.n) := by
      have ha := hfl (List.finRange (2 * N.n - 1))
        (fun k => (List.finRange (2 * N.n - 1)).map fun l =>
          intBounds (one_le_variantIntWidth N)
            (-(((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
            ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
            (cSlot N k l))
        (2 * N.n - 1) fun k _ => by simp
      simp only [List.length_finRange] at ha
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      exact le_trans ha (by nlinarith)
    have h4 : ((List.finRange (2 * N.n - 1)).flatMap fun k =>
        (List.finRange (2 * N.n - 1)).map fun l =>
          if k = l then
            intSumMulEq (one_le_variantIntWidth N)
              ((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l))
              true (deltaSlot N)
          else
            QFFormula.atom (.eqZero (polySum (((List.finRange (2 * N.n - 1)).map fun s =>
              (cSlot N k s, aiSlot N s l)).map fun p =>
                polyMul (twoIntPoly (one_le_variantIntWidth N) p.1)
                  (twoIntPoly (one_le_variantIntWidth N) p.2))))).length ≤
        (2 * N.n) * (2 * N.n) := by
      have ha := hfl (List.finRange (2 * N.n - 1))
        (fun k => (List.finRange (2 * N.n - 1)).map fun l =>
          if k = l then
            intSumMulEq (one_le_variantIntWidth N)
              ((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l))
              true (deltaSlot N)
          else
            QFFormula.atom (.eqZero (polySum (((List.finRange (2 * N.n - 1)).map fun s =>
              (cSlot N k s, aiSlot N s l)).map fun p =>
                polyMul (twoIntPoly (one_le_variantIntWidth N) p.1)
                  (twoIntPoly (one_le_variantIntWidth N) p.2)))))
        (2 * N.n - 1) fun k _ => by simp
      simp only [List.length_finRange] at ha
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      exact le_trans ha (by nlinarith)
    have h5 : ((List.finRange (2 * N.n - 1)).flatMap fun k =>
        (List.finRange N.n).map fun m =>
          intSumMulEq (one_le_variantIntWidth N)
            ((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, biSlot N s m))
            true (cbSlot N k m)).length ≤ (2 * N.n) * N.n := by
      have ha := hfl (List.finRange (2 * N.n - 1))
        (fun k => (List.finRange N.n).map fun m =>
          intSumMulEq (one_le_variantIntWidth N)
            ((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, biSlot N s m))
            true (cbSlot N k m))
        N.n fun k _ => by simp
      simp only [List.length_finRange] at ha
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      exact le_trans ha (by nlinarith)
    have h6 : ((List.finRange (2 * N.n - 1)).flatMap fun k =>
        (List.finRange N.n).map fun m =>
          intMulEq (one_le_variantIntWidth N) (cbSlot N k m) (otherNsSlot N m) (xSlot N k m)).length ≤
        (2 * N.n) * N.n := by
      have ha := hfl (List.finRange (2 * N.n - 1))
        (fun k => (List.finRange N.n).map fun m =>
          intMulEq (one_le_variantIntWidth N) (cbSlot N k m) (otherNsSlot N m) (xSlot N k m))
        N.n fun k _ => by simp
      simp only [List.length_finRange] at ha
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      exact le_trans ha (by nlinarith)
    have h7 : ((List.finRange (refinedNumRows N)).flatMap fun r =>
        (List.finRange N.n).map fun m =>
          intMulEq (one_le_variantIntWidth N) (deltaSlot N) (bSlot N r m) (dbSlot N r m)).length ≤
        refinedNumRows N * N.n := by
      have ha := hfl (List.finRange (refinedNumRows N))
        (fun r => (List.finRange N.n).map fun m =>
          intMulEq (one_le_variantIntWidth N) (deltaSlot N) (bSlot N r m) (dbSlot N r m))
        N.n fun r _ => by simp
      simp only [List.length_finRange] at ha; exact ha
    have h8 : ((List.finRange (refinedNumRows N)).flatMap fun r =>
        (List.finRange N.n).map fun m =>
          intSumMulSubProdEq (one_le_variantIntWidth N)
            ((List.finRange (2 * N.n - 1)).map fun k => (aSlot N r k, xSlot N k m))
            (dbSlot N r m) (otherNsSlot N m) (wSlot N r m)).length ≤ refinedNumRows N * N.n := by
      have ha := hfl (List.finRange (refinedNumRows N))
        (fun r => (List.finRange N.n).map fun m =>
          intSumMulSubProdEq (one_le_variantIntWidth N)
            ((List.finRange (2 * N.n - 1)).map fun k => (aSlot N r k, xSlot N k m))
            (dbSlot N r m) (otherNsSlot N m) (wSlot N r m))
        N.n fun r _ => by simp
      simp only [List.length_finRange] at ha; exact ha
    omega
  · have hW1 := one_le_variantIntWidth N
    have hMaster := variantIntWidth_master_bound N
    have hdet_bnd : (((2 * N.n - 1) * refinedMaxEntry N : ℕ) ^ (2 * N.n - 1)) < 2 ^ (variantIntWidth N - 1) := by
      have h1 : 1 ≤ (2 * N.n - 1) * refinedMaxEntry N + 1 := by omega
      have ha : ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) ≤
          ((2 * N.n - 1) * refinedMaxEntry N + 1) ^ 2 *
            ((2 * N.n - 1) * refinedMaxEntry N) ^ (2 * N.n - 1) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos h1)
      have hBnum : 1 ≤ 16 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2 * geomBound N * vertBound N :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
          (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (one_le_geomBound N))))))
          (one_le_geomBound N)) (one_le_vertBound N)
      have h2z : 1 ≤ (2 * ((4 * geomBound N ^ 2) ^ N.n) ^ 2) ^ N.n :=
        Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide)
          (Nat.pow_pos (one_le_geomBound N))))))
      exact lt_of_le_of_lt (by simpa using masterBound_le_of_mul_le N ha hBnum h2z) hMaster
    have hib_size : ∀ lo hi : ℤ, lo.natAbs < 2 ^ (variantIntWidth N - 1) →
        hi.natAbs < 2 ^ (variantIntWidth N - 1) →
        ∀ slot : Fin (variantIntWidth N) → Fin (varCount N),
        qfFormulaSize (intBounds hW1 lo hi slot) ≤
          3 + 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 1) + 1) :=
      fun lo hi hlo hhi slot => by
      have htwo := pb_twoIntPoly_bounds hW1 slot
      have h2lo : (2 * lo).natAbs < 2 ^ variantIntWidth N := by
        have hW2 : variantIntWidth N = (variantIntWidth N - 1) + 1 := by omega
        conv_rhs => rw [hW2, pow_succ, mul_comm]
        rw [Int.natAbs_mul]; change 2 * lo.natAbs < _; omega
      have h2hi : (2 * hi).natAbs < 2 ^ variantIntWidth N := by
        have hW2 : variantIntWidth N = (variantIntWidth N - 1) + 1 := by omega
        conv_rhs => rw [hW2, pow_succ, mul_comm]
        rw [Int.natAbs_mul]; change 2 * hi.natAbs < _; omega
      have hb1 := pb_polySub_bounds (twoIntPoly hW1 slot) [smConst (2 * lo)]
        (variantIntWidth N + 1) 1 (variantIntWidth N + 1) (variantIntWidth N + 1) 1 0
        (le_of_eq htwo.1) (by simp)
        htwo.2.1 (fun m hm => by simp at hm; rw [hm]; exact pb_intBitLen_le_of_lt_pow hW1 h2lo)
        htwo.2.2 (fun m hm => by simp at hm; rw [hm]; simp [pb_sum_exps_smConst])
      have hb2 := pb_polySub_bounds [smConst (2 * hi)] (twoIntPoly hW1 slot)
        1 (variantIntWidth N + 1) (variantIntWidth N + 1) (variantIntWidth N + 1) 0 1
        (by simp) (le_of_eq htwo.1)
        (fun m hm => by simp at hm; rw [hm]; exact pb_intBitLen_le_of_lt_pow hW1 h2hi) htwo.2.1
        (fun m hm => by simp at hm; rw [hm]; simp [pb_sum_exps_smConst]) htwo.2.2
      have hsp1 := pb_sparsePolySize_le _ (variantIntWidth N + 2) (variantIntWidth N + 3) 1 hb1.1
        (fun m hm => le_trans (hb1.2.1 m hm) (by omega)) hb1.2.2
      have hsp2 := pb_sparsePolySize_le _ (variantIntWidth N + 2) (variantIntWidth N + 3) 1
        (le_trans hb2.1 (by omega))
        (fun m hm => le_trans (hb2.2.1 m hm) (by omega)) hb2.2.2
      simp only [intBounds, qfFormulaSize]
      omega
    have h2W : 2 ≤ 2 ^ (variantIntWidth N - 1) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by have := two_le_variantIntWidth N; omega : 1 ≤ variantIntWidth N - 1)
      simpa using this
    unfold certLinearFs at hφ
    dsimp only at hφ
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_singleton] at hφ
    rcases hφ with ((((((((⟨k, l, r, rfl⟩ | ⟨k, m, r, rfl⟩) | rfl) | ⟨k, l, rfl⟩) |
      ⟨k, l, rfl⟩) | ⟨k, m, rfl⟩) | ⟨k, m, rfl⟩) | ⟨r, m, rfl⟩) | ⟨r, m, rfl⟩)
    · refine le_trans (pb_qfFormulaSize_imp1 _ _ _) ?_
      have hs := pb_slotLinEq_size hW1 (aiSlot N k l) [(1, aSlot N r l)] 0 2
        (fun p hp => by simp at hp; rw [hp]; rfl) (by decide)
      simp only [List.length_singleton] at hs
      have h1 : variantIntWidth N + 1 + (1 * (variantIntWidth N + 1) + 1) ≤
          2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
            ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) := by
        have hpos : 1 ≤ N.n := N.hn
        nlinarith only [hW1, hpos]
      have h2 : variantIntWidth N + 2 + varCount N + 9 ≤ 4 * variantIntWidth N + 12 + varCount N := by omega
      have hmul := Nat.mul_le_mul h1 h2
      omega
    · refine le_trans (pb_qfFormulaSize_imp1 _ _ _) ?_
      have hs := pb_slotLinEq_size hW1 (biSlot N k m) [(1, bSlot N r m)] 0 2
        (fun p hp => by simp at hp; rw [hp]; rfl) (by decide)
      simp only [List.length_singleton] at hs
      have h1 : variantIntWidth N + 1 + (1 * (variantIntWidth N + 1) + 1) ≤
          2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
            ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) := by
        have hpos : 1 ≤ N.n := N.hn
        nlinarith only [hW1, hpos]
      have h2 : variantIntWidth N + 2 + varCount N + 9 ≤ 4 * variantIntWidth N + 12 + varCount N := by omega
      have hmul := Nat.mul_le_mul h1 h2
      omega
    · have hpos_bnd : ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)).natAbs <
          2 ^ (variantIntWidth N - 1) := by
        rw [Int.natAbs_pow, Int.natAbs_natCast]; exact hdet_bnd
      have hib := hib_size 1 ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))
        (by change 1 < 2 ^ (variantIntWidth N - 1); omega)
        hpos_bnd (deltaSlot N)
      have h1 : 2 * (variantIntWidth N + 2) ≤
          (variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1) := by
        nlinarith only [hW1]
      have h2 : variantIntWidth N + 3 + 1 + varCount N + 2 ≤ 4 * variantIntWidth N + 12 + varCount N := by
        omega
      have hle1 : 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 1) + 1) ≤
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
            (4 * variantIntWidth N + 12 + varCount N) := by
        calc 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 1) + 1)
            ≤ 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 2)) := by
              have : 1 ≤ variantIntWidth N + 2 := by omega
              nlinarith only [this]
          _ = (2 * (variantIntWidth N + 2)) * (variantIntWidth N + 3 + 1 + varCount N + 2) := by ring
          _ ≤ ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
                (4 * variantIntWidth N + 12 + varCount N) := Nat.mul_le_mul h1 h2
      have hle2 : ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
            (4 * variantIntWidth N + 12 + varCount N) ≤
          (2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
              ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1))) *
            (4 * variantIntWidth N + 12 + varCount N) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hpos_bnd : ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)).natAbs <
          2 ^ (variantIntWidth N - 1) := by
        rw [Int.natAbs_pow, Int.natAbs_natCast]; exact hdet_bnd
      have hnd : (-((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1))).natAbs <
          2 ^ (variantIntWidth N - 1) := by
        rw [Int.natAbs_neg]; exact hpos_bnd
      have hib := hib_size (-((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)))
        ((((2 * N.n - 1) * refinedMaxEntry N : ℕ) : ℤ) ^ (2 * N.n - 1)) hnd hpos_bnd (cSlot N k l)
      have h1 : 2 * (variantIntWidth N + 2) ≤
          (variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1) := by
        nlinarith only [hW1]
      have h2 : variantIntWidth N + 3 + 1 + varCount N + 2 ≤ 4 * variantIntWidth N + 12 + varCount N := by
        omega
      have hle1 : 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 1) + 1) ≤
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
            (4 * variantIntWidth N + 12 + varCount N) := by
        calc 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 1) + 1)
            ≤ 2 * ((variantIntWidth N + 2) * (variantIntWidth N + 3 + 1 + varCount N + 2)) := by
              have : 1 ≤ variantIntWidth N + 2 := by omega
              nlinarith only [this]
          _ = (2 * (variantIntWidth N + 2)) * (variantIntWidth N + 3 + 1 + varCount N + 2) := by ring
          _ ≤ ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
                (4 * variantIntWidth N + 12 + varCount N) := Nat.mul_le_mul h1 h2
      have hle2 : ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) *
            (4 * variantIntWidth N + 12 + varCount N) ≤
          (2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
              ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1))) *
            (4 * variantIntWidth N + 12 + varCount N) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · split_ifs
      · have hs := pb_intSumMulEq_size hW1 ((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l))
          true (deltaSlot N)
        simp only [List.length_map, List.length_finRange] at hs
        have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
        have hmul := Nat.mul_le_mul_right ((variantIntWidth N + 1) * (variantIntWidth N + 1)) hdn
        have hmul2 := Nat.mul_le_mul_right (4 * variantIntWidth N + 12 + varCount N) (by omega :
          (2 * N.n - 1) * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) + (variantIntWidth N + 1) ≤
          2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
            ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)))
        omega
      · have hPS := pb_polySum_bounds
          (((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, aiSlot N s l)).map
            fun p => polyMul (twoIntPoly hW1 p.1) (twoIntPoly hW1 p.2))
          ((variantIntWidth N + 1) * (variantIntWidth N + 1)) ((variantIntWidth N + 1) + (variantIntWidth N + 1)) (1 + 1)
          (fun q hq => by
            rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
            exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW1 p.1).1)
              (le_of_eq (pb_twoIntPoly_bounds hW1 p.2).1) (pb_twoIntPoly_bounds hW1 p.1).2.1
              (pb_twoIntPoly_bounds hW1 p.2).2.1 (pb_twoIntPoly_bounds hW1 p.1).2.2
              (pb_twoIntPoly_bounds hW1 p.2).2.2).1)
          (fun q hq m hm => by
            rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
            exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW1 p.1).1)
              (le_of_eq (pb_twoIntPoly_bounds hW1 p.2).1) (pb_twoIntPoly_bounds hW1 p.1).2.1
              (pb_twoIntPoly_bounds hW1 p.2).2.1 (pb_twoIntPoly_bounds hW1 p.1).2.2
              (pb_twoIntPoly_bounds hW1 p.2).2.2).2.1 m hm)
          (fun q hq m hm => by
            rw [List.mem_map] at hq; rcases hq with ⟨p, _, rfl⟩
            exact (pb_polyMul_bounds _ _ _ _ _ _ _ _ (le_of_eq (pb_twoIntPoly_bounds hW1 p.1).1)
              (le_of_eq (pb_twoIntPoly_bounds hW1 p.2).1) (pb_twoIntPoly_bounds hW1 p.1).2.1
              (pb_twoIntPoly_bounds hW1 p.2).2.1 (pb_twoIntPoly_bounds hW1 p.1).2.2
              (pb_twoIntPoly_bounds hW1 p.2).2.2).2.2 m hm)
        simp only [List.length_map, List.length_finRange] at hPS
        have hsp := pb_sparsePolySize_le _ _ _ _ hPS.1 hPS.2.1 hPS.2.2
        change 1 + sparsePolySize _ ≤ _
        have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
        have hmul := Nat.mul_le_mul_right ((variantIntWidth N + 1) * (variantIntWidth N + 1)) hdn
        have hmul2 := Nat.mul_le_mul (by omega :
          (2 * N.n - 1) * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) ≤
          2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
            ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)))
          (by omega : variantIntWidth N + 1 + (variantIntWidth N + 1) + (1 + 1) + varCount N + 1 ≤
            4 * variantIntWidth N + 12 + varCount N)
        omega
    · have hs := pb_intSumMulEq_size hW1 ((List.finRange (2 * N.n - 1)).map fun s => (cSlot N k s, biSlot N s m))
        true (cbSlot N k m)
      simp only [List.length_map, List.length_finRange] at hs
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      have hmul := Nat.mul_le_mul_right ((variantIntWidth N + 1) * (variantIntWidth N + 1)) hdn
      have hmul2 := Nat.mul_le_mul_right (4 * variantIntWidth N + 12 + varCount N) (by omega :
        (2 * N.n - 1) * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) + (variantIntWidth N + 1) ≤
        2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)))
      omega
    · have hs := pb_intMulEq_size hW1 (cbSlot N k m) (otherNsSlot N m) (xSlot N k m)
      have hmul := Nat.mul_le_mul_right (4 * variantIntWidth N + 12 + varCount N) (by omega :
        (variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1) ≤
        2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)))
      omega
    · have hs := pb_intMulEq_size hW1 (deltaSlot N) (bSlot N r m) (dbSlot N r m)
      have hmul := Nat.mul_le_mul_right (4 * variantIntWidth N + 12 + varCount N) (by omega :
        (variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1) ≤
        2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)))
      omega
    · have hs := pb_intSumMulSubProdEq_size hW1 ((List.finRange (2 * N.n - 1)).map fun k => (aSlot N r k, xSlot N k m))
        (dbSlot N r m) (otherNsSlot N m) (wSlot N r m)
      simp only [List.length_map, List.length_finRange] at hs
      have hdn : 2 * N.n - 1 ≤ 2 * N.n := by omega
      have hmul := Nat.mul_le_mul_right ((variantIntWidth N + 1) * (variantIntWidth N + 1)) hdn
      have hmul2 := Nat.mul_le_mul_right (4 * variantIntWidth N + 12 + varCount N) (by omega :
        (2 * N.n - 1) * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)) ≤
        2 * N.n * ((variantIntWidth N + 1) * (variantIntWidth N + 1)) +
          ((variantIntWidth N + 1) * (variantIntWidth N + 1) + (variantIntWidth N + 1)))
      omega

private lemma pb_yTreeFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (yTreeFs N))) := by
  have hL : HasPolySize (fun N =>
      N.n * (2 * N.n) + 2 * N.n +
        N.n * (N.n * ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n + 1))) :=
    hps_add (hps_add (hps_mul hps_n (hps_mul (hps_const 2) hps_n)) (hps_mul (hps_const 2) hps_n))
      (hps_mul hps_n (hps_mul hps_n (hps_add (hps_add (hps_add (hps_add
        (hps_mul (hps_mul (hps_const 2) hps_n) hps_n) hps_numEdges) hps_numEdges)
        (hps_mul (hps_const 2) hps_n)) (hps_const 1))))
  have hB : HasPolySize (fun N => 6 * varCount N + 4 * Sized.bitSize N + 50) :=
    hps_add (hps_add (hps_mul (hps_const 6) hps_varCount) (hps_mul (hps_const 4) hps_bitSize)) (hps_const 50)
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · unfold yTreeFs
    dsimp only
    simp only [List.length_append, List.length_map, List.length_finRange]
    have hnn : ((List.finRange N.n).flatMap fun m =>
        (List.finRange (2 * (N.n - 1))).map fun t =>
          QFFormula.atom (.geZero [smLinear 1 (yVar N m t)])).length ≤ N.n * (2 * N.n) := by
      have h1 := pb_list_length_flatMap_le (List.finRange N.n)
        (fun m => (List.finRange (2 * (N.n - 1))).map fun t =>
          QFFormula.atom (.geZero [smLinear 1 (yVar N m t)]))
        (2 * (N.n - 1)) fun _ _ => by simp
      simp only [List.length_finRange] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
    have hrt : (2 * (N.n - 1)) ≤ 2 * N.n := by omega
    have hnr : (((List.finRange N.n).filter fun m => decide (m.1 ≠ 0)).flatMap fun m =>
        [varEqBool (depthVar N m ⟨0, N.hn⟩) false] ++
        ((List.finRange (N.n - 1)).flatMap fun k =>
          (((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).flatMap
            fun t => (List.finRange N.n).map fun p =>
              imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (parentVar N m p) true
                (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)]))) ++
          ((List.finRange N.numEdges).map fun αp =>
            imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (pEdgeVar N m αp) true
              (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1, by omega⟩),
                smConst (-((N.edgeVec αp).normSq : ℤ))]))) ++
          ((List.finRange N.numEdges).map fun αc =>
            imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (cEdgeVar N m αc) true
              (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
                smConst (-((N.edgeVec αc).normSq : ℤ))]))) ++
          (((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).map
            fun t => imp1 (depthVar N m ⟨k.1 + 1, by omega⟩) true
              (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)]))))).length ≤
        N.n * (N.n * ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n + 1)) := by
      have hpos : 1 ≤ N.n := N.hn
      have h1 := pb_list_length_flatMap_le ((List.finRange N.n).filter fun m => decide (m.1 ≠ 0))
        (fun m =>
          [varEqBool (depthVar N m ⟨0, N.hn⟩) false] ++
          ((List.finRange (N.n - 1)).flatMap fun k =>
            (((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).flatMap
              fun t => (List.finRange N.n).map fun p =>
                imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (parentVar N m p) true
                  (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)]))) ++
            ((List.finRange N.numEdges).map fun αp =>
              imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (pEdgeVar N m αp) true
                (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1, by omega⟩),
                  smConst (-((N.edgeVec αp).normSq : ℤ))]))) ++
            ((List.finRange N.numEdges).map fun αc =>
              imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (cEdgeVar N m αc) true
                (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
                  smConst (-((N.edgeVec αc).normSq : ℤ))]))) ++
            (((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).map
              fun t => imp1 (depthVar N m ⟨k.1 + 1, by omega⟩) true
                (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)])))))
        (N.n * ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n + 1)) fun m _ => by
        rw [List.length_append, List.length_singleton]
        have h2 := pb_list_length_flatMap_le (List.finRange (N.n - 1))
          (fun k =>
            (((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).flatMap
              fun t => (List.finRange N.n).map fun p =>
                imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (parentVar N m p) true
                  (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)]))) ++
            ((List.finRange N.numEdges).map fun αp =>
              imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (pEdgeVar N m αp) true
                (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1, by omega⟩),
                  smConst (-((N.edgeVec αp).normSq : ℤ))]))) ++
            ((List.finRange N.numEdges).map fun αc =>
              imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (cEdgeVar N m αc) true
                (.atom (.eqZero [smSq 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
                  smConst (-((N.edgeVec αc).normSq : ℤ))]))) ++
            (((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).map
              fun t => imp1 (depthVar N m ⟨k.1 + 1, by omega⟩) true
                (.atom (.eqZero [smLinear 1 (yVar N m t), smConst (-1)]))))
          ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n) fun k _ => by
          simp only [List.length_append, List.length_map, List.length_finRange]
          have hp := pb_list_length_flatMap_le ((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1))
            (fun t => (List.finRange N.n).map fun p =>
              imp2 (depthVar N m ⟨k.1 + 1, by omega⟩) true (parentVar N m p) true
                (.atom (.eqZero [smLinear 1 (yVar N m t), smLinear (-1) (yVar N p t)])))
            N.n fun _ _ => by rw [List.length_map, List.length_finRange]
          have hfp : ((List.finRange (2 * (N.n - 1))).filter fun t => decide (t.1 < 2 * k.1)).length ≤ 2 * N.n :=
            le_trans (List.length_filter_le _ _) (by simp)
          have hfs : ((List.finRange (2 * (N.n - 1))).filter fun t => decide (2 * k.1 + 2 ≤ t.1)).length ≤ 2 * N.n :=
            le_trans (List.length_filter_le _ _) (by simp)
          have := Nat.mul_le_mul_right N.n hfp
          omega
        simp only [List.length_finRange] at h2
        have hn1 : N.n - 1 ≤ N.n := by omega
        have hmul := Nat.mul_le_mul_right ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n) hn1
        have heq : N.n * ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n + 1) =
            N.n * ((2 * N.n) * N.n + N.numEdges + N.numEdges + 2 * N.n) + N.n := by ring
        omega
      have hfm : ((List.finRange N.n).filter fun m => decide (m.1 ≠ 0)).length ≤ N.n :=
        le_trans (List.length_filter_le _ _) (by simp)
      exact le_trans h1 (Nat.mul_le_mul_right _ hfm)
    omega
  · have hS2 : 2 ≤ Sized.bitSize N := pb_two_le_bitSize N
    unfold yTreeFs at hφ
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with (⟨m, t, rfl⟩ | ⟨t, rfl⟩) | ⟨m, _, hmem⟩
    · change 1 + sparsePolySize [smLinear 1 (yVar N m t)] ≤ _
      have hsp := pb_sparsePolySize_le [smLinear (n := varCount N) 1 (yVar N m t)] 1 2 1 (by simp)
        (fun mon hmon => by simp at hmon; rw [hmon]; rfl)
        (fun mon hmon => by simp at hmon; rw [hmon]; simp [pb_sum_exps_smLinear])
      omega
    · change 1 + sparsePolySize [smLinear 1 (yVar N ⟨0, N.hn⟩ t), smConst (-1)] ≤ _
      have hsp := pb_sparsePolySize_le [smLinear (n := varCount N) 1 (yVar N ⟨0, N.hn⟩ t), smConst (-1)] 2 2 1 (by simp)
        (fun mon hmon => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon; rcases hmon with rfl | rfl <;> rfl)
        (fun mon hmon => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon
          rcases hmon with rfl | rfl <;> simp [pb_sum_exps_smLinear, pb_sum_exps_smConst])
      omega
    · rcases hmem with rfl | ⟨k, hmem⟩
      · have := pb_qfFormulaSize_varEqBool (depthVar N m ⟨0, N.hn⟩) false; omega
      · rcases hmem with ((hpref | hpE) | hcE) | hsuff
        · rcases hpref with ⟨t, _, p, rfl⟩
          refine le_trans (pb_qfFormulaSize_imp2 _ _ _ _ _) ?_
          have hsp := pb_sparsePolySize_le [smLinear (n := varCount N) 1 (yVar N m t),
            smLinear (-1) (yVar N p t)] 2 2 1 (by simp)
            (fun mon hmon => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon; rcases hmon with rfl | rfl <;> rfl)
            (fun mon hmon => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon; rcases hmon with rfl | rfl <;> simp [pb_sum_exps_smLinear])
          change 1 + sparsePolySize _ + 4 * varCount N + 24 ≤ _
          omega
        · rcases hpE with ⟨αp, rfl⟩
          refine le_trans (pb_qfFormulaSize_imp2 _ _ _ _ _) ?_
          have hns : intBitLen (-((N.edgeVec αp).normSq : ℤ)) ≤ 2 * Sized.bitSize N + 3 := by
            have hc := pb_condReflectEdge_coord_lt N αp false
            have hre : (N.edgeVec αp).a.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
              change ((N.allEdges.get αp).b.re - (N.allEdges.get αp).a.re).natAbs ≤ _
              simp only [condReflectEdge, Bool.false_eq_true, ↓reduceIte] at hc; omega
            have him : (N.edgeVec αp).b.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
              change ((N.allEdges.get αp).b.im - (N.allEdges.get αp).a.im).natAbs ≤ _
              simp only [condReflectEdge, Bool.false_eq_true, ↓reduceIte] at hc; omega
            have hnsq : (N.edgeVec αp).normSq < 2 ^ (2 * Sized.bitSize N + 2) := by
              unfold IntVec2.normSq
              have h1 : (N.edgeVec αp).a.natAbs ^ 2 ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
                calc (N.edgeVec αp).a.natAbs ^ 2 ≤ (2 * 2 ^ (Sized.bitSize N - 1)) ^ 2 := Nat.pow_le_pow_left hre 2
                  _ = 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
              have h2 : (N.edgeVec αp).b.natAbs ^ 2 ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
                calc (N.edgeVec αp).b.natAbs ^ 2 ≤ (2 * 2 ^ (Sized.bitSize N - 1)) ^ 2 := Nat.pow_le_pow_left him 2
                  _ = 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
              have h3 : 8 * (2 ^ (Sized.bitSize N - 1)) ^ 2 = 2 ^ (2 * Sized.bitSize N + 1) := by
                calc 8 * (2 ^ (Sized.bitSize N - 1)) ^ 2 = 2 ^ 3 * 2 ^ (2 * (Sized.bitSize N - 1)) := by
                      rw [← pow_mul, mul_comm (Sized.bitSize N - 1) 2]; rfl
                  _ = 2 ^ (3 + 2 * (Sized.bitSize N - 1)) := by rw [← pow_add]
                  _ = 2 ^ (2 * Sized.bitSize N + 1) := by congr 1; omega
              have hlt : 2 ^ (2 * Sized.bitSize N + 1) < 2 ^ (2 * Sized.bitSize N + 2) :=
                Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega
            exact pb_intBitLen_le_of_lt_pow (by omega) (by simpa using hnsq)
          have hsp := pb_sparsePolySize_le [smSq (n := varCount N) 1 (yVar N m ⟨2 * k.1, by omega⟩),
            smConst (-((N.edgeVec αp).normSq : ℤ))] 2 (2 * Sized.bitSize N + 3) 2 (by simp)
            (fun mon hmon => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon
              rcases hmon with rfl | rfl
              · dsimp only [smSq]; have : intBitLen 1 = 2 := by unfold intBitLen natBitLen; simp
                omega
              · exact hns)
            (fun mon hmon => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon
              rcases hmon with rfl | rfl <;> simp [pb_sum_exps_smSq, pb_sum_exps_smConst])
          change 1 + sparsePolySize _ + 4 * varCount N + 24 ≤ _
          omega
        · rcases hcE with ⟨αc, rfl⟩
          refine le_trans (pb_qfFormulaSize_imp2 _ _ _ _ _) ?_
          have hns : intBitLen (-((N.edgeVec αc).normSq : ℤ)) ≤ 2 * Sized.bitSize N + 3 := by
            have hc := pb_condReflectEdge_coord_lt N αc false
            have hre : (N.edgeVec αc).a.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
              change ((N.allEdges.get αc).b.re - (N.allEdges.get αc).a.re).natAbs ≤ _
              simp only [condReflectEdge, Bool.false_eq_true, ↓reduceIte] at hc; omega
            have him : (N.edgeVec αc).b.natAbs ≤ 2 * 2 ^ (Sized.bitSize N - 1) := by
              change ((N.allEdges.get αc).b.im - (N.allEdges.get αc).a.im).natAbs ≤ _
              simp only [condReflectEdge, Bool.false_eq_true, ↓reduceIte] at hc; omega
            have hnsq : (N.edgeVec αc).normSq < 2 ^ (2 * Sized.bitSize N + 2) := by
              unfold IntVec2.normSq
              have h1 : (N.edgeVec αc).a.natAbs ^ 2 ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
                calc (N.edgeVec αc).a.natAbs ^ 2 ≤ (2 * 2 ^ (Sized.bitSize N - 1)) ^ 2 := Nat.pow_le_pow_left hre 2
                  _ = 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
              have h2 : (N.edgeVec αc).b.natAbs ^ 2 ≤ 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by
                calc (N.edgeVec αc).b.natAbs ^ 2 ≤ (2 * 2 ^ (Sized.bitSize N - 1)) ^ 2 := Nat.pow_le_pow_left him 2
                  _ = 4 * (2 ^ (Sized.bitSize N - 1)) ^ 2 := by ring
              have h3 : 8 * (2 ^ (Sized.bitSize N - 1)) ^ 2 = 2 ^ (2 * Sized.bitSize N + 1) := by
                calc 8 * (2 ^ (Sized.bitSize N - 1)) ^ 2 = 2 ^ 3 * 2 ^ (2 * (Sized.bitSize N - 1)) := by
                      rw [← pow_mul, mul_comm (Sized.bitSize N - 1) 2]; rfl
                  _ = 2 ^ (3 + 2 * (Sized.bitSize N - 1)) := by rw [← pow_add]
                  _ = 2 ^ (2 * Sized.bitSize N + 1) := by congr 1; omega
              have hlt : 2 ^ (2 * Sized.bitSize N + 1) < 2 ^ (2 * Sized.bitSize N + 2) :=
                Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega
            exact pb_intBitLen_le_of_lt_pow (by omega) (by simpa using hnsq)
          have hsp := pb_sparsePolySize_le [smSq (n := varCount N) 1 (yVar N m ⟨2 * k.1 + 1, by omega⟩),
            smConst (-((N.edgeVec αc).normSq : ℤ))] 2 (2 * Sized.bitSize N + 3) 2 (by simp)
            (fun mon hmon => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon
              rcases hmon with rfl | rfl
              · dsimp only [smSq]; have : intBitLen 1 = 2 := by unfold intBitLen natBitLen; simp
                omega
              · exact hns)
            (fun mon hmon => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon
              rcases hmon with rfl | rfl <;> simp [pb_sum_exps_smSq, pb_sum_exps_smConst])
          change 1 + sparsePolySize _ + 4 * varCount N + 24 ≤ _
          omega
        · rcases hsuff with ⟨t, _, rfl⟩
          refine le_trans (pb_qfFormulaSize_imp1 _ _ _) ?_
          have hsp := pb_sparsePolySize_le [smLinear (n := varCount N) 1 (yVar N m t), smConst (-1)] 2 2 1 (by simp)
            (fun mon hmon => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon; rcases hmon with rfl | rfl <;> rfl)
            (fun mon hmon => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmon
              rcases hmon with rfl | rfl <;> simp [pb_sum_exps_smLinear, pb_sum_exps_smConst])
          change 1 + sparsePolySize _ + 2 * varCount N + 12 ≤ _
          omega

private lemma pb_rowLenProdPoly_size (N : NormalizedConnInstance)
    (slot : Fin N.n → Fin (variantIntWidth N) → Fin (varCount N)) :
    sparsePolySize (rowLenProdPoly N slot) ≤
      1 + (N.n * (variantIntWidth N + 1)) * (variantIntWidth N + 1 + (2 * N.n + 1) + varCount N + 1) := by
  have hW1 := one_le_variantIntWidth N
  unfold rowLenProdPoly
  refine pb_sparsePolySize_le _ _ _ _ ?_ (fun m hm => ?_) (fun m hm => ?_)
  · have h1 := pb_list_length_flatMap_le (List.finRange N.n)
      (fun m => (twoIntPoly hW1 (slot m)).map fun mon =>
        ({ coeff := mon.coeff
           exps := fun v => mon.exps v +
             ((List.finRange (2 * (N.n - 1))).map fun t => if v = yVar N m t then 1 else 0).sum } :
          SparseMonomial (varCount N)))
      (variantIntWidth N + 1) fun m _ => by
        rw [List.length_map]; exact le_of_eq (pb_twoIntPoly_bounds hW1 (slot m)).1
    simp only [List.length_finRange] at h1; exact h1
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hm
    rcases hm with ⟨m₀, mon, hmon, rfl⟩
    exact (pb_twoIntPoly_bounds hW1 (slot m₀)).2.1 mon hmon
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hm
    rcases hm with ⟨m₀, mon, hmon, rfl⟩
    have hySum : (∑ v : Fin (varCount N), ((List.finRange (2 * (N.n - 1))).map fun t =>
        if v = yVar N m₀ t then 1 else 0).sum) = 2 * (N.n - 1) := by
      have hterm : ∀ v : Fin (varCount N), ((List.finRange (2 * (N.n - 1))).map fun t =>
          if v = yVar N m₀ t then 1 else 0).sum =
          ∑ t : Fin (2 * (N.n - 1)), if v = yVar N m₀ t then 1 else 0 := fun v => by
        rw [← Fin.sum_univ_def]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have h1 : ∀ t : Fin (2 * (N.n - 1)),
          (∑ v : Fin (varCount N), if v = yVar N m₀ t then 1 else 0) = 1 := fun t =>
        Finset.sum_eq_single (yVar N m₀ t) (fun _ _ h => if_neg h) (fun h => absurd (Finset.mem_univ _) h) |>.trans
          (if_pos rfl)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, hySum]
    have hmonD := (pb_twoIntPoly_bounds hW1 (slot m₀)).2.2 mon hmon
    omega

private lemma pb_ineqFs_size :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (ineqFs N))) := by
  have hL : HasPolySize (fun N => refinedNumRows N + 1) := hps_add hps_refinedNumRows (hps_const 1)
  have hB : HasPolySize (fun N =>
      4 + 2 * (1 + (N.n * (variantIntWidth N + 1)) * (variantIntWidth N + 1 + (2 * N.n + 1) + varCount N + 1))) :=
    hps_add (hps_const 4) (hps_mul (hps_const 2) (hps_add (hps_const 1)
      (hps_mul (hps_mul hps_n (hps_add hps_variantIntWidth (hps_const 1)))
        (hps_add (hps_add (hps_add (hps_add hps_variantIntWidth (hps_const 1))
          (hps_add (hps_mul (hps_const 2) hps_n) (hps_const 1))) hps_varCount) (hps_const 1)))))
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · simp [ineqFs]
  · unfold ineqFs at hφ
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hφ
    rcases hφ with ⟨r, rfl⟩ | rfl
    · have := pb_rowLenProdPoly_size N (wSlot N r)
      change 1 + sparsePolySize _ ≤ _
      omega
    · have := pb_rowLenProdPoly_size N (xSlot N ⟨2 * N.n - 2, by have := N.hn; omega⟩)
      change 1 + (1 + sparsePolySize _) + (1 + (1 + sparsePolySize _)) ≤ _
      omega

private lemma pb_cycleFs_size (reqSimple : Bool) :
    HasPolySize (fun N => qfFormulaSize (vfBigAnd (cycleFs reqSimple N))) := by
  have hsame : ∀ N α γ, qfFormulaSize (samePtF N α γ) ≤ 4 * varCount N + 25 := fun N α γ => by
    simp only [samePtF, signIsF, pb_qfFormulaSize_and]
    have h1 := pb_qfFormulaSize_varEqBool (signVar N 0 α γ Sign3.zero.toFin3) true
    have h2 := pb_qfFormulaSize_varEqBool (signVar N 1 α γ Sign3.zero.toFin3) true
    omega
  have honEdge : ∀ N α β, qfFormulaSize (onEdgeF N α β) ≤ 6 * varCount N + 40 := fun N α β => by
    simp only [onEdgeF, signIsF, pb_qfFormulaSize_and, pb_qfFormulaSize_not]
    have h1 := pb_qfFormulaSize_varEqBool (signVar N 2 α β Sign3.zero.toFin3) true
    have h2 := pb_qfFormulaSize_varEqBool (signVar N 3 α β Sign3.neg.toFin3) true
    have h3 := pb_qfFormulaSize_varEqBool (signVar N 4 α β Sign3.pos.toFin3) true
    omega
  have hbetw : ∀ N α γ δ, qfFormulaSize (betweenF N α γ δ) ≤ 20 * varCount N + 120 := fun N α γ δ => by
    simp only [betweenF, signIsF, pb_qfFormulaSize_or, pb_qfFormulaSize_and]
    have h1 := pb_qfFormulaSize_varEqBool (signVar N 0 α γ Sign3.neg.toFin3) true
    have h2 := pb_qfFormulaSize_varEqBool (signVar N 0 γ δ Sign3.neg.toFin3) true
    have h3 := pb_qfFormulaSize_varEqBool (signVar N 0 α γ Sign3.pos.toFin3) true
    have h4 := pb_qfFormulaSize_varEqBool (signVar N 0 γ δ Sign3.pos.toFin3) true
    have h5 := pb_qfFormulaSize_varEqBool (signVar N 0 α γ Sign3.zero.toFin3) true
    have h6 := pb_qfFormulaSize_varEqBool (signVar N 0 γ δ Sign3.zero.toFin3) true
    have h7 := pb_qfFormulaSize_varEqBool (signVar N 1 α γ Sign3.neg.toFin3) true
    have h8 := pb_qfFormulaSize_varEqBool (signVar N 1 γ δ Sign3.neg.toFin3) true
    have h9 := pb_qfFormulaSize_varEqBool (signVar N 1 α γ Sign3.pos.toFin3) true
    have h10 := pb_qfFormulaSize_varEqBool (signVar N 1 γ δ Sign3.pos.toFin3) true
    omega
  have honEdgeElem : ∀ N α δ β,
      qfFormulaSize (onEdgeElemF N α δ β) ≤ (N.numEdges + 1) * (26 * varCount N + 165) + 1 := by
    intro N α δ β
    simp only [onEdgeElemF, pb_qfFormulaSize_and, pb_qfFormulaSize_not]
    have hs := hsame N α δ
    have he1 := honEdge N α β
    have he2 := honEdge N δ β
    have hbig := pb_qfFormulaSize_vfBigAnd ((List.finRange N.numEdges).map fun γ =>
        .not (.and (onEdgeF N γ β) (betweenF N α γ δ))) (26 * varCount N + 164) fun φ hφ => by
      rw [List.mem_map] at hφ; rcases hφ with ⟨γ, _, rfl⟩
      simp only [pb_qfFormulaSize_not, pb_qfFormulaSize_and]
      have := honEdge N γ β; have := hbetw N α γ δ; omega
    simp only [List.length_map, List.length_finRange] at hbig
    have hadd : 26 * varCount N + 164 + 1 = 26 * varCount N + 165 := by omega
    rw [hadd] at hbig
    rw [add_mul, one_mul]
    omega
  have honPieceElem : ∀ N α δ i,
      qfFormulaSize (onPieceElemF N α δ i) ≤
        N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1 := by
    intro N α δ i
    unfold onPieceElemF
    have hbig := pb_qfFormulaSize_vfBigOr
      (((List.finRange N.numEdges).filter fun β => ownerPiece N β == i).map fun β => onEdgeElemF N α δ β)
      ((N.numEdges + 1) * (26 * varCount N + 165) + 1) fun φ hφ => by
      rw [List.mem_map] at hφ; rcases hφ with ⟨β, _, rfl⟩; exact honEdgeElem N α δ β
    have hlen : (((List.finRange N.numEdges).filter fun β => ownerPiece N β == i).map fun β =>
        onEdgeElemF N α δ β).length ≤ N.numEdges := by
      rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
    exact le_trans hbig (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have hexpElem : ∀ N α δ,
      qfFormulaSize (exposedElemF N α δ) ≤
        (N.n ^ 2 + N.n + 1) * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) + 10 := by
    intro N α δ
    have h1 := pb_qfFormulaSize_vfBigOr ((List.finRange N.n).map fun i => onPieceElemF N α δ i)
      (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1)
      fun φ hφ => by rw [List.mem_map] at hφ; rcases hφ with ⟨i, _, rfl⟩; exact honPieceElem N α δ i
    simp only [List.length_map, List.length_finRange] at h1
    have h2 := pb_qfFormulaSize_vfBigAnd ((List.finRange N.n).flatMap fun i₁ =>
        ((List.finRange N.n).filter fun i₂ => decide (i₁.1 < i₂.1)).map fun i₂ =>
          .not (.and (onPieceElemF N α δ i₁) (onPieceElemF N α δ i₂)))
      (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 2)
      fun φ hφ => by
        rw [List.mem_flatMap] at hφ; rcases hφ with ⟨i₁, _, hφ⟩
        rw [List.mem_map] at hφ; rcases hφ with ⟨i₂, _, rfl⟩
        simp only [pb_qfFormulaSize_not, pb_qfFormulaSize_and]
        have := honPieceElem N α δ i₁; have := honPieceElem N α δ i₂; omega
    have hlen2 : ((List.finRange N.n).flatMap fun i₁ =>
        ((List.finRange N.n).filter fun i₂ => decide (i₁.1 < i₂.1)).map fun i₂ =>
          QFFormula.not (.and (onPieceElemF N α δ i₁) (onPieceElemF N α δ i₂))).length ≤ N.n ^ 2 := by
      have ha := pb_list_length_flatMap_le (List.finRange N.n)
        (fun i₁ => ((List.finRange N.n).filter fun i₂ => decide (i₁.1 < i₂.1)).map fun i₂ =>
          QFFormula.not (.and (onPieceElemF N α δ i₁) (onPieceElemF N α δ i₂)))
        N.n fun i₁ _ => by
        rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
      simp only [List.length_finRange] at ha; simpa [pow_two] using ha
    have h2' := le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen2) 1)
    have h1' : N.n * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1 + 1) ≤
        N.n * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) :=
      Nat.mul_le_mul_left N.n (by omega)
    have h2'' : N.n ^ 2 * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 2 + 1) ≤
        N.n ^ 2 * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) :=
      Nat.mul_le_mul_left (N.n ^ 2) (by omega)
    have heq : (N.n ^ 2 + N.n + 1) * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) =
        N.n ^ 2 * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) +
          N.n * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) +
          (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) := by ring
    simp only [exposedElemF, pb_qfFormulaSize_and]
    omega
  have hL : HasPolySize (fun N =>
      (N.numEdges + 1) + N.numEdges + N.numEdges * (N.numEdges + 1) + N.numEdges ^ 4 +
        2 * N.numEdges ^ 2 + N.numEdges ^ 2 + (N.numEdges + 1) * N.numEdges ^ 3 +
        N.numEdges ^ 2 + N.numEdges ^ 2) :=
    hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add
      (hps_add hps_numEdges (hps_const 1)) hps_numEdges)
      (hps_mul hps_numEdges (hps_add hps_numEdges (hps_const 1))))
      (hps_pow hps_numEdges 4))
      (hps_mul (hps_const 2) (hps_pow hps_numEdges 2)))
      (hps_pow hps_numEdges 2))
      (hps_mul (hps_add hps_numEdges (hps_const 1)) (hps_pow hps_numEdges 3)))
      (hps_pow hps_numEdges 2)) (hps_pow hps_numEdges 2)
  have hB : HasPolySize (fun N =>
      (N.n ^ 2 + N.n + 1) * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) + 10 +
        ((N.numEdges + 1) * N.numEdges + N.numEdges ^ 2 + 1) * (20 * varCount N + 150) +
        16 * varCount N + 100) := by
    have hexp_ps : HasPolySize (fun N =>
        (N.n ^ 2 + N.n + 1) * (2 * (N.numEdges * ((N.numEdges + 1) * (26 * varCount N + 165) + 2) + 1) + 10) + 10) :=
      hps_add (hps_mul (hps_add (hps_add (hps_pow hps_n 2) hps_n) (hps_const 1))
        (hps_add (hps_mul (hps_const 2) (hps_add (hps_mul hps_numEdges (hps_add
          (hps_mul (hps_add hps_numEdges (hps_const 1))
            (hps_add (hps_mul (hps_const 26) hps_varCount) (hps_const 165))) (hps_const 2))) (hps_const 1))) (hps_const 10)))
        (hps_const 10)
    exact hps_add (hps_add (hps_add hexp_ps
      (hps_mul (hps_add (hps_add (hps_mul (hps_add hps_numEdges (hps_const 1)) hps_numEdges)
        (hps_pow hps_numEdges 2)) (hps_const 1))
        (hps_add (hps_mul (hps_const 20) hps_varCount) (hps_const 150))))
      (hps_mul (hps_const 16) hps_varCount)) (hps_const 100)
  refine pb_hps_list_vfBigAnd hL hB (fun N => ?_) (fun N φ hφ => ?_)
  · unfold cycleFs
    split_ifs
    · simp
    · dsimp only
      simp only [List.length_append, List.length_map, List.length_finRange]
      have h1 : ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (ℓ.1 < 3)).length ≤ N.numEdges + 1 :=
        le_trans (List.length_filter_le _ _) (by simp)
      have h2 : ((List.finRange N.numEdges).flatMap fun k =>
          ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
            imp1 (cycLenVar N ℓ) true (varEqBool (inCycPrefixVar N k) true)).length ≤
          N.numEdges * (N.numEdges + 1) := by
        have ha := pb_list_length_flatMap_le (List.finRange N.numEdges)
          (fun k => ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
            imp1 (cycLenVar N ℓ) true (varEqBool (inCycPrefixVar N k) true))
          (N.numEdges + 1) fun k _ => by
          rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
        simp only [List.length_finRange] at ha; exact ha
      have h3 : ((List.finRange N.numEdges).flatMap fun k₁ =>
          ((List.finRange N.numEdges).filter fun k₂ => decide (k₁.1 ≠ k₂.1)).flatMap fun k₂ =>
            (List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
                  (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂))).length ≤
          N.numEdges ^ 4 := by
        have ha := pb_list_length_flatMap_le (List.finRange N.numEdges)
          (fun k₁ => ((List.finRange N.numEdges).filter fun k₂ => decide (k₁.1 ≠ k₂.1)).flatMap fun k₂ =>
            (List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
                  (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂)))
          (N.numEdges * (N.numEdges * N.numEdges)) fun k₁ _ => by
          have hb := pb_list_length_flatMap_le ((List.finRange N.numEdges).filter fun k₂ => decide (k₁.1 ≠ k₂.1))
            (fun k₂ => (List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
                  (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂)))
            (N.numEdges * N.numEdges) fun k₂ _ => by
            have hc := pb_list_length_flatMap_le (List.finRange N.numEdges)
              (fun γ₁ => (List.finRange N.numEdges).map fun γ₂ =>
                imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
                  (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂)))
              N.numEdges fun γ₁ _ => by simp
            simp only [List.length_finRange] at hc; exact hc
          have hf : ((List.finRange N.numEdges).filter fun k₂ => decide (k₁.1 ≠ k₂.1)).length ≤ N.numEdges :=
            le_trans (List.length_filter_le _ _) (by simp)
          exact le_trans hb (Nat.mul_le_mul_right _ hf)
        simp only [List.length_finRange] at ha
        calc _ ≤ N.numEdges * (N.numEdges * (N.numEdges * N.numEdges)) := ha
          _ = N.numEdges ^ 4 := by ring
      have h4 : ((List.finRange N.numEdges).flatMap fun α =>
          (List.finRange N.numEdges).flatMap fun δ =>
            [imp1 (expVar N α δ) true (exposedElemF N α δ),
             .or (.not (exposedElemF N α δ)) (varEqBool (expVar N α δ) true)]).length =
          2 * N.numEdges ^ 2 := by
        rw [List.length_flatMap]
        have ha : ∀ α : Fin N.numEdges, ((List.finRange N.numEdges).flatMap fun δ =>
            [imp1 (expVar N α δ) true (exposedElemF N α δ),
             .or (.not (exposedElemF N α δ)) (varEqBool (expVar N α δ) true)]).length = 2 * N.numEdges := fun α => by
          rw [List.length_flatMap]; simp [List.map_const']; ring
        simp [ha, List.map_const', pow_two]; ring
      have h5 : ((List.finRange N.numEdges).flatMap fun γ₁ => (List.finRange N.numEdges).map fun γ₂ =>
          imp1 (cycAdjVar N γ₁ γ₂) true
            (vfBigOr (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
              ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).map fun k =>
                if hL0 : 0 < ℓ.1 then
                  let kNext : Fin N.numEdges :=
                    ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                  .and (varEqBool (cycLenVar N ℓ) true)
                    (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
                else .const false))).length = N.numEdges ^ 2 := by
        rw [List.length_flatMap]; simp [List.map_const', pow_two]
      have h6 : (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
          ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).flatMap fun k =>
            (List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                if hL0 : 0 < ℓ.1 then
                  let kNext : Fin N.numEdges :=
                    ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                  imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true (cycVar N kNext γ₂) true
                    (varEqBool (cycAdjVar N γ₁ γ₂) true)
                else .const true).length ≤
          (N.numEdges + 1) * N.numEdges ^ 3 := by
        have ha := pb_list_length_flatMap_le ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1))
          (fun ℓ => ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).flatMap fun k =>
            (List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                if hL0 : 0 < ℓ.1 then
                  let kNext : Fin N.numEdges :=
                    ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                  imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true (cycVar N kNext γ₂) true
                    (varEqBool (cycAdjVar N γ₁ γ₂) true)
                else .const true)
          (N.numEdges * (N.numEdges * N.numEdges)) fun ℓ _ => by
          have hb := pb_list_length_flatMap_le ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1))
            (fun k => (List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                if hL0 : 0 < ℓ.1 then
                  let kNext : Fin N.numEdges :=
                    ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                  imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true (cycVar N kNext γ₂) true
                    (varEqBool (cycAdjVar N γ₁ γ₂) true)
                else .const true)
            (N.numEdges * N.numEdges) fun k _ => by
            have hc := pb_list_length_flatMap_le (List.finRange N.numEdges)
              (fun γ₁ => (List.finRange N.numEdges).map fun γ₂ =>
                if hL0 : 0 < ℓ.1 then
                  let kNext : Fin N.numEdges :=
                    ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                  imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true (cycVar N kNext γ₂) true
                    (varEqBool (cycAdjVar N γ₁ γ₂) true)
                else .const true)
              N.numEdges fun γ₁ _ => by simp
            simp only [List.length_finRange] at hc; exact hc
          have hfk : ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).length ≤ N.numEdges :=
            le_trans (List.length_filter_le _ _) (by simp)
          exact le_trans hb (Nat.mul_le_mul_right _ hfk)
        have hfl : ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).length ≤ N.numEdges + 1 :=
          le_trans (List.length_filter_le _ _) (by simp)
        calc _ ≤ _ := ha
          _ ≤ (N.numEdges + 1) * (N.numEdges * (N.numEdges * N.numEdges)) := Nat.mul_le_mul_right _ hfl
          _ = (N.numEdges + 1) * N.numEdges ^ 3 := by ring
      have h7 : ((List.finRange N.numEdges).flatMap fun γ₁ => (List.finRange N.numEdges).map fun γ₂ =>
          imp1 (cycAdjVar N γ₁ γ₂) true (varEqBool (expVar N γ₁ γ₂) true)).length = N.numEdges ^ 2 := by
        rw [List.length_flatMap]; simp [List.map_const', pow_two]
      have h8 : ((List.finRange N.numEdges).flatMap fun α => (List.finRange N.numEdges).map fun δ =>
          imp1 (expVar N α δ) true
            (vfBigOr ((List.finRange N.numEdges).flatMap fun γ₁ =>
              (List.finRange N.numEdges).map fun γ₂ =>
                .and (varEqBool (cycAdjVar N γ₁ γ₂) true)
                  (.or (.and (samePtF N α γ₁) (samePtF N δ γ₂))
                       (.and (samePtF N δ γ₁) (samePtF N α γ₂)))))).length = N.numEdges ^ 2 := by
        rw [List.length_flatMap]; simp [List.map_const', pow_two]
      dsimp only at h5 h6
      omega
  · unfold cycleFs at hφ
    split_ifs at hφ
    · cases hφ
    · rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append,
        List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hφ
      rcases hφ with (((((((hlen | hpf) | hpb) | hds) | heiff) | haf) | hab) | hae) | hc
      · rw [List.mem_map] at hlen; rcases hlen with ⟨ℓ, _, rfl⟩
        have := pb_qfFormulaSize_varEqBool (cycLenVar N ℓ) false; omega
      · rw [List.mem_map] at hpf; rcases hpf with ⟨k, _, rfl⟩
        refine le_trans (pb_qfFormulaSize_imp1 _ _ _) ?_
        have hbig := pb_qfFormulaSize_vfBigOr
          (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
            varEqBool (cycLenVar N ℓ) true)
          (2 * varCount N + 10) fun ψ hψ => by
          rw [List.mem_map] at hψ; rcases hψ with ⟨ℓ, _, rfl⟩; exact pb_qfFormulaSize_varEqBool _ _
        have hlen : (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).map fun ℓ =>
            varEqBool (cycLenVar N ℓ) true).length ≤ (N.numEdges + 1) * N.numEdges + N.numEdges ^ 2 + 1 := by
          rw [List.length_map]
          have hfl : ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (k.1 < ℓ.1)).length ≤ N.numEdges + 1 :=
            le_trans (List.length_filter_le _ _) (by simp)
          nlinarith [N.numEdges_pos]
        have hbig' := le_trans hbig (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
        have hle1 : 2 * varCount N + 10 + 1 ≤ 20 * varCount N + 150 := by omega
        have := Nat.mul_le_mul_left ((N.numEdges + 1) * N.numEdges + N.numEdges ^ 2 + 1) hle1
        omega
      · simp only [List.mem_flatMap, List.mem_map] at hpb
        rcases hpb with ⟨k, _, ℓ, _, rfl⟩
        have := pb_qfFormulaSize_imp1 (cycLenVar N ℓ) true (varEqBool (inCycPrefixVar N k) true)
        have := pb_qfFormulaSize_varEqBool (inCycPrefixVar N k) true
        omega
      · simp only [List.mem_flatMap, List.mem_map] at hds
        rcases hds with ⟨k₁, _, k₂, _, γ₁, _, γ₂, _, rfl⟩
        have := pb_qfFormulaSize_imp4 (inCycPrefixVar N k₁) true (inCycPrefixVar N k₂) true
          (cycVar N k₁ γ₁) true (cycVar N k₂ γ₂) true (.not (samePtF N γ₁ γ₂))
        have := pb_qfFormulaSize_not (samePtF N γ₁ γ₂)
        have := hsame N γ₁ γ₂
        omega
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at heiff
        rcases heiff with ⟨α, _, δ, _, rfl | rfl⟩
        · have := pb_qfFormulaSize_imp1 (expVar N α δ) true (exposedElemF N α δ)
          have := hexpElem N α δ; omega
        · have := pb_qfFormulaSize_or (.not (exposedElemF N α δ)) (varEqBool (expVar N α δ) true)
          have := pb_qfFormulaSize_not (exposedElemF N α δ)
          have := hexpElem N α δ; have := pb_qfFormulaSize_varEqBool (expVar N α δ) true; omega
      · simp only [List.mem_flatMap, List.mem_map] at haf
        rcases haf with ⟨γ₁, _, γ₂, _, rfl⟩
        refine le_trans (pb_qfFormulaSize_imp1 _ _ _) ?_
        have hbig := pb_qfFormulaSize_vfBigOr
          (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
            ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).map fun k =>
              if hL0 : 0 < ℓ.1 then
                let kNext : Fin N.numEdges :=
                  ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                QFFormula.and (varEqBool (cycLenVar N ℓ) true)
                  (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
              else .const false)
          (6 * varCount N + 40) fun ψ hψ => by
          simp only [List.mem_flatMap, List.mem_map] at hψ
          rcases hψ with ⟨ℓ, _, k, _, rfl⟩
          split_ifs with hL0
          · simp only [pb_qfFormulaSize_and]
            have := pb_qfFormulaSize_varEqBool (cycLenVar N ℓ) true
            have := pb_qfFormulaSize_varEqBool (cycVar N k γ₁) true
            have := pb_qfFormulaSize_varEqBool
              (cycVar N ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩ γ₂) true
            omega
          · change 1 ≤ 6 * varCount N + 40; omega
        have hlen : (((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).flatMap fun ℓ =>
            ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).map fun k =>
              if hL0 : 0 < ℓ.1 then
                let kNext : Fin N.numEdges :=
                  ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                QFFormula.and (varEqBool (cycLenVar N ℓ) true)
                  (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
              else .const false).length ≤
            (N.numEdges + 1) * N.numEdges + N.numEdges ^ 2 + 1 := by
          have ha := pb_list_length_flatMap_le ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1))
            (fun ℓ => ((List.finRange N.numEdges).filter fun k => decide (k.1 < ℓ.1)).map fun k =>
              if hL0 : 0 < ℓ.1 then
                let kNext : Fin N.numEdges :=
                  ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩
                QFFormula.and (varEqBool (cycLenVar N ℓ) true)
                  (.and (varEqBool (cycVar N k γ₁) true) (varEqBool (cycVar N kNext γ₂) true))
              else .const false)
            N.numEdges fun ℓ _ => by rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
          have hfl : ((List.finRange (N.numEdges + 1)).filter fun ℓ => decide (3 ≤ ℓ.1)).length ≤ N.numEdges + 1 :=
            le_trans (List.length_filter_le _ _) (by simp)
          have := Nat.mul_le_mul_right N.numEdges hfl
          omega
        dsimp only at hbig
        have hbig' := le_trans hbig (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
        have hle1 : 6 * varCount N + 40 + 1 ≤ 20 * varCount N + 150 := by omega
        have := Nat.mul_le_mul_left ((N.numEdges + 1) * N.numEdges + N.numEdges ^ 2 + 1) hle1
        omega
      · simp only [List.mem_flatMap, List.mem_map] at hab
        rcases hab with ⟨ℓ, _, k, _, γ₁, _, γ₂, _, rfl⟩
        split_ifs with hL0
        · have := pb_qfFormulaSize_imp3 (cycLenVar N ℓ) true (cycVar N k γ₁) true
            (cycVar N ⟨(k.1 + 1) % ℓ.1, lt_of_lt_of_le (Nat.mod_lt _ hL0) (Nat.le_of_lt_succ ℓ.2)⟩ γ₂)
            true (varEqBool (cycAdjVar N γ₁ γ₂) true)
          have := pb_qfFormulaSize_varEqBool (cycAdjVar N γ₁ γ₂) true
          omega
        · simp [qfFormulaSize]
      · simp only [List.mem_flatMap, List.mem_map] at hae
        rcases hae with ⟨γ₁, _, γ₂, _, rfl⟩
        have := pb_qfFormulaSize_imp1 (cycAdjVar N γ₁ γ₂) true (varEqBool (expVar N γ₁ γ₂) true)
        have := pb_qfFormulaSize_varEqBool (expVar N γ₁ γ₂) true
        omega
      · simp only [List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨α, _, δ, _, rfl⟩
        refine le_trans (pb_qfFormulaSize_imp1 _ _ _) ?_
        have hbig := pb_qfFormulaSize_vfBigOr
          ((List.finRange N.numEdges).flatMap fun γ₁ => (List.finRange N.numEdges).map fun γ₂ =>
            QFFormula.and (varEqBool (cycAdjVar N γ₁ γ₂) true)
              (.or (.and (samePtF N α γ₁) (samePtF N δ γ₂))
                   (.and (samePtF N δ γ₁) (samePtF N α γ₂))))
          (18 * varCount N + 130) fun ψ hψ => by
          simp only [List.mem_flatMap, List.mem_map] at hψ
          rcases hψ with ⟨γ₁, _, γ₂, _, rfl⟩
          simp only [pb_qfFormulaSize_and, pb_qfFormulaSize_or]
          have := pb_qfFormulaSize_varEqBool (cycAdjVar N γ₁ γ₂) true
          have := hsame N α γ₁; have := hsame N δ γ₂
          have := hsame N δ γ₁; have := hsame N α γ₂
          omega
        have hlen : ((List.finRange N.numEdges).flatMap fun γ₁ => (List.finRange N.numEdges).map fun γ₂ =>
            QFFormula.and (varEqBool (cycAdjVar N γ₁ γ₂) true)
              (.or (.and (samePtF N α γ₁) (samePtF N δ γ₂))
                   (.and (samePtF N δ γ₁) (samePtF N α γ₂)))).length =
            N.numEdges ^ 2 := by
          rw [List.length_flatMap]; simp [List.map_const', pow_two]
        rw [hlen] at hbig
        have hle1 : N.numEdges ^ 2 ≤ (N.numEdges + 1) * N.numEdges + N.numEdges ^ 2 + 1 := by omega
        have hle2 : 18 * varCount N + 130 + 1 ≤ 20 * varCount N + 150 := by omega
        have := Nat.mul_le_mul hle1 hle2
        omega

theorem variantNormToPLLETR_size_bound :
    ∃ C d : ℕ, ∀ allowRefl reqSimple (N : NormalizedConnInstance),
      Sized.bitSize (variantNormToPLLETR allowRefl reqSimple N) ≤ C * (Sized.bitSize N + 1) ^ d := by
  have hpairs : HasPolySize (fun N =>
      ∑ e : Fin (1 + N.numEdges), intVec2BitLen ((variantNormToPLLETR false false N).pairs e)) :=
    hps_le pb_pairs_bitSize_le
      (hps_mul (hps_add (hps_const 1) hps_numEdges) (hps_add (hps_mul (hps_const 2) hps_bitSize) (hps_const 4)))
  have hbase : HasPolySize (fun N =>
      1 + (1 + N.numEdges) + varCount N +
        (∑ e : Fin (1 + N.numEdges), intVec2BitLen ((variantNormToPLLETR false false N).pairs e)) +
        (qfFormulaSize (vfBigAnd (boolSignFs N)) +
         qfFormulaSize (vfBigAnd (oneHotFs N)) +
         qfFormulaSize (vfBigAnd (treeFs N)) +
         qfFormulaSize (vfBigAnd (zFs N)) +
         qfFormulaSize (vfBigAnd (matrixRowsFs N)) +
         qfFormulaSize (vfBigAnd (certLinearFs N)) +
         qfFormulaSize (vfBigAnd (yTreeFs N)) +
         qfFormulaSize (vfBigAnd (ineqFs N)) + 9)) := by
    refine hps_add (hps_add (hps_add (hps_add (hps_const 1) (hps_add (hps_const 1) hps_numEdges)) hps_varCount) hpairs)
      (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add (hps_add
        pb_boolSignFs_size pb_oneHotFs_size) pb_treeFs_size) pb_zFs_size) pb_matrixRowsFs_size)
        pb_certLinearFs_size) pb_yTreeFs_size) pb_ineqFs_size) (hps_const 9))
  have hall := hps_add (hps_add hbase (pb_reflFs_size false)) (pb_cycleFs_size true)
  rcases hall with ⟨C, d, h⟩
  refine ⟨C, d, fun allowRefl reqSimple N => ?_⟩
  have hone : ∀ {n : ℕ} (φ : QFFormula n), 1 ≤ qfFormulaSize φ := by
    intro n φ
    cases φ with
    | atom a => cases a <;> simp only [qfFormulaSize] <;> omega
    | const _ => simp only [qfFormulaSize]; omega
    | not _ => simp only [qfFormulaSize]; omega
    | and _ _ => simp only [qfFormulaSize]; omega
    | or _ _ => simp only [qfFormulaSize]; omega
  have hrefl_le : qfFormulaSize (vfBigAnd (reflFs allowRefl N)) ≤ qfFormulaSize (vfBigAnd (reflFs false N)) := by
    cases allowRefl
    · exact le_rfl
    · simp only [reflFs, ↓reduceIte, vfBigAnd, qfFormulaSize]
      exact hone _
  have hcyc_le : qfFormulaSize (vfBigAnd (cycleFs reqSimple N)) ≤ qfFormulaSize (vfBigAnd (cycleFs true N)) := by
    cases reqSimple
    · simp only [cycleFs, Bool.not_false, ↓reduceIte, vfBigAnd, qfFormulaSize]
      exact hone _
    · exact le_rfl
  have hpair_eq : ∀ (allowRefl' reqSimple' : Bool),
      (variantNormToPLLETR allowRefl' reqSimple' N).pairs =
        (variantNormToPLLETR false false N).pairs := fun _ _ => rfl
  have hsz : Sized.bitSize (variantNormToPLLETR allowRefl reqSimple N) ≤
      (1 + (1 + N.numEdges) + varCount N +
        (∑ e : Fin (1 + N.numEdges), intVec2BitLen ((variantNormToPLLETR false false N).pairs e)) +
        (qfFormulaSize (vfBigAnd (boolSignFs N)) +
         qfFormulaSize (vfBigAnd (oneHotFs N)) +
         qfFormulaSize (vfBigAnd (treeFs N)) +
         qfFormulaSize (vfBigAnd (zFs N)) +
         qfFormulaSize (vfBigAnd (matrixRowsFs N)) +
         qfFormulaSize (vfBigAnd (certLinearFs N)) +
         qfFormulaSize (vfBigAnd (yTreeFs N)) +
         qfFormulaSize (vfBigAnd (ineqFs N)) + 9)) +
      qfFormulaSize (vfBigAnd (reflFs false N)) +
      qfFormulaSize (vfBigAnd (cycleFs true N)) := by
    change 1 + (1 + N.numEdges) + varCount N +
        (∑ e : Fin (1 + N.numEdges), intVec2BitLen ((variantNormToPLLETR allowRefl reqSimple N).pairs e)) +
        qfFormulaSize (variantNormFormula allowRefl reqSimple N) ≤ _
    rw [hpair_eq allowRefl reqSimple]
    unfold variantNormFormula
    simp only [qfFormulaSize]
    omega
  exact le_trans hsz (h N)

private lemma pb_encList_length_ge {α : Type*} (e : α → List Bool) (f : α → ℕ)
    (he : ∀ a, f a ≤ (e a).length) (l : List α) :
    1 + l.length + (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih =>
    simp only [encList, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    have ha := he a
    omega

lemma bitSize_le_encodeNormalizedConn_length (N : NormalizedConnInstance) :
    Sized.bitSize N ≤ (encodeNormalizedConn N).length := by
  have hent : ∀ z : ℤ, intBitLen z ≤ (encInt z).length := fun z => by
    unfold intBitLen encInt
    rw [List.length_cons]
    have := natBitLen_le_encNat_length z.natAbs
    omega
  have hg : ∀ g : GaussianInt, gaussianIntBitLen g ≤ (encGaussianInt g).length := fun g => by
    unfold gaussianIntBitLen encGaussianInt
    rw [List.length_append]
    exact Nat.add_le_add (hent g.re) (hent g.im)
  have hedge : ∀ e : IntEdge, intEdgeBitLen e ≤ (encIntEdge e).length := fun e => by
    unfold intEdgeBitLen encIntEdge
    rw [List.length_append]
    exact Nat.add_le_add (hg e.a) (hg e.b)
  have htri : ∀ Δ : IntTriangle, intTriangleBitLen Δ ≤ (encIntTriangle Δ).length := fun Δ => by
    unfold intTriangleBitLen encIntTriangle
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (hg (Δ.v 0)) (hg (Δ.v 1))) (hg (Δ.v 2))
  have hpoly : ∀ P : NormalizedPolygon, normalizedPolygonBitLen P ≤ (encNormalizedPolygon P).length :=
    fun P => by
      unfold normalizedPolygonBitLen encNormalizedPolygon
      rw [List.length_append]
      have h1 := pb_encList_length_ge encIntEdge intEdgeBitLen hedge P.edges
      have h2 := pb_encList_length_ge encIntTriangle intTriangleBitLen htri P.triangles
      omega
  have hfin := pb_encList_length_ge encNormalizedPolygon normalizedPolygonBitLen hpoly (List.ofFn N.pieces)
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at hfin
  simp only [Function.comp_def] at hfin
  unfold encodeNormalizedConn encFinFun
  rw [List.length_append]
  have hn := encNat_length_ge_one N.n
  change 1 + N.n + ∑ i : Fin N.n, normalizedPolygonBitLen (N.pieces i) ≤ _
  omega

theorem variantNormToPLLETR_enc_size_bound :
    ∃ C d : ℕ, ∀ allowRefl reqSimple (N : NormalizedConnInstance),
      Sized.bitSize (variantNormToPLLETR allowRefl reqSimple N) ≤
        C * ((encodeNormalizedConn N).length + 1) ^ d := by
  rcases variantNormToPLLETR_size_bound with ⟨C, d, h⟩
  refine ⟨C, d, fun allowRefl reqSimple N => ?_⟩
  have hle : Sized.bitSize N + 1 ≤ (encodeNormalizedConn N).length + 1 :=
    Nat.add_le_add_right (bitSize_le_encodeNormalizedConn_length N) 1
  exact le_trans (h allowRefl reqSimple N)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle d))

theorem variantToPLLETR_size_bound :
    ∃ C d : ℕ, ∀ allowRefl reqSimple (inst : ConnInstance),
      Sized.bitSize (variantToPLLETR allowRefl reqSimple inst) ≤ C * (Sized.bitSize inst + 1) ^ d := by
  rcases variantNormToPLLETR_size_bound with ⟨C₂, d₂, h₂⟩
  rcases normalizeConn_size_bound with ⟨C₁, d₁, h₁⟩
  refine ⟨C₂ * (C₁ + 1) ^ d₂, d₁ * d₂, fun allowRefl reqSimple inst => ?_⟩
  have hnorm : Sized.bitSize (normalizeConn inst) + 1 ≤ (C₁ + 1) * (Sized.bitSize inst + 1) ^ d₁ := by
    have hpow : 1 ≤ (Sized.bitSize inst + 1) ^ d₁ := Nat.one_le_pow d₁ _ (Nat.succ_pos _)
    have := h₁ inst
    nlinarith
  calc Sized.bitSize (variantToPLLETR allowRefl reqSimple inst)
      ≤ C₂ * (Sized.bitSize (normalizeConn inst) + 1) ^ d₂ := h₂ allowRefl reqSimple (normalizeConn inst)
    _ ≤ C₂ * ((C₁ + 1) * (Sized.bitSize inst + 1) ^ d₁) ^ d₂ :=
        Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left hnorm d₂)
    _ = C₂ * (C₁ + 1) ^ d₂ * (Sized.bitSize inst + 1) ^ (d₁ * d₂) := by
        rw [mul_pow, ← pow_mul]; ring

end PolyBounds

end ConnLean
