import ConnLean.Spec
import ConnLean.VPort
import ConnLean.Toolkit
import ConnLean.Forcing
import ConnLean.PairedWord

/-!
# Final Geometric Assembly of the Lower Bound (`PairedReturnWord ≤_m CONN`)

This file compiles any `W : PairedReturnWord` satisfying `PairedDataSetting W` into an explicit
`ConnInstance` of rational simple polygons (`RatSimplePolygon` from `ConnLean.Spec`) and proves:
1. Explicit construction of `framePoly W hW : RatSimplePolygon` (exterior gear + slit + chamber +
   root output V-port `A_0`) and `cardPoly W hW idx : RatSimplePolygon` for every movable piece
   (level cards `(i, a)`, `turn`, and `terminal`), packaged as `pairedWordToConn W hW : ConnInstance`.
2. Completeness: `W.Accepted W.height → CONN.Accepted (pairedWordToConn W hW)`.
3. Soundness: `CONN.Accepted (pairedWordToConn W hW) → W.Accepted W.height`.
4. Combined equivalence `pairedWordToConn_iff` and polynomial bit-size bound
   `pairedWordToConn_size_bound`.
-/

open Bornology Metric Set Schoenflies Schoenflies.Plane

namespace ConnLean

/-! ## Section 1: `ℂ` ↔ `Plane` Isometry and General Polygon Topology Helpers -/

/-- Convert `z : ℂ` to `Schoenflies.Plane`. -/
noncomputable def c2p (z : ℂ) : Plane := Plane.mk z.re z.im

/-- Convert `p : Schoenflies.Plane` to `ℂ`. -/
noncomputable def p2c (p : Plane) : ℂ := ⟨p 0, p 1⟩

@[simp] lemma c2p_zero_coord (z : ℂ) : c2p z 0 = z.re := rfl
@[simp] lemma c2p_one_coord (z : ℂ) : c2p z 1 = z.im := rfl
@[simp] lemma p2c_re (p : Plane) : (p2c p).re = p 0 := rfl
@[simp] lemma p2c_im (p : Plane) : (p2c p).im = p 1 := rfl

@[simp] lemma p2c_c2p (z : ℂ) : p2c (c2p z) = z := by
  apply Complex.ext <;> rfl

@[simp] lemma c2p_p2c (p : Plane) : c2p (p2c p) = p := by
  ext i; fin_cases i <;> rfl

lemma c2p_injective : Function.Injective c2p :=
  Function.LeftInverse.injective p2c_c2p

lemma p2c_injective : Function.Injective p2c :=
  Function.LeftInverse.injective c2p_p2c

@[simp] lemma c2p_zero : c2p 0 = 0 := by
  ext i; fin_cases i <;> simp [c2p]

@[simp] lemma c2p_add (z w : ℂ) : c2p (z + w) = c2p z + c2p w := by
  ext i; fin_cases i <;> simp [c2p]

@[simp] lemma c2p_sub (z w : ℂ) : c2p (z - w) = c2p z - c2p w := by
  ext i; fin_cases i <;> simp [c2p]

@[simp] lemma c2p_neg (z : ℂ) : c2p (-z) = -c2p z := by
  ext i; fin_cases i <;> simp [c2p]

@[simp] lemma c2p_smul (r : ℝ) (z : ℂ) : c2p (r • z) = r • c2p z := by
  ext i; fin_cases i <;> simp [c2p]

@[simp] lemma p2c_add (p q : Plane) : p2c (p + q) = p2c p + p2c q := by
  apply Complex.ext <;> simp [p2c]

@[simp] lemma p2c_sub (p q : Plane) : p2c (p - q) = p2c p - p2c q := by
  apply Complex.ext <;> simp [p2c]

@[simp] lemma p2c_smul (r : ℝ) (p : Plane) : p2c (r • p) = r • p2c p := by
  apply Complex.ext <;> simp [p2c]

lemma norm_c2p (z : ℂ) : ‖c2p z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma norm_p2c (p : Plane) : ‖p2c p‖ = ‖p‖ := by
  simpa [c2p_p2c] using (norm_c2p (p2c p)).symm

lemma isometry_c2p : Isometry c2p := by
  rw [isometry_iff_dist_eq]
  intro z w
  rw [dist_eq_norm, dist_eq_norm, ← c2p_sub, norm_c2p]

lemma isometry_p2c : Isometry p2c := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, ← p2c_sub, norm_p2c]

/-- `c2p` as a homeomorphism `ℂ ≃ₜ Plane`. -/
noncomputable def c2pHomeo : ℂ ≃ₜ Plane where
  toFun := c2p
  invFun := p2c
  left_inv := p2c_c2p
  right_inv := c2p_p2c
  continuous_toFun := isometry_c2p.continuous
  continuous_invFun := isometry_p2c.continuous

lemma inner_c2p (u v : ℂ) : inner ℝ (c2p u) (c2p v) = VPort.dot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, VPort.dot, c2p]
  ring

lemma det_c2p (u v : ℂ) : Plane.det (c2p u) (c2p v) = VPort.cross u v := by
  simp [Plane.det, VPort.cross, c2p]

lemma c2p_gaussianRat (g : GaussianRat) : c2p g.toComplex = ratPointToPlane (g.re, g.im) := by
  ext i; fin_cases i <;> rfl

lemma c2p_image_segment (a b : ℂ) : c2p '' segment ℝ a b = segment ℝ (c2p a) (c2p b) := by
  ext y
  rw [← c2p_p2c y]
  simp only [Set.mem_image, c2p_injective.eq_iff, exists_eq_right, segment_eq_image]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [← c2p_smul, ← c2p_smul, ← c2p_add, h]
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    apply c2p_injective
    rw [c2p_add, c2p_smul, c2p_smul, h]

/-- Convert a `PlaneRigidMotion` to `Forcing.RigidMotion`. -/
noncomputable def PlaneRigidMotion.toComplexRigid (M : PlaneRigidMotion) : Forcing.RigidMotion where
  t := p2c M.trans
  r := p2c M.rot
  norm_r := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [p2c_re, p2c_im, M.rot_unit, Real.sqrt_one]

/-- Convert a `Forcing.RigidMotion` to `PlaneRigidMotion`. -/
noncomputable def Forcing.RigidMotion.toPlaneRigid (m : Forcing.RigidMotion) : PlaneRigidMotion where
  rot := c2p m.r
  rot_unit := by
    have h := Complex.sq_norm m.r
    rw [m.norm_r, one_pow, Complex.normSq_apply] at h
    simp only [c2p_zero_coord, c2p_one_coord]
    linarith
  trans := c2p m.t

lemma PlaneRigidMotion.apply_c2p (M : PlaneRigidMotion) (z : ℂ) :
    M.apply (c2p z) = c2p (M.toComplexRigid.apply z) := by
  ext i
  fin_cases i <;>
    simp [PlaneRigidMotion.apply, PlaneRigidMotion.rotApply,
      PlaneRigidMotion.toComplexRigid, Forcing.RigidMotion.apply, c2p, p2c] <;>
    ring

lemma Forcing.RigidMotion.toPlaneRigid_apply (m : Forcing.RigidMotion) (z : ℂ) :
    m.toPlaneRigid.apply (c2p z) = c2p (m.apply z) := by
  ext i
  fin_cases i <;>
    simp [Forcing.RigidMotion.toPlaneRigid, PlaneRigidMotion.apply,
      PlaneRigidMotion.rotApply, Forcing.RigidMotion.apply, c2p] <;>
    ring

/-- Composition of two `PlaneRigidMotion`s (`(M₁.comp M₂).apply x = M₁.apply (M₂.apply x)`). -/
def PlaneRigidMotion.comp (M₁ M₂ : PlaneRigidMotion) : PlaneRigidMotion where
  rot := Plane.mk (M₁.rot 0 * M₂.rot 0 - M₁.rot 1 * M₂.rot 1)
                  (M₁.rot 1 * M₂.rot 0 + M₁.rot 0 * M₂.rot 1)
  rot_unit := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := M₁.rot_unit
    have h2 := M₂.rot_unit
    nlinarith [sq_nonneg (M₁.rot 0), sq_nonneg (M₁.rot 1),
               sq_nonneg (M₂.rot 0), sq_nonneg (M₂.rot 1)]
  trans := M₁.apply M₂.trans

lemma PlaneRigidMotion.comp_apply (M₁ M₂ : PlaneRigidMotion) (x : Plane) :
    (M₁.comp M₂).apply x = M₁.apply (M₂.apply x) := by
  ext i
  fin_cases i <;>
    simp [PlaneRigidMotion.comp, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply] <;>
    ring

/-- Identity `PlaneRigidMotion`. -/
def PlaneRigidMotion.id : PlaneRigidMotion where
  rot := Plane.mk 1 0
  rot_unit := by norm_num
  trans := 0

@[simp] lemma PlaneRigidMotion.id_apply (x : Plane) : PlaneRigidMotion.id.apply x = x := by
  ext i; fin_cases i <;> simp [PlaneRigidMotion.id, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply]

/-- **Jordan interior identification lemma**:
If `U` is a nonempty open bounded connected subset of `Plane` disjoint from `P.carrier`
whose frontier lies in `P.carrier`, then `P.polyInt = U` and `P.polyRegion = closure U`. -/
theorem polyInt_eq_of_open_connected_bounded (P : SimplePolygon) {U : Set Plane}
    (hopen : IsOpen U) (hconn : IsConnected U) (hbdd : IsBounded U)
    (hdisj : Disjoint U P.carrier) (hfront : frontier U ⊆ P.carrier) :
    P.polyInt = U ∧ P.polyRegion = closure U := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hU_sub_compl : U ⊆ P.carrierᶜ := Set.disjoint_left.mp hdisj
  have hx₀_compl : x₀ ∈ P.carrierᶜ := hU_sub_compl hx₀
  set C := connectedComponentIn P.carrierᶜ x₀
  have hU_sub_C : U ⊆ C := hconn.isPreconnected.subset_connectedComponentIn hx₀ hU_sub_compl
  have hC_sub_U : C ⊆ U := by
    have hC_sub_compl : C ⊆ P.carrierᶜ := connectedComponentIn_subset P.carrierᶜ x₀
    have hC_cov : C ⊆ U ∪ (closure U)ᶜ := by
      intro y hy
      by_cases hycl : y ∈ closure U
      · left
        have hnotf : y ∉ frontier U := fun hf => hC_sub_compl hy (hfront hf)
        rw [hopen.frontier_eq] at hnotf
        by_contra hnotU
        exact hnotf ⟨hycl, hnotU⟩
      · exact Or.inr hycl
    have hC_disj_out : ¬ (C ∩ (closure U)ᶜ).Nonempty := by
      intro hne
      have hCU : (C ∩ U).Nonempty := ⟨x₀, hU_sub_C hx₀, hx₀⟩
      obtain ⟨z, _, hzU, hzOut⟩ :=
        isPreconnected_connectedComponentIn U (closure U)ᶜ
          hopen isClosed_closure.isOpen_compl hC_cov hCU hne
      exact hzOut (subset_closure hzU)
    intro y hy
    rcases hC_cov hy with hyU | hyOut
    · exact hyU
    · exact absurd ⟨y, hy, hyOut⟩ hC_disj_out
  have hCU_eq : C = U := Set.Subset.antisymm hC_sub_U hU_sub_C
  have hx₀_in : x₀ ∈ P.polyInt := by
    rw [SimplePolygon.polyInt, Schoenflies.mem_inside_iff]
    exact ⟨hx₀_compl, by change IsBounded C; rw [hCU_eq]; exact hbdd⟩
  have hC_eq_int : C = P.polyInt :=
    P.poly.isSeparating_carrier.connectedComponentIn_eq_inside hx₀_in
  have hint : P.polyInt = U := hC_eq_int.symm.trans hCU_eq
  exact ⟨hint, by rw [SimplePolygon.polyRegion, hint]⟩

/-- Finite unions of sets satisfying `A i ⊆ closure (interior (A i))` are interior-disjoint
whenever their components are pairwise interior-disjoint. -/
theorem disjoint_interior_iUnion_of_pairwise {ι κ : Type*} [Finite ι] [Finite κ]
    {A : ι → Set Plane} {B : κ → Set Plane}
    (hA : ∀ i, A i ⊆ closure (interior (A i)))
    (hB : ∀ j, B j ⊆ closure (interior (B j)))
    (hdisj : ∀ i j, Disjoint (interior (A i)) (interior (B j))) :
    Disjoint (interior (⋃ i, A i)) (interior (⋃ j, B j)) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  set U := interior (⋃ i, A i) ∩ interior (⋃ j, B j)
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior
  have hxU : x ∈ U := ⟨hxA, hxB⟩
  have hU_sub_A : U ⊆ ⋃ i, closure (interior (A i)) := by
    intro y hy
    have hyA : y ∈ ⋃ i, A i := interior_subset hy.1
    rcases Set.mem_iUnion.mp hyA with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hA i hi⟩
  obtain ⟨i, y₁, hy₁U, hy₁A⟩ : ∃ i, (U ∩ interior (A i)).Nonempty := by
    by_contra hall
    push Not at hall
    have hdisj_cl : ∀ i, Disjoint U (closure (interior (A i))) := fun i =>
      (Set.disjoint_iff_inter_eq_empty.mpr (hall i)).closure_right hU_open
    rcases Set.mem_iUnion.mp (hU_sub_A hxU) with ⟨i, hi⟩
    exact Set.disjoint_left.mp (hdisj_cl i) hxU hi
  set U₁ := U ∩ interior (A i)
  have hU₁_open : IsOpen U₁ := hU_open.inter isOpen_interior
  have hy₁U₁ : y₁ ∈ U₁ := ⟨hy₁U, hy₁A⟩
  have hU₁_sub_B : U₁ ⊆ ⋃ j, closure (interior (B j)) := by
    intro y hy
    have hyB : y ∈ ⋃ j, B j := interior_subset hy.1.2
    rcases Set.mem_iUnion.mp hyB with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hB j hj⟩
  obtain ⟨j, y₂, hy₂U₁, hy₂B⟩ : ∃ j, (U₁ ∩ interior (B j)).Nonempty := by
    by_contra hall
    push Not at hall
    have hdisj_cl : ∀ j, Disjoint U₁ (closure (interior (B j))) := fun j =>
      (Set.disjoint_iff_inter_eq_empty.mpr (hall j)).closure_right hU₁_open
    rcases Set.mem_iUnion.mp (hU₁_sub_B hy₁U₁) with ⟨j, hj⟩
    exact Set.disjoint_left.mp (hdisj_cl j) hy₁U₁ hj
  exact Set.disjoint_left.mp (hdisj i j) hy₂U₁.2 hy₂B

/-- Bounding-box separation of two segments in `Plane`. -/
lemma disjoint_segment_of_coord_lt {a₁ b₁ a₂ b₂ : Plane} (k : Fin 2)
    (ha₁ : a₁ k < a₂ k) (ha₂ : a₁ k < b₂ k) (hb₁ : b₁ k < a₂ k) (hb₂ : b₁ k < b₂ k) :
    Disjoint (segment ℝ a₁ b₁) (segment ℝ a₂ b₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [segment_eq_image] at hx1 hx2
  rcases hx1 with ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩
  rcases hx2 with ⟨t₂, ⟨ht₂0, ht₂1⟩, heq⟩
  have hcoord := congrArg (fun p : Plane => p k) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  have h1 : (1 - t₁) * a₁ k + t₁ * b₁ k ≤ max (a₁ k) (b₁ k) := by
    have : a₁ k ≤ max (a₁ k) (b₁ k) := le_max_left _ _
    have : b₁ k ≤ max (a₁ k) (b₁ k) := le_max_right _ _
    nlinarith
  have h2 : min (a₂ k) (b₂ k) ≤ (1 - t₂) * a₂ k + t₂ * b₂ k := by
    have : min (a₂ k) (b₂ k) ≤ a₂ k := min_le_left _ _
    have : min (a₂ k) (b₂ k) ≤ b₂ k := min_le_right _ _
    nlinarith
  have hlt : max (a₁ k) (b₁ k) < min (a₂ k) (b₂ k) :=
    max_lt (lt_min ha₁ ha₂) (lt_min hb₁ hb₂)
  linarith

/-- Adjacent edges of a strictly `k`-monotone chain meet only at their shared vertex. -/
lemma segment_inter_adjacent_of_coord_lt {a b c : Plane} (k : Fin 2)
    (hab : a k < b k) (hbc : b k < c k) :
    segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
  intro x ⟨hx1, hx2⟩
  rw [segment_eq_image] at hx1 hx2
  rcases hx1 with ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩
  rcases hx2 with ⟨t₂, ⟨ht₂0, ht₂1⟩, heq⟩
  have hcoord := congrArg (fun p : Plane => p k) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  have ht₁_eq : t₁ = 1 := by nlinarith
  simp [ht₁_eq]

/-- Normalizing a `CONN.Accepted` assembly so that piece `i₀` has the identity rigid motion. -/
lemma contactConnected_comp_left {n : ℕ} (M : PlaneRigidMotion) (P : Fin n → SimplePolygon)
    (h : contactConnected P) :
    contactConnected (fun i => M.mapSimplePolygon (P i)) := by
  intro i j
  induction h i j with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    exact ih.tail ⟨hab.1, M.shareSegment_map hab.2⟩

lemma normalize_frame_assembly (inst : ConnInstance) (i₀ : Fin inst.n)
    (hacc : CONN.Accepted inst) :
    ∃ M : Fin inst.n → PlaneRigidMotion,
      M i₀ = PlaneRigidMotion.id ∧
      (∀ i j : Fin inst.n, i ≠ j →
        Disjoint ((M i).mapSimplePolygon (inst.pieces i).toSimplePolygon).polyInt
                 ((M j).mapSimplePolygon (inst.pieces j).toSimplePolygon).polyInt) ∧
      contactConnected (fun i => (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon) := by
  obtain ⟨M₀, hdisj₀, hconn₀⟩ := (CONN.Accepted_iff_contactConnected inst).mp hacc
  let Minv := (M₀ i₀).inv
  let M : Fin inst.n → PlaneRigidMotion := fun i =>
    if i = i₀ then PlaneRigidMotion.id else Minv.comp (M₀ i)
  have hmap_eq : ∀ i, (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon =
      Minv.mapSimplePolygon ((M₀ i).mapSimplePolygon (inst.pieces i).toSimplePolygon) := by
    intro i
    have hpt : ∀ x, (M i).apply x = Minv.apply ((M₀ i).apply x) := by
      intro x
      dsimp only [M]
      split_ifs with hi
      · subst hi; simp [Minv, PlaneRigidMotion.left_inv]
      · exact Minv.comp_apply (M₀ i) x
    cases h : (inst.pieces i).toSimplePolygon with
    | mk m poly =>
      simp only [PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.mapClosedPolygon]
      congr 1
      cases poly
      congr 1
      funext k
      exact hpt _
  refine ⟨M, by simp [M], ?_, ?_⟩
  · intro i j hij
    rw [hmap_eq i, hmap_eq j, PlaneRigidMotion.polyInt_mapSimplePolygon Minv,
        PlaneRigidMotion.polyInt_mapSimplePolygon Minv]
    exact Set.disjoint_image_of_injective Minv.isometry.injective (hdisj₀ i j hij)
  · have hfun : (fun i => (M i).mapSimplePolygon (inst.pieces i).toSimplePolygon) =
        (fun i => Minv.mapSimplePolygon ((M₀ i).mapSimplePolygon (inst.pieces i).toSimplePolygon)) :=
      funext hmap_eq
    rw [hfun]
    exact contactConnected_comp_left Minv _ hconn₀

/-! ## Section 2: Exact Rational Parameters of a `PairedReturnWord` -/

/-- Exact rational `ε_Q = (10^7 * (2n + 2))⁻¹` matching `W.eps`. -/
def epsQ (W : PairedReturnWord) : ℚ :=
  ((10 ^ 7 * (2 * W.n + 2) : ℕ) : ℚ)⁻¹

/-- Exact natural height `H_N = 10^15 * (2n + 2)` matching `W.height`. -/
def heightNat (W : PairedReturnWord) : ℕ :=
  10 ^ 15 * (2 * W.n + 2)

/-- Number of slabs `N = H / 4000 = 25 * 10^10 * (2n + 2)`. -/
def slabCount (W : PairedReturnWord) : ℕ :=
  25 * 10 ^ 10 * (2 * W.n + 2)

/-- Exterior gear outer radius `R = 16 * (2n + 2) * H`. -/
def gearRadiusNat (W : PairedReturnWord) : ℕ :=
  16 * (2 * W.n + 2) * heightNat W

lemma epsQ_cast (W : PairedReturnWord) : (epsQ W : ℝ) = W.eps := by
  unfold epsQ PairedReturnWord.eps PairedReturnWord.Lambda PairedReturnWord.pieceCount
  push_cast
  norm_num

lemma heightNat_cast (W : PairedReturnWord) : (heightNat W : ℝ) = W.height := by
  unfold heightNat PairedReturnWord.height PairedReturnWord.Lambda PairedReturnWord.pieceCount
  push_cast
  ring

lemma four_thousand_mul_slabCount (W : PairedReturnWord) :
    4000 * slabCount W = heightNat W := by
  unfold slabCount heightNat
  ring

lemma slabCount_ge_two (W : PairedReturnWord) : 2 ≤ slabCount W := by
  unfold slabCount
  omega

lemma gearRadiusNat_ge_one (W : PairedReturnWord) : 1 ≤ gearRadiusNat W := by
  unfold gearRadiusNat heightNat
  nlinarith

/-- Rational tag rotation `tagRotQ W m = cayley (m * ε_Q)` for `m : ℕ`. -/
def tagRotQ (W : PairedReturnWord) (m : ℕ) : GaussianRat :=
  GaussianRat.cayley ((m : ℚ) * epsQ W)

lemma normSq_tagRotQ (W : PairedReturnWord) (m : ℕ) : (tagRotQ W m).normSq = 1 :=
  GaussianRat.normSq_cayley _

/-- Exact relation `Complex.arg (cayley s).toComplex = 2 * arctan s` for `|s| < 1`. -/
lemma arg_cayley_eq (s : ℚ) (hs : |(s : ℝ)| < 1) :
    Complex.arg (GaussianRat.cayley s).toComplex = 2 * Real.arctan (s : ℝ) := by
  set t : ℝ := (s : ℝ)
  set θ : ℝ := Real.arctan t
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos t
  have htan : Real.tan θ = t := Real.tan_arctan t
  have hsin_eq : Real.sin θ = t * Real.cos θ := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (ne_of_gt hcos_pos)]
  have hcos_sq : Real.cos θ ^ 2 = (1 + t ^ 2)⁻¹ := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hsin_eq] at hsc
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hmul : (1 + t ^ 2) * Real.cos θ ^ 2 = 1 := by nlinarith
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hre : (GaussianRat.cayley s).toComplex.re = Real.cos (2 * θ) := by
    simp only [GaussianRat.toComplex, GaussianRat.cayley]
    push_cast
    change (1 - t ^ 2) / (1 + t ^ 2) = Real.cos (2 * θ)
    rw [Real.cos_two_mul, hcos_sq]
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have him : (GaussianRat.cayley s).toComplex.im = Real.sin (2 * θ) := by
    simp only [GaussianRat.toComplex, GaussianRat.cayley]
    push_cast
    change 2 * t / (1 + t ^ 2) = Real.sin (2 * θ)
    rw [Real.sin_two_mul, hsin_eq]
    have hmul : 2 * (t * Real.cos θ) * Real.cos θ = 2 * t * Real.cos θ ^ 2 := by ring
    rw [hmul, hcos_sq]
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  set φ : ℝ := 2 * θ
  have hce : (GaussianRat.cayley s).toComplex =
      Complex.cos ↑φ + Complex.sin ↑φ * Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im, add_zero, hre, φ]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_re, zero_add, him, φ]
  have hθ_lt : |θ| < Real.pi / 4 := by
    have h1 : Real.arctan (-1) < θ := Real.arctan_strictMono (abs_lt.mp hs).1
    have h2 : θ < Real.arctan 1 := Real.arctan_strictMono (abs_lt.mp hs).2
    rw [Real.arctan_neg, Real.arctan_one] at h1
    rw [Real.arctan_one] at h2
    exact abs_lt.mpr ⟨h1, h2⟩
  have h2θ : φ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have := abs_lt.mp hθ_lt
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hce]
  exact Complex.arg_cos_add_sin_mul_I h2θ

lemma arg_tagRotQ (W : PairedReturnWord) {m : ℕ} (hm : m ≤ 2 * W.pieceCount) :
    Complex.arg (tagRotQ W m).toComplex = Forcing.tagAngle W m := by
  unfold tagRotQ Forcing.tagAngle Forcing.cayleyAngle
  have hs : |(((m : ℚ) * epsQ W : ℚ) : ℝ)| < 1 := by
    push_cast
    rw [epsQ_cast]
    have hm' : (m : ℝ) ≤ 2 * (W.pieceCount : ℝ) := by exact_mod_cast hm
    have h2P := Forcing.two_P_eps_eq W
    have heps := Forcing.eps_pos W
    have hnn : 0 ≤ (m : ℝ) * W.eps := by positivity
    rw [abs_of_nonneg hnn]
    calc (m : ℝ) * W.eps ≤ (2 * (W.pieceCount : ℝ)) * W.eps :=
          mul_le_mul_of_nonneg_right hm' (le_of_lt heps)
      _ = 2 / 10 ^ 7 := h2P
      _ < 1 := by norm_num
  rw [arg_cayley_eq _ hs]
  push_cast
  rw [epsQ_cast]

lemma admissible_tag_pair (W : PairedReturnWord) {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ 2 * W.pieceCount) (hm₂ : m₂ ≤ 2 * W.pieceCount) :
    VPort.AdmissibleParams (tagRotQ W m₁) (tagRotQ W m₂) where
  a_ne_zero := by
    intro h
    have h1 := normSq_tagRotQ W m₁
    rw [h, GaussianRat.normSq_zero] at h1
    norm_num at h1
  g_unit := normSq_tagRotQ W m₂
  arg_a_le := by
    rw [arg_tagRotQ W hm₁]
    have ⟨h0, h1⟩ := (Forcing.eq12_tag_gaps W).1 m₁ hm₁
    rw [abs_of_nonneg h0]
    linarith
  arg_g_le := by
    rw [arg_tagRotQ W hm₂]
    have ⟨h0, h1⟩ := (Forcing.eq12_tag_gaps W).1 m₂ hm₂
    rw [abs_of_nonneg h0]
    linarith

lemma admissible_output_pair (W : PairedReturnWord) {v : GaussianRat}
    (hv : v ≠ 0) (hv_ang : |Complex.arg v.toComplex| ≤ 4 * W.eps ^ 4)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 2 * W.pieceCount) (hm₂ : m₂ ≤ 2 * W.pieceCount) :
    VPort.AdmissibleParams (v * tagRotQ W m₁) (tagRotQ W m₂) where
  a_ne_zero := by
    intro h
    have hns : (v * tagRotQ W m₁).normSq = 0 := (GaussianRat.normSq_eq_zero_iff _).mpr h
    rw [GaussianRat.normSq_mul, normSq_tagRotQ, mul_one] at hns
    exact hv ((GaussianRat.normSq_eq_zero_iff _).mp hns)
  g_unit := normSq_tagRotQ W m₂
  arg_a_le := by
    rw [GaussianRat.toComplex_mul]
    have htag_range := (Forcing.eq12_tag_gaps W).1 m₁ hm₁
    have harg_m1 : Complex.arg (tagRotQ W m₁).toComplex = Forcing.tagAngle W m₁ :=
      arg_tagRotQ W hm₁
    have hv_small : |Complex.arg v.toComplex| < 1 / 10 ^ 7 := by
      have h4 := Forcing.eight_eps_pow4_lt W
      have heps := Forcing.eps_lt_inv_1e7 W
      linarith [Forcing.eps_pos W]
    have hvne : v.toComplex ≠ 0 := by
      intro h0
      apply hv
      have hre0 : (v.re : ℝ) = 0 := by
        have := congrArg Complex.re h0; simpa [GaussianRat.toComplex] using this
      have him0 : (v.im : ℝ) = 0 := by
        have := congrArg Complex.im h0; simpa [GaussianRat.toComplex] using this
      exact GaussianRat.ext (by exact_mod_cast hre0) (by exact_mod_cast him0)
    have htag_ne : (tagRotQ W m₁).toComplex ≠ 0 := by
      intro h0
      have h1 := GaussianRat.norm_toComplex_cayley ((m₁ : ℚ) * epsQ W)
      change ‖(tagRotQ W m₁).toComplex‖ = 1 at h1
      rw [h0, norm_zero] at h1; norm_num at h1
    have hsum_range : Complex.arg v.toComplex + Complex.arg (tagRotQ W m₁).toComplex ∈
        Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_m1]
      have hv' := abs_lt.mp hv_small
      constructor <;> linarith [Real.pi_gt_three]
    have hmul_arg : Complex.arg (v.toComplex * (tagRotQ W m₁).toComplex) =
        Complex.arg v.toComplex + Complex.arg (tagRotQ W m₁).toComplex :=
      Complex.arg_mul hvne htag_ne hsum_range
    rw [hmul_arg, harg_m1]
    have htri := abs_add_le (Complex.arg v.toComplex) (Forcing.tagAngle W m₁)
    rw [abs_of_nonneg htag_range.1] at htri
    linarith
  arg_g_le := by
    rw [arg_tagRotQ W hm₂]
    have ⟨h0, h1⟩ := (Forcing.eq12_tag_gaps W).1 m₂ hm₂
    rw [abs_of_nonneg h0]
    linarith

/-! ## Section 3: Polynomial Bit-Size Helpers (`natBitLen`, `intBitLen`, `ratBitLen`) -/

lemma natBitLen_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

lemma natBitLen_add_le (a b : ℕ) : natBitLen (a + b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  by_cases h : a + b = 0
  · simp [h]; omega
  · have hle : a + b ≤ 2 * max a b := by omega
    have hlog : Nat.log 2 (a + b) ≤ Nat.log 2 (2 * max a b) := Nat.log_mono_right hle
    have hmax_pos : 0 < max a b := by omega
    have hlog2 : Nat.log 2 (2 * max a b) = Nat.log 2 (max a b) + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hmax_le : Nat.log 2 (max a b) ≤ Nat.log 2 a + Nat.log 2 b := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; omega
      · rw [max_eq_left hba]; omega
    omega

lemma natBitLen_mul_le (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  unfold natBitLen
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
      have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' h1 h2
          _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; congr 1; omega
      have hlog : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.mul_ne_zero ha hb)).mpr hmul
      omega

lemma natBitLen_le_self_add_one (a : ℕ) : natBitLen a ≤ a + 1 := by
  unfold natBitLen
  have : Nat.log 2 a ≤ a := Nat.log_le_self 2 a
  omega

lemma intBitLen_neg (z : ℤ) : intBitLen (-z) = intBitLen z := by
  simp [intBitLen]

lemma intBitLen_add_le (a b : ℤ) : intBitLen (a + b) ≤ intBitLen a + intBitLen b := by
  unfold intBitLen
  have h1 : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
  have h2 := le_trans (natBitLen_mono h1) (natBitLen_add_le a.natAbs b.natAbs)
  omega

lemma intBitLen_sub_le (a b : ℤ) : intBitLen (a - b) ≤ intBitLen a + intBitLen b := by
  rw [sub_eq_add_neg, ← intBitLen_neg b]
  exact intBitLen_add_le a (-b)

lemma intBitLen_mul_le (a b : ℤ) : intBitLen (a * b) ≤ intBitLen a + intBitLen b := by
  unfold intBitLen
  rw [Int.natAbs_mul]
  have h := natBitLen_mul_le a.natAbs b.natAbs
  omega

lemma ratBitLen_div_int_nat_le (a : ℤ) (b : ℕ) (hb : b ≠ 0) :
    ratBitLen ((a : ℚ) / (b : ℚ)) ≤ intBitLen a + natBitLen b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hmul_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hbd : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp [hqd, hbd] at hq
    linarith
  have hmul_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_n : q.num.natAbs * b = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using h
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ∣ b := hcop.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩
  have hden_le : q.den ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hden_dvd
  have hnum_le : q.num.natAbs ≤ a.natAbs := by
    rcases eq_or_ne a 0 with rfl | ha
    · have : q = 0 := by simp [q]
      simp [this]
    · have hnum_dvd : q.num.natAbs ∣ a.natAbs := hcop.dvd_of_dvd_mul_right ⟨b, by linarith⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hnum_dvd
  unfold ratBitLen intBitLen
  have h1 := natBitLen_mono hnum_le
  have h2 := natBitLen_mono hden_le
  omega

lemma ratBitLen_neg (q : ℚ) : ratBitLen (-q) = ratBitLen q := by
  simp [ratBitLen, intBitLen]

lemma ratBitLen_add_le (p q : ℚ) : ratBitLen (p + q) ≤ 2 * (ratBitLen p + ratBitLen q) := by
  have heq : p + q = (((p.num * q.den + q.num * p.den : ℤ) : ℚ)) / (((p.den * q.den : ℕ) : ℚ)) := by
    have hp : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.den_nz
    have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
    push_cast
    field_simp [hp, hq]
  rw [heq]
  have h1 := ratBitLen_div_int_nat_le (p.num * q.den + q.num * p.den) (p.den * q.den)
    (Nat.mul_ne_zero p.den_nz q.den_nz)
  have h2 := intBitLen_add_le (p.num * q.den) (q.num * p.den)
  have h3 := intBitLen_mul_le p.num q.den
  have h4 := intBitLen_mul_le q.num p.den
  have h5 := natBitLen_mul_le p.den q.den
  have h6 : intBitLen (q.den : ℤ) = natBitLen q.den + 1 := rfl
  have h7 : intBitLen (p.den : ℤ) = natBitLen p.den + 1 := rfl
  unfold ratBitLen at *
  have hpa : 1 ≤ intBitLen p.num := by unfold intBitLen; omega
  have hqa : 1 ≤ intBitLen q.num := by unfold intBitLen; omega
  have hpd : 1 ≤ natBitLen p.den := by unfold natBitLen; omega
  have hqd : 1 ≤ natBitLen q.den := by unfold natBitLen; omega
  omega

lemma ratBitLen_sub_le (p q : ℚ) : ratBitLen (p - q) ≤ 2 * (ratBitLen p + ratBitLen q) := by
  rw [sub_eq_add_neg, ← ratBitLen_neg q]
  exact ratBitLen_add_le p (-q)

lemma ratBitLen_mul_le (p q : ℚ) : ratBitLen (p * q) ≤ ratBitLen p + ratBitLen q := by
  have heq : p * q = (((p.num * q.num : ℤ) : ℚ)) / (((p.den * q.den : ℕ) : ℚ)) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  rw [heq]
  have h1 := ratBitLen_div_int_nat_le (p.num * q.num) (p.den * q.den)
    (Nat.mul_ne_zero p.den_nz q.den_nz)
  have h2 := intBitLen_mul_le p.num q.num
  have h3 := natBitLen_mul_le p.den q.den
  unfold ratBitLen at *
  omega

lemma ratBitLen_inv_le (q : ℚ) : ratBitLen q⁻¹ ≤ ratBitLen q + 1 := by
  by_cases hq : q = 0
  · subst hq; simp [ratBitLen, intBitLen, natBitLen]
  · have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hnum_pos : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_ne
    let numI : ℤ := if 0 ≤ q.num then (q.den : ℤ) else -(q.den : ℤ)
    have heq : q⁻¹ = (numI : ℚ) / (q.num.natAbs : ℚ) := by
      dsimp only [numI]
      split_ifs with hpos
      · have hcast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
          have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hpos
          have h2 : (((q.num.natAbs : ℤ) : ℚ)) = (q.num : ℚ) := congrArg (Int.cast (R := ℚ)) h1
          simpa using h2
        push_cast
        rw [hcast, ← inv_div, Rat.num_div_den]
      · have hneg : q.num < 0 := not_le.mp hpos
        have hcast : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
          have h1 : (q.num.natAbs : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
          have h2 : (((q.num.natAbs : ℤ) : ℚ)) = ((-q.num : ℤ) : ℚ) := congrArg (Int.cast (R := ℚ)) h1
          simpa using h2
        push_cast
        rw [hcast, neg_div_neg_eq, ← inv_div, Rat.num_div_den]
    rw [heq]
    have h1 := ratBitLen_div_int_nat_le numI q.num.natAbs hnum_pos
    have h2 : intBitLen numI = natBitLen q.den + 1 := by
      dsimp only [numI]; split_ifs <;> simp [intBitLen]
    unfold ratBitLen intBitLen at *
    omega

lemma ratBitLen_div_le (p q : ℚ) : ratBitLen (p / q) ≤ ratBitLen p + ratBitLen q + 1 := by
  rw [div_eq_mul_inv]
  have h1 := ratBitLen_mul_le p q⁻¹
  have h2 := ratBitLen_inv_le q
  omega

lemma ratBitLen_natCast_le (n : ℕ) : ratBitLen (n : ℚ) ≤ natBitLen n + 2 := by
  unfold ratBitLen intBitLen
  simp [natBitLen]

lemma ratBitLen_cayley_le (s : ℚ) :
    gaussianRatBitLen (GaussianRat.cayley s) ≤ 32 * (ratBitLen s + 1) := by
  unfold gaussianRatBitLen GaussianRat.cayley
  dsimp only
  have h1 : ratBitLen (1 : ℚ) = 3 := by decide
  have h2 : ratBitLen (2 : ℚ) = 4 := by decide
  have hs2 : ratBitLen (s ^ 2) ≤ 2 * ratBitLen s := by
    rw [sq]; have := ratBitLen_mul_le s s; omega
  have hden : ratBitLen (1 + s ^ 2) ≤ 2 * (3 + 2 * ratBitLen s) := by
    have := ratBitLen_add_le 1 (s ^ 2); omega
  have hnum1 : ratBitLen (1 - s ^ 2) ≤ 2 * (3 + 2 * ratBitLen s) := by
    have := ratBitLen_sub_le 1 (s ^ 2); omega
  have hnum2 : ratBitLen (2 * s) ≤ 4 + ratBitLen s := by
    have := ratBitLen_mul_le 2 s; omega
  have hre := ratBitLen_div_le (1 - s ^ 2) (1 + s ^ 2)
  have him := ratBitLen_div_le (2 * s) (1 + s ^ 2)
  omega

lemma gaussianRatBitLen_add_le (x y : GaussianRat) :
    gaussianRatBitLen (x + y) ≤ 2 * (gaussianRatBitLen x + gaussianRatBitLen y) := by
  unfold gaussianRatBitLen
  simp only [GaussianRat.add_re, GaussianRat.add_im]
  have h1 := ratBitLen_add_le x.re y.re
  have h2 := ratBitLen_add_le x.im y.im
  omega

lemma gaussianRatBitLen_mul_le (x y : GaussianRat) :
    gaussianRatBitLen (x * y) ≤ 4 * (gaussianRatBitLen x + gaussianRatBitLen y) := by
  unfold gaussianRatBitLen
  simp only [GaussianRat.mul_re, GaussianRat.mul_im]
  have h1 := ratBitLen_sub_le (x.re * y.re) (x.im * y.im)
  have h2 := ratBitLen_add_le (x.re * y.im) (x.im * y.re)
  have h3 := ratBitLen_mul_le x.re y.re
  have h4 := ratBitLen_mul_le x.im y.im
  have h5 := ratBitLen_mul_le x.re y.im
  have h6 := ratBitLen_mul_le x.im y.re
  omega

lemma ratBitLen_ratLineIntersect_le (n₁ n₂ : GaussianRat) (b₁ b₂ : ℚ) :
    gaussianRatBitLen (VPort.ratLineIntersect n₁ n₂ b₁ b₂) ≤
      16 * (gaussianRatBitLen n₁ + gaussianRatBitLen n₂ + ratBitLen b₁ + ratBitLen b₂ + 1) := by
  unfold gaussianRatBitLen VPort.ratLineIntersect VPort.qcross
  dsimp only
  have hd := ratBitLen_sub_le (n₁.re * n₂.im) (n₁.im * n₂.re)
  have hd1 := ratBitLen_mul_le n₁.re n₂.im
  have hd2 := ratBitLen_mul_le n₁.im n₂.re
  have hx := ratBitLen_sub_le (b₁ * n₂.im) (b₂ * n₁.im)
  have hx1 := ratBitLen_mul_le b₁ n₂.im
  have hx2 := ratBitLen_mul_le b₂ n₁.im
  have hy := ratBitLen_sub_le (n₁.re * b₂) (n₂.re * b₁)
  have hy1 := ratBitLen_mul_le n₁.re b₂
  have hy2 := ratBitLen_mul_le n₂.re b₁
  have hdivx := ratBitLen_div_le (b₁ * n₂.im - b₂ * n₁.im) (n₁.re * n₂.im - n₁.im * n₂.re)
  have hdivy := ratBitLen_div_le (n₁.re * b₂ - n₂.re * b₁) (n₁.re * n₂.im - n₁.im * n₂.re)
  omega

/-! ## Section 4: Frame Polygon (`framePoly`) -/

/-- Two non-collinear segments sharing an endpoint `b` intersect only at `{b}`. -/
lemma segment_inter_adjacent_of_det_ne_zero {a b c : Plane}
    (hdet : Plane.det (a - b) (c - b) ≠ 0) :
    segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
  intro x ⟨hx1, hx2⟩
  rw [segment_symm, segment_eq_image' ℝ] at hx1
  rw [segment_eq_image' ℝ] at hx2
  rcases hx1 with ⟨s, _, rfl⟩
  rcases hx2 with ⟨t, _, heq⟩
  have hst : s • (a - b) = t • (c - b) := by
    have := congrArg (fun p => p - b) heq
    simpa using this.symm
  have hd : Plane.det (s • (a - b)) (c - b) = Plane.det (t • (c - b)) (c - b) :=
    congrArg (fun p => Plane.det p (c - b)) hst
  rw [det_smul_left, det_smul_left, det_self, mul_zero] at hd
  have hs0 : s = 0 := (mul_eq_zero.mp hd).resolve_right hdet
  simp [hs0]

/-- Rational quarter-turn rotation on `GaussianRat`. -/
def quarterTurnQ (q : ℕ) (v : GaussianRat) : GaussianRat :=
  match q % 4 with
  | 0 => v
  | 1 => ⟨-v.im, v.re⟩
  | 2 => -v
  | _ => ⟨v.im, -v.re⟩

lemma c2p_quarterTurnQ (q : ℕ) (v : GaussianRat) :
    c2p (quarterTurnQ q v).toComplex = quarterTurn q (c2p v.toComplex) := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    (ext i; fin_cases i <;> simp [quarterTurnQ, quarterTurn, h, perp, c2p, GaussianRat.toComplex])

/-- Rational `j`-th gear unit direction `w_j`. -/
def gearDirQ (K j : ℕ) : GaussianRat :=
  quarterTurnQ (j / K) (GaussianRat.cayley (((j % K : ℕ) : ℚ) / (K : ℚ)))

lemma c2p_gearDirQ (K j : ℕ) :
    c2p (gearDirQ K j).toComplex = gearDir K j := by
  unfold gearDirQ gearDir
  rw [c2p_quarterTurnQ]
  congr 1
  ext i
  fin_cases i <;> simp [GaussianRat.cayley, GaussianRat.toComplex, cayleyUnit, c2p]

/-- Rational gear vertex radius: `R` at tips (`j` even), `R - 2/10^6` at valleys (`j` odd). -/
def gearRadiusQ (R j : ℕ) : ℚ :=
  if j % 2 = 0 then (R : ℚ) else (R : ℚ) - 2 / 10 ^ 6

lemma gearRadiusQ_cast (R j : ℕ) : (gearRadiusQ R j : ℝ) = gearRadius R j := by
  unfold gearRadiusQ gearRadius d_tooth
  by_cases he : Even j
  · have hm : j % 2 = 0 := Nat.even_iff.mp he
    simp [he, hm]
  · have hm : j % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
    simp [he, hm]

/-- Rational `j`-th gear vertex in gear-centered coordinates. -/
def gearVertQ (R j : ℕ) : GaussianRat :=
  let r := gearRadiusQ R j
  let w := gearDirQ (gearQuarterCount R) j
  ⟨r * w.re, r * w.im⟩

lemma c2p_gearVertQ (R j : ℕ) :
    c2p (gearVertQ R j).toComplex = gearVert R j := by
  unfold gearVertQ gearVert
  rw [← gearRadiusQ_cast, ← c2p_gearDirQ]
  ext i
  fin_cases i <;> simp [c2p, GaussianRat.toComplex]

/-- Gear center in chamber coordinates: `(0, -20.5)`. -/
def gearCenterQ : GaussianRat := ⟨0, -41 / 2⟩

/-- Half-width of the frame slit `w_slit / 2 = 1 / (2 * 10^9)`. -/
def wSlitHalfQ : ℚ := 1 / (2 * 10 ^ 9)

/-- Rational `j`-th gear vertex in chamber coordinates. -/
def gearVertChQ (R j : ℕ) : GaussianRat :=
  gearVertQ R j + gearCenterQ

/-- Upper slit-gear intersection point (in gear-centered coordinates) on edge `(2K - 1, 2K)`. -/
def slitGearTopQ (R : ℕ) : GaussianRat :=
  let K := gearQuarterCount R
  let v := gearVertQ R (2 * K - 1)
  let t := wSlitHalfQ / v.im
  ⟨(1 - t) * (-(R : ℚ)) + t * v.re, wSlitHalfQ⟩

/-- Lower slit-gear intersection point (in gear-centered coordinates) on edge `(2K, 2K + 1)`. -/
def slitGearBotQ (R : ℕ) : GaussianRat :=
  let K := gearQuarterCount R
  let v := gearVertQ R (2 * K + 1)
  let t := (-wSlitHalfQ) / v.im
  ⟨(1 - t) * (-(R : ℚ)) + t * v.re, -wSlitHalfQ⟩

/-- Upper and lower slit-gear intersection points in chamber coordinates. -/
def slitGearTopChQ (R : ℕ) : GaussianRat := slitGearTopQ R + gearCenterQ
def slitGearBotChQ (R : ℕ) : GaussianRat := slitGearBotQ R + gearCenterQ

/-- Root port apex `(x_0, 0) = (-2000, 0)`. -/
def rootApexQ : GaussianRat := ⟨-2000, 0⟩

/-- Upper and lower root output V-port vertices (label `A_0`, tag `u_0 = tagRotQ W 1`, `g = 1`). -/
def rootOutUpVertQ (W : PairedReturnWord) (k : Fin 7) : GaussianRat :=
  rootApexQ + VPort.tunedVert VPort.protoOutUpper (tagRotQ W 1) 1 k

def rootOutDnVertQ (W : PairedReturnWord) (k : Fin 7) : GaussianRat :=
  rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 k

/-- The 22 non-gear vertices of the frame polygon as a list (from upper slit-chamber corner around
the chamber and root port to lower slit-chamber corner). -/
def frameChamberList (W : PairedReturnWord) : List GaussianRat :=
  [⟨-3210, -41 / 2 + wSlitHalfQ⟩,
   ⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩,
   ⟨3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩,
   ⟨3210, -21⟩,
   ⟨-201202 / 100, -21⟩,
   ⟨-201202 / 100, -7998 / 1000⟩,
   rootOutDnVertQ W ⟨4, by omega⟩,
   rootOutDnVertQ W ⟨5, by omega⟩,
   rootOutDnVertQ W ⟨6, by omega⟩,
   ⟨-201202 / 100, -2002 / 1000⟩,
   ⟨-201202 / 100, 2002 / 1000⟩,
   rootOutUpVertQ W ⟨1, by omega⟩,
   rootOutUpVertQ W ⟨2, by omega⟩,
   rootOutUpVertQ W ⟨3, by omega⟩,
   ⟨-201202 / 100, 7998 / 1000⟩,
   ⟨-201202 / 100, 17978 / 1000⟩,
   ⟨-2012022 / 1000, 1798 / 100⟩,
   ⟨-2029978 / 1000, 1798 / 100⟩,
   ⟨-202998 / 100, 17978 / 1000⟩,
   ⟨-202998 / 100, -21⟩,
   ⟨-3210, -21⟩,
   ⟨-3210, -41 / 2 - wSlitHalfQ⟩]

lemma frameChamberList_length (W : PairedReturnWord) : (frameChamberList W).length = 22 := rfl

/-- The 22 non-gear vertices of the frame polygon indexed by `Fin 22`. -/
def frameChamberVertsQ (W : PairedReturnWord) (k : Fin 22) : GaussianRat :=
  (frameChamberList W)[k.1]'(by rw [frameChamberList_length]; exact k.2)

/-- Total vertex count of `framePoly W` is `4 * K + 23` (so `m = 4 * K + 20`). -/
def framePolyM (W : PairedReturnWord) : ℕ :=
  4 * gearQuarterCount (gearRadiusNat W) + 20

/-- Explicit cyclic vertex list of `framePoly W` as `GaussianRat`s. -/
def frameVertQ (W : PairedReturnWord) (i : ZMod (framePolyM W + 3)) : GaussianRat :=
  let R := gearRadiusNat W
  let K := gearQuarterCount R
  let idx := i.val
  if idx = 0 then slitGearBotChQ R
  else if idx < 4 * K then gearVertChQ R ((2 * K + idx) % (4 * K))
  else if idx = 4 * K then slitGearTopChQ R
  else frameChamberVertsQ W ⟨idx - (4 * K + 1), by
    have hlt : idx < framePolyM W + 3 := i.val_lt
    unfold framePolyM at hlt
    dsimp only [K, R] at *
    omega⟩

/-- Algebraic identity for proving non-collinearity at star-shaped gear vertices:
`‖u‖^2 * cross a b = dot u a * cross u b - dot u b * cross u a`. -/
lemma norm_sq_mul_cross_eq (u a b : ℂ) :
    (u.re ^ 2 + u.im ^ 2) * VPort.cross a b =
      VPort.dot u a * VPort.cross u b - VPort.dot u b * VPort.cross u a := by
  unfold VPort.dot VPort.cross
  ring

/-- If `u, v ∈ ℂ` satisfy `0 < cross u v` and `segment ℝ u v` avoids `{z | z.re ≤ 0 ∧ z.im = 0}`,
then `u.arg < v.arg` and every `z ∈ segment ℝ u v` has `u.arg ≤ z.arg ≤ v.arg`. -/
lemma arg_lt_of_cross_pos_avoid_negReal {u v : ℂ}
    (hcr : 0 < VPort.cross u v)
    (havoid : ∀ z ∈ segment ℝ u v, ¬ (z.re ≤ 0 ∧ z.im = 0)) :
    u.arg < v.arg ∧ ∀ z ∈ segment ℝ u v, u.arg ≤ z.arg ∧ z.arg ≤ v.arg := by
  have hu0 : u ≠ 0 := by
    intro h; subst h; simp [VPort.cross] at hcr
  have hv0 : v ≠ 0 := by
    intro h; subst h; simp [VPort.cross] at hcr
  have hlt_pair : ∀ {a b : ℂ}, 0 < VPort.cross a b →
      (∀ z ∈ segment ℝ a b, ¬ (z.re ≤ 0 ∧ z.im = 0)) → a.arg < b.arg := by
    intro a b hab hav
    have ha0 : a ≠ 0 := fun h => by subst h; simp [VPort.cross] at hab
    have hb0 : b ≠ 0 := fun h => by subst h; simp [VPort.cross] at hab
    have hsin : 0 < Real.sin (b.arg - a.arg) := by
      rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg ha0, Complex.cos_arg hb0, Complex.sin_arg]
      have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
      have heq : b.im / ‖b‖ * (a.re / ‖a‖) - b.re / ‖b‖ * (a.im / ‖a‖) =
          VPort.cross a b / (‖a‖ * ‖b‖) := by
        unfold VPort.cross; field_simp [hna.ne', hnb.ne']
      rw [heq]
      exact div_pos hab (mul_pos hna hnb)
    have ha_mem := Complex.arg_mem_Ioc a
    have hb_mem := Complex.arg_mem_Ioc b
    have ha_lt_pi : a.arg < Real.pi := by
      rcases lt_or_eq_of_le ha_mem.2 with h | h
      · exact h
      · exfalso
        have hre : a.re < 0 := by
          have := Complex.cos_arg ha0
          rw [h, Real.cos_pi] at this
          have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
          nlinarith [div_eq_iff hna.ne' |>.mp this.symm]
        have him : a.im = 0 := by
          have := Complex.sin_arg a
          rw [h, Real.sin_pi] at this
          have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
          exact (div_eq_zero_iff.mp this.symm).resolve_right hna.ne'
        exact hav a (left_mem_segment ℝ a b) ⟨le_of_lt hre, him⟩
    by_contra hge
    have hle : b.arg ≤ a.arg := not_lt.mp hge
    have hdiff_neg : b.arg - a.arg ≤ 0 := by linarith
    have hdiff_lt_neg_pi : b.arg - a.arg < -Real.pi := by
      by_contra hge'
      have h1 : -Real.pi ≤ b.arg - a.arg := not_lt.mp hge'
      have h2 : 0 ≤ -(b.arg - a.arg) := by linarith
      have h3 : -(b.arg - a.arg) ≤ Real.pi := by linarith
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi h2 h3
      rw [Real.sin_neg] at hsn
      linarith
    have ha_pos : 0 < a.arg := by linarith [hb_mem.1]
    have hb_neg : b.arg < 0 := by linarith [ha_lt_pi]
    have haim : 0 < a.im := by
      have := Complex.sin_arg a
      have hsp : 0 < Real.sin a.arg := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt_pi
      have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      nlinarith [div_eq_iff hna.ne' |>.mp this.symm]
    have hbim : b.im < 0 := by
      have := Complex.sin_arg b
      have hsp : 0 < Real.sin (-b.arg) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hb_mem.1])
      rw [Real.sin_neg] at hsp
      have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
      nlinarith [div_eq_iff hnb.ne' |>.mp this.symm]
    set s : ℝ := a.im / (a.im - b.im)
    have hden : 0 < a.im - b.im := by linarith
    have hs0 : 0 ≤ s := div_nonneg (le_of_lt haim) (le_of_lt hden)
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    set z : ℂ := (1 - s) • a + s • b
    have hz_seg : z ∈ segment ℝ a b := ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩
    have hzim : z.im = 0 := by
      simp only [z, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, s]
      field_simp [hden.ne']; ring
    have hzre : z.re < 0 := by
      have heq : z.re = -VPort.cross a b / (a.im - b.im) := by
        simp only [z, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, s, VPort.cross]
        field_simp [hden.ne']; ring
      rw [heq]
      exact div_neg_of_neg_of_pos (by linarith) hden
    exact hav z hz_seg ⟨le_of_lt hzre, hzim⟩
  refine ⟨hlt_pair hcr havoid, ?_⟩
  intro z hz
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  constructor
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · apply le_of_lt
      apply hlt_pair
      · simp only [VPort.cross_add_right, VPort.cross_smul_right]
        have hself : VPort.cross u u = 0 := by unfold VPort.cross; ring
        rw [hself, mul_zero, zero_add]
        exact mul_pos ht_pos hcr
      · intro w hw
        apply havoid w
        exact (convex_segment u v) (left_mem_segment ℝ u v)
          ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
          |> fun _ => by
            rw [segment_eq_image] at hw
            rcases hw with ⟨s, ⟨hs0, hs1⟩, rfl⟩
            refine ⟨1 - s * t, s * t, by nlinarith, by positivity, by ring, ?_⟩
            module
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · simp
    · apply le_of_lt
      apply hlt_pair
      · simp only [VPort.cross_add_left, VPort.cross_smul_left]
        have hself : VPort.cross v v = 0 := by unfold VPort.cross; ring
        rw [hself, mul_zero, add_zero]
        exact mul_pos (by linarith) hcr
      · intro w hw
        apply havoid w
        rw [segment_eq_image] at hw
        rcases hw with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        refine ⟨(1 - s) * (1 - t), 1 - (1 - s) * (1 - t), by nlinarith, by nlinarith, by ring, ?_⟩
        module

/-- Exact cross product of consecutive gear directions is strictly positive (`0 < det w_j w_{j+1}`). -/
lemma det_gearDir_succ_pos {K : ℕ} (hK : 0 < K) (j : ℕ) :
    0 < Plane.det (gearDir K j) (gearDir K (j + 1)) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hdet_qt : ∀ q u v, Plane.det (quarterTurn q u) (quarterTurn q v) = Plane.det u v := by
    intro q u v
    have hm : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> (simp [quarterTurn, h, Plane.det, perp]; try ring)
  have hdet_cu : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
      0 < Plane.det (cayleyUnit t₁) (cayleyUnit t₂) := by
    intro t₁ t₂ h1 h12 h2
    simp only [Plane.det, cayleyUnit_zero_coord, cayleyUnit_one_coord]
    have hd1 : 0 < 1 + t₁ ^ 2 := by positivity
    have hd2 : 0 < 1 + t₂ ^ 2 := by positivity
    have heq : (1 - t₁ ^ 2) / (1 + t₁ ^ 2) * (2 * t₂ / (1 + t₂ ^ 2)) -
        2 * t₁ / (1 + t₁ ^ 2) * ((1 - t₂ ^ 2) / (1 + t₂ ^ 2)) =
        2 * (t₂ - t₁) * (1 + t₁ * t₂) / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [heq]
    have : 0 < t₂ - t₁ := by linarith
    have : 0 < 1 + t₁ * t₂ := by nlinarith
    positivity
  by_cases hlast : j % K + 1 < K
  · have hdiv : (j + 1) / K = j / K := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K) + (j % K + 1) := by omega
      rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt hlast, add_zero]
    have hmod : (j + 1) % K = j % K + 1 := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K) + (j % K + 1) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    rw [gearDir, gearDir, hdiv, hmod, hdet_qt]
    apply hdet_cu
    · positivity
    · exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (j % K)) hKr
    · rw [div_le_one hKr]; exact_mod_cast hlast.le
  · have hrem : j % K = K - 1 := by have := Nat.mod_lt j hK; omega
    have hdiv : (j + 1) / K = j / K + 1 := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K + 1) := by rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_div_cancel_left _ hK]
    have hmod : (j + 1) % K = 0 := by
      have h1 := Nat.div_add_mod j K
      have h2 : j + 1 = K * (j / K + 1) := by rw [mul_add, mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    have hnext : gearDir K (j + 1) = quarterTurn (j / K) (cayleyUnit 1) := by
      rw [gearDir, hdiv, hmod, Nat.cast_zero, zero_div, cayleyUnit_zero, quarterTurn_add_one,
        cayleyUnit_one]
      have hperp : perp (Plane.mk 1 0) = Plane.mk 0 1 := by ext i; fin_cases i <;> simp [perp]
      rw [← hperp]
      have hcomm : ∀ q v, perp (quarterTurn q v) = quarterTurn q (perp v) := by
        intro q v
        have hm : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> (ext i; fin_cases i <;> simp [quarterTurn, h, perp])
      exact hcomm (j / K) (Plane.mk 1 0)
    rw [hnext, gearDir, hdet_qt]
    apply hdet_cu
    · positivity
    · rw [div_lt_one hKr]; exact_mod_cast Nat.mod_lt j hK
    · exact le_rfl

/-- Coordinate perturbation bound for `VPort.tunedVert` at scale `1/10` when `g = 1`. -/
lemma tunedVert_g1_dist_lt (P : VPort.Prototype7) {a : GaussianRat}
    (hp : VPort.AdmissibleParams a 1) (k : Fin 7) :
    ‖(VPort.tunedVert P a 1 k).toComplex -
      ((1 / 10 : ℝ) • VPort.intPairToComplex (P.verts k))‖ < 1 / 50 := by
  have h1 := VPort.tuned_vertex_perturbation P hp k
  have h2 := VPort.norm_nomVert_lt P k
  have harg := hp.arg_a_le
  have hua : ‖VPort.unitFrame a‖ = 1 := VPort.norm_unitFrame hp.a_ne_zero
  have hua_sub : ‖VPort.unitFrame a - 1‖ ≤ 1 / 10 ^ 6 := by
    have hre := VPort.unitFrame_re hp.a_ne_zero
    have him := VPort.unitFrame_im a
    set θ := Complex.arg a.toComplex
    have hsq : ‖VPort.unitFrame a - 1‖ ^ 2 ≤ θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hre, him]
      have hcs := Real.sin_sq_add_cos_sq θ
      have hc := Forcing.one_sub_cos_le_half_sq θ
      nlinarith
    have hnn : 0 ≤ ‖VPort.unitFrame a - 1‖ := norm_nonneg _
    have hle : ‖VPort.unitFrame a - 1‖ ≤ |θ| := by nlinarith [sq_abs θ, abs_nonneg θ]
    exact le_trans hle harg
  have htv_eq : (VPort.tunedVertUnscaled P a 1 k).toComplex =
      VPort.unitFrame a * VPort.unitFrameVertUnscaled P a 1 k := by
    unfold VPort.unitFrameVertUnscaled
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hua]
    simp
  have hunscaled : ‖(VPort.tunedVertUnscaled P a 1 k).toComplex -
      VPort.intPairToComplex (P.verts k)‖ < 1 / 5 := by
    rw [htv_eq]
    have hsplit : VPort.unitFrame a * VPort.unitFrameVertUnscaled P a 1 k -
        VPort.intPairToComplex (P.verts k) =
        VPort.unitFrame a * (VPort.unitFrameVertUnscaled P a 1 k - VPort.intPairToComplex (P.verts k)) +
        (VPort.unitFrame a - 1) * VPort.intPairToComplex (P.verts k) := by ring
    rw [hsplit]
    have htri := norm_add_le
      (VPort.unitFrame a * (VPort.unitFrameVertUnscaled P a 1 k - VPort.intPairToComplex (P.verts k)))
      ((VPort.unitFrame a - 1) * VPort.intPairToComplex (P.verts k))
    rw [norm_mul, hua, one_mul, norm_mul] at htri
    have hprod : ‖VPort.unitFrame a - 1‖ * ‖VPort.intPairToComplex (P.verts k)‖ ≤
        (1 / 10 ^ 6) * 216 :=
      mul_le_mul hua_sub (le_of_lt h2) (norm_nonneg _) (by norm_num)
    linarith
  have hsc : (VPort.tunedVert P a 1 k).toComplex =
      (1 / 10 : ℝ) • (VPort.tunedVertUnscaled P a 1 k).toComplex := by
    unfold VPort.tunedVert
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  rw [hsc, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- Gear-centered coordinates of the `4 * K + 1` points on the outer gear arc of `framePoly`. -/
noncomputable def gearArcPt (R i : ℕ) : Plane :=
  let K := gearQuarterCount R
  if i = 0 then c2p (slitGearBotQ R).toComplex
  else if i < 4 * K then gearVert R ((2 * K + i) % (4 * K))
  else c2p (slitGearTopQ R).toComplex

lemma gearVert_mod_4K (R j : ℕ) :
    gearVert R (j % (4 * gearQuarterCount R)) = gearVert R j := by
  set K := gearQuarterCount R
  have hK4 : 4 * K = 2 * (2 * K) := by ring
  have hrad : gearRadius R (j % (4 * K)) = gearRadius R j := by
    unfold gearRadius
    have hev : Even (j % (4 * K)) ↔ Even j := by
      rw [Nat.even_iff, Nat.even_iff, hK4, Nat.mod_mul_right_mod]
    simp [hev]
  have hdir : gearDir K (j % (4 * K)) = gearDir K j := by
    by_cases hK0 : K = 0
    · simp [hK0, gearDir]
    · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
      have hmodK : (j % (4 * K)) % K = j % K := by
        rw [Nat.mul_comm 4 K, Nat.mod_mul_right_mod]
      have hdiv4 : (j % (4 * K)) / K % 4 = j / K % 4 := by
        have h1 : (j % (4 * K)) / K = (j / K) % 4 := by
          rw [Nat.mul_comm 4 K, Nat.mod_mul_right_div_self]
        rw [h1, Nat.mod_mod]
      unfold gearDir quarterTurn
      rw [hmodK, hdiv4]
  unfold gearVert
  rw [hrad, hdir]

lemma gearVert_2K_sub_one_y_pos {R : ℕ} (hR : 1 ≤ R) :
    w_slit / 2 < (gearVert R (2 * gearQuarterCount R - 1)) 1 ∧
    9 / 10 ^ 9 < (gearVert R (2 * gearQuarterCount R - 1)) 1 := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hKge : 2 ≤ K := by unfold K gearQuarterCount; nlinarith
  have hnd : ¬ (K ∣ (2 * K - 1)) := by
    rintro ⟨c, hc⟩
    have hlt : 2 * K - 1 < 2 * K := by omega
    have hgt : K < 2 * K - 1 := by omega
    have hc1 : c < 2 := by nlinarith
    have hc0 : 1 < c := by nlinarith
    omega
  have hgt := (gear_nonaxis_coord_gt hR hnd).2
  have hdiv : (2 * K - 1) / K = 1 := by
    have h1 : 2 * K - 1 = K * 1 + (K - 1) := by omega
    rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
  have hrem_lt : (2 * K - 1) % K < K := Nat.mod_lt _ hKpos
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
  have ht_lt : (((2 * K - 1) % K : ℕ) : ℝ) / (K : ℝ) < 1 := by
    rw [div_lt_one hKr]; exact_mod_cast hrem_lt
  have ht_nn : 0 ≤ (((2 * K - 1) % K : ℕ) : ℝ) / (K : ℝ) := by positivity
  have hrad_pos : 0 < gearRadius R (2 * K - 1) := by
    unfold gearRadius d_tooth
    have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
    split_ifs <;> linarith
  have hy_pos : 0 < (gearVert R (2 * K - 1)) 1 := by
    simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    rw [show gearDir K (2 * K - 1) 1 = cayleyUnit ((((2 * K - 1) % K : ℕ) : ℝ) / K) 0 by
      simp [gearDir, hdiv, quarterTurn, perp]]
    apply mul_pos hrad_pos
    simp only [cayleyUnit_zero_coord]
    apply div_pos _ (by positivity)
    nlinarith
  rw [abs_of_pos hy_pos] at hgt
  exact ⟨by unfold w_slit; linarith, hgt⟩

lemma gearVert_2K_add_one_y_neg {R : ℕ} (hR : 1 ≤ R) :
    (gearVert R (2 * gearQuarterCount R + 1)) 1 < -(w_slit / 2) ∧
    (gearVert R (2 * gearQuarterCount R + 1)) 1 < -(9 / 10 ^ 9) := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hKge : 2 ≤ K := by unfold K gearQuarterCount; nlinarith
  have hnd : ¬ (K ∣ (2 * K + 1)) := by
    rintro ⟨c, hc⟩
    have hc1 : 2 < c := by nlinarith
    have hc2 : c < 3 := by nlinarith
    omega
  have hgt := (gear_nonaxis_coord_gt hR hnd).2
  have hdiv : (2 * K + 1) / K = 2 := by
    have h1 : 2 * K + 1 = K * 2 + 1 := by omega
    rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega), add_zero]
  have hrem : (2 * K + 1) % K = 1 := by
    have h1 : 2 * K + 1 = K * 2 + 1 := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
  have hrad_pos : 0 < gearRadius R (2 * K + 1) := by
    unfold gearRadius d_tooth
    have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
    split_ifs <;> linarith
  have hy_neg : (gearVert R (2 * K + 1)) 1 < 0 := by
    simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    rw [show gearDir K (2 * K + 1) 1 = -cayleyUnit ((((2 * K + 1) % K : ℕ) : ℝ) / K) 1 by
      simp [gearDir, hdiv, quarterTurn]]
    have hcy : 0 < cayleyUnit ((((2 * K + 1) % K : ℕ) : ℝ) / K) 1 := by
      simp only [cayleyUnit_one_coord, hrem, Nat.cast_one]
      positivity
    nlinarith
  rw [abs_of_neg hy_neg] at hgt
  exact ⟨by unfold w_slit; linarith, by linarith⟩

lemma slitGearTopQ_eq_combo {R : ℕ} (hR : 1 ≤ R) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      c2p (slitGearTopQ R).toComplex =
        (1 - t) • gearVert R (2 * gearQuarterCount R) +
        t • gearVert R (2 * gearQuarterCount R - 1) := by
  set K := gearQuarterCount R
  have hy := (gearVert_2K_sub_one_y_pos hR).1
  have hv1 : ((gearVertQ R (2 * K - 1)).im : ℝ) = (gearVert R (2 * K - 1)) 1 := by
    have := congrArg (fun p : Plane => p 1) (c2p_gearVertQ R (2 * K - 1))
    simpa [c2p, GaussianRat.toComplex] using this
  have hv0 : ((gearVertQ R (2 * K - 1)).re : ℝ) = (gearVert R (2 * K - 1)) 0 := by
    have := congrArg (fun p : Plane => p 0) (c2p_gearVertQ R (2 * K - 1))
    simpa [c2p, GaussianRat.toComplex] using this
  have hwh : (wSlitHalfQ : ℝ) = w_slit / 2 := by unfold wSlitHalfQ w_slit; norm_num
  have hwh_pos : 0 < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
  have hy_pos : 0 < (gearVert R (2 * K - 1)) 1 := by linarith
  set t : ℝ := (wSlitHalfQ : ℝ) / (gearVert R (2 * K - 1)) 1
  refine ⟨t, div_pos hwh_pos hy_pos, (div_lt_one hy_pos).mpr (by linarith), ?_⟩
  rw [gear_left_tip hR]
  ext idx
  fin_cases idx
  · change ((slitGearTopQ R).re : ℝ) = (1 - t) * -(R : ℝ) + t * (gearVert R (2 * K - 1)) 0
    simp only [slitGearTopQ, t]
    push_cast
    rw [hv0, hv1]
  · change ((slitGearTopQ R).im : ℝ) = (1 - t) * 0 + t * (gearVert R (2 * K - 1)) 1
    simp only [slitGearTopQ, t, mul_zero, zero_add]
    rw [div_mul_cancel₀ _ hy_pos.ne']

lemma slitGearBotQ_eq_combo {R : ℕ} (hR : 1 ≤ R) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      c2p (slitGearBotQ R).toComplex =
        (1 - t) • gearVert R (2 * gearQuarterCount R) +
        t • gearVert R (2 * gearQuarterCount R + 1) := by
  set K := gearQuarterCount R
  have hy := (gearVert_2K_add_one_y_neg hR).1
  have hv1 : ((gearVertQ R (2 * K + 1)).im : ℝ) = (gearVert R (2 * K + 1)) 1 := by
    have := congrArg (fun p : Plane => p 1) (c2p_gearVertQ R (2 * K + 1))
    simpa [c2p, GaussianRat.toComplex] using this
  have hv0 : ((gearVertQ R (2 * K + 1)).re : ℝ) = (gearVert R (2 * K + 1)) 0 := by
    have := congrArg (fun p : Plane => p 0) (c2p_gearVertQ R (2 * K + 1))
    simpa [c2p, GaussianRat.toComplex] using this
  have hwh : (wSlitHalfQ : ℝ) = w_slit / 2 := by unfold wSlitHalfQ w_slit; norm_num
  have hwh_pos : 0 < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
  have hy_neg : (gearVert R (2 * K + 1)) 1 < 0 := by linarith
  set t : ℝ := (-(wSlitHalfQ : ℝ)) / (gearVert R (2 * K + 1)) 1
  refine ⟨t, div_pos_of_neg_of_neg (by linarith) hy_neg, ?_, ?_⟩
  · rw [div_lt_one_of_neg hy_neg]; linarith
  · rw [gear_left_tip hR]
    ext idx
    fin_cases idx
    · change ((slitGearBotQ R).re : ℝ) = (1 - t) * -(R : ℝ) + t * (gearVert R (2 * K + 1)) 0
      simp only [slitGearBotQ, t]
      push_cast
      rw [hv0, hv1]
    · change ((slitGearBotQ R).im : ℝ) = (1 - t) * 0 + t * (gearVert R (2 * K + 1)) 1
      simp only [slitGearBotQ, t, mul_zero, zero_add]
      push_cast
      rw [div_mul_cancel₀ _ hy_neg.ne]

/-- Every gear arc edge `i < 4K` is a subsegment of the corresponding full gear edge,
has positive cross product, stays in the annulus `[R - d_tooth, R]`, and avoids `(-∞, 0]`. -/
lemma gearArcPt_edge_props {R : ℕ} (hR : 1 ≤ R) {i : ℕ} (hi : i < 4 * gearQuarterCount R) :
    let K := gearQuarterCount R
    0 < VPort.cross (p2c (gearArcPt R i)) (p2c (gearArcPt R (i + 1))) ∧
    (∀ x ∈ segment ℝ (gearArcPt R i) (gearArcPt R (i + 1)),
      (R : ℝ) - d_tooth ≤ ‖x‖ ∧ ‖x‖ ≤ (R : ℝ)) ∧
    (∀ x ∈ segment ℝ (gearArcPt R i) (gearArcPt R (i + 1)), ¬ (x 0 ≤ 0 ∧ x 1 = 0)) ∧
    (i ≠ 0 → i ≠ 4 * K - 1 →
      ∀ x ∈ segment ℝ (gearArcPt R i) (gearArcPt R (i + 1)), x 0 ≤ 0 → w_slit / 2 < |x 1|) := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hrad_pos : ∀ j, 0 < gearRadius R j := fun j => by
    unfold gearRadius d_tooth; split_ifs <;> linarith
  have hdet_vert : ∀ j, 0 < Plane.det (gearVert R j) (gearVert R (j + 1)) := fun j => by
    simp only [gearVert, det_smul_left, det_smul_right]
    exact mul_pos (hrad_pos (j + 1)) (mul_pos (hrad_pos j) (det_gearDir_succ_pos hKpos j))
  have hcross_eq : ∀ u v : Plane, VPort.cross (p2c u) (p2c v) = Plane.det u v := fun u v => by
    rw [← det_c2p, c2p_p2c, c2p_p2c]
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨t, ht0, ht1, hbot⟩ := slitGearBotQ_eq_combo hR
    have hp0 : gearArcPt R 0 = c2p (slitGearBotQ R).toComplex := by simp [gearArcPt]
    have hp1 : gearArcPt R 1 = gearVert R (2 * K + 1) := by
      have h1lt : 1 < 4 * K := by omega
      unfold gearArcPt
      rw [if_neg (by omega), if_pos h1lt]
      exact gearVert_mod_4K R (2 * K + 1)
    have hsub : segment ℝ (gearArcPt R 0) (gearArcPt R 1) ⊆
        segment ℝ (gearVert R (2 * K)) (gearVert R (2 * K + 1)) := by
      rw [hp0, hp1, hbot]
      exact (convex_segment _ _).segment_subset
        ⟨1 - t, t, by linarith, by linarith, by ring, rfl⟩
        (right_mem_segment ℝ _ _)
    refine ⟨?_, fun x hx => gear_edge_norm_bounds hR (2 * K) (hsub hx), ?_, fun h => absurd rfl h⟩
    · rw [hcross_eq, hp0, hp1, hbot, det_add_left, det_smul_left, det_smul_left, det_self,
          mul_zero, add_zero]
      exact mul_pos (by linarith) (hdet_vert (2 * K))
    · intro x hx ⟨_, hx1⟩
      rw [hp0, hp1, segment_eq_image] at hx
      rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hy0 : (c2p (slitGearBotQ R).toComplex) 1 < 0 := by
        change ((slitGearBotQ R).im : ℝ) < 0
        simp [slitGearBotQ, wSlitHalfQ]
      have hy1 : (gearVert R (2 * K + 1)) 1 < 0 := by
        have := (gearVert_2K_add_one_y_neg hR).1
        unfold w_slit at this; linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx1
      rcases eq_or_lt_of_le hs0 with rfl | hsp <;> nlinarith
  · by_cases hilast : i = 4 * K - 1
    · subst hilast
      obtain ⟨t, ht0, ht1, htop⟩ := slitGearTopQ_eq_combo hR
      have h4K : 4 * K - 1 + 1 = 4 * K := by omega
      have hp0 : gearArcPt R (4 * K - 1) = gearVert R (2 * K - 1) := by
        have hlt : 4 * K - 1 < 4 * K := by omega
        have hne : 4 * K - 1 ≠ 0 := by omega
        unfold gearArcPt
        rw [if_neg hne, if_pos hlt]
        have hmod : (2 * K + (4 * K - 1)) % (4 * K) = (2 * K - 1) % (4 * K) := by
          have : 2 * K + (4 * K - 1) = (2 * K - 1) + 4 * K := by omega
          rw [this, Nat.add_mod_right]
        rw [hmod, gearVert_mod_4K]
      have hp1 : gearArcPt R (4 * K - 1 + 1) = c2p (slitGearTopQ R).toComplex := by
        rw [h4K]; unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega)]
      have hsub : segment ℝ (gearArcPt R (4 * K - 1)) (gearArcPt R (4 * K - 1 + 1)) ⊆
          segment ℝ (gearVert R (2 * K - 1)) (gearVert R (2 * K)) := by
        rw [hp0, hp1, htop]
        exact (convex_segment _ _).segment_subset
          (left_mem_segment ℝ _ _)
          ⟨t, 1 - t, by linarith, by linarith, by ring, by abel⟩
      refine ⟨?_, ?_, ?_, fun _ h => absurd rfl h⟩
      · rw [hcross_eq, hp0, hp1, htop, det_add_right, det_smul_right, det_smul_right, det_self,
            mul_zero, add_zero]
        have h2K : 2 * K - 1 + 1 = 2 * K := by omega
        rw [← h2K]
        exact mul_pos (by linarith) (hdet_vert (2 * K - 1))
      · intro x hx
        have h2K : 2 * K - 1 + 1 = 2 * K := by omega
        have hx' : x ∈ segment ℝ (gearVert R (2 * K - 1)) (gearVert R (2 * K - 1 + 1)) := by
          rw [h2K]; exact hsub hx
        exact gear_edge_norm_bounds hR (2 * K - 1) hx'
      · intro x hx ⟨_, hx1⟩
        rw [hp0, hp1, segment_eq_image] at hx
        rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        have hy0 : 0 < (gearVert R (2 * K - 1)) 1 := by
          have := (gearVert_2K_sub_one_y_pos hR).1
          unfold w_slit at this; linarith
        have hy1 : 0 < (c2p (slitGearTopQ R).toComplex) 1 := by
          change 0 < ((slitGearTopQ R).im : ℝ)
          simp [slitGearTopQ, wSlitHalfQ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx1
        rcases eq_or_lt_of_le hs0 with rfl | hsp <;> nlinarith
    · -- Interior gear edge `1 ≤ i ≤ 4 * K - 2`
      set j := (2 * K + i) % (4 * K)
      have hj_lt : j < 4 * K := Nat.mod_lt _ (by omega)
      have hj_ne1 : j ≠ 2 * K := by
        dsimp [j]
        by_cases h : i < 2 * K
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have : (2 * K + i) % (4 * K) = i - 2 * K := by
            have heq : 2 * K + i = (i - 2 * K) + 4 * K := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega
      have hj_ne2 : j + 1 ≠ 2 * K := by
        dsimp [j]
        by_cases h : i < 2 * K
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have : (2 * K + i) % (4 * K) = i - 2 * K := by
            have heq : 2 * K + i = (i - 2 * K) + 4 * K := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this]; omega
      have hp0 : gearArcPt R i = gearVert R j := by
        unfold gearArcPt; rw [if_neg hi0, if_pos hi]
      have hp1 : gearArcPt R (i + 1) = gearVert R (j + 1) := by
        have hi1 : i + 1 < 4 * K := by omega
        unfold gearArcPt; rw [if_neg (by omega), if_pos hi1]
        have hmod : (2 * K + (i + 1)) % (4 * K) = (j + 1) % (4 * K) := by
          dsimp [j]
          rw [← Nat.add_assoc, Nat.mod_add_mod]
        rw [hmod, gearVert_mod_4K]
      rw [hp0, hp1]
      refine ⟨by rw [hcross_eq]; exact hdet_vert j,
        fun x hx => gear_edge_norm_bounds hR j hx,
        ?_,
        fun _ _ x hx hx0 => gear_slit_exclusive_edges hR hj_lt hj_ne1 hj_ne2 hx hx0⟩
      intro x hx ⟨hx0, hx1⟩
      have hgt := gear_slit_exclusive_edges hR hj_lt hj_ne1 hj_ne2 hx hx0
      rw [hx1, abs_zero] at hgt
      unfold w_slit at hgt
      norm_num at hgt

/-- Strict angular monotonicity along the entire `4 * K + 1`-point gear arc. -/
lemma gearArcPt_arg_strictMono {R : ℕ} (hR : 1 ≤ R) {i j : ℕ}
    (hij : i < j) (hj : j ≤ 4 * gearQuarterCount R) :
    (p2c (gearArcPt R i)).arg < (p2c (gearArcPt R j)).arg := by
  have hstep : ∀ k < 4 * gearQuarterCount R,
      (p2c (gearArcPt R k)).arg < (p2c (gearArcPt R (k + 1))).arg := by
    intro k hk
    obtain ⟨hcr, _, havoid, _⟩ := gearArcPt_edge_props hR hk
    refine (arg_lt_of_cross_pos_avoid_negReal hcr ?_).1
    intro z hz
    have hz' : c2p z ∈ segment ℝ (gearArcPt R k) (gearArcPt R (k + 1)) := by
      have himg := c2p_image_segment (p2c (gearArcPt R k)) (p2c (gearArcPt R (k + 1)))
      rw [c2p_p2c, c2p_p2c] at himg
      rw [← himg]
      exact ⟨z, hz, rfl⟩
    exact havoid (c2p z) hz'
  induction hij with
  | refl => exact hstep i (by omega)
  | @step m hle ih => exact lt_trans (ih (by omega)) (hstep m (by omega))

/-- Every point on gear arc edge `i` has polar angle in `[arg (gearArcPt R i), arg (gearArcPt R (i+1))]`. -/
lemma gearArcPt_edge_arg_bounds {R : ℕ} (hR : 1 ≤ R) {i : ℕ} (hi : i < 4 * gearQuarterCount R)
    {x : Plane} (hx : x ∈ segment ℝ (gearArcPt R i) (gearArcPt R (i + 1))) :
    (p2c (gearArcPt R i)).arg ≤ (p2c x).arg ∧ (p2c x).arg ≤ (p2c (gearArcPt R (i + 1))).arg := by
  obtain ⟨hcr, _, havoid, _⟩ := gearArcPt_edge_props hR hi
  have hseg : p2c x ∈ segment ℝ (p2c (gearArcPt R i)) (p2c (gearArcPt R (i + 1))) := by
    have himg := c2p_image_segment (p2c (gearArcPt R i)) (p2c (gearArcPt R (i + 1)))
    rw [c2p_p2c, c2p_p2c] at himg
    rw [← himg] at hx
    rcases hx with ⟨z, hz, hzx⟩
    rwa [← hzx, p2c_c2p]
  refine (arg_lt_of_cross_pos_avoid_negReal hcr ?_).2 (p2c x) hseg
  intro z hz
  have hz' : c2p z ∈ segment ℝ (gearArcPt R i) (gearArcPt R (i + 1)) := by
    have himg := c2p_image_segment (p2c (gearArcPt R i)) (p2c (gearArcPt R (i + 1)))
    rw [c2p_p2c, c2p_p2c] at himg
    rw [← himg]
    exact ⟨z, hz, rfl⟩
  exact havoid (c2p z) hz'

lemma tagRotQ_zero (W : PairedReturnWord) : tagRotQ W 0 = 1 := by
  unfold tagRotQ GaussianRat.cayley
  ext <;> simp

lemma admissible_root (W : PairedReturnWord) : VPort.AdmissibleParams (tagRotQ W 1) 1 := by
  have h1 : 1 ≤ 2 * W.pieceCount := by have := Forcing.pieceCount_ge_four W; omega
  have h := admissible_tag_pair W h1 (Nat.zero_le _)
  rwa [tagRotQ_zero] at h

/-- Exact line-incidence for a non-designated support of `VPort.tunedVert` when `g = 1`. -/
lemma dot_tunedVert_g1_curr (P : VPort.Prototype7) {a : GaussianRat}
    (hp : VPort.AdmissibleParams a 1) (k : Fin 7) (hne : k ≠ P.desigIdx) :
    VPort.dot (VPort.intPairToComplex (P.supports k).n) (VPort.tunedVert P a 1 k).toComplex =
      (VPort.tunedRhs P k : ℝ) / 10 := by
  have h := VPort.dot_unitFrameVertUnscaled_curr P hp k
  have hsc : (VPort.tunedVert P a 1 k).toComplex =
      (1 / 10 : ℝ) • (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a 1 k) := by
    unfold VPort.tunedVert VPort.unitFrameVertUnscaled
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, VPort.norm_unitFrame hp.a_ne_zero]
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  rw [hsc, VPort.dot_smul_right]
  have hn : VPort.unitFrameNormal P a 1 k =
      starRingEnd ℂ (VPort.unitFrame a) * VPort.intPairToComplex (P.supports k).n := by
    unfold VPort.unitFrameNormal VPort.relRot
    rw [if_neg hne, GaussianRat.toComplex_one, one_mul]
  have h2 : VPort.dot (VPort.intPairToComplex (P.supports k).n)
      (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a 1 k) = (VPort.tunedRhs P k : ℝ) := by
    rw [VPort.dot_comm, VPort.dot_mul_left, VPort.dot_comm]
    have h0 := VPort.dot_unitFrameVertUnscaled_curr P hp k
    rwa [hn] at h0
  rw [h2]; ring

lemma dot_tunedVert_g1_prev (P : VPort.Prototype7) {a : GaussianRat}
    (hp : VPort.AdmissibleParams a 1) (k : Fin 7) (hne : VPort.prev7 k ≠ P.desigIdx) :
    VPort.dot (VPort.intPairToComplex (P.supports (VPort.prev7 k)).n)
      (VPort.tunedVert P a 1 k).toComplex = (VPort.tunedRhs P (VPort.prev7 k) : ℝ) / 10 := by
  have hsc : (VPort.tunedVert P a 1 k).toComplex =
      (1 / 10 : ℝ) • (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a 1 k) := by
    unfold VPort.tunedVert VPort.unitFrameVertUnscaled
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, VPort.norm_unitFrame hp.a_ne_zero]
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  rw [hsc, VPort.dot_smul_right]
  have hn : VPort.unitFrameNormal P a 1 (VPort.prev7 k) =
      starRingEnd ℂ (VPort.unitFrame a) * VPort.intPairToComplex (P.supports (VPort.prev7 k)).n := by
    unfold VPort.unitFrameNormal VPort.relRot
    rw [if_neg hne, GaussianRat.toComplex_one, one_mul]
  have h2 : VPort.dot (VPort.intPairToComplex (P.supports (VPort.prev7 k)).n)
      (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a 1 k) =
      (VPort.tunedRhs P (VPort.prev7 k) : ℝ) := by
    rw [VPort.dot_comm, VPort.dot_mul_left, VPort.dot_comm]
    have h0 := VPort.dot_unitFrameVertUnscaled_prev P hp k
    rwa [hn] at h0
  rw [h2]; ring

/-- Tight coordinate bounds for the 6 exposed root V-port vertices in `frameChamberVertsQ W`. -/
lemma rootOut_coords (W : PairedReturnWord) :
    let d4 := (rootOutDnVertQ W ⟨4, by omega⟩).toComplex
    let d5 := (rootOutDnVertQ W ⟨5, by omega⟩).toComplex
    let d6 := (rootOutDnVertQ W ⟨6, by omega⟩).toComplex
    let u1 := (rootOutUpVertQ W ⟨1, by omega⟩).toComplex
    let u2 := (rootOutUpVertQ W ⟨2, by omega⟩).toComplex
    let u3 := (rootOutUpVertQ W ⟨3, by omega⟩).toComplex
    (-2008.02 < d4.re ∧ d4.re < -2007.98 ∧ d4.im = -7.998) ∧
    (-2002.22 < d5.re ∧ d5.re < -2002.18 ∧ -2.22 < d5.im ∧ d5.im < -2.18) ∧
    (-2002.32 < d6.re ∧ d6.re < -2002.28 ∧ d6.im = -2.002) ∧
    (-2002.32 < u1.re ∧ u1.re < -2002.28 ∧ u1.im = 2.002) ∧
    (-2002.22 < u2.re ∧ u2.re < -2002.18 ∧ 2.18 < u2.im ∧ u2.im < 2.22) ∧
    (-2008.02 < u3.re ∧ u3.re < -2007.98 ∧ u3.im = 7.998) := by
  have hp := admissible_root W
  have hbox : ∀ (P : VPort.Prototype7) (k : Fin 7),
      |((rootApexQ + VPort.tunedVert P (tagRotQ W 1) 1 k).toComplex).re -
        (-2000 + ((P.verts k).1 : ℝ) / 10)| < 1 / 50 ∧
      |((rootApexQ + VPort.tunedVert P (tagRotQ W 1) 1 k).toComplex).im -
        (((P.verts k).2 : ℝ) / 10)| < 1 / 50 := by
    intro P k
    have hd := tunedVert_g1_dist_lt P hp k
    have hre := lt_of_le_of_lt (Complex.abs_re_le_norm _) hd
    have him := lt_of_le_of_lt (Complex.abs_im_le_norm _) hd
    rw [GaussianRat.toComplex_add]
    simp only [Complex.add_re, Complex.add_im, rootApexQ, GaussianRat.toComplex, Complex.sub_re,
      Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, VPort.intPairToComplex] at hre him ⊢
    constructor
    · have h1 : (-2000 : ℝ) + ((VPort.tunedVert P (tagRotQ W 1) 1 k).re : ℝ) -
          (-2000 + ((P.verts k).1 : ℝ) / 10) =
          ((VPort.tunedVert P (tagRotQ W 1) 1 k).re : ℝ) - (1 / 10) * ((P.verts k).1 : ℝ) := by ring
      push_cast at hre ⊢
      rwa [h1]
    · have h2 : (0 : ℝ) + ((VPort.tunedVert P (tagRotQ W 1) 1 k).im : ℝ) -
          ((P.verts k).2 : ℝ) / 10 =
          ((VPort.tunedVert P (tagRotQ W 1) 1 k).im : ℝ) - (1 / 10) * ((P.verts k).2 : ℝ) := by ring
      push_cast at him ⊢
      rwa [h2]
  have h_d4_y : (rootOutDnVertQ W ⟨4, by omega⟩).toComplex.im = -7.998 := by
    have h := dot_tunedVert_g1_prev VPort.protoOutLower hp ⟨4, by omega⟩ (by decide)
    have hsup : VPort.protoOutLower.supports (VPort.prev7 ⟨4, by omega⟩) = ⟨(0, -1), 80⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutLower (VPort.prev7 ⟨4, by omega⟩) = 80 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h
    unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add] at h
    rw [rootOutDnVertQ, GaussianRat.toComplex_add]
    simp only [Complex.add_im, rootApexQ, GaussianRat.toComplex, Rat.cast_zero, zero_add]
    change (VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).toComplex.im = -7.998
    linarith [show ((80 - 1 / 50 : ℚ) : ℝ) / 10 = 7.998 by norm_num]
  have h_d6_y : (rootOutDnVertQ W ⟨6, by omega⟩).toComplex.im = -2.002 := by
    have h := dot_tunedVert_g1_curr VPort.protoOutLower hp ⟨6, by omega⟩ (by decide)
    have hsup : VPort.protoOutLower.supports ⟨6, by omega⟩ = ⟨(0, 1), -20⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutLower ⟨6, by omega⟩ = -20 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h
    unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add] at h
    rw [rootOutDnVertQ, GaussianRat.toComplex_add]
    simp only [Complex.add_im, rootApexQ, GaussianRat.toComplex, Rat.cast_zero, zero_add]
    change (VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨6, by omega⟩).toComplex.im = -2.002
    linarith [show ((-20 - 1 / 50 : ℚ) : ℝ) / 10 = -2.002 by norm_num]
  have h_u1_y : (rootOutUpVertQ W ⟨1, by omega⟩).toComplex.im = 2.002 := by
    have h := dot_tunedVert_g1_prev VPort.protoOutUpper hp ⟨1, by omega⟩ (by decide)
    have hsup : VPort.protoOutUpper.supports (VPort.prev7 ⟨1, by omega⟩) = ⟨(0, -1), -20⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutUpper (VPort.prev7 ⟨1, by omega⟩) = -20 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h
    unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add] at h
    rw [rootOutUpVertQ, GaussianRat.toComplex_add]
    simp only [Complex.add_im, rootApexQ, GaussianRat.toComplex, Rat.cast_zero, zero_add]
    change (VPort.tunedVert VPort.protoOutUpper (tagRotQ W 1) 1 ⟨1, by omega⟩).toComplex.im = 2.002
    linarith [show ((-20 - 1 / 50 : ℚ) : ℝ) / 10 = -2.002 by norm_num]
  have h_u3_y : (rootOutUpVertQ W ⟨3, by omega⟩).toComplex.im = 7.998 := by
    have h := dot_tunedVert_g1_curr VPort.protoOutUpper hp ⟨3, by omega⟩ (by decide)
    have hsup : VPort.protoOutUpper.supports ⟨3, by omega⟩ = ⟨(0, 1), 80⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutUpper ⟨3, by omega⟩ = 80 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h
    unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add] at h
    rw [rootOutUpVertQ, GaussianRat.toComplex_add]
    simp only [Complex.add_im, rootApexQ, GaussianRat.toComplex, Rat.cast_zero, zero_add]
    change (VPort.tunedVert VPort.protoOutUpper (tagRotQ W 1) 1 ⟨3, by omega⟩).toComplex.im = 7.998
    linarith [show ((80 - 1 / 50 : ℚ) : ℝ) / 10 = 7.998 by norm_num]
  have bd4 := hbox VPort.protoOutLower ⟨4, by omega⟩
  have bd5 := hbox VPort.protoOutLower ⟨5, by omega⟩
  have bd6 := hbox VPort.protoOutLower ⟨6, by omega⟩
  have bu1 := hbox VPort.protoOutUpper ⟨1, by omega⟩
  have bu2 := hbox VPort.protoOutUpper ⟨2, by omega⟩
  have bu3 := hbox VPort.protoOutUpper ⟨3, by omega⟩
  have vd4 : VPort.protoOutLower.verts ⟨4, by omega⟩ = (-80, -80) := by decide
  have vd5 : VPort.protoOutLower.verts ⟨5, by omega⟩ = (-22, -22) := by decide
  have vd6 : VPort.protoOutLower.verts ⟨6, by omega⟩ = (-23, -20) := by decide
  have vu1 : VPort.protoOutUpper.verts ⟨1, by omega⟩ = (-23, 20) := by decide
  have vu2 : VPort.protoOutUpper.verts ⟨2, by omega⟩ = (-22, 22) := by decide
  have vu3 : VPort.protoOutUpper.verts ⟨3, by omega⟩ = (-80, 80) := by decide
  rw [vd4] at bd4; rw [vd5] at bd5; rw [vd6] at bd6
  rw [vu1] at bu1; rw [vu2] at bu2; rw [vu3] at bu3
  simp only [Int.cast_neg, Int.cast_ofNat, abs_lt] at bd4 bd5 bd6 bu1 bu2 bu3
  dsimp only [rootOutDnVertQ, rootOutUpVertQ] at h_d4_y h_d6_y h_u1_y h_u3_y ⊢
  refine ⟨⟨by linarith, by linarith, h_d4_y⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, h_d6_y⟩,
          ⟨by linarith, by linarith, h_u1_y⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, h_u3_y⟩⟩

/-- Bounding box of all 22 chamber/root vertices: `[-3210, 3210] × [-21, P * H + 21]`. -/
lemma frameChamberVerts_box (W : PairedReturnWord) (k : Fin 22) :
    -3210 ≤ ((frameChamberVertsQ W k).toComplex).re ∧
    ((frameChamberVertsQ W k).toComplex).re ≤ 3210 ∧
    -21 ≤ ((frameChamberVertsQ W k).toComplex).im ∧
    ((frameChamberVertsQ W k).toComplex).im ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by
    have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  set Htop : ℝ := ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21
  have hHtop_ge : (32021 : ℝ) ≤ Htop := by dsimp [Htop]; nlinarith
  have hHtop_cast : ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = Htop := by
    dsimp [Htop]; push_cast; ring
  have ⟨hd4, hd5, hd6, hu1, hu2, hu3⟩ := rootOut_coords W
  have hgoal : ∀ (x y : ℝ), -3210 ≤ x → x ≤ 3210 → -21 ≤ y → y ≤ 32021 →
      -3210 ≤ x ∧ x ≤ 3210 ∧ -21 ≤ y ∧ y ≤ Htop :=
    fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, le_trans h4 hHtop_ge⟩
  suffices hall : ∀ g ∈ frameChamberList W,
      -3210 ≤ g.toComplex.re ∧ g.toComplex.re ≤ 3210 ∧
      -21 ≤ g.toComplex.im ∧ g.toComplex.im ≤ Htop by
    exact hall _ (List.getElem_mem _)
  intro g hg
  simp only [frameChamberList, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hgoal <;> simp only [GaussianRat.toComplex, wSlitHalfQ] <;> norm_num
  · simp only [GaussianRat.toComplex]; rw [hHtop_cast]; refine ⟨by norm_num, by norm_num, by linarith, le_rfl⟩
  · simp only [GaussianRat.toComplex]; rw [hHtop_cast]; refine ⟨by norm_num, by norm_num, by linarith, le_rfl⟩
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> linarith [hd4.1, hd4.2.1, hd4.2.2]
  · apply hgoal <;> linarith [hd5.1, hd5.2.1, hd5.2.2.1, hd5.2.2.2]
  · apply hgoal <;> linarith [hd6.1, hd6.2.1, hd6.2.2]
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> linarith [hu1.1, hu1.2.1, hu1.2.2]
  · apply hgoal <;> linarith [hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2]
  · apply hgoal <;> linarith [hu3.1, hu3.2.1, hu3.2.2]
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex] <;> norm_num
  · apply hgoal <;> simp only [GaussianRat.toComplex, wSlitHalfQ] <;> norm_num

/-- Every chamber/root vertex of `framePoly W` lies strictly inside `ball (0, -20.5) (2 * P * H)`,
which is strictly inside the inner gear radius `R - d_tooth`. -/
lemma frameChamberVerts_norm_lt (W : PairedReturnWord) (k : Fin 22) :
    ‖c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex‖ <
      (gearRadiusNat W : ℝ) - d_tooth := by
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by
    have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  have hR_eq : (gearRadiusNat W : ℝ) = 16 * ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) := by
    unfold gearRadiusNat; push_cast; ring
  have ⟨hx1, hx2, hy1, hy2⟩ := frameChamberVerts_box W k
  have hx : |(c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex) 0| ≤ 3210 := by
    change |((frameChamberVertsQ W k).toComplex).re - (gearCenterQ.toComplex).re| ≤ 3210
    simp only [gearCenterQ, GaussianRat.toComplex, Rat.cast_zero, sub_zero, abs_le]
    exact ⟨hx1, hx2⟩
  have hy : |(c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex) 1| ≤
      ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 42 := by
    change |((frameChamberVertsQ W k).toComplex).im - (gearCenterQ.toComplex).im| ≤ _
    have hgc : (gearCenterQ.toComplex).im = -41 / 2 := by simp [gearCenterQ, GaussianRat.toComplex]
    rw [hgc, abs_le]
    constructor <;> nlinarith
  have hnorm_le : ‖c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex‖ ≤
      |(c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex) 0| +
      |(c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex) 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have h0 := abs_nonneg ((c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex) 0)
    have h1 := abs_nonneg ((c2p (frameChamberVertsQ W k).toComplex - c2p gearCenterQ.toComplex) 1)
    calc Real.sqrt (_ ^ 2 + _ ^ 2) ≤ Real.sqrt ((_ + _) ^ 2) := by
          apply Real.sqrt_le_sqrt; nlinarith
      _ = _ := Real.sqrt_sq (by linarith)
  unfold d_tooth
  nlinarith

/-- Helper: `c2p (frameVertQ W i).toComplex` in gear-centered coordinates for `i.val ≤ 4 * K`. -/
lemma frameVert_gear_eq (W : PairedReturnWord) (i : ZMod (framePolyM W + 3))
    (hi : i.val ≤ 4 * gearQuarterCount (gearRadiusNat W)) :
    c2p (frameVertQ W i).toComplex - c2p gearCenterQ.toComplex =
      gearArcPt (gearRadiusNat W) i.val := by
  unfold frameVertQ gearArcPt
  by_cases h0 : i.val = 0
  · rw [if_pos h0, if_pos h0, slitGearBotChQ, GaussianRat.toComplex_add, c2p_add,
        add_sub_cancel_right]
  · rw [if_neg h0, if_neg h0]
    by_cases hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W)
    · rw [if_pos hlt, if_pos hlt, gearVertChQ, GaussianRat.toComplex_add, c2p_add,
          add_sub_cancel_right, c2p_gearVertQ]
    · have heq : i.val = 4 * gearQuarterCount (gearRadiusNat W) := by omega
      rw [if_neg hlt, if_neg hlt, if_pos heq, slitGearTopChQ, GaussianRat.toComplex_add,
          c2p_add, add_sub_cancel_right]

/-- Non-collinearity (`det ≠ 0`) at every interior gear arc vertex `1 ≤ idx ≤ 4 * K - 1`. -/
lemma gearArcPt_corner {R : ℕ} (hR : 1 ≤ R) {idx : ℕ}
    (h1 : 1 ≤ idx) (h2 : idx < 4 * gearQuarterCount R) :
    Plane.det (gearArcPt R (idx - 1) - gearArcPt R idx)
              (gearArcPt R (idx + 1) - gearArcPt R idx) ≠ 0 := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hdt_pos : 0 < d_tooth := by unfold d_tooth; norm_num
  have hRdt_pos : 0 < (R : ℝ) - d_tooth := by unfold d_tooth; linarith
  -- At `u = gearArcPt R idx = gearVert R j`, we have `cross u a < 0 < cross u b`
  -- where `a = gearArcPt R (idx - 1) - u`, `b = gearArcPt R (idx + 1) - u`.
  -- And `dot u a` and `dot u b` have the SAME strict sign (both `> 0` if `j` is odd/valley,
  -- both `< 0` if `j` is even/tip)!
  set j := (2 * K + idx) % (4 * K)
  have hu : gearArcPt R idx = gearVert R j := by
    unfold gearArcPt; rw [if_neg (by omega), if_pos h2]
  have hu_norm : ‖gearArcPt R idx‖ = gearRadius R j := by
    rw [hu, gearVert, norm_smul, Real.norm_eq_abs, norm_gearDir, mul_one, abs_of_pos]
    unfold gearRadius; split_ifs <;> linarith
  have hu_pos : 0 < (p2c (gearArcPt R idx)).re ^ 2 + (p2c (gearArcPt R idx)).im ^ 2 := by
    have hsq : (p2c (gearArcPt R idx)).re ^ 2 + (p2c (gearArcPt R idx)).im ^ 2 = ‖gearArcPt R idx‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two, p2c]
    rw [hsq, hu_norm]; unfold gearRadius; split_ifs <;> positivity
  have hcr_prev : 0 < VPort.cross (p2c (gearArcPt R (idx - 1))) (p2c (gearArcPt R idx)) := by
    have h := (gearArcPt_edge_props hR (i := idx - 1) (by omega)).1
    rwa [show idx - 1 + 1 = idx by omega] at h
  have hcr_next : 0 < VPort.cross (p2c (gearArcPt R idx)) (p2c (gearArcPt R (idx + 1))) :=
    (gearArcPt_edge_props hR h2).1
  set u := p2c (gearArcPt R idx)
  set a := p2c (gearArcPt R (idx - 1) - gearArcPt R idx)
  set b := p2c (gearArcPt R (idx + 1) - gearArcPt R idx)
  have hcr_ua : VPort.cross u a < 0 := by
    have : VPort.cross u a = -VPort.cross (p2c (gearArcPt R (idx - 1))) u := by
      simp [u, a, VPort.cross]; ring
    linarith
  have hcr_ub : 0 < VPort.cross u b := by
    have : VPort.cross u b = VPort.cross u (p2c (gearArcPt R (idx + 1))) := by
      simp [u, b, VPort.cross]; ring
    linarith
  have hdet_eq : Plane.det (gearArcPt R (idx - 1) - gearArcPt R idx)
      (gearArcPt R (idx + 1) - gearArcPt R idx) = VPort.cross a b := by
    rw [← det_c2p, c2p_p2c, c2p_p2c]
  rw [hdet_eq]
  have hid := norm_sq_mul_cross_eq u a b
  -- Show `dot u a` and `dot u b` have the same strict sign!
  have hdot_same_sign : (0 < VPort.dot u a ∧ 0 < VPort.dot u b) ∨
      (VPort.dot u a < 0 ∧ VPort.dot u b < 0) := by
    have hdot_eq_inner : ∀ w : Plane, VPort.dot u (p2c w) = inner ℝ (gearArcPt R idx) w := fun w => by
      rw [← inner_c2p, c2p_p2c, c2p_p2c]
    rw [hdot_eq_inner, hdot_eq_inner]
    -- Helper: for any `x` on the segment `(gearVert R j, gearVert R j')` (`x = gearVert R j + s • (gearVert R j' - gearVert R j)`, `s > 0`),
    -- `inner u (x - u)` has the same sign as `inner u (gearVert R j' - u)`.
    have hj_prev : ∃ s : ℝ, 0 < s ∧
        gearArcPt R (idx - 1) - gearArcPt R idx = s • (gearVert R ((j + 4 * K - 1) % (4 * K)) - gearVert R j) := by
      by_cases h1eq : idx = 1
      · subst h1eq
        obtain ⟨t, ht0, ht1, hbot⟩ := slitGearBotQ_eq_combo hR
        have hj1 : j = 2 * K + 1 := by
          dsimp [j]; exact Nat.mod_eq_of_lt (by omega)
        have hjp : (j + 4 * K - 1) % (4 * K) = 2 * K := by
          rw [hj1]; have : 2 * K + 1 + 4 * K - 1 = 2 * K + 4 * K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨1 - t, by linarith, ?_⟩
        have hp0 : gearArcPt R 0 = c2p (slitGearBotQ R).toComplex := by simp [gearArcPt]
        rw [show 1 - 1 = 0 by rfl, hp0, hu, hbot, hjp, hj1]
        module
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul, hu]
        have hp : gearArcPt R (idx - 1) = gearVert R ((j + 4 * K - 1) % (4 * K)) := by
          unfold gearArcPt; rw [if_neg (by omega), if_pos (by omega)]
          have hmod : (2 * K + (idx - 1)) % (4 * K) = (j + 4 * K - 1) % (4 * K) := by
            dsimp [j]
            have h1' : 2 * K + idx = (2 * K + (idx - 1)) + 1 := by omega
            have hlt1 : (2 * K + (idx - 1)) % (4 * K) < 4 * K := Nat.mod_lt _ (by omega)
            by_cases hm : (2 * K + (idx - 1)) % (4 * K) + 1 < 4 * K
            · have hj_eq : (2 * K + idx) % (4 * K) = (2 * K + (idx - 1)) % (4 * K) + 1 := by
                rw [h1', Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 4 * K), Nat.mod_eq_of_lt hm]
              rw [hj_eq]
              have : (2 * K + (idx - 1)) % (4 * K) + 1 + 4 * K - 1 = (2 * K + (idx - 1)) % (4 * K) + 4 * K := by omega
              rw [this, Nat.add_mod_right, Nat.mod_mod]
            · have hm_eq : (2 * K + (idx - 1)) % (4 * K) = 4 * K - 1 := by omega
              have hj_eq : (2 * K + idx) % (4 * K) = 0 := by
                rw [h1', Nat.add_mod, hm_eq, Nat.mod_eq_of_lt (by omega : 1 < 4 * K),
                    show 4 * K - 1 + 1 = 4 * K by omega, Nat.mod_self]
              rw [hj_eq, hm_eq, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
        rw [hp]
    have hj_next : ∃ s : ℝ, 0 < s ∧
        gearArcPt R (idx + 1) - gearArcPt R idx = s • (gearVert R (j + 1) - gearVert R j) := by
      by_cases hlast : idx = 4 * K - 1
      · subst hlast
        obtain ⟨t, ht0, ht1, htop⟩ := slitGearTopQ_eq_combo hR
        have hj1 : j = 2 * K - 1 := by
          dsimp [j]
          have : 2 * K + (4 * K - 1) = (2 * K - 1) + 4 * K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨1 - t, by linarith, ?_⟩
        have hp1 : gearArcPt R (4 * K - 1 + 1) = c2p (slitGearTopQ R).toComplex := by
          rw [show 4 * K - 1 + 1 = 4 * K by omega]; unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega)]
        rw [hp1, hu, htop, hj1, show 2 * K - 1 + 1 = 2 * K by omega]
        module
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul, hu]
        have hp : gearArcPt R (idx + 1) = gearVert R (j + 1) := by
          unfold gearArcPt; rw [if_neg (by omega), if_pos (by omega)]
          have hmod : (2 * K + (idx + 1)) % (4 * K) = (j + 1) % (4 * K) := by
            dsimp [j]; rw [← Nat.add_assoc, Nat.mod_add_mod]
          rw [hmod, gearVert_mod_4K]
        rw [hp]
    obtain ⟨s₁, hs₁, hprev_eq⟩ := hj_prev
    obtain ⟨s₂, hs₂, hnext_eq⟩ := hj_next
    rw [hprev_eq, hnext_eq, hu, real_inner_smul_right, real_inner_smul_right]
    rcases Nat.even_or_odd j with hev | hodd
    · -- Tip vertex (`j` even): `‖gearVert R j‖ = R`, neighbors have norm `R - d_tooth < R`
      right
      have htip_neg : ∀ v : Plane, ‖v‖ < ‖gearVert R j‖ →
          inner ℝ (gearVert R j) (v - gearVert R j) < 0 := by
        intro v hv
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have hcs := real_inner_le_norm (gearVert R j) v
        have hpos : 0 < ‖gearVert R j‖ := by rw [← hu, hu_norm]; unfold gearRadius; rw [if_pos hev]; linarith
        nlinarith
      have hnorm_j : ‖gearVert R j‖ = (R : ℝ) := by
        rw [← hu, hu_norm]; unfold gearRadius; rw [if_pos hev]
      have hnorm_odd : ∀ m : ℕ, Odd m → ‖gearVert R m‖ < ‖gearVert R j‖ := by
        intro m hm
        rw [hnorm_j, gearVert, norm_smul, Real.norm_eq_abs, norm_gearDir, mul_one,
            gearRadius, if_neg (Nat.not_even_iff_odd.2 hm), abs_of_pos hRdt_pos]
        linarith
      have hodd_next : Odd (j + 1) := hev.add_one
      have hodd_prev : Odd ((j + 4 * K - 1) % (4 * K)) := by
        rw [Nat.odd_iff]
        have h4K : 4 * K = 2 * (2 * K) := by ring
        rw [h4K, Nat.mod_mul_right_mod]
        have hj2 : j % 2 = 0 := Nat.even_iff.mp hev
        omega
      exact ⟨mul_neg_of_pos_of_neg hs₁ (htip_neg _ (hnorm_odd _ hodd_prev)),
             mul_neg_of_pos_of_neg hs₂ (htip_neg _ (hnorm_odd _ hodd_next))⟩
    · -- Valley vertex (`j` odd): use `gear_val_tip_inner_pos`!
      left
      have hjp_eq : gearVert R ((j + 4 * K - 1) % (4 * K)) = gearVert R (j - 1) := by
        have hj_pos : 1 ≤ j := by obtain ⟨k, hk⟩ := hodd; omega
        have hmod : (j + 4 * K - 1) % (4 * K) = (j - 1) % (4 * K) := by
          have : j + 4 * K - 1 = (j - 1) + 4 * K := by omega
          rw [this, Nat.add_mod_right]
        rw [hmod, gearVert_mod_4K]
      rw [hjp_eq]
      have hj_pos : 1 ≤ j := by obtain ⟨k, hk⟩ := hodd; omega
      exact ⟨mul_pos hs₁ (gear_val_tip_inner_pos hR hodd (Or.inr (by omega))),
             mul_pos hs₂ (gear_val_tip_inner_pos hR hodd (Or.inl rfl))⟩
  intro hzero
  rw [hzero, mul_zero] at hid
  rcases hdot_same_sign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

/-- Integer bounding box `(xlo, xhi, ylo, yhi)` scaled by `10^10` for each of the 21 chamber/root
edges (with `yhi = 100000 * 10^10` as a sentinel for `H_top` on edges `0, 1, 2`). Using `ℤ` lets
`decide` verify all `21 × 21` non-adjacent separations instantaneously. -/
def chamberEdgeBoxZ : Fin 21 → ℤ × ℤ × ℤ × ℤ :=
  let S : ℤ := 10 ^ 10
  fun e => match e.1 with
  | 0  => (-3210 * S, -3210 * S, -205 * (S / 10) + 5, 100000 * S)
  | 1  => (-3210 * S, 3210 * S, 32021 * S, 100000 * S)
  | 2  => (3210 * S, 3210 * S, -21 * S, 100000 * S)
  | 3  => (-201202 * (S / 100), 3210 * S, -21 * S, -21 * S)
  | 4  => (-201202 * (S / 100), -201202 * (S / 100), -21 * S, -7998 * (S / 1000))
  | 5  => (-201202 * (S / 100), -200798 * (S / 100), -7998 * (S / 1000), -7998 * (S / 1000))
  | 6  => (-200802 * (S / 100), -200218 * (S / 100), -7998 * (S / 1000), -218 * (S / 100))
  | 7  => (-200232 * (S / 100), -200218 * (S / 100), -222 * (S / 100), -2002 * (S / 1000))
  | 8  => (-201202 * (S / 100), -200228 * (S / 100), -2002 * (S / 1000), -2002 * (S / 1000))
  | 9  => (-201202 * (S / 100), -201202 * (S / 100), -2002 * (S / 1000), 2002 * (S / 1000))
  | 10 => (-201202 * (S / 100), -200228 * (S / 100), 2002 * (S / 1000), 2002 * (S / 1000))
  | 11 => (-200232 * (S / 100), -200218 * (S / 100), 2002 * (S / 1000), 222 * (S / 100))
  | 12 => (-200802 * (S / 100), -200218 * (S / 100), 218 * (S / 100), 7998 * (S / 1000))
  | 13 => (-201202 * (S / 100), -200798 * (S / 100), 7998 * (S / 1000), 7998 * (S / 1000))
  | 14 => (-201202 * (S / 100), -201202 * (S / 100), 7998 * (S / 1000), 17978 * (S / 1000))
  | 15 => (-2012022 * (S / 1000), -201202 * (S / 100), 17978 * (S / 1000), 1798 * (S / 100))
  | 16 => (-2029978 * (S / 1000), -2012022 * (S / 1000), 1798 * (S / 100), 1798 * (S / 100))
  | 17 => (-202998 * (S / 100), -2029978 * (S / 1000), 17978 * (S / 1000), 1798 * (S / 100))
  | 18 => (-202998 * (S / 100), -202998 * (S / 100), -21 * S, 17978 * (S / 1000))
  | 19 => (-3210 * S, -202998 * (S / 100), -21 * S, -21 * S)
  | _  => (-3210 * S, -3210 * S, -21 * S, -205 * (S / 10) - 5)

/-- Decidable strict box separation for all non-adjacent pairs of the 21 chamber/root edges. -/
lemma chamberEdgeBoxZ_sep :
    ∀ a b : Fin 21, a.1 + 1 < b.1 →
      let (ax1, ax2, ay1, ay2) := chamberEdgeBoxZ a
      let (bx1, bx2, by1, by2) := chamberEdgeBoxZ b
      ax2 < bx1 ∨ bx2 < ax1 ∨ ay2 < by1 ∨ by2 < ay1 := by
  decide

lemma chamberEdgeBoxZ_ylo_le : ∀ e : Fin 21, (chamberEdgeBoxZ e).2.2.1 ≤ 32021 * 10 ^ 10 := by
  decide

set_option maxHeartbeats 800000 in
/-- Containment of each chamber/root edge in its `chamberEdgeBoxZ` (scaled by `10⁻¹⁰`). -/
lemma chamberEdge_in_box (W : PairedReturnWord) (e : Fin 21) :
    let (x1, x2, y1, y2) := chamberEdgeBoxZ e
    let p := c2p (frameChamberVertsQ W ⟨e.1, by omega⟩).toComplex
    let q := c2p (frameChamberVertsQ W ⟨e.1 + 1, by omega⟩).toComplex
    (x1 : ℝ) ≤ (10 ^ 10 : ℝ) * p 0 ∧ (10 ^ 10 : ℝ) * p 0 ≤ (x2 : ℝ) ∧
    (x1 : ℝ) ≤ (10 ^ 10 : ℝ) * q 0 ∧ (10 ^ 10 : ℝ) * q 0 ≤ (x2 : ℝ) ∧
    (y1 : ℝ) ≤ (10 ^ 10 : ℝ) * p 1 ∧ (y1 : ℝ) ≤ (10 ^ 10 : ℝ) * q 1 ∧
    (y2 < 100000 * 10 ^ 10 → (10 ^ 10 : ℝ) * p 1 ≤ (y2 : ℝ) ∧ (10 ^ 10 : ℝ) * q 1 ≤ (y2 : ℝ)) := by
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by
    have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  set Htop : ℝ := ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21
  have hHtop_ge : (32021 : ℝ) ≤ Htop := by dsimp [Htop]; nlinarith
  have hHtop_cast : ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = Htop := by
    dsimp [Htop]; push_cast; ring
  have hrc := rootOut_coords W
  have hd4 : -2008.02 < (rootOutDnVertQ W 4).toComplex.re ∧ (rootOutDnVertQ W 4).toComplex.re < -2007.98 ∧ (rootOutDnVertQ W 4).toComplex.im = -7.998 := hrc.1
  have hd5 : -2002.22 < (rootOutDnVertQ W 5).toComplex.re ∧ (rootOutDnVertQ W 5).toComplex.re < -2002.18 ∧ -2.22 < (rootOutDnVertQ W 5).toComplex.im ∧ (rootOutDnVertQ W 5).toComplex.im < -2.18 := hrc.2.1
  have hd6 : -2002.32 < (rootOutDnVertQ W 6).toComplex.re ∧ (rootOutDnVertQ W 6).toComplex.re < -2002.28 ∧ (rootOutDnVertQ W 6).toComplex.im = -2.002 := hrc.2.2.1
  have hu1 : -2002.32 < (rootOutUpVertQ W 1).toComplex.re ∧ (rootOutUpVertQ W 1).toComplex.re < -2002.28 ∧ (rootOutUpVertQ W 1).toComplex.im = 2.002 := hrc.2.2.2.1
  have hu2 : -2002.22 < (rootOutUpVertQ W 2).toComplex.re ∧ (rootOutUpVertQ W 2).toComplex.re < -2002.18 ∧ 2.18 < (rootOutUpVertQ W 2).toComplex.im ∧ (rootOutUpVertQ W 2).toComplex.im < 2.22 := hrc.2.2.2.2.1
  have hu3 : -2008.02 < (rootOutUpVertQ W 3).toComplex.re ∧ (rootOutUpVertQ W 3).toComplex.re < -2007.98 ∧ (rootOutUpVertQ W 3).toComplex.im = 7.998 := hrc.2.2.2.2.2
  have hcast : ∀ (z : ℤ) (r : ℝ), ((z : ℝ) / 10 ^ 10 ≤ r) → (z : ℝ) ≤ (10 ^ 10 : ℝ) * r := fun z r h => by
    have hp : (0 : ℝ) < 10 ^ 10 := by positivity
    exact (div_le_iff₀' hp).mp h
  have hcast' : ∀ (z : ℤ) (r : ℝ), (r ≤ (z : ℝ) / 10 ^ 10) → (10 ^ 10 : ℝ) * r ≤ (z : ℝ) := fun z r h => by
    have hp : (0 : ℝ) < 10 ^ 10 := by positivity
    exact (le_div_iff₀' hp).mp h
  rcases e with ⟨e, he⟩
  interval_cases e
  · have h0 : frameChamberVertsQ W ⟨0, by omega⟩ = ⟨-3210, -41 / 2 + wSlitHalfQ⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨1, by omega⟩ = ⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex, wSlitHalfQ, hHtop_cast]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hcast _ _ (by norm_num; linarith), fun h => by norm_num at h⟩
  · have h0 : frameChamberVertsQ W ⟨1, by omega⟩ = ⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨2, by omega⟩ = ⟨3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex, hHtop_cast]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      hcast _ _ (by norm_num; linarith), hcast _ _ (by norm_num; linarith), fun h => by norm_num at h⟩
  · have h0 : frameChamberVertsQ W ⟨2, by omega⟩ = ⟨3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨3, by omega⟩ = ⟨3210, -21⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex, hHtop_cast]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      hcast _ _ (by norm_num; linarith), by norm_num, fun h => by norm_num at h⟩
  · have h0 : frameChamberVertsQ W ⟨3, by omega⟩ = ⟨3210, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨4, by omega⟩ = ⟨-201202 / 100, -21⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨4, by omega⟩ = ⟨-201202 / 100, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨5, by omega⟩ = ⟨-201202 / 100, -7998 / 1000⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨5, by omega⟩ = ⟨-201202 / 100, -7998 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨6, by omega⟩ = rootOutDnVertQ W 4 := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨by norm_num [GaussianRat.toComplex], by norm_num [GaussianRat.toComplex],
      hcast _ _ (by norm_num; linarith [hd4.1]), hcast' _ _ (by norm_num; linarith [hd4.2.1]),
      by norm_num [GaussianRat.toComplex], hcast _ _ (by norm_num; linarith [hd4.2.2]),
      fun _ => ⟨by norm_num [GaussianRat.toComplex], hcast' _ _ (by norm_num; linarith [hd4.2.2])⟩⟩
  · have h0 : frameChamberVertsQ W ⟨6, by omega⟩ = rootOutDnVertQ W 4 := rfl
    have h1 : frameChamberVertsQ W ⟨7, by omega⟩ = rootOutDnVertQ W 5 := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨hcast _ _ (by norm_num; linarith [hd4.1]), hcast' _ _ (by norm_num; linarith [hd4.2.1]),
      hcast _ _ (by norm_num; linarith [hd5.1]), hcast' _ _ (by norm_num; linarith [hd5.2.1]),
      hcast _ _ (by norm_num; linarith [hd4.2.2]), hcast _ _ (by norm_num; linarith [hd5.2.2.1]),
      fun _ => ⟨hcast' _ _ (by norm_num; linarith [hd4.2.2]), hcast' _ _ (by norm_num; linarith [hd5.2.2.2])⟩⟩
  · have h0 : frameChamberVertsQ W ⟨7, by omega⟩ = rootOutDnVertQ W 5 := rfl
    have h1 : frameChamberVertsQ W ⟨8, by omega⟩ = rootOutDnVertQ W 6 := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨hcast _ _ (by norm_num; linarith [hd5.1]), hcast' _ _ (by norm_num; linarith [hd5.2.1]),
      hcast _ _ (by norm_num; linarith [hd6.1]), hcast' _ _ (by norm_num; linarith [hd6.2.1]),
      hcast _ _ (by norm_num; linarith [hd5.2.2.1]), hcast _ _ (by norm_num; linarith [hd6.2.2]),
      fun _ => ⟨hcast' _ _ (by norm_num; linarith [hd5.2.2.2]), hcast' _ _ (by norm_num; linarith [hd6.2.2])⟩⟩
  · have h0 : frameChamberVertsQ W ⟨8, by omega⟩ = rootOutDnVertQ W 6 := rfl
    have h1 : frameChamberVertsQ W ⟨9, by omega⟩ = ⟨-201202 / 100, -2002 / 1000⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨hcast _ _ (by norm_num; linarith [hd6.1]), hcast' _ _ (by norm_num; linarith [hd6.2.1]),
      by norm_num [GaussianRat.toComplex], by norm_num [GaussianRat.toComplex],
      hcast _ _ (by norm_num; linarith [hd6.2.2]), by norm_num [GaussianRat.toComplex],
      fun _ => ⟨hcast' _ _ (by norm_num; linarith [hd6.2.2]), by norm_num [GaussianRat.toComplex]⟩⟩
  · have h0 : frameChamberVertsQ W ⟨9, by omega⟩ = ⟨-201202 / 100, -2002 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨10, by omega⟩ = ⟨-201202 / 100, 2002 / 1000⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨10, by omega⟩ = ⟨-201202 / 100, 2002 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨11, by omega⟩ = rootOutUpVertQ W 1 := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨by norm_num [GaussianRat.toComplex], by norm_num [GaussianRat.toComplex],
      hcast _ _ (by norm_num; linarith [hu1.1]), hcast' _ _ (by norm_num; linarith [hu1.2.1]),
      by norm_num [GaussianRat.toComplex], hcast _ _ (by norm_num; linarith [hu1.2.2]),
      fun _ => ⟨by norm_num [GaussianRat.toComplex], hcast' _ _ (by norm_num; linarith [hu1.2.2])⟩⟩
  · have h0 : frameChamberVertsQ W ⟨11, by omega⟩ = rootOutUpVertQ W 1 := rfl
    have h1 : frameChamberVertsQ W ⟨12, by omega⟩ = rootOutUpVertQ W 2 := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨hcast _ _ (by norm_num; linarith [hu1.1]), hcast' _ _ (by norm_num; linarith [hu1.2.1]),
      hcast _ _ (by norm_num; linarith [hu2.1]), hcast' _ _ (by norm_num; linarith [hu2.2.1]),
      hcast _ _ (by norm_num; linarith [hu1.2.2]), hcast _ _ (by norm_num; linarith [hu2.2.2.1]),
      fun _ => ⟨hcast' _ _ (by norm_num; linarith [hu1.2.2]), hcast' _ _ (by norm_num; linarith [hu2.2.2.2])⟩⟩
  · have h0 : frameChamberVertsQ W ⟨12, by omega⟩ = rootOutUpVertQ W 2 := rfl
    have h1 : frameChamberVertsQ W ⟨13, by omega⟩ = rootOutUpVertQ W 3 := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨hcast _ _ (by norm_num; linarith [hu2.1]), hcast' _ _ (by norm_num; linarith [hu2.2.1]),
      hcast _ _ (by norm_num; linarith [hu3.1]), hcast' _ _ (by norm_num; linarith [hu3.2.1]),
      hcast _ _ (by norm_num; linarith [hu2.2.2.1]), hcast _ _ (by norm_num; linarith [hu3.2.2]),
      fun _ => ⟨hcast' _ _ (by norm_num; linarith [hu2.2.2.2]), hcast' _ _ (by norm_num; linarith [hu3.2.2])⟩⟩
  · have h0 : frameChamberVertsQ W ⟨13, by omega⟩ = rootOutUpVertQ W 3 := rfl
    have h1 : frameChamberVertsQ W ⟨14, by omega⟩ = ⟨-201202 / 100, 7998 / 1000⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord]
    refine ⟨hcast _ _ (by norm_num; linarith [hu3.1]), hcast' _ _ (by norm_num; linarith [hu3.2.1]),
      by norm_num [GaussianRat.toComplex], by norm_num [GaussianRat.toComplex],
      hcast _ _ (by norm_num; linarith [hu3.2.2]), by norm_num [GaussianRat.toComplex],
      fun _ => ⟨hcast' _ _ (by norm_num; linarith [hu3.2.2]), by norm_num [GaussianRat.toComplex]⟩⟩
  · have h0 : frameChamberVertsQ W ⟨14, by omega⟩ = ⟨-201202 / 100, 7998 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨15, by omega⟩ = ⟨-201202 / 100, 17978 / 1000⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨15, by omega⟩ = ⟨-201202 / 100, 17978 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨16, by omega⟩ = ⟨-2012022 / 1000, 1798 / 100⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨16, by omega⟩ = ⟨-2012022 / 1000, 1798 / 100⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨17, by omega⟩ = ⟨-2029978 / 1000, 1798 / 100⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨17, by omega⟩ = ⟨-2029978 / 1000, 1798 / 100⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨18, by omega⟩ = ⟨-202998 / 100, 17978 / 1000⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨18, by omega⟩ = ⟨-202998 / 100, 17978 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨19, by omega⟩ = ⟨-202998 / 100, -21⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨19, by omega⟩ = ⟨-202998 / 100, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨20, by omega⟩ = ⟨-3210, -21⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · have h0 : frameChamberVertsQ W ⟨20, by omega⟩ = ⟨-3210, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨21, by omega⟩ = ⟨-3210, -41 / 2 - wSlitHalfQ⟩ := rfl
    dsimp only [chamberEdgeBoxZ]; rw [h0, h1]
    simp only [c2p_zero_coord, c2p_one_coord, GaussianRat.toComplex, wSlitHalfQ]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩

/-- Any two non-adjacent chamber/root edges of `framePoly W` are disjoint. -/
lemma frameChamber_edges_disjoint (W : PairedReturnWord) {a b : Fin 21} (hab : a.1 + 1 < b.1) :
    Disjoint
      (segment ℝ (c2p (frameChamberVertsQ W ⟨a.1, by omega⟩).toComplex)
                 (c2p (frameChamberVertsQ W ⟨a.1 + 1, by omega⟩).toComplex))
      (segment ℝ (c2p (frameChamberVertsQ W ⟨b.1, by omega⟩).toComplex)
                 (c2p (frameChamberVertsQ W ⟨b.1 + 1, by omega⟩).toComplex)) := by
  have hsep := chamberEdgeBoxZ_sep a b hab
  have ha := chamberEdge_in_box W a
  have hb := chamberEdge_in_box W b
  dsimp only at hsep ha hb
  rcases hsep with hx1 | hx2 | hy1 | hy2
  · have hx1' : ((chamberEdgeBoxZ a).2.1 : ℝ) < ((chamberEdgeBoxZ b).1 : ℝ) := by exact_mod_cast hx1
    exact disjoint_segment_of_coord_lt 0 (by linarith) (by linarith) (by linarith) (by linarith)
  · have hx2' : ((chamberEdgeBoxZ b).2.1 : ℝ) < ((chamberEdgeBoxZ a).1 : ℝ) := by exact_mod_cast hx2
    exact (disjoint_segment_of_coord_lt 0 (by linarith) (by linarith) (by linarith) (by linarith)).symm
  · have hy_lt : (chamberEdgeBoxZ a).2.2.2 < 100000 * 10 ^ 10 := by
      have h1 := chamberEdgeBoxZ_ylo_le b
      exact lt_of_lt_of_le hy1 (le_trans h1 (by decide))
    have hy1' : ((chamberEdgeBoxZ a).2.2.2 : ℝ) < ((chamberEdgeBoxZ b).2.2.1 : ℝ) := by exact_mod_cast hy1
    have ha_hi := ha.2.2.2.2.2.2 hy_lt
    exact disjoint_segment_of_coord_lt 1 (by linarith) (by linarith) (by linarith) (by linarith)
  · have hy_lt : (chamberEdgeBoxZ b).2.2.2 < 100000 * 10 ^ 10 := by
      have h1 := chamberEdgeBoxZ_ylo_le a
      exact lt_of_lt_of_le hy2 (le_trans h1 (by decide))
    have hy2' : ((chamberEdgeBoxZ b).2.2.2 : ℝ) < ((chamberEdgeBoxZ a).2.2.1 : ℝ) := by exact_mod_cast hy2
    have hb_hi := hb.2.2.2.2.2.2 hy_lt
    exact (disjoint_segment_of_coord_lt 1 (by linarith) (by linarith) (by linarith) (by linarith)).symm

set_option maxHeartbeats 400000 in
/-- Non-collinearity (`det ≠ 0`) at all 20 interior corners `1 ≤ k ≤ 20` of `frameChamberVertsQ W`. -/
lemma frameChamber_corner (W : PairedReturnWord) (k : Fin 20) :
    Plane.det
      (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex -
       c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex)
      (c2p (frameChamberVertsQ W ⟨k.1 + 2, by omega⟩).toComplex -
       c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex) ≠ 0 := by
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by
    have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  set Htop : ℝ := ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21
  have hHtop_ge : (32021 : ℝ) ≤ Htop := by dsimp [Htop]; nlinarith
  have hHtop_cast : ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = Htop := by
    dsimp [Htop]; push_cast; ring
  have hrc := rootOut_coords W
  set d4 := (rootOutDnVertQ W ⟨4, by omega⟩).toComplex
  set d5 := (rootOutDnVertQ W ⟨5, by omega⟩).toComplex
  set d6 := (rootOutDnVertQ W ⟨6, by omega⟩).toComplex
  set u1 := (rootOutUpVertQ W ⟨1, by omega⟩).toComplex
  set u2 := (rootOutUpVertQ W ⟨2, by omega⟩).toComplex
  set u3 := (rootOutUpVertQ W ⟨3, by omega⟩).toComplex
  have hd4 : -2008.02 < ((rootOutDnVertQ W ⟨4, by omega⟩).re : ℝ) ∧
      ((rootOutDnVertQ W ⟨4, by omega⟩).re : ℝ) < -2007.98 ∧
      ((rootOutDnVertQ W ⟨4, by omega⟩).im : ℝ) = -7.998 := hrc.1
  have hd5 : -2002.22 < ((rootOutDnVertQ W ⟨5, by omega⟩).re : ℝ) ∧
      ((rootOutDnVertQ W ⟨5, by omega⟩).re : ℝ) < -2002.18 ∧
      -2.22 < ((rootOutDnVertQ W ⟨5, by omega⟩).im : ℝ) ∧
      ((rootOutDnVertQ W ⟨5, by omega⟩).im : ℝ) < -2.18 := hrc.2.1
  have hd6 : -2002.32 < ((rootOutDnVertQ W ⟨6, by omega⟩).re : ℝ) ∧
      ((rootOutDnVertQ W ⟨6, by omega⟩).re : ℝ) < -2002.28 ∧
      ((rootOutDnVertQ W ⟨6, by omega⟩).im : ℝ) = -2.002 := hrc.2.2.1
  have hu1 : -2002.32 < ((rootOutUpVertQ W 1).re : ℝ) ∧
      ((rootOutUpVertQ W 1).re : ℝ) < -2002.28 ∧
      ((rootOutUpVertQ W 1).im : ℝ) = 2.002 := hrc.2.2.2.1
  have hu2 : -2002.22 < ((rootOutUpVertQ W ⟨2, by omega⟩).re : ℝ) ∧
      ((rootOutUpVertQ W ⟨2, by omega⟩).re : ℝ) < -2002.18 ∧
      2.18 < ((rootOutUpVertQ W ⟨2, by omega⟩).im : ℝ) ∧
      ((rootOutUpVertQ W ⟨2, by omega⟩).im : ℝ) < 2.22 := hrc.2.2.2.2.1
  have hu3 : -2008.02 < ((rootOutUpVertQ W ⟨3, by omega⟩).re : ℝ) ∧
      ((rootOutUpVertQ W ⟨3, by omega⟩).re : ℝ) < -2007.98 ∧
      ((rootOutUpVertQ W ⟨3, by omega⟩).im : ℝ) = 7.998 := hrc.2.2.2.2.2
  have hmk_re : ∀ (a b : ℚ), (GaussianRat.mk a b).toComplex.re = (a : ℝ) := fun _ _ => rfl
  have hmk_im : ∀ (a b : ℚ), (GaussianRat.mk a b).toComplex.im = (b : ℝ) := fun _ _ => rfl
  have hdet_simp : ∀ a b c : GaussianRat,
      Plane.det (c2p a.toComplex - c2p b.toComplex) (c2p c.toComplex - c2p b.toComplex) =
        (a.toComplex.re - b.toComplex.re) * (c.toComplex.im - b.toComplex.im) -
        (a.toComplex.im - b.toComplex.im) * (c.toComplex.re - b.toComplex.re) := fun a b c => by
    simp [Plane.det, c2p]
  rw [hdet_simp]
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h0 : frameChamberVertsQ W ⟨0, by omega⟩ = ⟨-3210, -41 / 2 + wSlitHalfQ⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨1, by omega⟩ = ⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨2, by omega⟩ = ⟨3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex, wSlitHalfQ, hHtop_cast]; norm_num; linarith
  · have h0 : frameChamberVertsQ W ⟨1, by omega⟩ = ⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨2, by omega⟩ = ⟨3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨3, by omega⟩ = ⟨3210, -21⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex, hHtop_cast]; norm_num; linarith
  · have h0 : frameChamberVertsQ W ⟨2, by omega⟩ = ⟨3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨3, by omega⟩ = ⟨3210, -21⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨4, by omega⟩ = ⟨-201202 / 100, -21⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex, hHtop_cast]; norm_num; linarith
  · have h0 : frameChamberVertsQ W ⟨3, by omega⟩ = ⟨3210, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨4, by omega⟩ = ⟨-201202 / 100, -21⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨5, by omega⟩ = ⟨-201202 / 100, -7998 / 1000⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]; norm_num
  · have h0 : frameChamberVertsQ W ⟨4, by omega⟩ = ⟨-201202 / 100, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨5, by omega⟩ = ⟨-201202 / 100, -7998 / 1000⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨6, by omega⟩ = rootOutDnVertQ W ⟨4, by omega⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; linarith [hd4.1, hd4.2.2]
  · have h0 : frameChamberVertsQ W ⟨5, by omega⟩ = ⟨-201202 / 100, -7998 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨6, by omega⟩ = rootOutDnVertQ W ⟨4, by omega⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨7, by omega⟩ = rootOutDnVertQ W ⟨5, by omega⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; nlinarith [hd4.1, hd4.2.2, hd5.2.2.1]
  · have h0 : frameChamberVertsQ W ⟨6, by omega⟩ = rootOutDnVertQ W ⟨4, by omega⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨7, by omega⟩ = rootOutDnVertQ W ⟨5, by omega⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨8, by omega⟩ = rootOutDnVertQ W ⟨6, by omega⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]
    nlinarith [hd4.1, hd4.2.1, hd4.2.2, hd5.1, hd5.2.1, hd5.2.2.1, hd5.2.2.2, hd6.1, hd6.2.1, hd6.2.2]
  · have h0 : frameChamberVertsQ W ⟨7, by omega⟩ = rootOutDnVertQ W ⟨5, by omega⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨8, by omega⟩ = rootOutDnVertQ W ⟨6, by omega⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨9, by omega⟩ = ⟨-201202 / 100, -2002 / 1000⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; nlinarith [hd5.2.2.2, hd6.1, hd6.2.2]
  · have h0 : frameChamberVertsQ W ⟨8, by omega⟩ = rootOutDnVertQ W ⟨6, by omega⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨9, by omega⟩ = ⟨-201202 / 100, -2002 / 1000⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨10, by omega⟩ = ⟨-201202 / 100, 2002 / 1000⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; linarith [hd6.1, hd6.2.2]
  · have h0 : frameChamberVertsQ W ⟨9, by omega⟩ = ⟨-201202 / 100, -2002 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨10, by omega⟩ = ⟨-201202 / 100, 2002 / 1000⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨11, by omega⟩ = rootOutUpVertQ W ⟨1, by omega⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; linarith [hu1.1, hu1.2.2]
  · have h0 : frameChamberVertsQ W ⟨10, by omega⟩ = ⟨-201202 / 100, 2002 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨11, by omega⟩ = rootOutUpVertQ W ⟨1, by omega⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨12, by omega⟩ = rootOutUpVertQ W ⟨2, by omega⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; nlinarith [hu1.1, hu1.2.2, hu2.2.2.1]
  · have h0 : frameChamberVertsQ W ⟨11, by omega⟩ = rootOutUpVertQ W 1 := rfl
    have h1 : frameChamberVertsQ W ⟨12, by omega⟩ = rootOutUpVertQ W ⟨2, by omega⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨13, by omega⟩ = rootOutUpVertQ W ⟨3, by omega⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]
    nlinarith [hu1.1, hu1.2.1, hu1.2.2, hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2, hu3.1, hu3.2.1, hu3.2.2]
  · have h0 : frameChamberVertsQ W ⟨12, by omega⟩ = rootOutUpVertQ W ⟨2, by omega⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨13, by omega⟩ = rootOutUpVertQ W ⟨3, by omega⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨14, by omega⟩ = ⟨-201202 / 100, 7998 / 1000⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; nlinarith [hu2.2.2.2, hu3.1, hu3.2.2]
  · have h0 : frameChamberVertsQ W ⟨13, by omega⟩ = rootOutUpVertQ W ⟨3, by omega⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨14, by omega⟩ = ⟨-201202 / 100, 7998 / 1000⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨15, by omega⟩ = ⟨-201202 / 100, 17978 / 1000⟩ := rfl
    rw [h0, h1, h2]; simp only [hmk_re, hmk_im]; norm_num; change _ ≠ 0; linarith [hu3.1, hu3.2.2]
  · have h0 : frameChamberVertsQ W ⟨14, by omega⟩ = ⟨-201202 / 100, 7998 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨15, by omega⟩ = ⟨-201202 / 100, 17978 / 1000⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨16, by omega⟩ = ⟨-2012022 / 1000, 1798 / 100⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]; norm_num
  · have h0 : frameChamberVertsQ W ⟨15, by omega⟩ = ⟨-201202 / 100, 17978 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨16, by omega⟩ = ⟨-2012022 / 1000, 1798 / 100⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨17, by omega⟩ = ⟨-2029978 / 1000, 1798 / 100⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]; norm_num
  · have h0 : frameChamberVertsQ W ⟨16, by omega⟩ = ⟨-2012022 / 1000, 1798 / 100⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨17, by omega⟩ = ⟨-2029978 / 1000, 1798 / 100⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨18, by omega⟩ = ⟨-202998 / 100, 17978 / 1000⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]; norm_num
  · have h0 : frameChamberVertsQ W ⟨17, by omega⟩ = ⟨-2029978 / 1000, 1798 / 100⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨18, by omega⟩ = ⟨-202998 / 100, 17978 / 1000⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨19, by omega⟩ = ⟨-202998 / 100, -21⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]; norm_num
  · have h0 : frameChamberVertsQ W ⟨18, by omega⟩ = ⟨-202998 / 100, 17978 / 1000⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨19, by omega⟩ = ⟨-202998 / 100, -21⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨20, by omega⟩ = ⟨-3210, -21⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex]; norm_num
  · have h0 : frameChamberVertsQ W ⟨19, by omega⟩ = ⟨-202998 / 100, -21⟩ := rfl
    have h1 : frameChamberVertsQ W ⟨20, by omega⟩ = ⟨-3210, -21⟩ := rfl
    have h2 : frameChamberVertsQ W ⟨21, by omega⟩ = ⟨-3210, -41 / 2 - wSlitHalfQ⟩ := rfl
    rw [h0, h1, h2]; simp only [GaussianRat.toComplex, wSlitHalfQ]; norm_num

/-- All 22 chamber/root vertices of `framePoly W` are pairwise distinct. -/
lemma frameChamber_inj (W : PairedReturnWord) :
    Function.Injective (fun k : Fin 22 => c2p (frameChamberVertsQ W k).toComplex) := by
  intro a b hab
  by_contra hne
  have hlt : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  have hne_of_lt : ∀ i j : Fin 22, i.1 < j.1 →
      c2p (frameChamberVertsQ W i).toComplex ≠ c2p (frameChamberVertsQ W j).toComplex := by
    intro i j hij heq
    by_cases h1 : j.1 = i.1 + 1
    · by_cases hi0 : i.1 < 20
      · have hdet := frameChamber_corner W ⟨i.1, hi0⟩
        have hidx : (⟨i.1 + 1, by omega⟩ : Fin 22) = j := Fin.ext h1.symm
        rw [hidx, heq, sub_self] at hdet
        simp [Plane.det] at hdet
      · have hi20 : i.1 = 20 := by omega
        have hj21 : j.1 = 21 := by omega
        have hdet := frameChamber_corner W ⟨19, by omega⟩
        have hi' : (⟨19 + 1, by omega⟩ : Fin 22) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨19 + 2, by omega⟩ : Fin 22) = j := Fin.ext (by dsimp; omega)
        rw [hi', hj', heq, sub_self] at hdet
        simp [Plane.det] at hdet
    · by_cases h2 : j.1 = i.1 + 2
      · have hdet := frameChamber_corner W ⟨i.1, by omega⟩
        have hj' : (⟨i.1 + 2, by omega⟩ : Fin 22) = j := Fin.ext h2.symm
        rw [hj', heq, det_self] at hdet
        exact hdet rfl
      · have hdisj := frameChamber_edges_disjoint W (a := ⟨i.1, by omega⟩) (b := ⟨j.1 - 1, by omega⟩) (by dsimp; omega)
        have hm1 : c2p (frameChamberVertsQ W i).toComplex ∈
            segment ℝ (c2p (frameChamberVertsQ W ⟨(⟨i.1, by omega⟩ : Fin 21).1, by omega⟩).toComplex)
                      (c2p (frameChamberVertsQ W ⟨(⟨i.1, by omega⟩ : Fin 21).1 + 1, by omega⟩).toComplex) :=
          left_mem_segment ℝ _ _
        have hm2 : c2p (frameChamberVertsQ W j).toComplex ∈
            segment ℝ (c2p (frameChamberVertsQ W ⟨(⟨j.1 - 1, by omega⟩ : Fin 21).1, by omega⟩).toComplex)
                      (c2p (frameChamberVertsQ W ⟨(⟨j.1 - 1, by omega⟩ : Fin 21).1 + 1, by omega⟩).toComplex) := by
          have hj' : (⟨(⟨j.1 - 1, by omega⟩ : Fin 21).1 + 1, by omega⟩ : Fin 22) = j := Fin.ext (by dsimp; omega)
          rw [hj']; exact right_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hdisj (heq ▸ hm1) hm2
  rcases hlt with h | h
  · exact hne_of_lt a b h hab
  · exact hne_of_lt b a h hab.symm

lemma gearRadiusNat_ge (W : PairedReturnWord) : 100000 ≤ gearRadiusNat W := by
  unfold gearRadiusNat heightNat
  have := W.hn
  nlinarith

/-- Every upper-half gear arc vertex (`2*K + 1 ≤ j ≤ 4*K - 1`) has `y > wSlitHalfQ`. -/
lemma gearArcPt_upper_y_gt {R : ℕ} (hR : 1 ≤ R) {j : ℕ}
    (hj1 : 2 * gearQuarterCount R + 1 ≤ j) (hj2 : j ≤ 4 * gearQuarterCount R - 1) :
    (wSlitHalfQ : ℝ) < (gearArcPt R j) 1 := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hpt : gearArcPt R j = gearVert R (j - 2 * K) := by
    unfold gearArcPt
    rw [if_neg (by omega), if_pos (by omega)]
    have hmod : (2 * K + j) % (4 * K) = (j - 2 * K) % (4 * K) := by
      have : 2 * K + j = (j - 2 * K) + 4 * K := by omega
      rw [this, Nat.add_mod_right]
    rw [hmod, gearVert_mod_4K]
  rw [hpt]
  set k := j - 2 * K
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 2 * K - 1 := by omega
  have hrad_pos : 0 < gearRadius R k := by
    unfold gearRadius d_tooth; split_ifs <;> linarith
  by_cases hdiv : K ∣ k
  · rcases hdiv with ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · simp at hc; omega
      · rfl
      · exfalso
        have hle : 2 * K ≤ K * (c + 2) := by
          calc 2 * K = K * 2 := Nat.mul_comm 2 K
            _ ≤ K * (c + 2) := Nat.mul_le_mul_left K (by omega)
        have : K * (c + 2) = k := hc.symm
        omega
    have hkK : k = K := by rw [hc, hc1, mul_one]
    rw [hkK]
    simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    have hdir : gearDir K K 1 = 1 := by
      have hKK : K / K = 1 := Nat.div_self hKpos
      have hKm : K % K = 0 := Nat.mod_self K
      simp [gearDir, hKK, hKm, quarterTurn, cayleyUnit]
    rw [hdir, mul_one]
    unfold gearRadius d_tooth wSlitHalfQ; split_ifs <;> norm_num <;> linarith
  · have hgt := (gear_nonaxis_coord_gt hR hdiv).2
    have hy_pos : 0 < (gearVert R k) 1 := by
      simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
      by_cases hltK : k < K
      · have hd0 : k / K = 0 := Nat.div_eq_of_lt hltK
        have hr : k % K = k := Nat.mod_eq_of_lt hltK
        have hdir : gearDir K k 1 = cayleyUnit ((k : ℝ) / K) 1 := by
          simp [gearDir, hd0, hr, quarterTurn]
        rw [hdir, cayleyUnit_one_coord]
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
        have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
        exact mul_pos hrad_pos (by positivity)
      · have hgeK : K < k := by
          have : k ≠ K := fun h => hdiv ⟨1, by omega⟩
          omega
        have hd1 : k / K = 1 := by
          have : k = (k - K) + K * 1 := by omega
          rw [this, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hr : k % K = k - K := by
          have : k = (k - K) + K * 1 := by omega
          calc k % K = ((k - K) + K * 1) % K := by rw [← this]
            _ = (k - K) % K := Nat.add_mul_mod_self_left _ _ _
            _ = k - K := Nat.mod_eq_of_lt (by omega)
        have hdir : gearDir K k 1 = cayleyUnit (((k - K : ℕ) : ℝ) / K) 0 := by
          simp [gearDir, hd1, hr, quarterTurn]
        rw [hdir, cayleyUnit_zero_coord]
        have htlt : ((k - K : ℕ) : ℝ) / (K : ℝ) < 1 := by
          rw [div_lt_one (Nat.cast_pos.2 hKpos)]
          exact_mod_cast (show k - K < K by omega)
        have htnn : 0 ≤ ((k - K : ℕ) : ℝ) / (K : ℝ) := by positivity
        have hnum : 0 < 1 - (((k - K : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by nlinarith
        exact mul_pos hrad_pos (div_pos hnum (by positivity))
    rw [abs_of_pos hy_pos] at hgt
    unfold wSlitHalfQ; norm_num; linarith

/-- Every lower-half gear arc vertex (`1 ≤ j ≤ 2*K - 1`) has `y < -wSlitHalfQ`. -/
lemma gearArcPt_lower_y_lt {R : ℕ} (hR : 1 ≤ R) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * gearQuarterCount R - 1) :
    (gearArcPt R j) 1 < -(wSlitHalfQ : ℝ) := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hpt : gearArcPt R j = gearVert R (2 * K + j) := by
    unfold gearArcPt
    rw [if_neg (by omega), if_pos (by omega), gearVert_mod_4K]
  rw [hpt]
  set k := 2 * K + j
  have hk1 : 2 * K + 1 ≤ k := by omega
  have hk2 : k ≤ 4 * K - 1 := by omega
  have hrad_pos : 0 < gearRadius R k := by
    unfold gearRadius d_tooth; split_ifs <;> linarith
  by_cases hdiv : K ∣ k
  · rcases hdiv with ⟨c, hc⟩
    have hc3 : c = 3 := by
      have hlo : 2 < c := by
        by_contra h
        have : K * c ≤ K * 2 := Nat.mul_le_mul_left K (by omega)
        omega
      have hhi : c < 4 := by
        by_contra h
        have : K * 4 ≤ K * c := Nat.mul_le_mul_left K (by omega)
        omega
      omega
    have hk3K : k = 3 * K := by rw [hc, hc3, mul_comm]
    rw [hk3K]
    simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    have hdir : gearDir K (3 * K) 1 = -1 := by
      have h3 : 3 * K / K = 3 := Nat.mul_div_cancel 3 hKpos
      have hm : 3 * K % K = 0 := Nat.mul_mod_left 3 K
      simp [gearDir, h3, hm, quarterTurn, cayleyUnit]
    rw [hdir]
    unfold gearRadius d_tooth wSlitHalfQ; split_ifs <;> norm_num <;> linarith
  · have hgt := (gear_nonaxis_coord_gt hR hdiv).2
    have hy_neg : (gearVert R k) 1 < 0 := by
      simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
      by_cases hlt3K : k < 3 * K
      · have hd2 : k / K = 2 := by
          have : k = (k - 2 * K) + K * 2 := by omega
          rw [this, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hr : k % K = k - 2 * K := by
          have : k = (k - 2 * K) + K * 2 := by omega
          calc k % K = ((k - 2 * K) + K * 2) % K := by rw [← this]
            _ = (k - 2 * K) % K := Nat.add_mul_mod_self_left _ _ _
            _ = k - 2 * K := Nat.mod_eq_of_lt (by omega)
        have hdir : gearDir K k 1 = -cayleyUnit (((k - 2 * K : ℕ) : ℝ) / K) 1 := by
          simp [gearDir, hd2, hr, quarterTurn]
        rw [hdir, cayleyUnit_one_coord]
        have hkpos : (0 : ℝ) < ((k - 2 * K : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
        have hpos : 0 < 2 * (((k - 2 * K : ℕ) : ℝ) / (K : ℝ)) /
            (1 + (((k - 2 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2) := by positivity
        nlinarith
      · have hgt3K : 3 * K < k := by
          have : k ≠ 3 * K := fun h => hdiv ⟨3, by omega⟩
          omega
        have hd3 : k / K = 3 := by
          have : k = (k - 3 * K) + K * 3 := by omega
          rw [this, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hr : k % K = k - 3 * K := by
          have : k = (k - 3 * K) + K * 3 := by omega
          calc k % K = ((k - 3 * K) + K * 3) % K := by rw [← this]
            _ = (k - 3 * K) % K := Nat.add_mul_mod_self_left _ _ _
            _ = k - 3 * K := Nat.mod_eq_of_lt (by omega)
        have hdir : gearDir K k 1 = -cayleyUnit (((k - 3 * K : ℕ) : ℝ) / K) 0 := by
          simp [gearDir, hd3, hr, quarterTurn]
        rw [hdir, cayleyUnit_zero_coord]
        have htlt : ((k - 3 * K : ℕ) : ℝ) / (K : ℝ) < 1 := by
          rw [div_lt_one (Nat.cast_pos.2 hKpos)]
          exact_mod_cast (show k - 3 * K < K by omega)
        have htnn : 0 ≤ ((k - 3 * K : ℕ) : ℝ) / (K : ℝ) := by positivity
        have hnum : 0 < 1 - (((k - 3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by nlinarith
        have hpos : 0 < (1 - (((k - 3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2) /
            (1 + (((k - 3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2) := div_pos hnum (by positivity)
        nlinarith
    rw [abs_of_neg hy_neg] at hgt
    unfold wSlitHalfQ; norm_num; linarith

/-- The three right-most gear arc vertices (`2*K - 1`, `2*K`, `2*K + 1`) have strictly positive
`x`-coordinate. -/
lemma gearArcPt_right_x_pos {R : ℕ} (hR : 1 ≤ R) :
    0 < (gearArcPt R (2 * gearQuarterCount R - 1)) 0 ∧
    0 < (gearArcPt R (2 * gearQuarterCount R)) 0 ∧
    0 < (gearArcPt R (2 * gearQuarterCount R + 1)) 0 := by
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hKge2 : 2 ≤ K := by unfold K gearQuarterCount; omega
  have hRr : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.2 hR
  have hrad_pos : ∀ k, 0 < gearRadius R k := fun k => by
    unfold gearRadius d_tooth; split_ifs <;> linarith
  have h2K : gearArcPt R (2 * K) = gearVert R 0 := by
    unfold gearArcPt
    rw [if_neg (by omega), if_pos (by omega)]
    rw [show (2 * K + 2 * K) % (4 * K) = 0 by rw [show 2 * K + 2 * K = 4 * K by omega, Nat.mod_self]]
  have h2Km1 : gearArcPt R (2 * K - 1) = gearVert R (4 * K - 1) := by
    unfold gearArcPt
    rw [if_neg (by omega), if_pos (by omega)]
    rw [show (2 * K + (2 * K - 1)) % (4 * K) = 4 * K - 1 by
      rw [show 2 * K + (2 * K - 1) = 4 * K - 1 by omega, Nat.mod_eq_of_lt (by omega)]]
  have h2Kp1 : gearArcPt R (2 * K + 1) = gearVert R 1 := by
    unfold gearArcPt
    rw [if_neg (by omega), if_pos (by omega)]
    have hmod : (2 * K + (2 * K + 1)) % (4 * K) = 1 := by
      rw [show 2 * K + (2 * K + 1) = 1 + 4 * K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2Km1]; simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    have hd3 : (4 * K - 1) / K = 3 := by
      have : 4 * K - 1 = (K - 1) + K * 3 := by omega
      rw [this, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
    have hr : (4 * K - 1) % K = K - 1 := by
      have : 4 * K - 1 = (K - 1) + K * 3 := by omega
      calc (4 * K - 1) % K = ((K - 1) + K * 3) % K := by rw [← this]
        _ = (K - 1) % K := Nat.add_mul_mod_self_left _ _ _
        _ = K - 1 := Nat.mod_eq_of_lt (by omega)
    have hdir : gearDir K (4 * K - 1) 0 = cayleyUnit (((K - 1 : ℕ) : ℝ) / K) 1 := by
      simp [gearDir, hd3, hr, quarterTurn]
    rw [hdir, cayleyUnit_one_coord]
    have hpos1 : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hposK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
    exact mul_pos (hrad_pos _) (by positivity)
  · rw [h2K]; simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    have hdir : gearDir K 0 0 = 1 := by simp [gearDir, quarterTurn, cayleyUnit]
    rw [hdir, mul_one]; exact hrad_pos 0
  · rw [h2Kp1]; simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
    have hd0 : 1 / K = 0 := Nat.div_eq_of_lt (by omega)
    have hr : 1 % K = 1 := Nat.mod_eq_of_lt (by omega)
    have hdir : gearDir K 1 0 = cayleyUnit ((1 : ℝ) / K) 0 := by
      simp [gearDir, hd0, hr, quarterTurn]
    rw [hdir, cayleyUnit_zero_coord]
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hKge2
    have h1lt : (1 : ℝ) / (K : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hnn : 0 ≤ (1 : ℝ) / (K : ℝ) := by positivity
    exact mul_pos (hrad_pos 1) (div_pos (by nlinarith) (by positivity))

lemma slitGear_x_lt {R : ℕ} (hR : 100000 ≤ R) :
    (c2p (slitGearTopQ R).toComplex) 0 < -3210 ∧
    (c2p (slitGearBotQ R).toComplex) 0 < -3210 := by
  have hR1 : 1 ≤ R := by omega
  have hRr : (100000 : ℝ) ≤ (R : ℝ) := Nat.cast_le.2 hR
  set K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR1
  have hKge2 : 2 ≤ K := by unfold K gearQuarterCount; omega
  constructor
  · obtain ⟨t, ht0, ht1, htop⟩ := slitGearTopQ_eq_combo hR1
    have htx := congrArg (fun p : Plane => p 0) htop
    have hty := congrArg (fun p : Plane => p 1) htop
    rw [gear_left_tip hR1] at htx hty
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add] at htx hty
    have hx_le : (gearVert R (2 * K - 1)) 0 ≤ 0 := by
      simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
      have hrad_pos : 0 < gearRadius R (2 * K - 1) := by
        unfold gearRadius d_tooth; split_ifs <;> linarith
      have hd1 : (2 * K - 1) / K = 1 := by
        have : 2 * K - 1 = (K - 1) + K * 1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hr : (2 * K - 1) % K = K - 1 := by
        have : 2 * K - 1 = (K - 1) + K * 1 := by omega
        calc (2 * K - 1) % K = ((K - 1) + K * 1) % K := by rw [← this]
          _ = (K - 1) % K := Nat.add_mul_mod_self_left _ _ _
          _ = K - 1 := Nat.mod_eq_of_lt (by omega)
      have hdir : gearDir K (2 * K - 1) 0 = -cayleyUnit (((K - 1 : ℕ) : ℝ) / K) 1 := by
        simp [gearDir, hd1, hr, quarterTurn]
      rw [hdir, cayleyUnit_one_coord]
      have : 0 ≤ 2 * (((K - 1 : ℕ) : ℝ) / (K : ℝ)) /
          (1 + (((K - 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2) := by positivity
      nlinarith
    have ht_lt_half : t < 1 / 2 := by
      have hy1 : (2 : ℝ) * (wSlitHalfQ : ℝ) < (gearVert R (2 * K - 1)) 1 := by
        have := (gearVert_2K_sub_one_y_pos hR1).2
        unfold wSlitHalfQ; norm_num; linarith
      have hsy : (c2p (slitGearTopQ R).toComplex) 1 = (wSlitHalfQ : ℝ) := by
        simp [c2p, slitGearTopQ, GaussianRat.toComplex]
      rw [hsy] at hty
      have hws : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
      nlinarith
    rw [htx]; nlinarith
  · obtain ⟨t, ht0, ht1, hbot⟩ := slitGearBotQ_eq_combo hR1
    have hbx := congrArg (fun p : Plane => p 0) hbot
    have hby := congrArg (fun p : Plane => p 1) hbot
    rw [gear_left_tip hR1] at hbx hby
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add] at hbx hby
    have hx_le : (gearVert R (2 * K + 1)) 0 ≤ 0 := by
      simp only [gearVert, PiLp.smul_apply, smul_eq_mul]
      have hrad_pos : 0 < gearRadius R (2 * K + 1) := by
        unfold gearRadius d_tooth; split_ifs <;> linarith
      have hd2 : (2 * K + 1) / K = 2 := by
        have : 2 * K + 1 = 1 + K * 2 := by omega
        rw [this, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hr : (2 * K + 1) % K = 1 := by
        have : 2 * K + 1 = 1 + K * 2 := by omega
        calc (2 * K + 1) % K = (1 + K * 2) % K := by rw [← this]
          _ = 1 % K := Nat.add_mul_mod_self_left _ _ _
          _ = 1 := Nat.mod_eq_of_lt (by omega)
      have hdir : gearDir K (2 * K + 1) 0 = -cayleyUnit ((1 : ℝ) / K) 0 := by
        simp [gearDir, hd2, hr, quarterTurn]
      rw [hdir, cayleyUnit_zero_coord]
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hKge2
      have h1lt : (1 : ℝ) / (K : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hnn : 0 ≤ (1 : ℝ) / (K : ℝ) := by positivity
      have hpos : 0 < (1 - ((1 : ℝ) / (K : ℝ)) ^ 2) / (1 + ((1 : ℝ) / (K : ℝ)) ^ 2) :=
        div_pos (by nlinarith) (by positivity)
      nlinarith
    have ht_lt_half : t < 1 / 2 := by
      have hy1 : (gearVert R (2 * K + 1)) 1 < -(2 : ℝ) * (wSlitHalfQ : ℝ) := by
        have := (gearVert_2K_add_one_y_neg hR1).2
        unfold wSlitHalfQ; norm_num; linarith
      have hsy : (c2p (slitGearBotQ R).toComplex) 1 = -(wSlitHalfQ : ℝ) := by
        simp [c2p, slitGearBotQ, GaussianRat.toComplex]
      rw [hsy] at hby
      have hws : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
      nlinarith
    rw [hbx]; nlinarith

lemma framePolyM_val_add1 (W : PairedReturnWord) (i : ZMod (framePolyM W + 3)) :
    (i + 1).val = if i.val + 1 < framePolyM W + 3 then i.val + 1 else 0 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < framePolyM W + 3)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = framePolyM W + 3 := by have := i.val_lt; omega
    rw [this, Nat.mod_self]

lemma framePolyM_val_sub1 (W : PairedReturnWord) (i : ZMod (framePolyM W + 3)) :
    (i - 1).val = if i.val = 0 then framePolyM W + 2 else i.val - 1 := by
  have hv := congrArg ZMod.val (sub_add_cancel i 1)
  rw [framePolyM_val_add1] at hv
  have hlt := (i - 1).val_lt
  split_ifs at hv with h1 <;> split_ifs with h2 <;> omega

lemma frameVert_gear_eq' (W : PairedReturnWord) (i : ZMod (framePolyM W + 3))
    (hi : i.val ≤ 4 * gearQuarterCount (gearRadiusNat W)) :
    c2p (frameVertQ W i).toComplex =
      c2p gearCenterQ.toComplex + gearArcPt (gearRadiusNat W) i.val :=
  eq_add_of_sub_eq' (frameVert_gear_eq W i hi)

lemma segment_add_left_sub {C a b x : Plane} (hx : x ∈ segment ℝ (C + a) (C + b)) :
    x - C ∈ segment ℝ a b := by
  rw [segment_eq_image] at hx ⊢
  rcases hx with ⟨t, ht, rfl⟩
  refine ⟨t, ht, ?_⟩
  ext idx; fin_cases idx <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma frameVert_chamber_eq (W : PairedReturnWord) (i : ZMod (framePolyM W + 3))
    (h1 : 4 * gearQuarterCount (gearRadiusNat W) + 1 ≤ i.val) :
    frameVertQ W i = frameChamberVertsQ W
      ⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1), by
        have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt
        omega⟩ := by
  unfold frameVertQ
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma frameGear_norm_edge (W : PairedReturnWord) {i : ℕ}
    (hi : i < 4 * gearQuarterCount (gearRadiusNat W)) {x : Plane}
    (hx : x ∈ segment ℝ (c2p gearCenterQ.toComplex + gearArcPt (gearRadiusNat W) i)
                        (c2p gearCenterQ.toComplex + gearArcPt (gearRadiusNat W) (i + 1))) :
    (gearRadiusNat W : ℝ) - d_tooth ≤ ‖x - c2p gearCenterQ.toComplex‖ :=
  (gearArcPt_edge_props (gearRadiusNat_ge_one W) hi).2.1 _ (segment_add_left_sub hx) |>.1

lemma frameChamber_norm_edge (W : PairedReturnWord) (k : Fin 21) {x : Plane}
    (hx : x ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex)
                        (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex)) :
    ‖x - c2p gearCenterQ.toComplex‖ < (gearRadiusNat W : ℝ) - d_tooth := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hsub : ∀ C a b : Plane, (1 - t) • a + t • b - C = (1 - t) • (a - C) + t • (b - C) := by
    intro C a b
    ext idx; fin_cases idx <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hsub]
  have ha := frameChamberVerts_norm_lt W ⟨k.1, by omega⟩
  have hb := frameChamberVerts_norm_lt W ⟨k.1 + 1, by omega⟩
  set B := (gearRadiusNat W : ℝ) - d_tooth
  have hle := norm_add_le
    ((1 - t) • (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex - c2p gearCenterQ.toComplex))
    (t • (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex - c2p gearCenterQ.toComplex))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0] at hle
  set na := ‖c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex - c2p gearCenterQ.toComplex‖
  set nb := ‖c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex - c2p gearCenterQ.toComplex‖
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · linarith
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · linarith
    · nlinarith

lemma chamberEdgeBoxZ_sep_topSlit : ∀ (k : Fin 21), 1 ≤ k.1 →
    -32100000000000 < (chamberEdgeBoxZ k).1 ∨
    -204999999995 < (chamberEdgeBoxZ k).2.2.1 ∨
    ((chamberEdgeBoxZ k).2.2.2 < 100000 * 10 ^ 10 ∧ (chamberEdgeBoxZ k).2.2.2 < -204999999995) := by
  decide

lemma chamberEdgeBoxZ_sep_botSlit : ∀ (k : Fin 21), k.1 ≤ 19 →
    -32100000000000 < (chamberEdgeBoxZ k).1 ∨
    -205000000005 < (chamberEdgeBoxZ k).2.2.1 ∨
    ((chamberEdgeBoxZ k).2.2.2 < 100000 * 10 ^ 10 ∧ (chamberEdgeBoxZ k).2.2.2 < -205000000005) := by
  decide

/-- Helper: every chamber edge `1 ≤ k ≤ 20` is disjoint from any point with `x ≤ -3210` and
`y = -41/2 + wSlitHalfQ` (the top slit edge). -/
lemma frameChamber_disjoint_topSlit (W : PairedReturnWord) (k : Fin 21) (hk : 1 ≤ k.1)
    {x : Plane} (hx0 : x 0 ≤ -3210) (hx1 : x 1 = -41 / 2 + (wSlitHalfQ : ℝ))
    (hmem : x ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex)
                          (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex)) : False := by
  have hsep := chamberEdgeBoxZ_sep_topSlit k hk
  have hbox := chamberEdge_in_box W k
  rcases hbox_eq : chamberEdgeBoxZ k with ⟨x1, x2, y1, y2⟩
  rw [hbox_eq] at hbox hsep
  dsimp only at hbox hsep
  rw [segment_eq_image] at hmem
  rcases hmem with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx0 hx1
  have hws : (wSlitHalfQ : ℝ) = 5 / 10 ^ 10 := by unfold wSlitHalfQ; norm_num
  rw [hws] at hx1
  rcases hsep with h | h | ⟨hcap, h⟩
  · have h1 : (-32100000000000 : ℝ) < (x1 : ℝ) := by exact_mod_cast h
    nlinarith only [ht0, ht1, hx0, h1, hbox.1, hbox.2.2.1]
  · have h1 : (-204999999995 : ℝ) < (y1 : ℝ) := by exact_mod_cast h
    nlinarith only [ht0, ht1, hx1, h1, hbox.2.2.2.2.1, hbox.2.2.2.2.2.1]
  · have h1 : (y2 : ℝ) < -204999999995 := by exact_mod_cast h
    have hhi := hbox.2.2.2.2.2.2 hcap
    nlinarith only [ht0, ht1, hx1, h1, hhi.1, hhi.2]

/-- Helper: every chamber edge `0 ≤ k ≤ 19` is disjoint from any point with `x ≤ -3210` and
`y = -41/2 - wSlitHalfQ` (the bottom slit edge). -/
lemma frameChamber_disjoint_botSlit (W : PairedReturnWord) (k : Fin 21) (hk : k.1 ≤ 19)
    {x : Plane} (hx0 : x 0 ≤ -3210) (hx1 : x 1 = -41 / 2 - (wSlitHalfQ : ℝ))
    (hmem : x ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex)
                          (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex)) : False := by
  have hsep := chamberEdgeBoxZ_sep_botSlit k hk
  have hbox := chamberEdge_in_box W k
  rcases hbox_eq : chamberEdgeBoxZ k with ⟨x1, x2, y1, y2⟩
  rw [hbox_eq] at hbox hsep
  dsimp only at hbox hsep
  rw [segment_eq_image] at hmem
  rcases hmem with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx0 hx1
  have hws : (wSlitHalfQ : ℝ) = 5 / 10 ^ 10 := by unfold wSlitHalfQ; norm_num
  rw [hws] at hx1
  rcases hsep with h | h | ⟨hcap, h⟩
  · have h1 : (-32100000000000 : ℝ) < (x1 : ℝ) := by exact_mod_cast h
    nlinarith only [ht0, ht1, hx0, h1, hbox.1, hbox.2.2.1]
  · have h1 : (-205000000005 : ℝ) < (y1 : ℝ) := by exact_mod_cast h
    nlinarith only [ht0, ht1, hx1, h1, hbox.2.2.2.2.1, hbox.2.2.2.2.2.1]
  · have h1 : (y2 : ℝ) < -205000000005 := by exact_mod_cast h
    have hhi := hbox.2.2.2.2.2.2 hcap
    nlinarith only [ht0, ht1, hx1, h1, hhi.1, hhi.2]

private lemma det_ne_zero_of_horiz_left {x0 x1 y0 y1 y2 : ℝ}
    (hx : x0 < x1) (hy : y0 ≠ y2) :
    (x1 - x0) * (y2 - y0) - (y1 - y0) * (0 : ℝ) ≠ 0 := by
  have h1 : x1 - x0 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have h2 : y2 - y0 ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [mul_zero, sub_zero]
  exact mul_ne_zero h1 h2

private lemma c2p_mk_0 (a b : ℚ) : (c2p (⟨a, b⟩ : GaussianRat).toComplex) 0 = (a : ℝ) := rfl
private lemma c2p_mk_1 (a b : ℚ) : (c2p (⟨a, b⟩ : GaussianRat).toComplex) 1 = (b : ℝ) := rfl

private lemma slitGearTopQ_im (R : ℕ) :
    (c2p (slitGearTopQ R).toComplex) 1 = (wSlitHalfQ : ℝ) := rfl

private lemma slitGearBotQ_im (R : ℕ) :
    (c2p (slitGearBotQ R).toComplex) 1 = -(wSlitHalfQ : ℝ) := by
  change ((-wSlitHalfQ : ℚ) : ℝ) = -(wSlitHalfQ : ℝ); push_cast; rfl

private lemma det_corner_0_ne_zero {a b : Plane}
    (ha0 : a 0 < -3210) (ha1 : a 1 = -(wSlitHalfQ : ℝ)) (hb1 : b 1 < -(wSlitHalfQ : ℝ)) :
    Plane.det (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex - (c2p gearCenterQ.toComplex + a))
              ((c2p gearCenterQ.toComplex + b) - (c2p gearCenterQ.toComplex + a)) ≠ 0 := by
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by rw [gearCenterQ, c2p_mk_0]; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by rw [gearCenterQ, c2p_mk_1]; norm_num
  have hv0 : (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hv1 : (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex) 1 =
      -41 / 2 - (wSlitHalfQ : ℝ) := by rw [c2p_mk_1]; push_cast; ring
  simp only [Plane.det, PiLp.sub_apply, PiLp.add_apply, hv0, hv1, hC0, hC1]
  have ha1' : a.ofLp 1 = -(wSlitHalfQ : ℝ) := ha1
  have hb1' : b.ofLp 1 < -(wSlitHalfQ : ℝ) := hb1
  have ha0' : a.ofLp 0 < -3210 := ha0
  rw [ha1']
  have hzero : -41 / 2 - (wSlitHalfQ : ℝ) - (-41 / 2 + -(wSlitHalfQ : ℝ)) = 0 := by ring
  rw [hzero, zero_mul, sub_zero]
  exact mul_ne_zero (by linarith) (by linarith)

private lemma det_corner_4K_ne_zero {a b : Plane}
    (ha1 : (wSlitHalfQ : ℝ) < a 1) (hb0 : b 0 < -3210) (hb1 : b 1 = (wSlitHalfQ : ℝ)) :
    Plane.det ((c2p gearCenterQ.toComplex + a) - (c2p gearCenterQ.toComplex + b))
              (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex - (c2p gearCenterQ.toComplex + b)) ≠ 0 := by
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by rw [gearCenterQ, c2p_mk_0]; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by rw [gearCenterQ, c2p_mk_1]; norm_num
  have hv0 : (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hv1 : (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex) 1 =
      -41 / 2 + (wSlitHalfQ : ℝ) := by rw [c2p_mk_1]; push_cast; ring
  simp only [Plane.det, PiLp.sub_apply, PiLp.add_apply, hv0, hv1, hC0, hC1]
  have ha1' : (wSlitHalfQ : ℝ) < a.ofLp 1 := ha1
  have hb0' : b.ofLp 0 < -3210 := hb0
  have hb1' : b.ofLp 1 = (wSlitHalfQ : ℝ) := hb1
  rw [hb1']
  have hzero : -41 / 2 + (wSlitHalfQ : ℝ) - (-41 / 2 + (wSlitHalfQ : ℝ)) = 0 := sub_self _
  rw [hzero, mul_zero, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (by linarith) (by linarith))

private lemma framePoly_corner_0 (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hi0 : i.val = 0) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hR : 1 ≤ gearRadiusNat W := by omega
  have hKpos : 0 < gearQuarterCount (gearRadiusNat W) := gearQuarterCount_pos hR
  have hprev_val : (i - 1).val = 4 * gearQuarterCount (gearRadiusNat W) + 22 := by
    rw [framePolyM_val_sub1, if_pos hi0]; unfold framePolyM; omega
  have hnext_val : (i + 1).val = 1 := by
    rw [framePolyM_val_add1, if_pos (by omega)]; omega
  rw [frameVert_chamber_eq W (i - 1) (by omega), frameVert_gear_eq' W i (by omega),
      frameVert_gear_eq' W (i + 1) (by omega), hi0, hnext_val]
  have hc21 : (⟨(i - 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i - 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i - 1).val_lt; omega⟩ : Fin 22) =
      ⟨21, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hc21]
  have hv21 : frameChamberVertsQ W ⟨21, by omega⟩ = ⟨-3210, -41 / 2 - wSlitHalfQ⟩ := rfl
  have h0pt : gearArcPt (gearRadiusNat W) 0 = c2p (slitGearBotQ (gearRadiusNat W)).toComplex := by
    simp [gearArcPt]
  rw [hv21, h0pt]
  exact det_corner_0_ne_zero (slitGear_x_lt hR_ge).2 (slitGearBotQ_im _)
    (gearArcPt_lower_y_lt hR le_rfl (by omega))

private lemma framePoly_corner_gear (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hi0 : i.val ≠ 0) (hi_gear : i.val < 4 * gearQuarterCount (gearRadiusNat W)) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR : 1 ≤ gearRadiusNat W := gearRadiusNat_ge_one W
  have hprev_val : (i - 1).val = i.val - 1 := by rw [framePolyM_val_sub1, if_neg hi0]
  have hnext_val : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
  rw [frameVert_gear_eq' W (i - 1) (by omega), frameVert_gear_eq' W i (by omega),
      frameVert_gear_eq' W (i + 1) (by omega), hprev_val, hnext_val]
  simp only [add_sub_add_left_eq_sub]
  exact gearArcPt_corner hR (by omega) hi_gear

private lemma framePoly_corner_4K (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hi4K : i.val = 4 * gearQuarterCount (gearRadiusNat W)) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hR : 1 ≤ gearRadiusNat W := by omega
  have hKpos : 0 < gearQuarterCount (gearRadiusNat W) := gearQuarterCount_pos hR
  have hprev_val : (i - 1).val = 4 * gearQuarterCount (gearRadiusNat W) - 1 := by
    rw [framePolyM_val_sub1, if_neg (by omega)]; omega
  have hnext_val : (i + 1).val = 4 * gearQuarterCount (gearRadiusNat W) + 1 := by
    rw [framePolyM_val_add1, if_pos (by omega)]; omega
  rw [frameVert_gear_eq' W (i - 1) (by omega), frameVert_gear_eq' W i (by omega),
      frameVert_chamber_eq W (i + 1) (by omega), hprev_val, hi4K]
  have hc0 : (⟨(i + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i + 1).val_lt; omega⟩ : Fin 22) =
      ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hc0]
  have hv0 : frameChamberVertsQ W ⟨0, by omega⟩ = ⟨-3210, -41 / 2 + wSlitHalfQ⟩ := rfl
  have h4Kpt : gearArcPt (gearRadiusNat W) (4 * gearQuarterCount (gearRadiusNat W)) =
      c2p (slitGearTopQ (gearRadiusNat W)).toComplex := by
    unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega)]
  rw [hv0, h4Kpt]
  exact det_corner_4K_ne_zero (gearArcPt_upper_y_gt hR (by omega) le_rfl)
    (slitGear_x_lt hR_ge).1 (slitGearTopQ_im _)

private lemma framePoly_corner_4K1 (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hi4K1 : i.val = 4 * gearQuarterCount (gearRadiusNat W) + 1) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hR : 1 ≤ gearRadiusNat W := by omega
  have hKpos : 0 < gearQuarterCount (gearRadiusNat W) := gearQuarterCount_pos hR
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by rw [gearCenterQ, c2p_mk_0]; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by rw [gearCenterQ, c2p_mk_1]; norm_num
  have hslitTop_x := (slitGear_x_lt hR_ge).1
  have hprev_val : (i - 1).val = 4 * gearQuarterCount (gearRadiusNat W) := by
    rw [framePolyM_val_sub1, if_neg (by omega)]; omega
  have hnext_val : (i + 1).val = 4 * gearQuarterCount (gearRadiusNat W) + 2 := by
    rw [framePolyM_val_add1, if_pos (by omega)]; omega
  rw [frameVert_gear_eq' W (i - 1) (by omega), frameVert_chamber_eq W i (by omega),
      frameVert_chamber_eq W (i + 1) (by omega), hprev_val]
  have hc0 : (⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt; omega⟩ : Fin 22) =
      ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  have hc1 : (⟨(i + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i + 1).val_lt; omega⟩ : Fin 22) =
      ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hc0, hc1]
  have hv0 : frameChamberVertsQ W ⟨0, by omega⟩ = ⟨-3210, -41 / 2 + wSlitHalfQ⟩ := rfl
  have hv1 : frameChamberVertsQ W ⟨1, by omega⟩ =
      ⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ := rfl
  have h4Kpt : gearArcPt (gearRadiusNat W) (4 * gearQuarterCount (gearRadiusNat W)) =
      c2p (slitGearTopQ (gearRadiusNat W)).toComplex := by
    unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega)]
  rw [hv0, hv1, h4Kpt]
  have hv0_0 : (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hv0_1 : (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex) 1 =
      -41 / 2 + (wSlitHalfQ : ℝ) := by
    rw [c2p_mk_1]; push_cast; ring
  have hv1_0 : (c2p (⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ : GaussianRat).toComplex) 0 =
      -3210 := by rw [c2p_mk_0]; norm_num
  have hv1_1 : (c2p (⟨-3210, ((2 * W.n + 2) * heightNat W + 21 : ℕ)⟩ : GaussianRat).toComplex) 1 =
      (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℝ) := by rw [c2p_mk_1]; push_cast; rfl
  have htop_y := slitGearTopQ_im (gearRadiusNat W)
  have hHtop_gt : (0 : ℝ) < (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℝ) :=
    Nat.cast_pos.2 (by omega)
  have hws_lt : (wSlitHalfQ : ℝ) < 1 := by unfold wSlitHalfQ; norm_num
  simp only [Plane.det, PiLp.sub_apply, PiLp.add_apply, hv0_0, hv0_1, hv1_0, hv1_1, hC0, hC1, htop_y]
  have hzero : (-3210 : ℝ) - -3210 = 0 := sub_self _
  rw [hzero, mul_zero, sub_zero]
  exact mul_ne_zero (by linarith only [hslitTop_x]) (by linarith only [hHtop_gt, hws_lt])

private lemma framePoly_corner_last (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hiLast : i.val = 4 * gearQuarterCount (gearRadiusNat W) + 22) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by rw [gearCenterQ, c2p_mk_0]; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by rw [gearCenterQ, c2p_mk_1]; norm_num
  have hslitBot_x := (slitGear_x_lt hR_ge).2
  have hprev_val : (i - 1).val = 4 * gearQuarterCount (gearRadiusNat W) + 21 := by
    rw [framePolyM_val_sub1, if_neg (by omega)]; omega
  have hnext_val : (i + 1).val = 0 := by rw [framePolyM_val_add1, if_neg (by omega)]
  rw [frameVert_chamber_eq W (i - 1) (by omega), frameVert_chamber_eq W i (by omega),
      frameVert_gear_eq' W (i + 1) (by omega), hnext_val]
  have hc20 : (⟨(i - 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i - 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i - 1).val_lt; omega⟩ : Fin 22) =
      ⟨20, by omega⟩ := Fin.ext (by dsimp; omega)
  have hc21 : (⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt; omega⟩ : Fin 22) =
      ⟨21, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hc20, hc21]
  have hv20 : frameChamberVertsQ W ⟨20, by omega⟩ = ⟨-3210, -21⟩ := rfl
  have hv21 : frameChamberVertsQ W ⟨21, by omega⟩ = ⟨-3210, -41 / 2 - wSlitHalfQ⟩ := rfl
  have h0pt : gearArcPt (gearRadiusNat W) 0 = c2p (slitGearBotQ (gearRadiusNat W)).toComplex := by
    simp [gearArcPt]
  rw [hv20, hv21, h0pt]
  have hv20_0 : (c2p (⟨-3210, -21⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hv20_1 : (c2p (⟨-3210, -21⟩ : GaussianRat).toComplex) 1 = -21 := by
    rw [c2p_mk_1]; norm_num
  have hv21_0 : (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hv21_1 : (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex) 1 =
      -41 / 2 - (wSlitHalfQ : ℝ) := by
    rw [c2p_mk_1]; push_cast; ring
  have hbot_y := slitGearBotQ_im (gearRadiusNat W)
  have hws_lt : (wSlitHalfQ : ℝ) < 1 / 4 := by unfold wSlitHalfQ; norm_num
  simp only [Plane.det, PiLp.sub_apply, PiLp.add_apply, hv20_0, hv20_1, hv21_0, hv21_1, hC0, hC1, hbot_y]
  have hzero : (-3210 : ℝ) - -3210 = 0 := sub_self _
  rw [hzero, zero_mul, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (by linarith only [hws_lt]) (by linarith only [hslitBot_x]))

private lemma framePoly_corner_cham (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (h1 : 4 * gearQuarterCount (gearRadiusNat W) + 2 ≤ i.val)
    (h2 : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 22) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hprev_val : (i - 1).val = i.val - 1 := by rw [framePolyM_val_sub1, if_neg (by omega)]
  have hnext_val : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
  rw [frameVert_chamber_eq W (i - 1) (by omega), frameVert_chamber_eq W i (by omega),
      frameVert_chamber_eq W (i + 1) (by omega)]
  set k : Fin 20 := ⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 2), by omega⟩
  have h0' : (⟨(i - 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i - 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i - 1).val_lt; omega⟩ : Fin 22) =
      ⟨k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
  have h1' : (⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt; omega⟩ : Fin 22) =
      ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
  have h2' : (⟨(i + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i + 1).val_lt; omega⟩ : Fin 22) =
      ⟨k.1 + 2, by omega⟩ := Fin.ext (by dsimp [k]; omega)
  rw [h0', h1', h2']
  exact frameChamber_corner W k

/-- Non-collinearity (`det ≠ 0`) at every vertex of `framePoly W`. -/
lemma framePoly_corner (W : PairedReturnWord) (i : ZMod (framePolyM W + 3)) :
    Plane.det (c2p (frameVertQ W (i - 1)).toComplex - c2p (frameVertQ W i).toComplex)
              (c2p (frameVertQ W (i + 1)).toComplex - c2p (frameVertQ W i).toComplex) ≠ 0 := by
  have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt
  by_cases hi0 : i.val = 0
  · exact framePoly_corner_0 W hi0
  · by_cases hi_gear : i.val < 4 * gearQuarterCount (gearRadiusNat W)
    · exact framePoly_corner_gear W hi0 hi_gear
    · by_cases hi4K : i.val = 4 * gearQuarterCount (gearRadiusNat W)
      · exact framePoly_corner_4K W hi4K
      · by_cases hi4K1 : i.val = 4 * gearQuarterCount (gearRadiusNat W) + 1
        · exact framePoly_corner_4K1 W hi4K1
        · by_cases hiLast : i.val = 4 * gearQuarterCount (gearRadiusNat W) + 22
          · exact framePoly_corner_last W hiLast
          · exact framePoly_corner_cham W (by omega) (by omega)

/-- All vertices of `framePoly W` are pairwise distinct. -/
lemma framePoly_inj (W : PairedReturnWord) :
    Function.Injective (fun i : ZMod (framePolyM W + 3) => c2p (frameVertQ W i).toComplex) := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR : 1 ≤ gearRadiusNat W := gearRadiusNat_ge_one W
  have hKpos : 0 < gearQuarterCount (gearRadiusNat W) := gearQuarterCount_pos hR
  have hgear_norm_pt : ∀ j ≤ 4 * gearQuarterCount (gearRadiusNat W),
      (gearRadiusNat W : ℝ) - d_tooth ≤ ‖gearArcPt (gearRadiusNat W) j‖ := by
    intro j hj
    by_cases hlt : j < 4 * gearQuarterCount (gearRadiusNat W)
    · have h := frameGear_norm_edge W hlt (left_mem_segment ℝ _ _)
      simpa using h
    · have hj4K : j = 4 * gearQuarterCount (gearRadiusNat W) := by omega
      subst hj4K
      have h := frameGear_norm_edge W (i := 4 * gearQuarterCount (gearRadiusNat W) - 1) (by omega) (by
        rw [show 4 * gearQuarterCount (gearRadiusNat W) - 1 + 1 =
          4 * gearQuarterCount (gearRadiusNat W) by omega]
        exact right_mem_segment ℝ _ _)
      simpa using h
  intro a b hab
  dsimp only at hab
  by_cases ha : a.val ≤ 4 * gearQuarterCount (gearRadiusNat W) <;>
    by_cases hb : b.val ≤ 4 * gearQuarterCount (gearRadiusNat W)
  · rw [frameVert_gear_eq' W a ha, frameVert_gear_eq' W b hb] at hab
    have heq : gearArcPt (gearRadiusNat W) a.val = gearArcPt (gearRadiusNat W) b.val :=
      add_left_cancel hab
    have harg : (p2c (gearArcPt (gearRadiusNat W) a.val)).arg =
        (p2c (gearArcPt (gearRadiusNat W) b.val)).arg :=
      congrArg (fun p => (p2c p).arg) heq
    have hval : a.val = b.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact (ne_of_lt (gearArcPt_arg_strictMono hR h hb)) harg
      · exact (ne_of_gt (gearArcPt_arg_strictMono hR h ha)) harg
    exact (ZMod.val_injective (framePolyM W + 3)) hval
  · rw [frameVert_gear_eq' W a ha, frameVert_chamber_eq W b (by omega)] at hab
    have h1 := hgear_norm_pt a.val ha
    have h2 := frameChamberVerts_norm_lt W
      ⟨b.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
        by have hlt : b.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := b.val_lt; omega⟩
    rw [← hab] at h2
    simp only [add_sub_cancel_left] at h2
    linarith
  · rw [frameVert_chamber_eq W a (by omega), frameVert_gear_eq' W b hb] at hab
    have h1 := hgear_norm_pt b.val hb
    have h2 := frameChamberVerts_norm_lt W
      ⟨a.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
        by have hlt : a.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := a.val_lt; omega⟩
    rw [hab] at h2
    simp only [add_sub_cancel_left] at h2
    linarith
  · rw [frameVert_chamber_eq W a (by omega), frameVert_chamber_eq W b (by omega)] at hab
    have hfin := frameChamber_inj W hab
    have hval : a.val = b.val := by
      have := congrArg Fin.val hfin; dsimp at this; omega
    exact (ZMod.val_injective (framePolyM W + 3)) hval

/-- Helper: points on the top slit edge have `x ≤ -3210` and `y = -41/2 + wSlitHalfQ`. -/
lemma frameTopSlit_props (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hi : i.val = 4 * gearQuarterCount (gearRadiusNat W)) {x : Plane}
    (hx : x ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex)) :
    x 0 ≤ -3210 ∧ x 1 = -41 / 2 + (wSlitHalfQ : ℝ) := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hKpos : 0 < gearQuarterCount (gearRadiusNat W) := gearQuarterCount_pos (by omega)
  have hi1 : (i + 1).val = 4 * gearQuarterCount (gearRadiusNat W) + 1 := by
    rw [framePolyM_val_add1, if_pos (by omega)]; omega
  rw [frameVert_gear_eq' W i (by omega), frameVert_chamber_eq W (i + 1) (by omega), hi] at hx
  have hc0 : (⟨(i + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : (i + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i + 1).val_lt; omega⟩ : Fin 22) =
      ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  have h4Kpt : gearArcPt (gearRadiusNat W) (4 * gearQuarterCount (gearRadiusNat W)) =
      c2p (slitGearTopQ (gearRadiusNat W)).toComplex := by
    unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega)]
  have hv0 : frameChamberVertsQ W ⟨0, by omega⟩ = ⟨-3210, -41 / 2 + wSlitHalfQ⟩ := rfl
  rw [hc0, h4Kpt, hv0, segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by rw [gearCenterQ, c2p_mk_0]; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by rw [gearCenterQ, c2p_mk_1]; norm_num
  have htx : (c2p (slitGearTopQ (gearRadiusNat W)).toComplex) 0 < -3210 := (slitGear_x_lt hR_ge).1
  have hty := slitGearTopQ_im (gearRadiusNat W)
  have hx1 : (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hy1 : (c2p (⟨-3210, -41 / 2 + wSlitHalfQ⟩ : GaussianRat).toComplex) 1 =
      -41 / 2 + (wSlitHalfQ : ℝ) := by
    rw [c2p_mk_1]; push_cast; ring
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC0, zero_add, hx1]
    nlinarith only [ht0, ht1, htx]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC1, hty, hy1]; ring

/-- Helper: points on the bottom slit edge have `x ≤ -3210` and `y = -41/2 - wSlitHalfQ`. -/
lemma frameBotSlit_props (W : PairedReturnWord) {i : ZMod (framePolyM W + 3)}
    (hi : i.val = 4 * gearQuarterCount (gearRadiusNat W) + 22) {x : Plane}
    (hx : x ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex)) :
    x 0 ≤ -3210 ∧ x 1 = -41 / 2 - (wSlitHalfQ : ℝ) := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hi1 : (i + 1).val = 0 := by rw [framePolyM_val_add1, if_neg (by omega)]
  rw [frameVert_chamber_eq W i (by omega), frameVert_gear_eq' W (i + 1) (by omega), hi1] at hx
  have hc21 : (⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
      by have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt; omega⟩ : Fin 22) =
      ⟨21, by omega⟩ := Fin.ext (by dsimp; omega)
  have h0pt : gearArcPt (gearRadiusNat W) 0 = c2p (slitGearBotQ (gearRadiusNat W)).toComplex := by
    simp [gearArcPt]
  have hv21 : frameChamberVertsQ W ⟨21, by omega⟩ = ⟨-3210, -41 / 2 - wSlitHalfQ⟩ := rfl
  rw [hc21, h0pt, hv21, segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by rw [gearCenterQ, c2p_mk_0]; norm_num
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by rw [gearCenterQ, c2p_mk_1]; norm_num
  have hbx : (c2p (slitGearBotQ (gearRadiusNat W)).toComplex) 0 < -3210 := (slitGear_x_lt hR_ge).2
  have hby := slitGearBotQ_im (gearRadiusNat W)
  have hx0 : (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex) 0 = -3210 := by
    rw [c2p_mk_0]; norm_num
  have hy0 : (c2p (⟨-3210, -41 / 2 - wSlitHalfQ⟩ : GaussianRat).toComplex) 1 =
      -41 / 2 - (wSlitHalfQ : ℝ) := by
    rw [c2p_mk_1]; push_cast; ring
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC0, zero_add, hx0]
    nlinarith only [ht0, ht1, hbx]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC1, hby, hy0]; ring

private lemma seg_add_y_lt_contra {C a b x : Plane} {c : ℝ}
    (hx : x ∈ segment ℝ (C + a) (C + b)) (hx1 : x 1 = C 1 + c)
    (ha : a 1 < c) (hb : b 1 < c) : False := by
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx1
  have ha' : a.ofLp 1 < c := ha; have hb' : b.ofLp 1 < c := hb
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · linarith
  · rcases eq_or_lt_of_le ht1 with rfl | ht1' <;> nlinarith

private lemma seg_add_y_gt_contra {C a b x : Plane} {c : ℝ}
    (hx : x ∈ segment ℝ (C + a) (C + b)) (hx1 : x 1 = C 1 + c)
    (ha : c < a 1) (hb : c < b 1) : False := by
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx1
  have ha' : c < a.ofLp 1 := ha; have hb' : c < b.ofLp 1 := hb
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · linarith
  · rcases eq_or_lt_of_le ht1 with rfl | ht1' <;> nlinarith

private lemma seg_add_x_pos_contra {C a b x : Plane}
    (hx : x ∈ segment ℝ (C + a) (C + b)) (hC0 : C 0 = 0) (hx0 : x 0 ≤ -3210)
    (ha : 0 < a 0) (hb : 0 < b 0) : False := by
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx0
  have hC0' : C.ofLp 0 = 0 := hC0
  have ha' : 0 < a.ofLp 0 := ha; have hb' : 0 < b.ofLp 0 := hb
  rw [hC0', zero_add, zero_add] at hx0
  nlinarith

/-- Non-adjacent edges of `framePoly W` with `i.val < j.val` are disjoint. -/
lemma framePoly_nonadj_disjoint_lt (W : PairedReturnWord) {i j : ZMod (framePolyM W + 3)}
    (hij : i.val < j.val) (hj_ne : j ≠ i + 1) (hi_ne : i ≠ j + 1) :
    Disjoint (segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex))
             (segment ℝ (c2p (frameVertQ W j).toComplex) (c2p (frameVertQ W (j + 1)).toComplex)) := by
  have hM : framePolyM W + 3 = 4 * gearQuarterCount (gearRadiusNat W) + 23 := rfl
  have hR_ge : 100000 ≤ gearRadiusNat W := gearRadiusNat_ge W
  have hR : 1 ≤ gearRadiusNat W := by omega
  have hKpos : 0 < gearQuarterCount (gearRadiusNat W) := gearQuarterCount_pos hR
  have hC0 : (c2p gearCenterQ.toComplex) 0 = 0 := by simp [c2p, gearCenterQ, GaussianRat.toComplex]
  have hC1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by
    simp [c2p, gearCenterQ, GaussianRat.toComplex]
  have hws_pos : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
  have hi_ltM : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt
  have hj_ltM : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := j.val_lt
  have hgap : i.val + 1 < j.val := by
    by_contra h
    have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
    exact hj_ne ((ZMod.val_injective (framePolyM W + 3)) (by omega))
  have hnotwrap : ¬ (i.val = 0 ∧ j.val = 4 * gearQuarterCount (gearRadiusNat W) + 22) := by
    rintro ⟨hi0, hjlast⟩
    have hj1 : (j + 1).val = 0 := by rw [framePolyM_val_add1, if_neg (by omega)]
    exact hi_ne ((ZMod.val_injective (framePolyM W + 3)) (by omega))
  by_cases hi_g : i.val < 4 * gearQuarterCount (gearRadiusNat W)
  · have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
    rw [frameVert_gear_eq' W i (by omega), frameVert_gear_eq' W (i + 1) (by omega), hi1]
    by_cases hj_g : j.val < 4 * gearQuarterCount (gearRadiusNat W)
    · have hj1 : (j + 1).val = j.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
      rw [frameVert_gear_eq' W j (by omega), frameVert_gear_eq' W (j + 1) (by omega), hj1,
          Set.disjoint_left]
      intro x hxi hxj
      have hi_ub := (gearArcPt_edge_arg_bounds hR hi_g (segment_add_left_sub hxi)).2
      have hj_lb := (gearArcPt_edge_arg_bounds hR hj_g (segment_add_left_sub hxj)).1
      have hlt := gearArcPt_arg_strictMono hR hgap (by omega)
      linarith
    · by_cases hj_ts : j.val = 4 * gearQuarterCount (gearRadiusNat W)
      · rw [Set.disjoint_left]
        intro x hxi hxj
        obtain ⟨hx0, hx1⟩ := frameTopSlit_props W hj_ts hxj
        have hx1' : x 1 = (c2p gearCenterQ.toComplex) 1 + (wSlitHalfQ : ℝ) := by rw [hC1]; exact hx1
        by_cases hi_lo : i.val + 1 ≤ 2 * gearQuarterCount (gearRadiusNat W)
        · have hy0 : (gearArcPt (gearRadiusNat W) i.val) 1 < (wSlitHalfQ : ℝ) := by
            by_cases h0 : i.val = 0
            · rw [h0, show gearArcPt (gearRadiusNat W) 0 = c2p (slitGearBotQ (gearRadiusNat W)).toComplex by simp [gearArcPt], slitGearBotQ_im]
              linarith only [hws_pos]
            · exact lt_trans (gearArcPt_lower_y_lt hR (j := i.val) (by omega) (by omega)) (by linarith only [hws_pos])
          have hy1 : (gearArcPt (gearRadiusNat W) (i.val + 1)) 1 < (wSlitHalfQ : ℝ) := by
            by_cases h2K : i.val + 1 = 2 * gearQuarterCount (gearRadiusNat W)
            · rw [h2K]
              have : gearArcPt (gearRadiusNat W) (2 * gearQuarterCount (gearRadiusNat W)) =
                  gearVert (gearRadiusNat W) 0 := by
                unfold gearArcPt; rw [if_neg (by omega), if_pos (by omega)]
                rw [show (2 * gearQuarterCount (gearRadiusNat W) +
                    2 * gearQuarterCount (gearRadiusNat W)) %
                    (4 * gearQuarterCount (gearRadiusNat W)) = 0 by
                  rw [show 2 * gearQuarterCount (gearRadiusNat W) +
                    2 * gearQuarterCount (gearRadiusNat W) =
                    4 * gearQuarterCount (gearRadiusNat W) by omega, Nat.mod_self]]
              rw [this]; simp [gearVert, gearDir, quarterTurn, cayleyUnit]; unfold wSlitHalfQ; norm_num
            · exact lt_trans (gearArcPt_lower_y_lt hR (j := i.val + 1) (by omega) (by omega)) (by linarith only [hws_pos])
          exact seg_add_y_lt_contra hxi hx1' hy0 hy1
        · by_cases hi_eq2K : i.val = 2 * gearQuarterCount (gearRadiusNat W)
          · have hx_p := gearArcPt_right_x_pos hR
            have hxa : 0 < (gearArcPt (gearRadiusNat W) i.val) 0 := by rw [hi_eq2K]; exact hx_p.2.1
            have hxb : 0 < (gearArcPt (gearRadiusNat W) (i.val + 1)) 0 := by rw [hi_eq2K]; exact hx_p.2.2
            exact seg_add_x_pos_contra hxi hC0 hx0 hxa hxb
          · exact seg_add_y_gt_contra hxi hx1'
              (gearArcPt_upper_y_gt hR (j := i.val) (by omega) (by omega))
              (gearArcPt_upper_y_gt hR (j := i.val + 1) (by omega) (by omega))
      · by_cases hj_ch : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 22
        · have hj1 : (j + 1).val = j.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
          rw [frameVert_chamber_eq W j (by omega), frameVert_chamber_eq W (j + 1) (by omega),
              Set.disjoint_left]
          intro x hxi hxj
          have h1 := frameGear_norm_edge W hi_g hxi
          set k : Fin 21 := ⟨j.val - (4 * gearQuarterCount (gearRadiusNat W) + 1), by omega⟩
          have ha' : (⟨j.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
              by have hlt : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := j.val_lt; omega⟩ : Fin 22) =
              ⟨k.1, by omega⟩ := rfl
          have hb' : (⟨(j + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
              by have hlt : (j + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (j + 1).val_lt; omega⟩ : Fin 22) =
              ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ := Fin.ext (by dsimp [k]; rw [hj1]; omega)
          rw [ha', hb'] at hxj
          have h2 := frameChamber_norm_edge W k hxj
          linarith
        · have hj_last : j.val = 4 * gearQuarterCount (gearRadiusNat W) + 22 := by omega
          have hi_pos : 1 ≤ i.val := by by_contra h; exact hnotwrap ⟨by omega, hj_last⟩
          rw [Set.disjoint_left]
          intro x hxi hxj
          obtain ⟨hx0, hx1⟩ := frameBotSlit_props W hj_last hxj
          have hx1' : x 1 = (c2p gearCenterQ.toComplex) 1 + -(wSlitHalfQ : ℝ) := by rw [hC1, ← sub_eq_add_neg]; exact hx1
          by_cases hi_hi : 2 * gearQuarterCount (gearRadiusNat W) ≤ i.val
          · have hy0 : -(wSlitHalfQ : ℝ) < (gearArcPt (gearRadiusNat W) i.val) 1 := by
              by_cases h2K : i.val = 2 * gearQuarterCount (gearRadiusNat W)
              · rw [h2K]
                have : gearArcPt (gearRadiusNat W) (2 * gearQuarterCount (gearRadiusNat W)) =
                    gearVert (gearRadiusNat W) 0 := by
                  unfold gearArcPt; rw [if_neg (by omega), if_pos (by omega)]
                  rw [show (2 * gearQuarterCount (gearRadiusNat W) +
                      2 * gearQuarterCount (gearRadiusNat W)) %
                      (4 * gearQuarterCount (gearRadiusNat W)) = 0 by
                    rw [show 2 * gearQuarterCount (gearRadiusNat W) +
                      2 * gearQuarterCount (gearRadiusNat W) =
                      4 * gearQuarterCount (gearRadiusNat W) by omega, Nat.mod_self]]
                rw [this]; simp [gearVert, gearDir, quarterTurn, cayleyUnit]; unfold wSlitHalfQ; norm_num
              · exact lt_trans (by linarith only [hws_pos]) (gearArcPt_upper_y_gt hR (j := i.val) (by omega) (by omega))
            have hy1 : -(wSlitHalfQ : ℝ) < (gearArcPt (gearRadiusNat W) (i.val + 1)) 1 := by
              by_cases h4K : i.val + 1 = 4 * gearQuarterCount (gearRadiusNat W)
              · rw [h4K]
                have : gearArcPt (gearRadiusNat W) (4 * gearQuarterCount (gearRadiusNat W)) =
                    c2p (slitGearTopQ (gearRadiusNat W)).toComplex := by
                  unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega)]
                rw [this, slitGearTopQ_im]; linarith only [hws_pos]
              · exact lt_trans (by linarith only [hws_pos]) (gearArcPt_upper_y_gt hR (j := i.val + 1) (by omega) (by omega))
            exact seg_add_y_gt_contra hxi hx1' hy0 hy1
          · by_cases hi_eq : i.val = 2 * gearQuarterCount (gearRadiusNat W) - 1
            · have hx_p := gearArcPt_right_x_pos hR
              have hxa : 0 < (gearArcPt (gearRadiusNat W) i.val) 0 := by rw [hi_eq]; exact hx_p.1
              have hxb : 0 < (gearArcPt (gearRadiusNat W) (i.val + 1)) 0 := by
                rw [show i.val + 1 = 2 * gearQuarterCount (gearRadiusNat W) by omega]; exact hx_p.2.1
              exact seg_add_x_pos_contra hxi hC0 hx0 hxa hxb
            · exact seg_add_y_lt_contra hxi hx1'
                (gearArcPt_lower_y_lt hR (j := i.val) (by omega) (by omega))
                (gearArcPt_lower_y_lt hR (j := i.val + 1) (by omega) (by omega))
  · by_cases hi_ts : i.val = 4 * gearQuarterCount (gearRadiusNat W)
    · by_cases hj_ch : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 22
      · have hj1 : (j + 1).val = j.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
        rw [frameVert_chamber_eq W j (by omega), frameVert_chamber_eq W (j + 1) (by omega),
            Set.disjoint_left]
        intro x hxi hxj
        obtain ⟨hx0, hx1⟩ := frameTopSlit_props W hi_ts hxi
        set k : Fin 21 := ⟨j.val - (4 * gearQuarterCount (gearRadiusNat W) + 1), by omega⟩
        have ha' : (⟨j.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
            by have hlt : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := j.val_lt; omega⟩ : Fin 22) =
            ⟨k.1, by omega⟩ := rfl
        have hb' : (⟨(j + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
            by have hlt : (j + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (j + 1).val_lt; omega⟩ : Fin 22) =
            ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ := Fin.ext (by dsimp [k]; rw [hj1]; omega)
        rw [ha', hb'] at hxj
        exact frameChamber_disjoint_topSlit W k (by dsimp [k]; omega) hx0 hx1 hxj
      · have hj_last : j.val = 4 * gearQuarterCount (gearRadiusNat W) + 22 := by omega
        rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 := (frameTopSlit_props W hi_ts hxi).2
        have h2 := (frameBotSlit_props W hj_last hxj).2
        linarith
    · have hi_ch : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 22 := by omega
      have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
      rw [frameVert_chamber_eq W i (by omega), frameVert_chamber_eq W (i + 1) (by omega)]
      set ki : Fin 21 := ⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1), by omega⟩
      have hai : (⟨i.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
          by have hlt : i.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := i.val_lt; omega⟩ : Fin 22) =
          ⟨ki.1, by omega⟩ := rfl
      have hbi : (⟨(i + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
          by have hlt : (i + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (i + 1).val_lt; omega⟩ : Fin 22) =
          ⟨ki.1 + 1, Nat.succ_lt_succ ki.isLt⟩ := Fin.ext (by dsimp [ki]; rw [hi1]; omega)
      rw [hai, hbi]
      by_cases hj_ch : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 22
      · have hj1 : (j + 1).val = j.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
        rw [frameVert_chamber_eq W j (by omega), frameVert_chamber_eq W (j + 1) (by omega)]
        set kj : Fin 21 := ⟨j.val - (4 * gearQuarterCount (gearRadiusNat W) + 1), by omega⟩
        have haj : (⟨j.val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
            by have hlt : j.val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := j.val_lt; omega⟩ : Fin 22) =
            ⟨kj.1, by omega⟩ := rfl
        have hbj : (⟨(j + 1).val - (4 * gearQuarterCount (gearRadiusNat W) + 1),
            by have hlt : (j + 1).val < 4 * gearQuarterCount (gearRadiusNat W) + 23 := (j + 1).val_lt; omega⟩ : Fin 22) =
            ⟨kj.1 + 1, Nat.succ_lt_succ kj.isLt⟩ := Fin.ext (by dsimp [kj]; rw [hj1]; omega)
        rw [haj, hbj]
        exact frameChamber_edges_disjoint W (by dsimp [ki, kj]; omega)
      · have hj_last : j.val = 4 * gearQuarterCount (gearRadiusNat W) + 22 := by omega
        rw [Set.disjoint_left]
        intro x hxi hxj
        obtain ⟨hx0, hx1⟩ := frameBotSlit_props W hj_last hxj
        exact frameChamber_disjoint_botSlit W ki (by dsimp [ki]; omega) hx0 hx1 hxi

/-- Generic constructor for `Schoenflies.ClosedPolygon m` from vertex injectivity, non-collinearity
at every corner, and pairwise disjointness of non-adjacent edges (`i.val < j.val`). -/
noncomputable def mkClosedPolygon {m : ℕ} (v : ZMod (m + 3) → Plane)
    (hinj : Function.Injective v)
    (hcorner : ∀ i : ZMod (m + 3), Plane.det (v (i - 1) - v i) (v (i + 1) - v i) ≠ 0)
    (hdisj : ∀ {i j : ZMod (m + 3)}, i.val < j.val → j ≠ i + 1 → i ≠ j + 1 →
      Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))) :
    Schoenflies.ClosedPolygon m where
  vertex := v
  vertex_inj := hinj
  edges_meet i j hij := by
    by_cases h1 : j = i + 1
    · subst h1
      have hdet := hcorner (i + 1)
      rw [add_sub_cancel_right] at hdet
      intro x hx
      exact Or.inr (Set.mem_singleton_iff.mp (segment_inter_adjacent_of_det_ne_zero hdet hx))
    · by_cases h2 : i = j + 1
      · subst h2
        have hdet := hcorner (j + 1)
        rw [add_sub_cancel_right] at hdet
        intro x hx
        exact Or.inl (Set.mem_singleton_iff.mp (segment_inter_adjacent_of_det_ne_zero hdet ⟨hx.2, hx.1⟩))
      · have hne : i.val ≠ j.val := fun h => hij ((ZMod.val_injective (m + 3)) h)
        have hd : Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1))) := by
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact hdisj h h1 h2
          · exact (hdisj h h2 h1).symm
        intro x hx
        exact absurd hx.2 (Set.disjoint_left.mp hd hx.1)
  corner := hcorner

/-- `frameVertQ W` defines a valid `Schoenflies.ClosedPolygon (framePolyM W)`. -/
noncomputable def framePoly_closed (W : PairedReturnWord) :
    Schoenflies.ClosedPolygon (framePolyM W) :=
  mkClosedPolygon
    (fun i => c2p (frameVertQ W i).toComplex)
    (framePoly_inj W)
    (framePoly_corner W)
    (fun h h1 h2 => framePoly_nonadj_disjoint_lt W h h1 h2)

lemma c2p_eq_ratPointToPlane (q : GaussianRat) :
    c2p q.toComplex = ratPointToPlane (q.re, q.im) := by
  ext k; fin_cases k <;> rfl

/-- The frame rational simple polygon `framePoly W hW` (computable). -/
def framePoly (W : PairedReturnWord) (_hW : PairedDataSetting W) : RatSimplePolygon where
  m := framePolyM W
  verts i := ((frameVertQ W i).re, (frameVertQ W i).im)
  isSimple := ⟨framePoly_closed W, fun i => c2p_eq_ratPointToPlane (frameVertQ W i)⟩

@[simp] lemma framePoly_poly (W : PairedReturnWord) (hW : PairedDataSetting W) :
    (framePoly W hW).poly = framePoly_closed W :=
  (framePoly W hW).poly_eq (framePoly_closed W) fun i => c2p_eq_ratPointToPlane (frameVertQ W i)

/-! ### Section 4e: Polynomial Bit-Size Bound for `framePoly` and `VPort.tunedVert` -/

lemma word_n_le_bitSize (W : PairedReturnWord) : W.n ≤ Sized.bitSize W := by
  change W.n ≤ 1 + W.n + gaussianRatBitLen W.tau0 + _
  omega

lemma gaussianRatBitLen_ofIntPair_le (p : ℤ × ℤ) :
    gaussianRatBitLen (GaussianRat.ofIntPair p) ≤ intBitLen p.1 + intBitLen p.2 + 4 := by
  unfold gaussianRatBitLen GaussianRat.ofIntPair ratBitLen
  have h1 : ((p.1 : ℚ)).num = p.1 := Rat.num_intCast p.1
  have h2 : ((p.1 : ℚ)).den = 1 := Rat.den_intCast p.1
  have h3 : ((p.2 : ℚ)).num = p.2 := Rat.num_intCast p.2
  have h4 : ((p.2 : ℚ)).den = 1 := Rat.den_intCast p.2
  rw [h1, h2, h3, h4]
  have hn1 : natBitLen 1 = 1 := by decide
  omega

lemma gaussianRatBitLen_tunedVert_const (P : VPort.Prototype7) :
    ∃ C : ℕ, ∀ (a g : GaussianRat) (k : Fin 7),
      gaussianRatBitLen (VPort.tunedVert P a g k) ≤
        C * (gaussianRatBitLen a + gaussianRatBitLen g + 1) := by
  let f : Fin 7 → ℕ := fun j =>
    intBitLen (P.supports j).n.1 + intBitLen (P.supports j).n.2 + 4 + ratBitLen (VPort.tunedRhs P j)
  let B_sup : ℕ := ∑ j : Fin 7, f j
  let B10 : ℕ := ratBitLen (10 : ℚ)
  refine ⟨200 * (B_sup + B10 + 10), fun a g k => ?_⟩
  have hf_le : ∀ j : Fin 7, f j ≤ B_sup := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hnorm : ∀ j : Fin 7,
      gaussianRatBitLen (VPort.tunedNormal P a g j) ≤
        4 * (gaussianRatBitLen a + gaussianRatBitLen g) + 4 * B_sup := by
    intro j
    have hsup : f j ≤ B_sup := hf_le j
    dsimp only [f] at hsup
    unfold VPort.tunedNormal; dsimp only
    have hof := gaussianRatBitLen_ofIntPair_le (P.supports j).n
    split_ifs
    · have hm := gaussianRatBitLen_mul_le a (GaussianRat.ofIntPair (P.supports j).n); omega
    · have hm := gaussianRatBitLen_mul_le g (GaussianRat.ofIntPair (P.supports j).n); omega
  have hli := ratBitLen_ratLineIntersect_le
    (VPort.tunedNormal P a g (VPort.prev7 k)) (VPort.tunedNormal P a g k)
    (VPort.tunedRhs P (VPort.prev7 k)) (VPort.tunedRhs P k)
  have h1 := hnorm (VPort.prev7 k)
  have h2 := hnorm k
  have hs1 : ratBitLen (VPort.tunedRhs P (VPort.prev7 k)) ≤ B_sup := by
    have := hf_le (VPort.prev7 k); dsimp only [f] at this; omega
  have hs2 : ratBitLen (VPort.tunedRhs P k) ≤ B_sup := by
    have := hf_le k; dsimp only [f] at this; omega
  unfold VPort.tunedVert VPort.tunedVertUnscaled gaussianRatBitLen
  dsimp only
  have hre := ratBitLen_div_le (VPort.ratLineIntersect (VPort.tunedNormal P a g (VPort.prev7 k))
    (VPort.tunedNormal P a g k) (VPort.tunedRhs P (VPort.prev7 k)) (VPort.tunedRhs P k)).re 10
  have him := ratBitLen_div_le (VPort.ratLineIntersect (VPort.tunedNormal P a g (VPort.prev7 k))
    (VPort.tunedNormal P a g k) (VPort.tunedRhs P (VPort.prev7 k)) (VPort.tunedRhs P k)).im 10
  unfold gaussianRatBitLen at hli h1 h2
  have hB10 : ratBitLen (10 : ℚ) = B10 := rfl
  rw [hB10] at hre him
  nlinarith

lemma gaussianRatBitLen_tagRotQ_le (W : PairedReturnWord) {m : ℕ} (hm : m ≤ 4 * W.n + 4) :
    gaussianRatBitLen (tagRotQ W m) ≤ 100 * (natBitLen (W.n + 1) + 40) := by
  unfold tagRotQ epsQ
  have h1 := ratBitLen_cayley_le ((m : ℚ) * ((10 ^ 7 * (2 * W.n + 2) : ℕ) : ℚ)⁻¹)
  have hm_le : ratBitLen (m : ℚ) ≤ natBitLen m + 2 := ratBitLen_natCast_le m
  have hm_bl : natBitLen m ≤ natBitLen (4 * W.n + 4) := natBitLen_mono hm
  have hm_bl2 : natBitLen (4 * W.n + 4) ≤ natBitLen 4 + natBitLen (W.n + 1) := by
    rw [show 4 * W.n + 4 = 4 * (W.n + 1) by ring]; exact natBitLen_mul_le 4 (W.n + 1)
  have hden_le : ratBitLen ((10 ^ 7 * (2 * W.n + 2) : ℕ) : ℚ)⁻¹ ≤
      natBitLen (10 ^ 7 * (2 * W.n + 2)) + 3 := by
    have := ratBitLen_inv_le ((10 ^ 7 * (2 * W.n + 2) : ℕ) : ℚ)
    have := ratBitLen_natCast_le (10 ^ 7 * (2 * W.n + 2))
    omega
  have hden_bl : natBitLen (10 ^ 7 * (2 * W.n + 2)) ≤ natBitLen (10 ^ 7) + natBitLen 2 + natBitLen (W.n + 1) := by
    calc natBitLen (10 ^ 7 * (2 * W.n + 2))
        ≤ natBitLen (10 ^ 7) + natBitLen (2 * (W.n + 1)) := by
          rw [show 2 * W.n + 2 = 2 * (W.n + 1) by ring]; exact natBitLen_mul_le _ _
      _ ≤ natBitLen (10 ^ 7) + (natBitLen 2 + natBitLen (W.n + 1)) := by
          have := natBitLen_mul_le 2 (W.n + 1); omega
      _ = _ := by ring
  have hmul := ratBitLen_mul_le (m : ℚ) ((10 ^ 7 * (2 * W.n + 2) : ℕ) : ℚ)⁻¹
  have hc4 : natBitLen 4 ≤ 4 := by decide
  have hc2 : natBitLen 2 ≤ 3 := by decide
  have hc7 : natBitLen (10 ^ 7) ≤ 25 := by decide
  omega

lemma gaussianRatBitLen_gearVertQ_le :
    ∃ C : ℕ, ∀ (R j : ℕ), 1 ≤ R → gaussianRatBitLen (gearVertQ R j) ≤ 100 * natBitLen R + C := by
  let B_dt : ℕ := ratBitLen (2 / 10 ^ 6 : ℚ)
  refine ⟨2200 + 4 * B_dt, fun R j hR => ?_⟩
  have hKpos : 0 < gearQuarterCount R := gearQuarterCount_pos hR
  have hK_bl : natBitLen (gearQuarterCount R) ≤ natBitLen R + 28 := by
    unfold gearQuarterCount
    have h1 := natBitLen_mul_le (10 ^ 8) R
    have h2 : natBitLen (10 ^ 8) ≤ 28 := by decide
    omega
  have hrad : ratBitLen (gearRadiusQ R j) ≤ 2 * natBitLen R + 2 * B_dt + 10 := by
    unfold gearRadiusQ
    split_ifs
    · have := ratBitLen_natCast_le R; omega
    · have h1 := ratBitLen_sub_le (R : ℚ) (2 / 10 ^ 6)
      have h2 := ratBitLen_natCast_le R
      have hB : ratBitLen (2 / 10 ^ 6 : ℚ) = B_dt := rfl
      rw [hB] at h1; omega
  have hdir : gaussianRatBitLen (gearDirQ (gearQuarterCount R) j) ≤
      64 * natBitLen (gearQuarterCount R) + 200 := by
    unfold gearDirQ
    set q := ((j % gearQuarterCount R : ℕ) : ℚ) / (gearQuarterCount R : ℚ)
    have hq_bl : ratBitLen q ≤ 2 * natBitLen (gearQuarterCount R) + 5 := by
      have hd := ratBitLen_div_le ((j % gearQuarterCount R : ℕ) : ℚ) (gearQuarterCount R : ℚ)
      have h1 := ratBitLen_natCast_le (j % gearQuarterCount R)
      have h2 := ratBitLen_natCast_le (gearQuarterCount R)
      have hrem : natBitLen (j % gearQuarterCount R) ≤ natBitLen (gearQuarterCount R) :=
        natBitLen_mono (le_of_lt (Nat.mod_lt j hKpos))
      change ratBitLen (((j % gearQuarterCount R : ℕ) : ℚ) / (gearQuarterCount R : ℚ)) ≤ _
      omega
    have hcay := ratBitLen_cayley_le q
    unfold quarterTurnQ gaussianRatBitLen at hcay ⊢
    have hmod4 : j / gearQuarterCount R % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize j / gearQuarterCount R % 4 = r at hmod4 ⊢
    interval_cases r
    · simp only; omega
    · simp only; rw [ratBitLen_neg]; omega
    · change ratBitLen (-(GaussianRat.cayley q).re) + ratBitLen (-(GaussianRat.cayley q).im) ≤ _
      rw [ratBitLen_neg, ratBitLen_neg]; omega
    · simp only; rw [ratBitLen_neg]; omega
  unfold gearVertQ gaussianRatBitLen
  dsimp only
  have hre := ratBitLen_mul_le (gearRadiusQ R j) (gearDirQ (gearQuarterCount R) j).re
  have him := ratBitLen_mul_le (gearRadiusQ R j) (gearDirQ (gearQuarterCount R) j).im
  unfold gaussianRatBitLen at hdir
  omega

private def frameConstList : List ℚ :=
  [gearCenterQ.re, gearCenterQ.im, wSlitHalfQ, rootApexQ.re, rootApexQ.im,
   1, 0, -3210, 3210, -41 / 2 + wSlitHalfQ, -41 / 2 - wSlitHalfQ, -21,
   -201202 / 100, -7998 / 1000, -2002 / 1000, 2002 / 1000, 7998 / 1000,
   17978 / 1000, -2012022 / 1000, 1798 / 100, -2029978 / 1000, -202998 / 100]

private lemma frameConst_bitLen_bound :
    ∃ B : ℕ, 1000 ≤ B ∧ ∀ q ∈ frameConstList, ratBitLen q ≤ B :=
  ⟨(frameConstList.map ratBitLen).sum + 1000, Nat.le_add_left _ _, fun q hq =>
    Nat.le_trans (List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)) (Nat.le_add_right _ _)⟩

private lemma ratSimplePolygon_bitSize_le (P : RatSimplePolygon) (B : ℕ)
    (hB : ∀ i : ZMod (P.m + 3), ratBitLen (P.verts i).1 + ratBitLen (P.verts i).2 ≤ B) :
    Sized.bitSize P ≤ (P.m + 3) + (P.m + 3) * B := by
  show RatSimplePolygon.bitSize P ≤ _
  unfold RatSimplePolygon.bitSize
  have hsum : ∑ i : Fin (P.m + 3),
      (ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).1 +
       ratBitLen (P.verts (i.1 : ZMod (P.m + 3))).2) ≤ (P.m + 3) * B := by
    calc _ ≤ ∑ _i : Fin (P.m + 3), B := Finset.sum_le_sum fun i _ => hB (i.1 : ZMod (P.m + 3))
      _ = (P.m + 3) * B := by simp
  exact Nat.add_le_add_left hsum _

private lemma frameChamber_bitLen_le :
    ∃ B_c : ℕ, 1 ≤ B_c ∧ ∀ (W : PairedReturnWord) (k : Fin 22),
      gaussianRatBitLen ((frameChamberList W).get k) ≤ B_c * (Sized.bitSize W + 1) := by
  obtain ⟨Cu, hCu⟩ := gaussianRatBitLen_tunedVert_const VPort.protoOutUpper
  obtain ⟨Cd, hCd⟩ := gaussianRatBitLen_tunedVert_const VPort.protoOutLower
  obtain ⟨B_const, hBc_ge, hmem_le⟩ := frameConst_bitLen_bound
  have hroot : gaussianRatBitLen rootApexQ ≤ 2 * B_const := by
    have h1 := hmem_le rootApexQ.re (by simp [frameConstList])
    have h2 := hmem_le rootApexQ.im (by simp [frameConstList])
    unfold gaussianRatBitLen; omega
  have hone : gaussianRatBitLen (1 : GaussianRat) ≤ 2 * B_const := by
    have h1 := hmem_le (1 : ℚ) (by simp [frameConstList])
    have h2 := hmem_le (0 : ℚ) (by simp [frameConstList])
    change ratBitLen (1 : ℚ) + ratBitLen (0 : ℚ) ≤ 2 * B_const; omega
  set B_c : ℕ := 20000 * (Cu + Cd + 1) * (B_const + 100)
  have hBc_def : B_c = 20000 * (Cu + Cd + 1) * (B_const + 100) := rfl
  have hBc_ge_lin : 20000 * (B_const + 100) ≤ B_c := by
    rw [hBc_def]
    calc 20000 * (B_const + 100) = 20000 * 1 * (B_const + 100) := by ring
      _ ≤ 20000 * (Cu + Cd + 1) * (B_const + 100) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  refine ⟨B_c, by omega, fun W k => ?_⟩
  set S := Sized.bitSize W
  have hWn : W.n ≤ S := word_n_le_bitSize W
  have htag1 : gaussianRatBitLen (tagRotQ W 1) ≤ 100 * (S + 42) := by
    have h1 := gaussianRatBitLen_tagRotQ_le W (m := 1) (by omega)
    have h2 : natBitLen (W.n + 1) ≤ S + 2 :=
      le_trans (natBitLen_mono (by omega : W.n + 1 ≤ S + 1)) (natBitLen_le_self_add_one (S + 1))
    omega
  have hup_le : ∀ j, gaussianRatBitLen (rootOutUpVertQ W j) ≤ B_c * (S + 1) := fun j => by
    unfold rootOutUpVertQ
    have ha := gaussianRatBitLen_add_le rootApexQ (VPort.tunedVert VPort.protoOutUpper (tagRotQ W 1) 1 j)
    have ht := hCu (tagRotQ W 1) 1 j
    have hmul1 : Cu * (100 * (S + 42) + 2 * B_const + 1) ≤
        (Cu + Cd + 1) * (4500 + 2 * B_const) * (S + 1) := by
      have h1 : 100 * (S + 42) + 2 * B_const + 1 ≤ (4500 + 2 * B_const) * (S + 1) := by nlinarith
      have h2 := Nat.mul_le_mul_left Cu h1
      have h3 := Nat.mul_le_mul_right ((4500 + 2 * B_const) * (S + 1)) (show Cu ≤ Cu + Cd + 1 by omega)
      linarith [show (Cu + Cd + 1) * ((4500 + 2 * B_const) * (S + 1)) =
        (Cu + Cd + 1) * (4500 + 2 * B_const) * (S + 1) by ring]
    have hmul2 : (Cu + Cd + 1) * (4500 + 2 * B_const) ≤ 5000 * (Cu + Cd + 1) * (B_const + 100) := by
      have : 4500 + 2 * B_const ≤ 5000 * (B_const + 100) := by omega
      have := Nat.mul_le_mul_left (Cu + Cd + 1) this
      linarith [show (Cu + Cd + 1) * (5000 * (B_const + 100)) =
        5000 * (Cu + Cd + 1) * (B_const + 100) by ring]
    have h1 : 2 * (2 * B_const + Cu * (100 * (S + 42) + 2 * B_const + 1)) ≤ B_c * (S + 1) := by
      have h3 := Nat.mul_le_mul_right (S + 1) hmul2
      have h4 : 2 * B_const ≤ 5000 * (Cu + Cd + 1) * (B_const + 100) * (S + 1) := by
        have : B_const ≤ B_c := by omega
        nlinarith only [this, hBc_def]
      rw [hBc_def]; linarith only [hmul1, h3, h4]
    nlinarith only [ha, ht, hroot, htag1, hone, h1]
  have hdn_le : ∀ j, gaussianRatBitLen (rootOutDnVertQ W j) ≤ B_c * (S + 1) := fun j => by
    unfold rootOutDnVertQ
    have ha := gaussianRatBitLen_add_le rootApexQ (VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 j)
    have ht := hCd (tagRotQ W 1) 1 j
    have hmul1 : Cd * (100 * (S + 42) + 2 * B_const + 1) ≤
        (Cu + Cd + 1) * (4500 + 2 * B_const) * (S + 1) := by
      have h1 : 100 * (S + 42) + 2 * B_const + 1 ≤ (4500 + 2 * B_const) * (S + 1) := by nlinarith
      have h2 := Nat.mul_le_mul_left Cd h1
      have h3 := Nat.mul_le_mul_right ((4500 + 2 * B_const) * (S + 1)) (show Cd ≤ Cu + Cd + 1 by omega)
      linarith [show (Cu + Cd + 1) * ((4500 + 2 * B_const) * (S + 1)) =
        (Cu + Cd + 1) * (4500 + 2 * B_const) * (S + 1) by ring]
    have hmul2 : (Cu + Cd + 1) * (4500 + 2 * B_const) ≤ 5000 * (Cu + Cd + 1) * (B_const + 100) := by
      have : 4500 + 2 * B_const ≤ 5000 * (B_const + 100) := by omega
      have := Nat.mul_le_mul_left (Cu + Cd + 1) this
      linarith [show (Cu + Cd + 1) * (5000 * (B_const + 100)) =
        5000 * (Cu + Cd + 1) * (B_const + 100) by ring]
    have h1 : 2 * (2 * B_const + Cd * (100 * (S + 42) + 2 * B_const + 1)) ≤ B_c * (S + 1) := by
      have h3 := Nat.mul_le_mul_right (S + 1) hmul2
      have h4 : 2 * B_const ≤ 5000 * (Cu + Cd + 1) * (B_const + 100) * (S + 1) := by
        have : B_const ≤ B_c := by omega
        nlinarith only [this, hBc_def]
      rw [hBc_def]; linarith only [hmul1, h3, h4]
    nlinarith only [ha, ht, hroot, htag1, hone, h1]
  have hHtop_le : ratBitLen (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) ≤ 2 * (S + 1) + 65 := by
    have h1 := ratBitLen_natCast_le ((2 * W.n + 2) * heightNat W + 21)
    have h2 : (2 * W.n + 2) * heightNat W + 21 ≤ 64 * 10 ^ 15 * (S + 1) ^ 2 := by
      unfold heightNat; have : 2 * W.n + 2 ≤ 2 * (S + 1) := by omega
      nlinarith
    have h3 := natBitLen_mono h2
    have h4 := natBitLen_mul_le (64 * 10 ^ 15) ((S + 1) ^ 2)
    have h5 : natBitLen ((S + 1) ^ 2) ≤ 2 * natBitLen (S + 1) := by
      rw [sq]; have := natBitLen_mul_le (S + 1) (S + 1); omega
    have h6 := natBitLen_le_self_add_one (S + 1)
    have hc : natBitLen (64 * 10 ^ 15) ≤ 58 := by decide
    omega
  have hpair : ∀ a b : ℚ, a ∈ frameConstList → b ∈ frameConstList →
      gaussianRatBitLen ⟨a, b⟩ ≤ B_c * (S + 1) := fun a b ha hb => by
    have h1 := hmem_le a ha
    have h2 := hmem_le b hb
    unfold gaussianRatBitLen; dsimp only; nlinarith only [h1, h2, hBc_ge_lin]
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · have h1 := hmem_le (-3210 : ℚ) (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
    change ratBitLen (-3210 : ℚ) + ratBitLen (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) ≤ _
    nlinarith only [h1, hHtop_le, hBc_ge_lin]
  · have h1 := hmem_le (3210 : ℚ) (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
    change ratBitLen (3210 : ℚ) + ratBitLen (((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) ≤ _
    nlinarith only [h1, hHtop_le, hBc_ge_lin]
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hdn_le ⟨4, by omega⟩
  · exact hdn_le ⟨5, by omega⟩
  · exact hdn_le ⟨6, by omega⟩
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hup_le ⟨1, by omega⟩
  · exact hup_le ⟨2, by omega⟩
  · exact hup_le ⟨3, by omega⟩
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
  · exact hpair _ _ (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])
                    (by unfold frameConstList; simp only [List.mem_cons, or_true, true_or])

private lemma frameVertQ_bitLen_le :
    ∃ B_v : ℕ, 1 ≤ B_v ∧ ∀ (W : PairedReturnWord) (i : ZMod (framePolyM W + 3)),
      gaussianRatBitLen (frameVertQ W i) ≤ B_v * (Sized.bitSize W + 1) := by
  obtain ⟨B_c, hBc1, hcham⟩ := frameChamber_bitLen_le
  obtain ⟨Cg, hCg⟩ := gaussianRatBitLen_gearVertQ_le
  obtain ⟨B_const, _, hmem_le⟩ := frameConst_bitLen_bound
  have hgc : gaussianRatBitLen gearCenterQ ≤ 2 * B_const := by
    have h1 := hmem_le gearCenterQ.re (by simp [frameConstList])
    have h2 := hmem_le gearCenterQ.im (by simp [frameConstList])
    unfold gaussianRatBitLen; omega
  have hws : ratBitLen wSlitHalfQ ≤ B_const := hmem_le wSlitHalfQ (by simp [frameConstList])
  have h1q : ratBitLen (1 : ℚ) ≤ B_const := hmem_le (1 : ℚ) (by simp [frameConstList])
  set B_v : ℕ := B_c + 20000 * (B_const + Cg + 100)
  refine ⟨B_v, by omega, fun W i => ?_⟩
  set S := Sized.bitSize W
  have hWn : W.n ≤ S := word_n_le_bitSize W
  set R := gearRadiusNat W
  set K := gearQuarterCount R
  have hR1 : 1 ≤ R := gearRadiusNat_ge_one W
  have hR_le : R ≤ 64 * 10 ^ 15 * (S + 1) ^ 2 := by
    unfold R gearRadiusNat heightNat
    have h2 : 2 * W.n + 2 ≤ 2 * (S + 1) := by omega
    nlinarith
  have hR_bl : natBitLen R ≤ 2 * (S + 1) + 60 := by
    have h1 : natBitLen R ≤ natBitLen (64 * 10 ^ 15 * (S + 1) ^ 2) := natBitLen_mono hR_le
    have h2 := natBitLen_mul_le (64 * 10 ^ 15) ((S + 1) ^ 2)
    have h3 : natBitLen ((S + 1) ^ 2) ≤ 2 * natBitLen (S + 1) := by
      rw [sq]; have := natBitLen_mul_le (S + 1) (S + 1); omega
    have h4 := natBitLen_le_self_add_one (S + 1)
    have hc : natBitLen (64 * 10 ^ 15) ≤ 58 := by decide
    omega
  have hgv : ∀ j, gaussianRatBitLen (gearVertQ R j) ≤ 200 * (S + 1) + 6000 + Cg := fun j => by
    have := hCg R j hR1; omega
  have hgvCh : ∀ j, gaussianRatBitLen (gearVertChQ R j) ≤ 400 * (S + 1) + 12000 + 2 * Cg + 4 * B_const := fun j => by
    unfold gearVertChQ
    have := gaussianRatBitLen_add_le (gearVertQ R j) gearCenterQ
    have := hgv j
    omega
  have hR_rat : ratBitLen (R : ℚ) ≤ 2 * (S + 1) + 62 := by
    have := ratBitLen_natCast_le R; omega
  have hslit_le : ∀ (sg : GaussianRat), (sg = slitGearTopQ R ∨ sg = slitGearBotQ R) →
      gaussianRatBitLen (sg + gearCenterQ) ≤ 3600 * (S + 1) + 110000 + 40 * Cg + 40 * B_const := by
    intro sg hsg
    have hadd := gaussianRatBitLen_add_le sg gearCenterQ
    have hsg_le : gaussianRatBitLen sg ≤ 1600 * (S + 1) + 50000 + 16 * Cg + 16 * B_const := by
      rcases hsg with rfl | rfl
      · unfold slitGearTopQ gaussianRatBitLen; dsimp only
        have hvg := hgv (2 * gearQuarterCount R - 1); unfold gaussianRatBitLen at hvg
        have ht := ratBitLen_div_le wSlitHalfQ (gearVertQ R (2 * gearQuarterCount R - 1)).im
        have h1mt := ratBitLen_sub_le 1 (wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im)
        have hp1 := ratBitLen_mul_le (1 - wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) (-(R : ℚ))
        rw [ratBitLen_neg] at hp1
        have hp2 := ratBitLen_mul_le (wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) (gearVertQ R (2 * gearQuarterCount R - 1)).re
        have hre := ratBitLen_add_le ((1 - wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im) * -(R : ℚ))
          (wSlitHalfQ / (gearVertQ R (2 * gearQuarterCount R - 1)).im * (gearVertQ R (2 * gearQuarterCount R - 1)).re)
        omega
      · unfold slitGearBotQ gaussianRatBitLen; dsimp only
        have hvg := hgv (2 * gearQuarterCount R + 1); unfold gaussianRatBitLen at hvg
        have ht := ratBitLen_div_le (-wSlitHalfQ) (gearVertQ R (2 * gearQuarterCount R + 1)).im
        rw [ratBitLen_neg] at ht
        have h1mt := ratBitLen_sub_le 1 ((-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im)
        have hp1 := ratBitLen_mul_le (1 - (-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) (-(R : ℚ))
        rw [ratBitLen_neg] at hp1
        have hp2 := ratBitLen_mul_le ((-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) (gearVertQ R (2 * gearQuarterCount R + 1)).re
        have hre := ratBitLen_add_le ((1 - (-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im) * -(R : ℚ))
          ((-wSlitHalfQ) / (gearVertQ R (2 * gearQuarterCount R + 1)).im * (gearVertQ R (2 * gearQuarterCount R + 1)).re)
        rw [ratBitLen_neg]
        omega
    omega
  have hBv_ge : 20000 * (B_const + Cg + 100) ≤ B_v := by omega
  unfold frameVertQ; dsimp only
  split_ifs
  · have h1 := hslit_le (slitGearBotQ R) (Or.inr rfl); unfold slitGearBotChQ
    nlinarith only [h1, hBv_ge]
  · have h1 := hgvCh ((2 * K + i.val) % (4 * K))
    nlinarith only [h1, hBv_ge]
  · have h1 := hslit_le (slitGearTopQ R) (Or.inl rfl); unfold slitGearTopChQ
    nlinarith only [h1, hBv_ge]
  · have h1 := hcham W ⟨i.val - (4 * K + 1), by have hlt : i.val < 4 * K + 23 := i.val_lt; omega⟩
    exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))

private lemma framePolyM_le (W : PairedReturnWord) :
    framePolyM W + 3 ≤ (4 * 64 * 10 ^ 23 + 23) * (Sized.bitSize W + 1) ^ 2 := by
  set S := Sized.bitSize W
  have hWn : W.n ≤ S := word_n_le_bitSize W
  have h2n : 2 * W.n + 2 ≤ 2 * (S + 1) := by omega
  have hsq : (2 * W.n + 2) * (2 * W.n + 2) ≤ 4 * (S + 1) ^ 2 := by
    have := Nat.mul_le_mul h2n h2n
    linarith [show (2 * (S + 1)) * (2 * (S + 1)) = 4 * (S + 1) ^ 2 by ring]
  have hR : gearRadiusNat W ≤ 64 * 10 ^ 15 * (S + 1) ^ 2 := by
    unfold gearRadiusNat heightNat
    have h1 : 16 * (2 * W.n + 2) * (10 ^ 15 * (2 * W.n + 2)) =
        16 * 10 ^ 15 * ((2 * W.n + 2) * (2 * W.n + 2)) := by ring
    have h2 : 16 * 10 ^ 15 * (4 * (S + 1) ^ 2) = 64 * 10 ^ 15 * (S + 1) ^ 2 := by ring
    rw [h1, ← h2]
    exact Nat.mul_le_mul_left _ hsq
  have hK : gearQuarterCount (gearRadiusNat W) ≤ 64 * 10 ^ 23 * (S + 1) ^ 2 := by
    unfold gearQuarterCount
    have h1 := Nat.mul_le_mul_left (10 ^ 8) hR
    have h2 : 10 ^ 8 * (64 * 10 ^ 15 * (S + 1) ^ 2) = 64 * 10 ^ 23 * (S + 1) ^ 2 := by
      have hp : (10 : ℕ) ^ 8 * 10 ^ 15 = 10 ^ 23 := by rw [← pow_add]
      calc 10 ^ 8 * (64 * 10 ^ 15 * (S + 1) ^ 2)
          = 64 * (10 ^ 8 * 10 ^ 15) * (S + 1) ^ 2 := by ring
        _ = 64 * 10 ^ 23 * (S + 1) ^ 2 := by rw [hp]
    rwa [h2] at h1
  unfold framePolyM
  have h1 := Nat.mul_le_mul_left 4 hK
  have h2 : 23 ≤ 23 * (S + 1) ^ 2 := Nat.le_mul_of_pos_right 23 (Nat.pow_pos (Nat.succ_pos S))
  have h3 : 4 * (64 * 10 ^ 23 * (S + 1) ^ 2) + 23 * (S + 1) ^ 2 =
      (4 * 64 * 10 ^ 23 + 23) * (S + 1) ^ 2 := by ring
  calc 4 * gearQuarterCount (gearRadiusNat W) + 20 + 3
      = 4 * gearQuarterCount (gearRadiusNat W) + 23 := by omega
    _ ≤ 4 * (64 * 10 ^ 23 * (S + 1) ^ 2) + 23 * (S + 1) ^ 2 := Nat.add_le_add h1 h2
    _ = (4 * 64 * 10 ^ 23 + 23) * (S + 1) ^ 2 := h3

lemma ratSimplePolygon_bitSize_le_of_eq (P : RatSimplePolygon) (m B : ℕ)
    (hm : P.m = m) (v : ZMod (m + 3) → GaussianRat)
    (hv : ∀ i : ZMod (P.m + 3), P.verts i = ((v (hm ▸ i)).re, (v (hm ▸ i)).im))
    (hB : ∀ i : ZMod (m + 3), gaussianRatBitLen (v i) ≤ B) :
    Sized.bitSize P ≤ (m + 3) + (m + 3) * B := by
  subst hm
  exact ratSimplePolygon_bitSize_le P B fun i => by
    rw [hv i]; exact hB i

private lemma framePoly_bitSize_aux (W : PairedReturnWord) (hW : PairedDataSetting W) (B : ℕ)
    (hB : ∀ i : ZMod (framePolyM W + 3), gaussianRatBitLen (frameVertQ W i) ≤ B) :
    Sized.bitSize (framePoly W hW) ≤ (framePolyM W + 3) + (framePolyM W + 3) * B :=
  ratSimplePolygon_bitSize_le_of_eq (framePoly W hW) (framePolyM W) B rfl (frameVertQ W)
    (fun _ => rfl) hB

private lemma poly_bitSize_combine {m M0 B_v S : ℕ} (hBv : 1 ≤ B_v)
    (hm : m ≤ M0 * (S + 1) ^ 2) :
    m + m * (B_v * (S + 1)) ≤ 2 * M0 * B_v * (S + 1) ^ 3 := by
  have hsq : (S + 1) ^ 2 ≤ (S + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos S) (by omega)
  have h1 : M0 * (S + 1) ^ 2 ≤ M0 * B_v * (S + 1) ^ 3 := by
    calc M0 * (S + 1) ^ 2 = M0 * 1 * (S + 1) ^ 2 := by ring
      _ ≤ M0 * B_v * (S + 1) ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hBv) hsq
  have h2 : M0 * (S + 1) ^ 2 * (B_v * (S + 1)) = M0 * B_v * (S + 1) ^ 3 := by ring
  calc m + m * (B_v * (S + 1))
      ≤ M0 * (S + 1) ^ 2 + M0 * (S + 1) ^ 2 * (B_v * (S + 1)) :=
        Nat.add_le_add hm (Nat.mul_le_mul_right _ hm)
    _ ≤ M0 * B_v * (S + 1) ^ 3 + M0 * B_v * (S + 1) ^ 3 := by
        rw [h2]; exact Nat.add_le_add_right h1 _
    _ = 2 * M0 * B_v * (S + 1) ^ 3 := by ring

/-- Polynomial bit-size bound for `framePoly W hW`. -/
theorem framePoly_bitSize :
    ∃ C : ℕ, ∀ (W : PairedReturnWord) (hW : PairedDataSetting W),
      Sized.bitSize (framePoly W hW) ≤ C * (Sized.bitSize W + 1) ^ 3 := by
  obtain ⟨B_v, hBv_pos, hvert_le⟩ := frameVertQ_bitLen_le
  exact ⟨2 * (4 * 64 * 10 ^ 23 + 23) * B_v, fun W hW =>
    le_trans (framePoly_bitSize_aux W hW _ (hvert_le W))
      (poly_bitSize_combine hBv_pos (framePolyM_le W))⟩

/-! ### Section 4f: Jordan Separation Helpers and Frame Geometry -/

/-- Any connected set disjoint from `P.carrier` that meets `Schoenflies.outside P.poly.carrier`
lies entirely in `Schoenflies.outside P.poly.carrier` (hence is disjoint from `P.polyInt`). -/
lemma subset_outside_of_connected (P : SimplePolygon) {S : Set Plane}
    (hconn : IsConnected S) (hdisj : Disjoint S P.carrier)
    {x₀ : Plane} (hx₀S : x₀ ∈ S) (hx₀_out : x₀ ∈ Schoenflies.outside P.poly.carrier) :
    S ⊆ Schoenflies.outside P.poly.carrier := by
  have hsub : S ⊆ P.poly.carrierᶜ := Set.disjoint_left.mp hdisj
  have hcc : S ⊆ connectedComponentIn P.poly.carrierᶜ x₀ :=
    hconn.isPreconnected.subset_connectedComponentIn hx₀S hsub
  have hEq : connectedComponentIn P.poly.carrierᶜ x₀ = Schoenflies.outside P.poly.carrier :=
    P.poly.isSeparating_carrier.connectedComponentIn_eq_outside hx₀_out
  rwa [hEq] at hcc

/-- Any connected set disjoint from `P.carrier` that meets `P.polyInt` lies entirely in `P.polyInt`. -/
lemma subset_inside_of_connected (P : SimplePolygon) {S : Set Plane}
    (hconn : IsConnected S) (hdisj : Disjoint S P.carrier)
    {x₀ : Plane} (hx₀S : x₀ ∈ S) (hx₀_in : x₀ ∈ P.polyInt) :
    S ⊆ P.polyInt := by
  have hsub : S ⊆ P.poly.carrierᶜ := Set.disjoint_left.mp hdisj
  have hcc : S ⊆ connectedComponentIn P.poly.carrierᶜ x₀ :=
    hconn.isPreconnected.subset_connectedComponentIn hx₀S hsub
  have hEq : connectedComponentIn P.poly.carrierᶜ x₀ = P.polyInt :=
    P.poly.isSeparating_carrier.connectedComponentIn_eq_inside hx₀_in
  rwa [hEq] at hcc

/-- Frontier-ball witness for `P.polyInt`: if `m ∈ P.carrier`, `r > 0`, and
`Metric.ball m r \ P.carrier ⊆ U_out ∪ U_in` with `U_out ⊆ outside`, then
`Metric.ball m r ∩ U_in` contains a point of `P.polyInt`. -/
lemma mem_inside_of_frontier_ball (P : SimplePolygon) {m : Plane} (hm : m ∈ P.carrier)
    {r : ℝ} (hr : 0 < r) {U_out U_in : Set Plane}
    (hcov : Metric.ball m r \ P.carrier ⊆ U_out ∪ U_in)
    (hout : U_out ⊆ Schoenflies.outside P.poly.carrier) :
    ∃ q ∈ Metric.ball m r ∩ U_in, q ∈ P.polyInt := by
  have hcl : m ∈ closure P.polyInt := by
    rw [← P.frontier_polyInt] at hm; exact hm.1
  obtain ⟨q, hq_ball, hq_in⟩ :=
    (_root_.mem_closure_iff.mp hcl) (Metric.ball m r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hq_not_car : q ∉ P.carrier := Set.disjoint_left.mp P.disjoint_polyInt_carrier hq_in
  rcases hcov ⟨hq_ball, hq_not_car⟩ with hq_out | hq_uin
  · exact absurd (hout hq_out) (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hq_in)
  · exact ⟨q, ⟨hq_ball, hq_uin⟩, hq_in⟩

/-- The complement of a closed ball in `Plane` is connected. -/
lemma isConnected_compl_closedBall_plane (M : ℝ) :
    IsConnected (Metric.closedBall (0 : Plane) M)ᶜ := by
  by_cases hM0 : M < 0
  · have hEq : (Metric.closedBall (0 : Plane) M)ᶜ = Set.univ := by
      ext p; simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_univ,
        iff_true]; linarith [norm_nonneg p]
    rw [hEq]; exact isConnected_univ
  push Not at hM0
  set S : Set Plane := (Metric.closedBall (0 : Plane) M)ᶜ
  set R : ℝ := M + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hMR : M < R := by dsimp [R]; linarith
  have hmem_of_norm : ∀ p : Plane, M < ‖p‖ → p ∈ S := fun p hp => by
    show ¬ dist p 0 ≤ M; rw [dist_zero_right]; linarith
  have hseg_S : ∀ a b : Plane, (∀ t ∈ Set.Icc (0 : ℝ) 1, M < ‖(1 - t) • a + t • b‖) →
      JoinedIn S a b := fun a b h => by
    have hsub : segment ℝ a b ⊆ S := by
      intro x hx; rw [segment_eq_image] at hx
      rcases hx with ⟨t, ht, rfl⟩; exact hmem_of_norm _ (h t ht)
    exact ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩
      |>.joinedIn a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)).mono hsub
  have hcoord0_le : ∀ p : Plane, |p 0| ≤ ‖p‖ := fun p => by
    have := EuclideanSpace.real_norm_sq_eq p; simp only [Fin.sum_univ_two] at this
    nlinarith [sq_nonneg (p 1), norm_nonneg p, sq_abs (p 0)]
  have hcoord1_le : ∀ p : Plane, |p 1| ≤ ‖p‖ := fun p => by
    have := EuclideanSpace.real_norm_sq_eq p; simp only [Fin.sum_univ_two] at this
    nlinarith [sq_nonneg (p 0), norm_nonneg p, sq_abs (p 1)]
  have hseg_coord0 : ∀ a b : Plane, M < |a 0| → a 0 = b 0 → JoinedIn S a b := fun a b ha heq =>
    hseg_S a b fun t _ => by
      have h0 : ((1 - t) • a + t • b) 0 = a 0 := by simp [← heq]; ring
      calc M < |a 0| := ha
        _ = |((1 - t) • a + t • b) 0| := by rw [h0]
        _ ≤ ‖(1 - t) • a + t • b‖ := hcoord0_le _
  have hseg_coord1 : ∀ a b : Plane, M < |a 1| → a 1 = b 1 → JoinedIn S a b := fun a b ha heq =>
    hseg_S a b fun t _ => by
      have h1 : ((1 - t) • a + t • b) 1 = a 1 := by simp [← heq]; ring
      calc M < |a 1| := ha
        _ = |((1 - t) • a + t • b) 1| := by rw [h1]
        _ ≤ ‖(1 - t) • a + t • b‖ := hcoord1_le _
  set p0 : Plane := Plane.mk R 0
  have hp0 : p0 ∈ S := hmem_of_norm p0 (lt_of_lt_of_le (by simp [p0, abs_of_pos hR_pos, hMR]) (hcoord0_le p0))
  have hjoin_p0 : ∀ x ∈ S, JoinedIn S x p0 := by
    intro x hx
    have hxM : M < ‖x‖ := by
      change ¬ dist x 0 ≤ M at hx; rw [dist_zero_right] at hx; linarith
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hM0 hxM
    set L : ℝ := 2 * max ‖x‖ R + 2
    have hL_gtR : 2 * R < L := by dsimp [L]; linarith [le_max_right ‖x‖ R]
    have hL_gtM : M < L := by linarith
    have hL_ge_x : ‖x‖ ≤ L := by dsimp [L]; linarith [le_max_left ‖x‖ R]
    set y : Plane := (L / ‖x‖) • x
    have hxy : JoinedIn S x y := hseg_S x y fun t ⟨ht0, ht1⟩ => by
      have hcomb : (1 - t) • x + t • y = ((1 - t) + t * (L / ‖x‖)) • x := by
        dsimp [y]; rw [smul_smul, ← add_smul]
      rw [hcomb, norm_smul, Real.norm_eq_abs]
      have hge1 : 1 ≤ (1 - t) + t * (L / ‖x‖) := by
        have : 1 ≤ L / ‖x‖ := (one_le_div hx_pos).mpr hL_ge_x
        nlinarith
      rw [abs_of_pos (by linarith)]
      nlinarith
    have hy_norm : ‖y‖ = L := by
      dsimp [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hx_pos)]
      field_simp [hx_pos.ne']
    have hy_sq : (y 0) ^ 2 + (y 1) ^ 2 = L ^ 2 := by
      have := EuclideanSpace.real_norm_sq_eq y
      simp only [Fin.sum_univ_two, hy_norm] at this; linarith
    have hbig : R < |y 0| ∨ R < |y 1| := by
      by_contra h; push Not at h
      have h0 : (y 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs (y 0)]; nlinarith [abs_nonneg (y 0), h.1]
      have h1 : (y 1) ^ 2 ≤ R ^ 2 := by rw [← sq_abs (y 1)]; nlinarith [abs_nonneg (y 1), h.2]
      nlinarith
    have hyp0 : JoinedIn S y p0 := by
      rcases hbig with h0 | h1
      · rcases le_or_gt 0 (y 0) with hy0 | hy0
        · rw [abs_of_nonneg hy0] at h0
          have h1 : JoinedIn S y (Plane.mk (y 0) 0) :=
            hseg_coord0 y (Plane.mk (y 0) 0) (by rw [abs_of_nonneg hy0]; linarith) (by simp)
          have h2 : JoinedIn S (Plane.mk (y 0) 0) p0 := hseg_S _ _ fun t ⟨ht0, ht1⟩ => by
            have h0c : ((1 - t) • Plane.mk (y 0) 0 + t • p0) 0 = (1 - t) * (y 0) + t * R := by
              simp [p0]
            have hgt : M < (1 - t) * (y 0) + t * R := by nlinarith
            calc M < (1 - t) * (y 0) + t * R := hgt
              _ ≤ |((1 - t) • Plane.mk (y 0) 0 + t • p0) 0| := by rw [h0c]; exact le_abs_self _
              _ ≤ ‖(1 - t) • Plane.mk (y 0) 0 + t • p0‖ := hcoord0_le _
          exact h1.trans h2
        · rw [abs_of_neg hy0] at h0
          have h1 : JoinedIn S y (Plane.mk (y 0) L) :=
            hseg_coord0 y (Plane.mk (y 0) L) (by rw [abs_of_neg hy0]; linarith) (by simp)
          have h2 : JoinedIn S (Plane.mk (y 0) L) (Plane.mk R L) :=
            hseg_coord1 _ _ (by simp [abs_of_pos (by linarith : 0 < L), hL_gtM]) (by simp)
          have h3 : JoinedIn S (Plane.mk R L) p0 :=
            hseg_coord0 _ _ (by simp [abs_of_pos hR_pos, hMR]) (by simp [p0])
          exact (h1.trans h2).trans h3
      · have h1 : JoinedIn S y (Plane.mk R (y 1)) :=
          hseg_coord1 y (Plane.mk R (y 1)) (by linarith) (by simp)
        have h2 : JoinedIn S (Plane.mk R (y 1)) p0 :=
          hseg_coord0 _ _ (by simp [abs_of_pos hR_pos, hMR]) (by simp [p0])
        exact h1.trans h2
    exact hxy.trans hyp0
  have hpc : IsPathConnected S := ⟨p0, hp0, fun x hx => (hjoin_p0 x hx).symm⟩
  exact hpc.isConnected

/-- Any point of norm strictly greater than every vertex norm of `P` lies in `Schoenflies.outside P.poly.carrier`. -/
lemma mem_outside_of_norm_gt (P : SimplePolygon) {M : ℝ}
    (hverts : ∀ i : ZMod (P.m + 3), ‖P.poly.vertex i‖ ≤ M)
    {x : Plane} (hx : M < ‖x‖) :
    x ∈ Schoenflies.outside P.poly.carrier := by
  have hdisj : Disjoint (Metric.closedBall (0 : Plane) M)ᶜ P.carrier := by
    rw [Set.disjoint_left]
    intro p hp hpc
    change ¬ dist p 0 ≤ M at hp
    rw [dist_zero_right] at hp
    rcases Set.mem_iUnion.mp hpc with ⟨i, hi⟩
    have hsub : segment ℝ (P.poly.vertex i) (P.poly.vertex (i + 1)) ⊆ Metric.closedBall 0 M :=
      (convex_closedBall (0 : Plane) M).segment_subset
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hverts i)
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hverts (i + 1))
    have hmem := hsub hi
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hp hmem
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp P.isBounded_polyInt
  set p_far : Plane := Plane.mk (max M R + 1) 0
  have hpf_norm : max M R + 1 ≤ ‖p_far‖ := by
    have h0 : p_far 0 = max M R + 1 := rfl
    have h1 : p_far 1 = 0 := rfl
    have hsq := EuclideanSpace.real_norm_sq_eq p_far
    simp only [Fin.sum_univ_two, h0, h1] at hsq
    have hpos : 0 ≤ max M R + 1 := by
      have hm0 : 0 ≤ M := le_trans (norm_nonneg _) (hverts 0)
      linarith [le_max_left M R]
    nlinarith [norm_nonneg p_far]
  have hpf_compl : p_far ∈ (Metric.closedBall (0 : Plane) M)ᶜ := by
    show ¬ dist p_far 0 ≤ M; rw [dist_zero_right]; linarith [le_max_left M R]
  have hpf_not_in : p_far ∉ P.polyInt := fun hin => by
    have hmem := hR hin
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_right M R]
  have hpf_not_car : p_far ∉ P.carrier := Set.disjoint_left.mp hdisj hpf_compl
  have hpf_out : p_far ∈ Schoenflies.outside P.poly.carrier := by
    rcases P.poly.connectedComponentIn_eq_inside_or_outside hpf_not_car with hin | hout
    · have hmem : p_far ∈ Schoenflies.inside P.poly.carrier := hin ▸ mem_connectedComponentIn hpf_not_car
      exact absurd hmem hpf_not_in
    · exact hout ▸ mem_connectedComponentIn hpf_not_car
  have hx_compl : x ∈ (Metric.closedBall (0 : Plane) M)ᶜ := by
    show ¬ dist x 0 ≤ M; rw [dist_zero_right]; linarith
  exact subset_outside_of_connected P (isConnected_compl_closedBall_plane M) hdisj hpf_compl hpf_out hx_compl


/-- Helper: every point on a segment lies between the linear-functional values of its endpoints. -/
lemma seg_lin_bounds (f : Plane →ₗ[ℝ] ℝ) {a b x : Plane} (hx : x ∈ segment ℝ a b) :
    min (f a) (f b) ≤ f x ∧ f x ≤ max (f a) (f b) := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hmin_a : min (f a) (f b) ≤ f a := min_le_left _ _
  have hmin_b : min (f a) (f b) ≤ f b := min_le_right _ _
  have hmax_a : f a ≤ max (f a) (f b) := le_max_left _ _
  have hmax_b : f b ≤ max (f a) (f b) := le_max_right _ _
  constructor <;> nlinarith

/-! ### Section 5f: Geometric Contracts for `framePoly` and `cardPoly` -/

/-- Closed interior chamber rectangle `[-3210, 3210] × [-21, P * H + 21]`. -/
def frameClosedChamber (W : PairedReturnWord) : Set Plane :=
  {p : Plane | -3210 ≤ p 0 ∧ p 0 ≤ 3210 ∧ -21 ≤ p 1 ∧ p 1 ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21}

/-- Closed horizontal slit `(-∞, -3210] × [-41/2 - wSlitHalfQ, -41/2 + wSlitHalfQ]`. -/
def frameClosedSlit : Set Plane :=
  {p : Plane | p 0 ≤ -3210 ∧ -41 / 2 - (wSlitHalfQ : ℝ) ≤ p 1 ∧ p 1 ≤ -41 / 2 + (wSlitHalfQ : ℝ)}

/-- Open chamber void minus the root output V-port box `[-2031, -2002] × [-21, 18.5]`, union the open slit ray. -/
def frameOpenVoid (W : PairedReturnWord) : Set Plane :=
  {p : Plane | -3210 < p 0 ∧ p 0 < 3210 ∧ 18.5 < p 1 ∧ p 1 < ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21} ∪
  {p : Plane | -3210 < p 0 ∧ p 0 < -2030.5 ∧ -21 < p 1 ∧ p 1 < 19} ∪
  {p : Plane | -2001.5 < p 0 ∧ p 0 < 3210 ∧ -21 < p 1 ∧ p 1 < 19} ∪
  {p : Plane | p 0 < -3209.5 ∧ -41 / 2 - (wSlitHalfQ : ℝ) < p 1 ∧ p 1 < -41 / 2 + (wSlitHalfQ : ℝ)}

lemma isConnected_union {A B : Set Plane} (hA : IsConnected A) (hB : IsConnected B)
    (hAB : (A ∩ B).Nonempty) : IsConnected (A ∪ B) :=
  ⟨hA.nonempty.mono Set.subset_union_left, hA.isPreconnected.union' hAB hB.isPreconnected⟩

lemma convex_lin_gt (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {p : Plane | c < f p} := by
  intro a ha b hb u v hu hv huv
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
  rcases eq_or_lt_of_le hu with rfl | hup
  · have hv1 : v = 1 := by linarith
    subst hv1; simp [hb]
  · have h1 : u * c < u * f a := mul_lt_mul_of_pos_left ha hup
    have h2 : v * c ≤ v * f b := mul_le_mul_of_nonneg_left (le_of_lt hb) hv
    have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
    linarith

lemma convex_lin_lt (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {p : Plane | f p < c} := by
  have h := convex_lin_gt (-f) (-c)
  convert h using 1; ext p; simp [lt_neg]

lemma isConnected_openBox {x1 x2 y1 y2 : ℝ} (hx : x1 < x2) (hy : y1 < y2) :
    IsConnected {p : Plane | x1 < p 0 ∧ p 0 < x2 ∧ y1 < p 1 ∧ p 1 < y2} := by
  let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fy : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hconv : Convex ℝ {p : Plane | x1 < p 0 ∧ p 0 < x2 ∧ y1 < p 1 ∧ p 1 < y2} := by
    have h := ((convex_lin_gt fx x1).inter (convex_lin_lt fx x2)).inter
              ((convex_lin_gt fy y1).inter (convex_lin_lt fy y2))
    convert h using 1; ext p; simp [fx, fy, and_assoc]
  refine hconv.isConnected ⟨c2p ⟨(x1 + x2) / 2, (y1 + y2) / 2⟩, ?_⟩
  simp only [Set.mem_setOf_eq, c2p, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma isConnected_openHalfStrip {x2 y1 y2 : ℝ} (hy : y1 < y2) :
    IsConnected {p : Plane | p 0 < x2 ∧ y1 < p 1 ∧ p 1 < y2} := by
  let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fy : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hconv : Convex ℝ {p : Plane | p 0 < x2 ∧ y1 < p 1 ∧ p 1 < y2} := by
    have h := (convex_lin_lt fx x2).inter ((convex_lin_gt fy y1).inter (convex_lin_lt fy y2))
    convert h using 1; ext p; simp [fx, fy]
  refine hconv.isConnected ⟨c2p ⟨x2 - 1, (y1 + y2) / 2⟩, ?_⟩
  simp only [Set.mem_setOf_eq, c2p, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma frameOpenVoid_isConnected (W : PairedReturnWord) :
    IsConnected (frameOpenVoid W) := by
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by
    have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  have hHtop : (32021 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by nlinarith
  have hw : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
  have hA := isConnected_openBox (x1 := -3210) (x2 := 3210) (y1 := 18.5)
    (y2 := ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21) (by norm_num) (by linarith)
  have hB := isConnected_openBox (x1 := -3210) (x2 := -2030.5) (y1 := -21) (y2 := 19) (by norm_num) (by norm_num)
  have hC := isConnected_openBox (x1 := -2001.5) (x2 := 3210) (y1 := -21) (y2 := 19) (by norm_num) (by norm_num)
  have hD := isConnected_openHalfStrip (x2 := -3209.5) (y1 := -41 / 2 - (wSlitHalfQ : ℝ))
    (y2 := -41 / 2 + (wSlitHalfQ : ℝ)) (by linarith)
  have hAB := isConnected_union hA hB ⟨c2p ⟨-2500, 18.75⟩, by
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, c2p, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, by linarith⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩⟩
  have hABC := isConnected_union hAB hC ⟨c2p ⟨0, 18.75⟩, by
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, c2p, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Or.inl ⟨by norm_num, by norm_num, by norm_num, by linarith⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩⟩
  exact isConnected_union hABC hD ⟨c2p ⟨-3209.75, -41 / 2⟩, by
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, c2p, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Or.inl (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩), ⟨by norm_num, by linarith, by linarith⟩⟩⟩

/-- Helper: every chamber edge `k : Fin 21` is disjoint from `frameOpenVoid W`. -/
private lemma chamberEdgeBoxZ_disjoint_void : ∀ k : Fin 21,
    -- Disjoint from A (`-3210 < x < 3210, 18.5 < y < Htop`):
    ((chamberEdgeBoxZ k).2.1 ≤ -32100000000000 ∨ 32100000000000 ≤ (chamberEdgeBoxZ k).1 ∨
     (chamberEdgeBoxZ k).2.2.2 ≤ 185000000000 ∨ 32021 * 10 ^ 10 ≤ (chamberEdgeBoxZ k).2.2.1) ∧
    -- Disjoint from B (`-3210 < x < -2030.5, -21 < y < 19`):
    ((chamberEdgeBoxZ k).2.1 ≤ -32100000000000 ∨ -20305000000000 ≤ (chamberEdgeBoxZ k).1 ∨
     (chamberEdgeBoxZ k).2.2.2 ≤ -210000000000 ∨ 190000000000 ≤ (chamberEdgeBoxZ k).2.2.1) ∧
    -- Disjoint from C (`-2001.5 < x < 3210, -21 < y < 19`):
    ((chamberEdgeBoxZ k).2.1 ≤ -20015000000000 ∨ 32100000000000 ≤ (chamberEdgeBoxZ k).1 ∨
     (chamberEdgeBoxZ k).2.2.2 ≤ -210000000000 ∨ 190000000000 ≤ (chamberEdgeBoxZ k).2.2.1) ∧
    -- Disjoint from D (`x < -3209.5, -20.5 - 5e-10 < y < -20.5 + 5e-10`):
    (-32095000000000 ≤ (chamberEdgeBoxZ k).1 ∨
     (chamberEdgeBoxZ k).2.2.2 ≤ -205000000005 ∨ -204999999995 ≤ (chamberEdgeBoxZ k).2.2.1) := by
  decide

/-- Helper: every point on the outer gear arc has norm `≤ R`. -/
lemma gearArcPt_norm_le {R : ℕ} (hR : 1 ≤ R) (j : ℕ) :
    ‖gearArcPt R j‖ ≤ (R : ℝ) := by
  have hgv_le : ∀ m : ℕ, ‖gearVert R m‖ ≤ (R : ℝ) := by
    intro m; unfold gearVert
    rw [norm_smul, Real.norm_eq_abs, norm_gearDir, mul_one]
    have hRpos : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    rw [abs_of_nonneg (by unfold gearRadius d_tooth; split_ifs <;> linarith only [hRpos])]
    unfold gearRadius d_tooth; split_ifs <;> linarith only [hRpos]
  unfold gearArcPt
  by_cases hj0 : j = 0
  · rw [if_pos hj0]
    obtain ⟨t, ht0, ht1, hbot⟩ := slitGearBotQ_eq_combo hR
    rw [hbot]
    have h2k := hgv_le (2 * gearQuarterCount R)
    have h2k1 := hgv_le (2 * gearQuarterCount R + 1)
    calc ‖(1 - t) • gearVert R (2 * gearQuarterCount R) + t • gearVert R (2 * gearQuarterCount R + 1)‖
        ≤ ‖(1 - t) • gearVert R (2 * gearQuarterCount R)‖ + ‖t • gearVert R (2 * gearQuarterCount R + 1)‖ := norm_add_le _ _
      _ = (1 - t) * ‖gearVert R (2 * gearQuarterCount R)‖ + t * ‖gearVert R (2 * gearQuarterCount R + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [ht1]), Real.norm_of_nonneg (le_of_lt ht0)]
      _ ≤ (1 - t) * (R : ℝ) + t * (R : ℝ) := by nlinarith only [ht0, ht1, h2k, h2k1]
      _ = (R : ℝ) := by ring
  · rw [if_neg hj0]
    by_cases hjlt : j < 4 * gearQuarterCount R
    · rw [if_pos hjlt]; exact hgv_le _
    · rw [if_neg hjlt]
      obtain ⟨t, ht0, ht1, htop⟩ := slitGearTopQ_eq_combo hR
      rw [htop]
      have h2k := hgv_le (2 * gearQuarterCount R)
      have h2k1 := hgv_le (2 * gearQuarterCount R - 1)
      calc ‖(1 - t) • gearVert R (2 * gearQuarterCount R) + t • gearVert R (2 * gearQuarterCount R - 1)‖
          ≤ ‖(1 - t) • gearVert R (2 * gearQuarterCount R)‖ + ‖t • gearVert R (2 * gearQuarterCount R - 1)‖ := norm_add_le _ _
        _ = (1 - t) * ‖gearVert R (2 * gearQuarterCount R)‖ + t * ‖gearVert R (2 * gearQuarterCount R - 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [ht1]), Real.norm_of_nonneg (le_of_lt ht0)]
        _ ≤ (1 - t) * (R : ℝ) + t * (R : ℝ) := by nlinarith only [ht0, ht1, h2k, h2k1]
        _ = (R : ℝ) := by ring

/-- Helper: no gear edge intersects the open slit strip `x < -3209.5`, `|y + 41/2| < wSlitHalfQ`. -/
private lemma gearArcPt_disjoint_slit {R : ℕ} (hR : 1 ≤ R) {j : ℕ}
    (hj : j < 4 * gearQuarterCount R) {x : Plane}
    (hx : x ∈ segment ℝ (c2p gearCenterQ.toComplex + gearArcPt R j)
                        (c2p gearCenterQ.toComplex + gearArcPt R (j + 1)))
    (hx0 : x 0 < -3209.5) (hy1 : -41 / 2 - (wSlitHalfQ : ℝ) < x 1)
    (hy2 : x 1 < -41 / 2 + (wSlitHalfQ : ℝ)) : False := by
  let K := gearQuarterCount R
  have hKpos : 0 < K := gearQuarterCount_pos hR
  have hc1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by unfold gearCenterQ; change ((-41 / 2 : ℚ) : ℝ) = _; norm_num
  have hc0 : (c2p gearCenterQ.toComplex) 0 = 0 := by unfold gearCenterQ; change ((0 : ℚ) : ℝ) = 0; norm_num
  let fy : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  by_cases hj_lo : j + 1 ≤ 2 * K - 1
  · have ha : (c2p gearCenterQ.toComplex + gearArcPt R j) 1 ≤ -41 / 2 - (wSlitHalfQ : ℝ) := by
      simp only [PiLp.add_apply, hc1]
      by_cases hj0 : j = 0
      · subst hj0; unfold gearArcPt; rw [if_pos rfl, slitGearBotQ_im]; linarith only []
      · linarith only [gearArcPt_lower_y_lt hR (by omega : 1 ≤ j) (by omega : j ≤ 2 * K - 1)]
    have hb : (c2p gearCenterQ.toComplex + gearArcPt R (j + 1)) 1 ≤ -41 / 2 - (wSlitHalfQ : ℝ) := by
      simp only [PiLp.add_apply, hc1]
      linarith only [gearArcPt_lower_y_lt hR (by omega : 1 ≤ j + 1) hj_lo]
    have hseg := (seg_lin_bounds fy hx).2
    dsimp only [fy, LinearMap.coe_mk, AddHom.coe_mk] at hseg
    linarith only [hseg, max_le ha hb, hy1]
  · by_cases hj_hi : 2 * K + 1 ≤ j
    · have ha : -41 / 2 + (wSlitHalfQ : ℝ) ≤ (c2p gearCenterQ.toComplex + gearArcPt R j) 1 := by
        simp only [PiLp.add_apply, hc1]
        linarith only [gearArcPt_upper_y_gt hR hj_hi (by omega : j ≤ 4 * K - 1)]
      have hb : -41 / 2 + (wSlitHalfQ : ℝ) ≤ (c2p gearCenterQ.toComplex + gearArcPt R (j + 1)) 1 := by
        simp only [PiLp.add_apply, hc1]
        by_cases hjlast : j + 1 = 4 * K
        · rw [hjlast]; unfold gearArcPt; rw [if_neg (by omega), if_neg (by omega), slitGearTopQ_im]
        · linarith only [gearArcPt_upper_y_gt hR (by omega : 2 * K + 1 ≤ j + 1) (by omega : j + 1 ≤ 4 * K - 1)]
      have hseg := (seg_lin_bounds fy hx).1
      dsimp only [fy, LinearMap.coe_mk, AddHom.coe_mk] at hseg
      linarith only [hseg, le_min ha hb, hy2]
    · have hK2 : 2 ≤ K := by
        rcases gearQuarterCount_even R with ⟨m, hm⟩
        change K = m + m at hm
        omega
      have hright_x : ∀ m : ℕ, 2 * K - 1 ≤ m → m ≤ 2 * K + 1 →
          0 < (c2p gearCenterQ.toComplex + gearArcPt R m) 0 := by
        intro m hm1 hm2
        simp only [PiLp.add_apply, hc0, zero_add]
        have hpt : gearArcPt R m = gearVert R ((2 * K + m) % (4 * K)) := by
          unfold gearArcPt; rw [if_neg (by omega), if_pos (by omega)]
        rw [hpt, gearVert]; simp only [PiLp.smul_apply, smul_eq_mul]
        have hrad : 0 < gearRadius R ((2 * K + m) % (4 * K)) := by
          have hRpos : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          unfold gearRadius d_tooth; split_ifs <;> linarith only [hRpos]
        apply mul_pos hrad
        have hK_def : gearQuarterCount R = K := rfl
        have hKpos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
        have hcases : m = 2 * K - 1 ∨ m = 2 * K ∨ m = 2 * K + 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · have hmod : (2 * K + (2 * K - 1)) % (4 * K) = 4 * K - 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod]
          have hdiv : (4 * K - 1) / K = 3 := by
            have h1 : 4 * K - 1 = (K - 1) + K * 3 := by omega
            rw [h1, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
          have hrem : (4 * K - 1) % K = K - 1 := by
            have h1 : 4 * K - 1 = (K - 1) + K * 3 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          unfold gearDir
          rw [hK_def, hdiv, hrem]
          have ht_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) / (K : ℝ) :=
            div_pos (Nat.cast_pos.mpr (by omega)) hKpos_r
          have hqt : (quarterTurn 3 (cayleyUnit (((K - 1 : ℕ) : ℝ) / (K : ℝ)))) 0 =
              (cayleyUnit (((K - 1 : ℕ) : ℝ) / (K : ℝ))) 1 := by simp [quarterTurn]
          rw [hqt, cayleyUnit_one_coord]
          exact div_pos (by linarith only [ht_pos]) (by nlinarith only [ht_pos])
        · have hmod : (2 * K + 2 * K) % (4 * K) = 0 := by rw [show 2 * K + 2 * K = 4 * K by omega, Nat.mod_self]
          rw [hmod]; simp [gearDir, quarterTurn, cayleyUnit]
        · have hmod : (2 * K + (2 * K + 1)) % (4 * K) = 1 := by
            have h1 : 2 * K + (2 * K + 1) = 1 + 4 * K := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hdiv : 1 / K = 0 := Nat.div_eq_of_lt (by omega)
          have hrem : 1 % K = 1 := Nat.mod_eq_of_lt (by omega)
          unfold gearDir
          rw [hK_def, hdiv, hrem]
          have hqt : (quarterTurn 0 (cayleyUnit (((1 : ℕ) : ℝ) / (K : ℝ)))) 0 =
              (cayleyUnit (((1 : ℕ) : ℝ) / (K : ℝ))) 0 := rfl
          rw [hqt, cayleyUnit_zero_coord, Nat.cast_one]
          have ht0 : (0 : ℝ) ≤ (1 : ℝ) / (K : ℝ) := div_nonneg zero_le_one (le_of_lt hKpos_r)
          have ht : (1 : ℝ) / (K : ℝ) < 1 := by rw [div_lt_one hKpos_r]; exact_mod_cast (by omega : 1 < K)
          exact div_pos (by nlinarith only [ht0, ht]) (by nlinarith only [ht0])
      have hx1 := hright_x j (by omega) (by omega)
      have hx2 := hright_x (j + 1) (by omega) (by omega)
      have hseg := (seg_lin_bounds fx hx).1
      dsimp only [fx, LinearMap.coe_mk, AddHom.coe_mk] at hseg
      linarith only [hseg, le_min (le_of_lt hx1) (le_of_lt hx2), hx0]

/-- Helper: every gear edge of `framePoly W` is disjoint from `frameOpenVoid W`. -/
private lemma frameGear_disjoint_frameOpenVoid (W : PairedReturnWord) {j : ℕ}
    (hj : j < 4 * gearQuarterCount (gearRadiusNat W)) {x : Plane}
    (hx : x ∈ segment ℝ (c2p gearCenterQ.toComplex + gearArcPt (gearRadiusNat W) j)
                        (c2p gearCenterQ.toComplex + gearArcPt (gearRadiusNat W) (j + 1))) :
    x ∉ frameOpenVoid W := by
  intro hv
  have hR1 : 1 ≤ gearRadiusNat W := gearRadiusNat_ge_one W
  have hnorm := frameGear_norm_edge W hj hx
  have hRge : (16 : ℝ) * ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) = (gearRadiusNat W : ℝ) := by
    unfold gearRadiusNat; push_cast; ring
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by
    have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  have hHtop : (32021 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by nlinarith only [hP, hH]
  have hR_big : 2 * (((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21) + 4000 < (gearRadiusNat W : ℝ) - d_tooth := by
    unfold d_tooth; nlinarith only [hP, hH, hRge]
  have hnorm_box : ∀ p : Plane, -3210 ≤ p 0 → p 0 ≤ 3210 → -21 ≤ p 1 →
      p 1 ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 →
      ‖p - c2p gearCenterQ.toComplex‖ < (gearRadiusNat W : ℝ) - d_tooth := by
    intro p hx0 hx1 hy0 hy1
    have hc0 : (c2p gearCenterQ.toComplex) 0 = 0 := by unfold gearCenterQ; change ((0 : ℚ) : ℝ) = 0; norm_num
    have hc1 : (c2p gearCenterQ.toComplex) 1 = -41 / 2 := by unfold gearCenterQ; change ((-41 / 2 : ℚ) : ℝ) = _; norm_num
    have hdx : |p 0 - (c2p gearCenterQ.toComplex) 0| ≤ 3210 := by rw [hc0, sub_zero, abs_le]; constructor <;> linarith only [hx0, hx1]
    have hdy : |p 1 - (c2p gearCenterQ.toComplex) 1| ≤ ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 42 := by
      rw [hc1, abs_le]; constructor <;> linarith only [hy0, hy1, hHtop]
    have hsq : ‖p - c2p gearCenterQ.toComplex‖ ^ 2 ≤
        3210 ^ 2 + (((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 42) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1 : |p 0 - (c2p gearCenterQ.toComplex) 0| ^ 2 ≤ 3210 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdx 2
      have h2 : |p 1 - (c2p gearCenterQ.toComplex) 1| ^ 2 ≤ (((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 42) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdy 2
      rw [sq_abs] at h1 h2; linarith only [h1, h2]
    have hlt_sq : ‖p - c2p gearCenterQ.toComplex‖ ^ 2 < ((gearRadiusNat W : ℝ) - d_tooth) ^ 2 := by
      nlinarith only [hsq, hHtop, hR_big]
    have hnn := norm_nonneg (p - c2p gearCenterQ.toComplex)
    nlinarith only [hlt_sq, hnn, hHtop, hR_big]
  rcases hv with ((hA | hB) | hC) | hD
  · exact absurd (hnorm_box x (le_of_lt hA.1) (le_of_lt hA.2.1) (by linarith only [hA.2.2.1]) (le_of_lt hA.2.2.2)) (not_lt.mpr hnorm)
  · exact absurd (hnorm_box x (le_of_lt hB.1) (by linarith only [hB.2.1]) (le_of_lt hB.2.2.1) (by linarith only [hB.2.2.2, hHtop])) (not_lt.mpr hnorm)
  · exact absurd (hnorm_box x (by linarith only [hC.1]) (le_of_lt hC.2.1) (le_of_lt hC.2.2.1) (by linarith only [hC.2.2.2, hHtop])) (not_lt.mpr hnorm)
  · exact gearArcPt_disjoint_slit hR1 hj hx hD.1 hD.2.1 hD.2.2

/-- Helper: every chamber edge of `framePoly W` is disjoint from `frameOpenVoid W`. -/
private lemma frameChamberEdge_disjoint_frameOpenVoid (W : PairedReturnWord) (k : Fin 21) {x : Plane}
    (hx : x ∈ segment ℝ (c2p (frameChamberVertsQ W ⟨k.1, by omega⟩).toComplex)
                        (c2p (frameChamberVertsQ W ⟨k.1 + 1, by omega⟩).toComplex))
    (hxV : x ∈ frameOpenVoid W) : False := by
  have hbox := chamberEdge_in_box W k
  have hsep := chamberEdgeBoxZ_disjoint_void k
  rcases hbeq : chamberEdgeBoxZ k with ⟨x1, x2, y1, y2⟩
  rw [hbeq] at hbox hsep; dsimp only at hbox hsep
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [frameOpenVoid, Set.mem_union, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxV
  have hws : (wSlitHalfQ : ℝ) = 5 / 10 ^ 10 := by unfold wSlitHalfQ; norm_num
  rcases hxV with ((hA | hB) | hC) | hD
  · rcases hsep.1 with h | h | h | h
    · have h' : (x2 : ℝ) ≤ -32100000000000 := by exact_mod_cast h
      nlinarith only [ht0, ht1, hA.1, h', hbox.2.1, hbox.2.2.2.1]
    · have h' : (32100000000000 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h
      nlinarith only [ht0, ht1, hA.2.1, h', hbox.1, hbox.2.2.1]
    · have h' : (y2 : ℝ) ≤ 185000000000 := by exact_mod_cast h
      have hhi := hbox.2.2.2.2.2.2 (by omega)
      nlinarith only [ht0, ht1, hA.2.2.1, h', hhi.1, hhi.2]
    · have h' : (32021 * 10 ^ 10 : ℝ) ≤ (y1 : ℝ) := by exact_mod_cast h
      have htop_k : k = ⟨1, by omega⟩ := by
        rcases k with ⟨kv, hkv⟩
        interval_cases kv <;> simp [chamberEdgeBoxZ] at hbeq <;> omega
      subst htop_k
      have hy0 : (c2p (frameChamberVertsQ W ⟨1, by omega⟩).toComplex) 1 =
          ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
        change ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = _; push_cast; ring
      have hy1 : (c2p (frameChamberVertsQ W ⟨2, by omega⟩).toComplex) 1 =
          ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := by
        change ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = _; push_cast; ring
      rw [hy0, hy1] at hA; linarith only [hA.2.2.2]
  · rcases hsep.2.1 with h | h | h | h
    · have h' : (x2 : ℝ) ≤ -32100000000000 := by exact_mod_cast h
      nlinarith only [ht0, ht1, hB.1, h', hbox.2.1, hbox.2.2.2.1]
    · have h' : (-20305000000000 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h
      nlinarith only [ht0, ht1, hB.2.1, h', hbox.1, hbox.2.2.1]
    · have h' : (y2 : ℝ) ≤ -210000000000 := by exact_mod_cast h
      have hhi := hbox.2.2.2.2.2.2 (by omega)
      nlinarith only [ht0, ht1, hB.2.2.1, h', hhi.1, hhi.2]
    · have h' : (190000000000 : ℝ) ≤ (y1 : ℝ) := by exact_mod_cast h
      nlinarith only [ht0, ht1, hB.2.2.2, h', hbox.2.2.2.2.1, hbox.2.2.2.2.2.1]
  · rcases hsep.2.2.1 with h | h | h | h
    · have h' : (x2 : ℝ) ≤ -20015000000000 := by exact_mod_cast h
      nlinarith only [ht0, ht1, hC.1, h', hbox.2.1, hbox.2.2.2.1]
    · have h' : (32100000000000 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h
      nlinarith only [ht0, ht1, hC.2.1, h', hbox.1, hbox.2.2.1]
    · have h' : (y2 : ℝ) ≤ -210000000000 := by exact_mod_cast h
      have hhi := hbox.2.2.2.2.2.2 (by omega)
      nlinarith only [ht0, ht1, hC.2.2.1, h', hhi.1, hhi.2]
    · have h' : (190000000000 : ℝ) ≤ (y1 : ℝ) := by exact_mod_cast h
      nlinarith only [ht0, ht1, hC.2.2.2, h', hbox.2.2.2.2.1, hbox.2.2.2.2.2.1]
  · rcases hsep.2.2.2 with h | h | h
    · have h' : (-32095000000000 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h
      nlinarith only [ht0, ht1, hD.1, h', hbox.1, hbox.2.2.1]
    · have h' : (y2 : ℝ) ≤ -205000000005 := by exact_mod_cast h
      have hhi := hbox.2.2.2.2.2.2 (by omega)
      rw [hws] at hD; nlinarith only [ht0, ht1, hD.2.1, h', hhi.1, hhi.2]
    · have h' : (-204999999995 : ℝ) ≤ (y1 : ℝ) := by exact_mod_cast h
      rw [hws] at hD; nlinarith only [ht0, ht1, hD.2.2, h', hbox.2.2.2.2.1, hbox.2.2.2.2.2.1]

/-- **Frame Void Contract**: `frameOpenVoid W` lies in the Jordan exterior of `framePoly W hW`,
hence is disjoint from `(framePoly W hW).interior`. -/
lemma frameOpenVoid_subset_outside (W : PairedReturnWord) (hW : PairedDataSetting W) :
    frameOpenVoid W ⊆ Schoenflies.outside (framePoly W hW).poly.carrier := by
  have hconn := frameOpenVoid_isConnected W
  let R := gearRadiusNat W
  let K := gearQuarterCount (gearRadiusNat W)
  have hK_eq : K = gearQuarterCount (gearRadiusNat W) := rfl
  have hM_eq : framePolyM W = 4 * K + 20 := rfl
  have hR1 : 1 ≤ R := gearRadiusNat_ge_one W
  have hKpos : 0 < K := gearQuarterCount_pos hR1
  -- Disjointness from carrier:
  have hdisj : Disjoint (frameOpenVoid W) (framePoly W hW).poly.carrier := by
    rw [Set.disjoint_left]
    intro x hxV hxC
    rw [framePoly_poly, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hxC
    change ∃ i : ZMod (framePolyM W + 3),
      x ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex) at hxC
    rcases hxC with ⟨i, hi⟩
    by_cases hgear : i.val < 4 * K
    · have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
      rw [frameVert_gear_eq' W i (by omega), frameVert_gear_eq' W (i + 1) (by omega), hi1] at hi
      exact frameGear_disjoint_frameOpenVoid W hgear hi hxV
    · by_cases hts : i.val = 4 * K
      · obtain ⟨_, hy⟩ := frameTopSlit_props W hts hi
        have hw : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
        have hw1 : (wSlitHalfQ : ℝ) < 1 / 10 := by unfold wSlitHalfQ; norm_num
        rcases hxV with ((hA | hB) | hC) | hD
        · linarith only [hy, hw1, hA.2.2.1]
        · obtain ⟨hx0, _⟩ := frameTopSlit_props W hts hi; linarith only [hx0, hB.1]
        · obtain ⟨hx0, _⟩ := frameTopSlit_props W hts hi; linarith only [hx0, hC.1]
        · linarith only [hy, hD.2.2]
      · by_cases hch : i.val < 4 * K + 22
        · have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
          have hch1 := frameVert_chamber_eq W i (by omega)
          have hch2 := frameVert_chamber_eq W (i + 1) (by omega)
          let k : Fin 21 := ⟨i.val - (4 * K + 1), by omega⟩
          have hv1 : frameVertQ W i = frameChamberVertsQ W ⟨k.1, by omega⟩ :=
            hch1.trans (congrArg (frameChamberVertsQ W) (Fin.ext rfl))
          have hv2 : frameVertQ W (i + 1) = frameChamberVertsQ W ⟨k.1 + 1, by omega⟩ :=
            hch2.trans (congrArg (frameChamberVertsQ W) (Fin.ext (by dsimp [k]; rw [hi1]; omega)))
          rw [hv1, hv2] at hi
          exact frameChamberEdge_disjoint_frameOpenVoid W k hi hxV
        · have hbs : i.val = 4 * K + 22 := by have := i.val_lt; omega
          obtain ⟨hx0, hy⟩ := frameBotSlit_props W hbs hi
          have hw0 : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
          have hw1 : (wSlitHalfQ : ℝ) < 1 / 10 := by unfold wSlitHalfQ; norm_num
          rcases hxV with ((hA | hB) | hC) | hD
          · linarith only [hy, hw0, hw1, hA.2.2.1]
          · linarith only [hx0, hB.1]
          · linarith only [hx0, hC.1]
          · linarith only [hy, hD.2.1]
  -- Witness point `(-R - 100, -41/2) ∈ frameOpenVoid W ∩ outside`:
  have hw0 : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
  have hw1 : (wSlitHalfQ : ℝ) ≤ 1 := by unfold wSlitHalfQ; norm_num
  have hv_le : ∀ j : ZMod ((framePoly W hW).toSimplePolygon.m + 3),
      ‖(framePoly W hW).toSimplePolygon.poly.vertex j‖ ≤ (R : ℝ) + 50 := by
    intro j
    have hj_lt : j.val < framePolyM W + 3 := j.val_lt
    simp only [RatSimplePolygon.toSimplePolygon, framePoly_poly]
    change ‖c2p (frameVertQ W j).toComplex‖ ≤ (R : ℝ) + 50
    have hc_norm : ‖c2p gearCenterQ.toComplex‖ ≤ 21 := by
      rw [norm_c2p]; unfold gearCenterQ GaussianRat.toComplex
      rw [Complex.norm_eq_sqrt_sq_add_sq]; push_cast
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    by_cases hjg : j.val ≤ 4 * K
    · rw [frameVert_gear_eq' W j hjg]
      have h1 := gearArcPt_norm_le hR1 j.val
      calc ‖c2p gearCenterQ.toComplex + gearArcPt R j.val‖
          ≤ ‖c2p gearCenterQ.toComplex‖ + ‖gearArcPt R j.val‖ := norm_add_le _ _
        _ ≤ (R : ℝ) + 50 := by linarith only [hc_norm, h1]
    · have hj_ge : 4 * gearQuarterCount (gearRadiusNat W) + 1 ≤ j.val := by omega
      have hidx : j.val - (4 * K + 1) < 22 := by omega
      have hch_eq : frameVertQ W j = frameChamberVertsQ W ⟨j.val - (4 * K + 1), hidx⟩ :=
        (frameVert_chamber_eq W j hj_ge).trans (congrArg (frameChamberVertsQ W) (Fin.ext rfl))
      rw [hch_eq]
      have hch := frameChamberVerts_norm_lt W ⟨j.val - (4 * K + 1), hidx⟩
      have htri : ‖c2p (frameChamberVertsQ W ⟨j.val - (4 * K + 1), hidx⟩).toComplex‖ ≤
          ‖c2p (frameChamberVertsQ W ⟨j.val - (4 * K + 1), hidx⟩).toComplex - c2p gearCenterQ.toComplex‖ +
          ‖c2p gearCenterQ.toComplex‖ := by
        simpa using norm_add_le
          (c2p (frameChamberVertsQ W ⟨j.val - (4 * K + 1), hidx⟩).toComplex - c2p gearCenterQ.toComplex)
          (c2p gearCenterQ.toComplex)
      have hR_eq : (gearRadiusNat W : ℝ) = (R : ℝ) := rfl
      unfold d_tooth at hch; linarith only [hch, htri, hc_norm, hR_eq]
  have hR_big : (4000 : ℝ) < (R : ℝ) := by
    have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
    have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
    have hReq : (R : ℝ) = 16 * ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) := by dsimp [R, gearRadiusNat]; push_cast; ring
    nlinarith only [hP, hH, hReq]
  let p0 : Plane := c2p ⟨-(R : ℝ) - 100, -41 / 2⟩
  have hp0_mem : p0 ∈ frameOpenVoid W :=
    Or.inr ⟨by change -(R : ℝ) - 100 < -3209.5; linarith only [hR_big],
            by change -41 / 2 - (wSlitHalfQ : ℝ) < (-41 / 2 : ℝ); linarith only [hw0],
            by change (-41 / 2 : ℝ) < -41 / 2 + (wSlitHalfQ : ℝ); linarith only [hw0]⟩
  have hp0_out : p0 ∈ Schoenflies.outside (framePoly W hW).poly.carrier :=
    mem_outside_of_norm_gt (framePoly W hW).toSimplePolygon hv_le (by
      rw [norm_c2p, Complex.norm_eq_sqrt_sq_add_sq]
      have hsq : ((R : ℝ) + 50) ^ 2 < (-(R : ℝ) - 100) ^ 2 + (-41 / 2 : ℝ) ^ 2 := by nlinarith only [hR_big]
      have hnn : (0 : ℝ) ≤ ((R : ℝ) + 50) ^ 2 := sq_nonneg _
      calc (R : ℝ) + 50 = Real.sqrt (((R : ℝ) + 50) ^ 2) := (Real.sqrt_sq (by linarith only [hR_big])).symm
        _ < Real.sqrt _ := Real.sqrt_lt_sqrt hnn hsq)
  exact subset_outside_of_connected (framePoly W hW).toSimplePolygon hconn hdisj hp0_mem hp0_out

/-- **Frame Gear Interior Contract**: The open inner gear disk minus the closed chamber and slit
is contained in `(framePoly W hW).interior`. -/
lemma framePoly_gearBall_subset_interior (W : PairedReturnWord) (hW : PairedDataSetting W) :
    Metric.ball (c2p gearCenterQ.toComplex) ((gearRadiusNat W : ℝ) - d_tooth) \
      (frameClosedChamber W ∪ frameClosedSlit) ⊆ (framePoly W hW).interior := by
  let R := gearRadiusNat W
  let K := gearQuarterCount (gearRadiusNat W)
  have hK_eq : K = gearQuarterCount (gearRadiusNat W) := rfl
  have hM_eq : framePolyM W = 4 * K + 20 := rfl
  let C := c2p gearCenterQ.toComplex
  let Rad : ℝ := (R : ℝ) - d_tooth
  let Htop : ℝ := ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21
  have hP : (4 : ℝ) ≤ ((2 * W.n + 2 : ℕ) : ℝ) := by have := W.hn; exact_mod_cast (show 4 ≤ 2 * W.n + 2 by omega)
  have hH : (8000 : ℝ) ≤ (heightNat W : ℝ) := by rw [heightNat_cast]; exact Forcing.height_ge_8000 W
  have hHtop : (32021 : ℝ) ≤ Htop := by dsimp [Htop]; nlinarith only [hP, hH]
  have hR_eq : (R : ℝ) = 16 * ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) := by
    dsimp [R, gearRadiusNat]; push_cast; ring
  have hRad_def : Rad = (R : ℝ) - 2 / 10 ^ 6 := rfl
  have hHtop_def : Htop = ((2 * W.n + 2 : ℕ) : ℝ) * (heightNat W : ℝ) + 21 := rfl
  have hRad_big : 2 * Htop + 10000 < Rad := by nlinarith only [hP, hH, hR_eq, hRad_def, hHtop_def]
  have hC0 : C 0 = 0 := by dsimp [C, gearCenterQ]; change ((0 : ℚ) : ℝ) = 0; norm_num
  have hC1 : C 1 = -41 / 2 := by dsimp [C, gearCenterQ]; change ((-41 / 2 : ℚ) : ℝ) = _; norm_num
  have hw : (0 : ℝ) < (wSlitHalfQ : ℝ) := by unfold wSlitHalfQ; norm_num
  have hw1 : (wSlitHalfQ : ℝ) < 1 / 10 := by unfold wSlitHalfQ; norm_num
  have hmem_ball : ∀ x y : ℝ, |x| ≤ 5000 → |y - (-41 / 2)| ≤ Htop + 200 → c2p ⟨x, y⟩ ∈ Metric.ball C Rad := by
    intro x y hx hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖c2p ⟨x, y⟩ - C‖ ^ 2 ≤ 5000 ^ 2 + (Htop + 200) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h0' : (c2p ⟨x, y⟩) 0 = x := rfl
      have h1' : (c2p ⟨x, y⟩) 1 = y := rfl
      rw [h0', h1', hC0, hC1, sub_zero]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at h1 h2; linarith only [h1, h2]
    have hlt : ‖c2p ⟨x, y⟩ - C‖ ^ 2 < Rad ^ 2 := by nlinarith only [hsq, hHtop, hRad_big]
    have hnn := norm_nonneg (c2p ⟨x, y⟩ - C)
    nlinarith only [hlt, hnn, hHtop, hRad_big]
  -- 5 convex open pieces covering `U = ball C Rad \ (frameClosedChamber W ∪ frameClosedSlit)`:
  let U := Metric.ball C Rad \ (frameClosedChamber W ∪ frameClosedSlit)
  let U1 := Metric.ball C Rad ∩ {p : Plane | p 0 < -3210 ∧ -41 / 2 + (wSlitHalfQ : ℝ) < p 1}
  let U2 := Metric.ball C Rad ∩ {p : Plane | Htop < p 1}
  let U3 := Metric.ball C Rad ∩ {p : Plane | 3210 < p 0}
  let U4 := Metric.ball C Rad ∩ {p : Plane | p 1 < -21}
  let U5 := Metric.ball C Rad ∩ {p : Plane | p 0 < -3210 ∧ p 1 < -41 / 2 - (wSlitHalfQ : ℝ)}
  let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fy : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hU1c : IsConnected U1 := by
    have hcv : Convex ℝ U1 := (convex_ball C Rad).inter
      ((convex_lin_lt fx (-3210)).inter (convex_lin_gt fy (-41 / 2 + (wSlitHalfQ : ℝ))))
    exact hcv.isConnected ⟨c2p ⟨-4000, Htop + 100⟩, hmem_ball (-4000) (Htop + 100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
      ⟨by change (-4000 : ℝ) < -3210; norm_num, by change -41 / 2 + (wSlitHalfQ : ℝ) < Htop + 100; linarith only [hHtop, hw1]⟩⟩
  have hU2c : IsConnected U2 :=
    ((convex_ball C Rad).inter (convex_lin_gt fy Htop)).isConnected
      ⟨c2p ⟨0, Htop + 100⟩, hmem_ball 0 (Htop + 100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
       by change Htop < Htop + 100; linarith only []⟩
  have hU3c : IsConnected U3 :=
    ((convex_ball C Rad).inter (convex_lin_gt fx 3210)).isConnected
      ⟨c2p ⟨4000, 0⟩, hmem_ball 4000 0 (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
       by change (3210 : ℝ) < 4000; norm_num⟩
  have hU4c : IsConnected U4 :=
    ((convex_ball C Rad).inter (convex_lin_lt fy (-21))).isConnected
      ⟨c2p ⟨0, -100⟩, hmem_ball 0 (-100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
       by change (-100 : ℝ) < -21; norm_num⟩
  have hU5c : IsConnected U5 := by
    have hcv : Convex ℝ U5 := (convex_ball C Rad).inter
      ((convex_lin_lt fx (-3210)).inter (convex_lin_lt fy (-41 / 2 - (wSlitHalfQ : ℝ))))
    exact hcv.isConnected ⟨c2p ⟨-4000, -100⟩, hmem_ball (-4000) (-100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
      ⟨by change (-4000 : ℝ) < -3210; norm_num, by change (-100 : ℝ) < -41 / 2 - (wSlitHalfQ : ℝ); linarith only [hw1]⟩⟩
  have hU_eq : U = U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 := by
    ext p; simp only [U, U1, U2, U3, U4, U5, frameClosedChamber, frameClosedSlit,
      Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hb, hnot⟩
      push Not at hnot
      obtain ⟨hch, hsl⟩ := hnot
      by_cases h1 : p 0 < -3210
      · have h2 := hsl (le_of_lt h1)
        by_cases h3 : p 1 < -41 / 2 - (wSlitHalfQ : ℝ)
        · exact Or.inr ⟨hb, h1, h3⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hb, h1, h2 (by linarith only [h3])⟩)))
      · by_cases h2 : 3210 < p 0
        · exact Or.inl (Or.inl (Or.inr ⟨hb, h2⟩))
        · by_cases h3 : p 1 < -21
          · exact Or.inl (Or.inr ⟨hb, h3⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hb, hch (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3])⟩)))
    · rintro ((((⟨hb, h1, h2⟩ | ⟨hb, h1⟩) | ⟨hb, h1⟩) | ⟨hb, h1⟩) | ⟨hb, h1, h2⟩)
      · exact ⟨hb, fun h => h.elim (fun h => by linarith only [h1, h.1]) (fun h => by linarith only [h2, h.2.2])⟩
      · exact ⟨hb, fun h => h.elim (fun h => by linarith only [h1, h.2.2.2]) (fun h => by linarith only [h1, hHtop, hw1, h.2.2])⟩
      · exact ⟨hb, fun h => h.elim (fun h => by linarith only [h1, h.2.1]) (fun h => by linarith only [h1, h.1])⟩
      · exact ⟨hb, fun h => h.elim (fun h => by linarith only [h1, h.2.2.1]) (fun h => by linarith only [h1, hw1, h.2.1])⟩
      · exact ⟨hb, fun h => h.elim (fun h => by linarith only [h1, h.1]) (fun h => by linarith only [h2, h.2.1])⟩
  have hU_conn : IsConnected U := by
    rw [hU_eq]
    have h12 := isConnected_union hU1c hU2c ⟨c2p ⟨-4000, Htop + 100⟩,
      ⟨hmem_ball (-4000) (Htop + 100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        ⟨by change (-4000 : ℝ) < -3210; norm_num, by change -41 / 2 + (wSlitHalfQ : ℝ) < Htop + 100; linarith only [hHtop, hw1]⟩⟩,
      ⟨hmem_ball (-4000) (Htop + 100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        by change Htop < Htop + 100; linarith only []⟩⟩
    have h123 := isConnected_union h12 hU3c ⟨c2p ⟨4000, Htop + 100⟩,
      Or.inr ⟨hmem_ball 4000 (Htop + 100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        by change Htop < Htop + 100; linarith only []⟩,
      ⟨hmem_ball 4000 (Htop + 100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        by change (3210 : ℝ) < 4000; norm_num⟩⟩
    have h1234 := isConnected_union h123 hU4c ⟨c2p ⟨4000, -100⟩,
      Or.inr ⟨hmem_ball 4000 (-100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        by change (3210 : ℝ) < 4000; norm_num⟩,
      ⟨hmem_ball 4000 (-100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        by change (-100 : ℝ) < -21; norm_num⟩⟩
    exact isConnected_union h1234 hU5c ⟨c2p ⟨-4000, -100⟩,
      Or.inr ⟨hmem_ball (-4000) (-100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        by change (-100 : ℝ) < -21; norm_num⟩,
      ⟨hmem_ball (-4000) (-100) (by norm_num) (by rw [abs_le]; constructor <;> linarith only [hHtop]),
        ⟨by change (-4000 : ℝ) < -3210; norm_num, by change (-100 : ℝ) < -41 / 2 - (wSlitHalfQ : ℝ); linarith only [hw1]⟩⟩⟩
  -- `U` is disjoint from `(framePoly W hW).poly.carrier`:
  have hU_disj : Disjoint U (framePoly W hW).poly.carrier := by
    rw [Set.disjoint_left]; intro x hxU hxC
    rw [framePoly_poly, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hxC
    change ∃ i : ZMod (framePolyM W + 3),
      x ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex) at hxC
    rcases hxC with ⟨i, hi⟩
    by_cases hgear : i.val < 4 * K
    · have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
      rw [frameVert_gear_eq' W i (by omega), frameVert_gear_eq' W (i + 1) (by omega), hi1] at hi
      have hnorm := frameGear_norm_edge W hgear hi
      have hlt : ‖x - C‖ < Rad := by simpa [Metric.mem_ball, dist_eq_norm] using hxU.1
      linarith only [hnorm, hlt]
    · by_cases hts : i.val = 4 * K
      · obtain ⟨hx0, hy⟩ := frameTopSlit_props W hts hi
        exact hxU.2 (Or.inr ⟨hx0, by linarith only [hy, hw], by linarith only [hy, hw]⟩)
      · by_cases hch : i.val < 4 * K + 22
        · have hi1 : (i + 1).val = i.val + 1 := by rw [framePolyM_val_add1, if_pos (by omega)]
          have hch1 := frameVert_chamber_eq W i (by omega)
          have hch2 := frameVert_chamber_eq W (i + 1) (by omega)
          rw [hch1, hch2] at hi
          have hb0 := frameChamberVerts_box W ⟨i.val - (4 * K + 1), by have := i.val_lt; omega⟩
          have hb1 := frameChamberVerts_box W ⟨(i + 1).val - (4 * K + 1), by have := (i + 1).val_lt; omega⟩
          rw [segment_eq_image] at hi; rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          apply hxU.2; left
          simp only [frameClosedChamber, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h00 : (c2p (frameChamberVertsQ W ⟨i.val - (4 * K + 1), by have := i.val_lt; omega⟩).toComplex) 0 =
              (frameChamberVertsQ W ⟨i.val - (4 * K + 1), by have := i.val_lt; omega⟩).toComplex.re := rfl
          have h01 : (c2p (frameChamberVertsQ W ⟨i.val - (4 * K + 1), by have := i.val_lt; omega⟩).toComplex) 1 =
              (frameChamberVertsQ W ⟨i.val - (4 * K + 1), by have := i.val_lt; omega⟩).toComplex.im := rfl
          have h10 : (c2p (frameChamberVertsQ W ⟨(i + 1).val - (4 * K + 1), by have := (i + 1).val_lt; omega⟩).toComplex) 0 =
              (frameChamberVertsQ W ⟨(i + 1).val - (4 * K + 1), by have := (i + 1).val_lt; omega⟩).toComplex.re := rfl
          have h11 : (c2p (frameChamberVertsQ W ⟨(i + 1).val - (4 * K + 1), by have := (i + 1).val_lt; omega⟩).toComplex) 1 =
              (frameChamberVertsQ W ⟨(i + 1).val - (4 * K + 1), by have := (i + 1).val_lt; omega⟩).toComplex.im := rfl
          rw [h00, h01, h10, h11]
          refine ⟨by nlinarith only [ht0, ht1, hb0.1, hb1.1], by nlinarith only [ht0, ht1, hb0.2.1, hb1.2.1],
                  by nlinarith only [ht0, ht1, hb0.2.2.1, hb1.2.2.1], by nlinarith only [ht0, ht1, hb0.2.2.2, hb1.2.2.2]⟩
        · have hbs : i.val = 4 * K + 22 := by have := i.val_lt; omega
          obtain ⟨hx0, hy⟩ := frameBotSlit_props W hbs hi
          exact hxU.2 (Or.inr ⟨hx0, by linarith only [hy, hw], by linarith only [hy, hw]⟩)
  -- Witness point in `U ∩ inside`: use `mem_inside_of_frontier_ball` at `q = (3210, 100)` on right wall!
  have hseg_wall : ∀ y : ℝ, -21 ≤ y → y ≤ Htop → c2p ⟨3210, y⟩ ∈ (framePoly W hW).poly.carrier := by
    intro y hy0 hy1
    rw [framePoly_poly, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion]
    change ∃ i : ZMod (framePolyM W + 3),
      c2p ⟨3210, y⟩ ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex)
    let idx : ZMod (framePolyM W + 3) := ((4 * K + 3 : ℕ) : ZMod (framePolyM W + 3))
    refine ⟨idx, ?_⟩
    have hval : idx.val = 4 * K + 3 := ZMod.val_natCast_of_lt (by omega)
    have hval1 : (idx + 1).val = 4 * K + 4 := by rw [framePolyM_val_add1, if_pos (by omega), hval]
    have hv1 : frameVertQ W idx = frameChamberVertsQ W ⟨2, by omega⟩ :=
      (frameVert_chamber_eq W idx (by omega)).trans (congrArg (frameChamberVertsQ W) (Fin.ext (by dsimp; omega)))
    have hv2 : frameVertQ W (idx + 1) = frameChamberVertsQ W ⟨3, by omega⟩ :=
      (frameVert_chamber_eq W (idx + 1) (by omega)).trans (congrArg (frameChamberVertsQ W) (Fin.ext (by dsimp; omega)))
    rw [hv1, hv2, segment_eq_image]
    let t : ℝ := (Htop - y) / (Htop + 21)
    refine ⟨t, ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    ext j; fin_cases j
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - t) * (3210 : ℝ) + t * (3210 : ℝ) = 3210; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - t) * (c2p (frameChamberVertsQ W ⟨2, by omega⟩).toComplex) 1 +
        t * (c2p (frameChamberVertsQ W ⟨3, by omega⟩).toComplex) 1 = y
      have hy2 : (c2p (frameChamberVertsQ W ⟨2, by omega⟩).toComplex) 1 = Htop := by
        change ((((2 * W.n + 2) * heightNat W + 21 : ℕ) : ℚ) : ℝ) = Htop; dsimp [Htop]; push_cast; ring
      have hy3 : (c2p (frameChamberVertsQ W ⟨3, by omega⟩).toComplex) 1 = -21 := by
        change ((-21 : ℚ) : ℝ) = -21; norm_num
      rw [hy2, hy3]; dsimp only [t]; field_simp [show Htop + 21 ≠ 0 by linarith only [hHtop]]; ring
  let q : Plane := c2p ⟨3210, 100⟩
  have hq_car : q ∈ (framePoly W hW).toSimplePolygon.carrier := hseg_wall 100 (by norm_num) (by linarith)
  have hcov : Metric.ball q 1 \ (framePoly W hW).toSimplePolygon.carrier ⊆ frameOpenVoid W ∪ U := by
    intro w ⟨hw_ball, hw_ncar⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    have h0 : |w 0 - 3210| < 1 := lt_of_le_of_lt (by
      have := PiLp.norm_apply_le (w - q) 0; simpa [q, c2p, Real.norm_eq_abs] using this) hw_ball
    have h1 : |w 1 - 100| < 1 := lt_of_le_of_lt (by
      have := PiLp.norm_apply_le (w - q) 1; simpa [q, c2p, Real.norm_eq_abs] using this) hw_ball
    rw [abs_lt] at h0 h1
    rcases lt_trichotomy (w 0) 3210 with hlt | heq | hgt
    · left; exact Or.inl (Or.inl (Or.inl ⟨by linarith, hlt, by linarith, by linarith⟩))
    · exfalso; apply hw_ncar
      have hw_eq : w = c2p ⟨3210, w 1⟩ := by ext j; fin_cases j; exact heq; rfl
      rw [hw_eq]; exact hseg_wall (w 1) (by linarith) (by linarith)
    · right; rw [hU_eq]; apply Or.inl; apply Or.inl; apply Or.inr
      refine ⟨?_, hgt⟩
      have hw_eq : w = c2p ⟨w 0, w 1⟩ := by ext j; fin_cases j <;> rfl
      rw [hw_eq]
      exact hmem_ball (w 0) (w 1) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨w, ⟨_, hw_U⟩, hw_in⟩ := mem_inside_of_frontier_ball (framePoly W hW).toSimplePolygon hq_car
    (by norm_num : (0 : ℝ) < 1) hcov (frameOpenVoid_subset_outside W hW)
  exact subset_inside_of_connected (framePoly W hW).toSimplePolygon hU_conn hU_disj hw_U hw_in


/-- Explicit `O(P^2)` vertex-count bound for `framePoly W hW` (`P = 2 * W.n + 2`). -/
theorem framePoly_vertex_count_le (W : PairedReturnWord) (hW : PairedDataSetting W) :
    (framePoly W hW).m + 3 ≤ 65 * 10 ^ 23 * (2 * W.n + 2) ^ 2 := by
  change framePolyM W + 3 ≤ 65 * 10 ^ 23 * (2 * W.n + 2) ^ 2
  unfold framePolyM gearQuarterCount gearRadiusNat heightNat
  nlinarith

end ConnLean
