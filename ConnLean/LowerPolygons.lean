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

private lemma c2p_eq_ratPointToPlane (q : GaussianRat) :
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

private lemma ratSimplePolygon_bitSize_le_of_eq (P : RatSimplePolygon) (m B : ℕ)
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

/-! ## Section 5: Movable Card Polygons (`cardPoly`) and `pairedWordToConn` -/

/-! ### Section 5a: `g`-Frame Coordinates and Abstract `CardSpec` -/

/-- Point `u * g + v * (i * g)` in `GaussianRat` (exact rational, zero division). -/
def gPt (g : GaussianRat) (u v : ℚ) : GaussianRat :=
  ⟨u * g.re - v * g.im, u * g.im + v * g.re⟩

/-- `g`-frame coordinates of a `GaussianRat`. -/
def gCoordU (g q : GaussianRat) : ℚ := VPort.qdot g q
def gCoordV (g q : GaussianRat) : ℚ := VPort.qdot ⟨-g.im, g.re⟩ q

lemma gPt_toComplex (g : GaussianRat) (u v : ℚ) :
    (gPt g u v).toComplex = g.toComplex * ⟨(u : ℝ), (v : ℝ)⟩ := by
  apply Complex.ext <;> simp [gPt, GaussianRat.toComplex] <;> ring

lemma gPt_gCoord {g : GaussianRat} (hg : g.normSq = 1) (q : GaussianRat) :
    gPt g (gCoordU g q) (gCoordV g q) = q := by
  unfold gPt gCoordU gCoordV VPort.qdot
  have hns : g.re ^ 2 + g.im ^ 2 = 1 := by
    unfold GaussianRat.normSq at hg; linarith
  ext
  · dsimp only; linear_combination q.re * hns
  · dsimp only; linear_combination q.im * hns

lemma gCoordU_gPt {g : GaussianRat} (hg : g.normSq = 1) (u v : ℚ) :
    gCoordU g (gPt g u v) = u := by
  unfold gCoordU gPt VPort.qdot
  have hns : g.re ^ 2 + g.im ^ 2 = 1 := by unfold GaussianRat.normSq at hg; linarith
  dsimp only; linear_combination u * hns

lemma gCoordV_gPt {g : GaussianRat} (hg : g.normSq = 1) (u v : ℚ) :
    gCoordV g (gPt g u v) = v := by
  unfold gCoordV gPt VPort.qdot
  have hns : g.re ^ 2 + g.im ^ 2 = 1 := by unfold GaussianRat.normSq at hg; linarith
  dsimp only; linear_combination v * hns

lemma gPt_sub (g : GaussianRat) (u1 v1 u0 v0 : ℚ) :
    gPt g u1 v1 - gPt g u0 v0 = gPt g (u1 - u0) (v1 - v0) := by
  ext <;> simp [gPt] <;> ring

lemma det_gPt {g : GaussianRat} (hg : g.normSq = 1) (u0 v0 u1 v1 u2 v2 : ℚ) :
    Plane.det (c2p (gPt g u1 v1).toComplex - c2p (gPt g u0 v0).toComplex)
              (c2p (gPt g u2 v2).toComplex - c2p (gPt g u0 v0).toComplex) =
      (((u1 - u0) * (v2 - v0) - (v1 - v0) * (u2 - u0) : ℚ) : ℝ) := by
  have hns : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = 1 := by
    have : g.re ^ 2 + g.im ^ 2 = 1 := by unfold GaussianRat.normSq at hg; linarith
    exact_mod_cast this
  simp only [Plane.det, PiLp.sub_apply, c2p_zero_coord, c2p_one_coord, gPt,
    GaussianRat.toComplex, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  linear_combination (((u1 : ℝ) - (u0 : ℝ)) * ((v2 : ℝ) - (v0 : ℝ)) -
    ((v1 : ℝ) - (v0 : ℝ)) * ((u2 : ℝ) - (u0 : ℝ))) * hns

lemma gaussianRatBitLen_gPt_le (g : GaussianRat) (u v : ℚ) :
    gaussianRatBitLen (gPt g u v) ≤ 20 * (ratBitLen u + ratBitLen v + gaussianRatBitLen g + 1) := by
  unfold gPt gaussianRatBitLen; dsimp only
  have h1 := ratBitLen_sub_le (u * g.re) (v * g.im)
  have h2 := ratBitLen_add_le (u * g.im) (v * g.re)
  have h3 := ratBitLen_mul_le u g.re
  have h4 := ratBitLen_mul_le v g.im
  have h5 := ratBitLen_mul_le u g.im
  have h6 := ratBitLen_mul_le v g.re
  omega

lemma ratBitLen_gCoordU_le (g q : GaussianRat) :
    ratBitLen (gCoordU g q) ≤ 10 * (gaussianRatBitLen g + gaussianRatBitLen q + 1) := by
  unfold gCoordU VPort.qdot gaussianRatBitLen
  have h1 := ratBitLen_add_le (g.re * q.re) (g.im * q.im)
  have h2 := ratBitLen_mul_le g.re q.re
  have h3 := ratBitLen_mul_le g.im q.im
  omega

lemma ratBitLen_gCoordV_le (g q : GaussianRat) :
    ratBitLen (gCoordV g q) ≤ 10 * (gaussianRatBitLen g + gaussianRatBitLen q + 1) := by
  unfold gCoordV VPort.qdot gaussianRatBitLen; dsimp only
  have h1 := ratBitLen_add_le (-g.im * q.re) (g.re * q.im)
  have h2 := ratBitLen_mul_le (-g.im) q.re
  rw [ratBitLen_neg] at h2
  have h3 := ratBitLen_mul_le g.re q.im
  omega

/-- Specification of a single V-port (input or output) on a movable card. -/
structure CardPortSpec where
  apex : GaussianRat
  a : GaussianRat

/-- Abstract specification of a movable card polygon (independent of `W`). -/
structure CardSpec where
  g : GaussianRat
  M : ℕ           -- half the slab count (`N = 2 * M`, `H = 8000 * M`, `M ≥ 1`)
  isTerminal : Bool
  inPorts : List CardPortSpec     -- 1 or 2 input ports, sorted by increasing `apex.re`
  outPorts : List CardPortSpec    -- 0, 1, or 2 output ports, sorted by decreasing `apex.re`
  rightProbes : List ℚ            -- 0, 1, or 2 y-heights in `{3000, 3500, 4000}`, increasing
  rightProbeX : ℚ                 -- 3210 or 3209
  leftProbes : List ℚ             -- 0 or 2 y-heights `[4000, 3000]`, decreasing

/-- Slab center `(0, 4000 * j + 2000)` in `GaussianRat`. -/
def slabCenterQ (j : ℕ) : GaussianRat := ⟨0, (4000 * j + 2000 : ℕ)⟩

/-- `g`-frame coordinates of slab `j`'s center. -/
def slabU (g : GaussianRat) (j : ℕ) : ℚ := gCoordU g (slabCenterQ j)
def slabV (g : GaussianRat) (j : ℕ) : ℚ := gCoordV g (slabCenterQ j)

/-- Right/left wall `u`-coordinates for even (`w = 3001.98`) and odd (`w = 3000.98`) slabs. -/
def uR_ev (g : GaussianRat) (j : ℕ) : ℚ := slabU g j + 300198 / 100
def uR_od (g : GaussianRat) (j : ℕ) : ℚ := slabU g j + 300098 / 100
def uL_ev (g : GaussianRat) (j : ℕ) : ℚ := slabU g j - 300198 / 100
def uL_od (g : GaussianRat) (j : ℕ) : ℚ := slabU g j - 300098 / 100

/-- Bottom/top `v`-coordinates of even slab `j` and the top of the last slab `2*M - 1`. -/
def vBot0 (g : GaussianRat) : ℚ := slabV g 0 - 193198 / 100
def vBotEv (g : GaussianRat) (j : ℕ) : ℚ := slabV g j - 2000
def vTopEv (g : GaussianRat) (j : ℕ) : ℚ := slabV g j + 2050
def vTopLast (S : CardSpec) : ℚ :=
  slabV S.g (2 * S.M - 1) + (if S.isTerminal then 201798 / 100 else 197798 / 100)

/-- The 5 vertices of a right probe at `(tipX, h)` attached to slab 0's right wall. -/
def rightProbeVertQ (g : GaussianRat) (tipX h : ℚ) (sub : Fin 5) : GaussianRat :=
  let uTip := gCoordU g ⟨tipX, h⟩
  let vTip := gCoordV g ⟨tipX, h⟩
  match sub.1 with
  | 0 => gPt g (uR_ev g 0) (vTip - 2)
  | 1 => gPt g (uTip - 1) (vTip - 2)
  | 2 => ⟨tipX, h⟩
  | 3 => gPt g (uTip - 1) (vTip + 2)
  | _ => gPt g (uR_ev g 0) (vTip + 2)

/-- The 5 vertices of a left probe at `(-3211, h)` attached to slab 0's left wall (going down). -/
def leftProbeVertQ (g : GaussianRat) (h : ℚ) (sub : Fin 5) : GaussianRat :=
  let uTip := gCoordU g ⟨-3211, h⟩
  let vTip := gCoordV g ⟨-3211, h⟩
  match sub.1 with
  | 0 => gPt g (uL_ev g 0) (vTip + 2)
  | 1 => gPt g (uTip + 1) (vTip + 2)
  | 2 => ⟨-3211, h⟩
  | 3 => gPt g (uTip + 1) (vTip - 2)
  | _ => gPt g (uL_ev g 0) (vTip - 2)

/-- The 16 vertices of an output V-port module (going right-to-left along top edge `vTop`). -/
def outPortVertQ (g : GaussianRat) (vTop : ℚ) (pt : CardPortSpec) (sub : Fin 16) : GaussianRat :=
  let up := gCoordU g pt.apex
  let vp := gCoordV g pt.apex
  let uR := up - 1202 / 100
  let uL := up - 2998 / 100
  match sub.1 with
  | 0 => gPt g uR vTop
  | 1 => gPt g uR (vp - 7998 / 1000)
  | 2 => pt.apex + VPort.tunedVert VPort.protoOutLower pt.a g ⟨4, by omega⟩
  | 3 => pt.apex + VPort.tunedVert VPort.protoOutLower pt.a g ⟨5, by omega⟩
  | 4 => pt.apex + VPort.tunedVert VPort.protoOutLower pt.a g ⟨6, by omega⟩
  | 5 => gPt g uR (vp - 2002 / 1000)
  | 6 => gPt g uR (vp + 2002 / 1000)
  | 7 => pt.apex + VPort.tunedVert VPort.protoOutUpper pt.a g ⟨1, by omega⟩
  | 8 => pt.apex + VPort.tunedVert VPort.protoOutUpper pt.a g ⟨2, by omega⟩
  | 9 => pt.apex + VPort.tunedVert VPort.protoOutUpper pt.a g ⟨3, by omega⟩
  | 10 => gPt g uR (vp + 7998 / 1000)
  | 11 => gPt g uR (vp + 17978 / 1000)
  | 12 => gPt g (uR - 2 / 1000) (vp + 1798 / 100)
  | 13 => gPt g (uL + 2 / 1000) (vp + 1798 / 100)
  | 14 => gPt g uL (vp + 17978 / 1000)
  | _ => gPt g uL vTop

/-- The 16 vertices of an input V-port module (going left-to-right along bottom edge `vBot`). -/
def inPortVertQ (g : GaussianRat) (vBot : ℚ) (pt : CardPortSpec) (sub : Fin 16) : GaussianRat :=
  let up := gCoordU g pt.apex
  let vp := gCoordV g pt.apex
  let uL := up + 2 / 100
  let uR := up + 2998 / 100
  match sub.1 with
  | 0 => gPt g uL vBot
  | 1 => gPt g uL (vp + 8998 / 1000)
  | 2 => pt.apex + VPort.tunedVert VPort.protoInUpper pt.a g ⟨5, by omega⟩
  | 3 => pt.apex + VPort.tunedVert VPort.protoInUpper pt.a g ⟨6, by omega⟩
  | 4 => pt.apex + VPort.tunedVert VPort.protoInUpper pt.a g ⟨0, by omega⟩
  | 5 => gPt g uL (vp + 3002 / 1000)
  | 6 => gPt g uL (vp - 3002 / 1000)
  | 7 => pt.apex + VPort.tunedVert VPort.protoInLower pt.a g ⟨0, by omega⟩
  | 8 => pt.apex + VPort.tunedVert VPort.protoInLower pt.a g ⟨1, by omega⟩
  | 9 => pt.apex + VPort.tunedVert VPort.protoInLower pt.a g ⟨2, by omega⟩
  | 10 => gPt g uL (vp - 8998 / 1000)
  | 11 => gPt g uL (vp - 19978 / 1000)
  | 12 => gPt g (uL + 2 / 1000) (vp - 1998 / 100)
  | 13 => gPt g (uR - 2 / 1000) (vp - 1998 / 100)
  | 14 => gPt g uR (vp - 19978 / 1000)
  | _ => gPt g uR vBot

/-- Block sizes for `cardVertQ S`. -/
def cardB0 (S : CardSpec) : ℕ := 5 + 5 * S.rightProbes.length
def cardB1 (S : CardSpec) : ℕ := 6 * (S.M - 1)
def cardB2 (S : CardSpec) : ℕ := 4 + 16 * S.outPorts.length
def cardB3 (S : CardSpec) : ℕ := 6 * (S.M - 1)
def cardB4 (S : CardSpec) : ℕ := 5 + 5 * S.leftProbes.length
def cardB5 (S : CardSpec) : ℕ := 16 * S.inPorts.length

/-- Total vertex count of `cardPoly S` (always `≥ 14`). -/
def cardVertCount (S : CardSpec) : ℕ :=
  cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S + cardB5 S

/-- `m` parameter of `cardPoly S` (`cardPolyM S + 3 = cardVertCount S`). -/
def cardPolyM (S : CardSpec) : ℕ := cardVertCount S - 3

lemma cardVertCount_ge_14 (S : CardSpec) : 14 ≤ cardVertCount S := by
  unfold cardVertCount cardB0 cardB1 cardB2 cardB3 cardB4 cardB5; omega

lemma cardPolyM_add_three (S : CardSpec) : cardPolyM S + 3 = cardVertCount S := by
  unfold cardPolyM; have := cardVertCount_ge_14 S; omega

/-- Explicit cyclic vertex list of `cardPoly S` indexed by `ZMod (cardPolyM S + 3)`. -/
def cardVertQ (S : CardSpec) (i : ZMod (cardPolyM S + 3)) : GaussianRat :=
  let idx := i.val
  let b0 := cardB0 S
  let b1 := b0 + cardB1 S
  let b2 := b1 + cardB2 S
  let b3 := b2 + cardB3 S
  let b4 := b3 + cardB4 S
  let g := S.g
  if h0 : idx < b0 then
    -- Block 0: slab 0 right side + right probes
    if h0a : idx = 0 then gPt g (uR_ev g 0 - 2 / 1000) (vBot0 g)
    else if h0b : idx = 1 then gPt g (uR_ev g 0) (vBot0 g + 2 / 1000)
    else if hpr : idx < 2 + 5 * S.rightProbes.length then
      let k := idx - 2
      let h := S.rightProbes[k / 5]'(by omega)
      rightProbeVertQ g S.rightProbeX h ⟨k % 5, Nat.mod_lt _ (by omega)⟩
    else if idx = 2 + 5 * S.rightProbes.length then gPt g (uR_ev g 0) (vTopEv g 0 - 2 / 1000)
    else if idx = 3 + 5 * S.rightProbes.length then gPt g (uR_ev g 0 - 2 / 1000) (vTopEv g 0)
    else gPt g (uR_od g 1) (vTopEv g 0)
  else if h1 : idx < b1 then
    -- Block 1: right slab-pairs `m = 1 .. M - 1`
    let k := idx - b0
    let m := 1 + k / 6
    match k % 6 with
    | 0 => gPt g (uR_od g (2 * m - 1)) (vBotEv g (2 * m))
    | 1 => gPt g (uR_ev g (2 * m) - 2 / 1000) (vBotEv g (2 * m))
    | 2 => gPt g (uR_ev g (2 * m)) (vBotEv g (2 * m) + 2 / 1000)
    | 3 => gPt g (uR_ev g (2 * m)) (vTopEv g (2 * m) - 2 / 1000)
    | 4 => gPt g (uR_ev g (2 * m) - 2 / 1000) (vTopEv g (2 * m))
    | _ => gPt g (uR_od g (2 * m + 1)) (vTopEv g (2 * m))
  else if h2 : idx < b2 then
    -- Block 2: top-right chamfer + output ports + top-left chamfer
    let k := idx - b1
    let vt := vTopLast S
    if h2a : k = 0 then gPt g (uR_od g (2 * S.M - 1)) (vt - 2 / 1000)
    else if h2b : k = 1 then gPt g (uR_od g (2 * S.M - 1) - 2 / 1000) vt
    else if hpo : k < 2 + 16 * S.outPorts.length then
      let j := k - 2
      let pt := S.outPorts[j / 16]'(by omega)
      outPortVertQ g vt pt ⟨j % 16, Nat.mod_lt _ (by omega)⟩
    else if k = 2 + 16 * S.outPorts.length then gPt g (uL_od g (2 * S.M - 1) + 2 / 1000) vt
    else gPt g (uL_od g (2 * S.M - 1)) (vt - 2 / 1000)
  else if h3 : idx < b3 then
    -- Block 3: left slab-pairs `m = M - 1` down to `1`
    let k := idx - b2
    let m := S.M - 1 - k / 6
    match k % 6 with
    | 0 => gPt g (uL_od g (2 * m + 1)) (vTopEv g (2 * m))
    | 1 => gPt g (uL_ev g (2 * m) + 2 / 1000) (vTopEv g (2 * m))
    | 2 => gPt g (uL_ev g (2 * m)) (vTopEv g (2 * m) - 2 / 1000)
    | 3 => gPt g (uL_ev g (2 * m)) (vBotEv g (2 * m) + 2 / 1000)
    | 4 => gPt g (uL_ev g (2 * m) + 2 / 1000) (vBotEv g (2 * m))
    | _ => gPt g (uL_od g (2 * m - 1)) (vBotEv g (2 * m))
  else if h4 : idx < b4 then
    -- Block 4: slab 0 left side + left probes
    let k := idx - b3
    if h4a : k = 0 then gPt g (uL_od g 1) (vTopEv g 0)
    else if h4b : k = 1 then gPt g (uL_ev g 0 + 2 / 1000) (vTopEv g 0)
    else if h4c : k = 2 then gPt g (uL_ev g 0) (vTopEv g 0 - 2 / 1000)
    else if hpl : k < 3 + 5 * S.leftProbes.length then
      let j := k - 3
      let h := S.leftProbes[j / 5]'(by omega)
      leftProbeVertQ g h ⟨j % 5, Nat.mod_lt _ (by omega)⟩
    else if k = 3 + 5 * S.leftProbes.length then gPt g (uL_ev g 0) (vBot0 g + 2 / 1000)
    else gPt g (uL_ev g 0 + 2 / 1000) (vBot0 g)
  else
    -- Block 5: bottom input ports
    let k := idx - b4
    let pt := S.inPorts[k / 16]'(by
      have hlt : idx < cardVertCount S := by rw [← cardPolyM_add_three]; exact i.val_lt
      unfold cardVertCount cardB5 at hlt
      dsimp only [b4, b3, b2, b1, b0] at hlt h4
      omega)
    inPortVertQ g (vBot0 g) pt ⟨k % 16, Nat.mod_lt _ (by omega)⟩

/-! ### Section 5b: `ValidCardSpec` and `cardSpecOfPiece` -/

/-- Validity invariants for an abstract `CardSpec` (independent of `W`). -/
structure ValidCardSpec (S : CardSpec) : Prop where
  g_unit : S.g.normSq = 1
  g_arg : |Complex.arg S.g.toComplex| ≤ 1 / 10 ^ 6
  M_ge : 1 ≤ S.M
  rightProbeX_bounds : 3209 ≤ S.rightProbeX ∧ S.rightProbeX ≤ 3210
  rightProbes_mem : ∀ h ∈ S.rightProbes, h = 3000 ∨ h = 3500 ∨ h = 4000
  rightProbes_sorted : S.rightProbes.Pairwise (fun a b => a + 500 ≤ b)
  leftProbes_mem : ∀ h ∈ S.leftProbes, h = 3000 ∨ h = 4000
  leftProbes_sorted : S.leftProbes.Pairwise (fun a b => b + 500 ≤ a)
  inPorts_len : 1 ≤ S.inPorts.length ∧ S.inPorts.length ≤ 2
  inPorts_props : ∀ pt ∈ S.inPorts,
    (-2200 ≤ pt.apex.re ∧ pt.apex.re ≤ -1800) ∧
    pt.apex.im = 0 ∧
    VPort.AdmissibleParams pt.a S.g
  inPorts_sorted : S.inPorts.Pairwise (fun p1 p2 => p1.apex.re + 199 ≤ p2.apex.re)
  outPorts_len : S.outPorts.length ≤ 2
  outPorts_term : S.isTerminal = true → S.outPorts = []
  outPorts_props : ∀ pt ∈ S.outPorts,
    (-2201 ≤ pt.apex.re ∧ pt.apex.re ≤ -1799) ∧
    (|(pt.apex.im : ℝ) - (8000 * (S.M : ℝ))| ≤ 1 / 10 ^ 6) ∧
    VPort.AdmissibleParams pt.a S.g
  outPorts_sorted : S.outPorts.Pairwise (fun p1 p2 => p2.apex.re + 199 ≤ p1.apex.re)

/-- Piece tag index in `{0, ..., 2P}`: `0` for frame, `P + 1 .. 2P` for movable pieces. -/
def pieceTagIdx (W : PairedReturnWord) : Forcing.PieceId W → ℕ
  | .frame => 0
  | .card i false => (2 * W.n + 2) + 1 + 2 * i.1
  | .card i true => (2 * W.n + 2) + 2 + 2 * i.1
  | .turn => (2 * W.n + 2) + 2 * W.n + 1
  | .terminal => (2 * W.n + 2) + 2 * W.n + 2

lemma pieceTagIdx_le (W : PairedReturnWord) (p : Forcing.PieceId W) :
    pieceTagIdx W p ≤ 2 * W.pieceCount := by
  unfold PairedReturnWord.pieceCount
  cases p with
  | frame => simp [pieceTagIdx]
  | card i a => cases a <;> simp [pieceTagIdx] <;> omega
  | turn => simp [pieceTagIdx]; omega
  | terminal => simp [pieceTagIdx]; omega

lemma pieceTagIdx_injective (W : PairedReturnWord) : Function.Injective (pieceTagIdx W) := by
  intro p1 p2 h
  cases p1 with
  | frame =>
    cases p2 with
    | frame => rfl
    | card i a => cases a <;> simp [pieceTagIdx] at h <;> omega
    | turn => simp [pieceTagIdx] at h
    | terminal => simp [pieceTagIdx] at h
  | card i1 a1 =>
    cases p2 with
    | frame => cases a1 <;> simp [pieceTagIdx] at h
    | card i2 a2 =>
      cases a1 <;> cases a2 <;> simp [pieceTagIdx] at h
      · exact congrArg (fun x => Forcing.PieceId.card x false) (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg (fun x => Forcing.PieceId.card x true) (Fin.ext (by omega))
    | turn => cases a1 <;> simp [pieceTagIdx] at h <;> omega
    | terminal => cases a1 <;> simp [pieceTagIdx] at h <;> omega
  | turn =>
    cases p2 with
    | frame => simp [pieceTagIdx] at h
    | card i a => cases a <;> simp [pieceTagIdx] at h <;> omega
    | turn => rfl
    | terminal => simp [pieceTagIdx] at h
  | terminal =>
    cases p2 with
    | frame => simp [pieceTagIdx] at h
    | card i a => cases a <;> simp [pieceTagIdx] at h <;> omega
    | turn => simp [pieceTagIdx] at h
    | terminal => rfl

/-- Port tag index in `{1, ..., P}`: `A_i ↦ i + 1`, `B_i ↦ n + 2 + i`. -/
def portTagIdx (W : PairedReturnWord) : Forcing.PortLabel W → ℕ
  | .A i => i.1 + 1
  | .B i => W.n + 2 + i.1

lemma portTagIdx_bounds (W : PairedReturnWord) (lbl : Forcing.PortLabel W) :
    1 ≤ portTagIdx W lbl ∧ portTagIdx W lbl ≤ W.pieceCount := by
  unfold PairedReturnWord.pieceCount
  cases lbl with
  | A i => simp [portTagIdx]; omega
  | B i => simp [portTagIdx]; omega

/-- Rational return shift `s_k = (-1)^k * 200` as `ℚ`. -/
def sShiftQ (k : ℕ) : ℚ := if k % 2 = 0 then 200 else -200

/-- Half slab count `M = 25 * 10^10 * (W.n + 1)` so `8000 * M = heightNat W`. -/
def halfSlabCount (W : PairedReturnWord) : ℕ := 25 * 10 ^ 10 * (W.n + 1)

lemma heightNat_eq_8000_mul_halfSlabCount (W : PairedReturnWord) :
    heightNat W = 8000 * halfSlabCount W := by
  unfold heightNat halfSlabCount; ring

/-- Concrete `CardSpec` for any movable piece `p : Forcing.PieceId W` (`p ≠ .frame`). -/
def cardSpecOfPiece (W : PairedReturnWord) (p : Forcing.PieceId W) : CardSpec :=
  let g := tagRotQ W (pieceTagIdx W p)
  let M := halfSlabCount W
  let H : ℚ := (heightNat W : ℚ)
  match p with
  | .frame =>
    -- unused dummy (frame uses `framePoly`)
    ⟨1, M, true, [⟨⟨-2000, 0⟩, tagRotQ W 1⟩], [], [], 3210, []⟩
  | .card i a =>
    let s := sShiftQ (i.1 + 1)
    let fwdIn : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (i.1 + 1)⟩
    let retIn : CardPortSpec := ⟨⟨-2000 + s, 0⟩, tagRotQ W (W.n + 2 + i.1 + 1)⟩
    let fwdOut : CardPortSpec :=
      ⟨⟨-2000, H⟩ + (W.fwd i a).d, (W.fwd i a).v * tagRotQ W (i.1 + 2)⟩
    let retOut : CardPortSpec :=
      ⟨⟨-2000 + s, H⟩, (W.retMotion i a).v * tagRotQ W (W.n + 2 + i.1)⟩
    let inPs := if (i.1 + 1) % 2 = 0 then [fwdIn, retIn] else [retIn, fwdIn]
    let outPs := if (i.1 + 1) % 2 = 0 then [retOut, fwdOut] else [fwdOut, retOut]
    let rProbes := if !a && decide (i ∈ W.marked) then [3500] else []
    ⟨g, M, false, inPs, outPs, rProbes, 3210, []⟩
  | .turn =>
    let inP : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 1)⟩
    let outP : CardPortSpec := ⟨⟨-2000, H⟩, W.turnMotion.v * tagRotQ W (2 * W.n + 2)⟩
    ⟨g, M, false, [inP], [outP], [3500], 3210, []⟩
  | .terminal =>
    let inP : CardPortSpec := ⟨⟨-2000, 0⟩, tagRotQ W (W.n + 2)⟩
    ⟨g, M, true, [inP], [], [3000, 4000], 3209, [4000, 3000]⟩

/-- Every movable piece `p ≠ .frame` satisfies `ValidCardSpec (cardSpecOfPiece W p)`. -/
lemma validCardSpec_ofPiece (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) :
    ValidCardSpec (cardSpecOfPiece W p) := by
  have hP4 : 4 ≤ W.pieceCount := Forcing.pieceCount_ge_four W
  have hM1 : 1 ≤ halfSlabCount W := by unfold halfSlabCount; omega
  have hH_eq : (heightNat W : ℝ) = 8000 * (halfSlabCount W : ℝ) := by
    have := heightNat_eq_8000_mul_halfSlabCount W
    exact_mod_cast this
  have htag_unit : ∀ m, (tagRotQ W m).normSq = 1 := fun m => by
    unfold tagRotQ GaussianRat.cayley GaussianRat.normSq; dsimp only
    have hden : (1 + ((m : ℚ) * epsQ W) ^ 2) ≠ 0 := by positivity
    field_simp [hden]; ring
  have htag_arg : ∀ m, m ≤ 2 * W.pieceCount → |Complex.arg (tagRotQ W m).toComplex| ≤ 1 / 10 ^ 6 :=
    fun m hm => by
      rw [arg_tagRotQ W hm]
      have ⟨h0, h1⟩ := (Forcing.eq12_tag_gaps W).1 m hm
      rw [abs_of_nonneg h0]; linarith
  have hd_norm : ∀ i a, ‖(W.fwd i a).d.toComplex‖ < 1 / 10 ^ 6 := fun i a => by
    have hsum := hW.offset_sum
    have hle : max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ ≤
        ∑ j : Fin W.n, max ‖(W.fwd j false).d.toComplex‖ ‖(W.fwd j true).d.toComplex‖ :=
      Finset.single_le_sum (f := fun j : Fin W.n => max ‖(W.fwd j false).d.toComplex‖ ‖(W.fwd j true).d.toComplex‖)
        (fun j _ => le_trans (norm_nonneg _) (le_max_left _ _)) (Finset.mem_univ i)
    have ha_le : ‖(W.fwd i a).d.toComplex‖ ≤ max ‖(W.fwd i false).d.toComplex‖ ‖(W.fwd i true).d.toComplex‖ := by
      cases a
      · exact le_max_left _ _
      · exact le_max_right _ _
    have heps := Forcing.eps_lt_inv_1e7 W
    linarith [show (10 ^ 7 : ℝ)⁻¹ < 1 / 10 ^ 6 by norm_num]
  have hd_re : ∀ i a, |((W.fwd i a).d.re : ℝ)| < 1 / 10 ^ 6 := fun i a =>
    lt_of_le_of_lt (Complex.abs_re_le_norm (W.fwd i a).d.toComplex) (hd_norm i a)
  have hd_im : ∀ i a, |((W.fwd i a).d.im : ℝ)| < 1 / 10 ^ 6 := fun i a =>
    lt_of_le_of_lt (Complex.abs_im_le_norm (W.fwd i a).d.toComplex) (hd_norm i a)
  have hg_le : pieceTagIdx W p ≤ 2 * W.pieceCount := pieceTagIdx_le W p
  cases p with
  | frame => exact absurd rfl hp
  | card i a =>
    have hgi : pieceTagIdx W (.card i a) ≤ 2 * W.pieceCount := hg_le
    have hA0 : i.1 + 1 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    have hA1 : i.1 + 2 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    have hB0 : W.n + 2 + i.1 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    have hB1 : W.n + 2 + i.1 + 1 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    have hdre := abs_lt.mp (hd_re i a)
    have hdim := abs_lt.mp (hd_im i a)
    have hdre_q1 : (-1 : ℚ) ≤ (W.fwd i a).d.re := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ (W.fwd i a).d.re)
    have hdre_q2 : (W.fwd i a).d.re ≤ 1 := by exact_mod_cast (by linarith : ((W.fwd i a).d.re : ℝ) ≤ 1)
    have hmod : (i.1 + 1) % 2 = 0 ∨ (i.1 + 1) % 2 = 1 := by omega
    refine ⟨htag_unit _, htag_arg _ hgi, hM1, ⟨by norm_num [cardSpecOfPiece], by norm_num [cardSpecOfPiece]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h hh; dsimp [cardSpecOfPiece] at hh; split_ifs at hh <;> simp at hh
      exact Or.inr (Or.inl hh)
    · dsimp [cardSpecOfPiece]; split_ifs <;> simp
    · intro h hh; simp [cardSpecOfPiece] at hh
    · simp [cardSpecOfPiece]
    · dsimp [cardSpecOfPiece]; split_ifs <;> simp
    · intro pt hpt; dsimp [cardSpecOfPiece] at hpt
      have hsub : pt = ⟨⟨-2000, 0⟩, tagRotQ W (i.1 + 1)⟩ ∨
          pt = ⟨⟨-2000 + sShiftQ (i.1 + 1), 0⟩, tagRotQ W (W.n + 2 + i.1 + 1)⟩ := by
        split_ifs at hpt <;> simp at hpt <;> tauto
      rcases hsub with rfl | rfl
      · exact ⟨⟨by norm_num, by norm_num⟩, rfl, admissible_tag_pair W hA0 hgi⟩
      · refine ⟨⟨?_, ?_⟩, rfl, admissible_tag_pair W hB1 hgi⟩ <;> (unfold sShiftQ; split_ifs <;> norm_num)
    · dsimp [cardSpecOfPiece]; rcases hmod with hm | hm
      · simp [hm, sShiftQ]; norm_num
      · simp [hm, sShiftQ]; norm_num
    · dsimp [cardSpecOfPiece]; split_ifs <;> simp
    · intro h; simp [cardSpecOfPiece] at h
    · intro pt hpt; dsimp [cardSpecOfPiece] at hpt
      have hsub : pt = ⟨⟨-2000, (heightNat W : ℚ)⟩ + (W.fwd i a).d, (W.fwd i a).v * tagRotQ W (i.1 + 2)⟩ ∨
          pt = ⟨⟨-2000 + sShiftQ (i.1 + 1), (heightNat W : ℚ)⟩, (W.retMotion i a).v * tagRotQ W (W.n + 2 + i.1)⟩ := by
        split_ifs at hpt <;> simp at hpt <;> tauto
      rcases hsub with rfl | rfl
      · refine ⟨⟨?_, ?_⟩, ?_, admissible_output_pair W (W.fwd i a).v_ne_zero (hW.fwd_angle i a) hA1 hgi⟩
        · change -2201 ≤ -2000 + (W.fwd i a).d.re; linarith
        · change -2000 + (W.fwd i a).d.re ≤ -1799; linarith
        · change |(((heightNat W : ℚ) + (W.fwd i a).d.im : ℚ) : ℝ) - 8000 * (halfSlabCount W : ℝ)| ≤ 1 / 10 ^ 6
          push_cast; rw [hH_eq]; rw [show 8000 * (halfSlabCount W : ℝ) + ((W.fwd i a).d.im : ℝ) - 8000 * (halfSlabCount W : ℝ) =
            ((W.fwd i a).d.im : ℝ) by ring]; exact le_of_lt (hd_im i a)
      · refine ⟨⟨?_, ?_⟩, ?_, admissible_output_pair W (W.retMotion i a).v_ne_zero (hW.ret_angle i a) hB0 hgi⟩
        · unfold sShiftQ; split_ifs <;> norm_num
        · unfold sShiftQ; split_ifs <;> norm_num
        · change |((heightNat W : ℚ) : ℝ) - 8000 * (halfSlabCount W : ℝ)| ≤ 1 / 10 ^ 6
          push_cast; rw [hH_eq, sub_self, abs_zero]; norm_num
    · dsimp [cardSpecOfPiece]; rcases hmod with hm | hm
      · simp [hm, sShiftQ]; linarith
      · simp [hm, sShiftQ]; linarith
  | turn =>
    have hAn : W.n + 1 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    have hBn : 2 * W.n + 2 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    refine ⟨htag_unit _, htag_arg _ hg_le, hM1, ⟨by norm_num [cardSpecOfPiece], by norm_num [cardSpecOfPiece]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h hh; simp [cardSpecOfPiece] at hh; exact Or.inr (Or.inl hh)
    · simp [cardSpecOfPiece]
    · intro h hh; simp [cardSpecOfPiece] at hh
    · simp [cardSpecOfPiece]
    · simp [cardSpecOfPiece]
    · intro pt hpt; simp [cardSpecOfPiece] at hpt; subst hpt
      exact ⟨⟨by norm_num, by norm_num⟩, rfl, admissible_tag_pair W hAn hg_le⟩
    · simp [cardSpecOfPiece]
    · simp [cardSpecOfPiece]
    · intro h; simp [cardSpecOfPiece] at h
    · intro pt hpt; simp [cardSpecOfPiece] at hpt; subst hpt
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, admissible_output_pair W W.turnMotion.v_ne_zero hW.turn_angle hBn hg_le⟩
      change |((heightNat W : ℚ) : ℝ) - 8000 * (halfSlabCount W : ℝ)| ≤ 1 / 10 ^ 6
      push_cast; rw [hH_eq, sub_self, abs_zero]; norm_num
    · simp [cardSpecOfPiece]
  | terminal =>
    have hB0 : W.n + 2 ≤ 2 * W.pieceCount := by unfold PairedReturnWord.pieceCount; omega
    refine ⟨htag_unit _, htag_arg _ hg_le, hM1, ⟨by norm_num [cardSpecOfPiece], by norm_num [cardSpecOfPiece]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h hh; simp [cardSpecOfPiece] at hh; rcases hh with rfl | rfl <;> tauto
    · simp [cardSpecOfPiece]; norm_num
    · intro h hh; simp [cardSpecOfPiece] at hh; rcases hh with rfl | rfl <;> tauto
    · simp [cardSpecOfPiece]; norm_num
    · simp [cardSpecOfPiece]
    · intro pt hpt; simp [cardSpecOfPiece] at hpt; subst hpt
      exact ⟨⟨by norm_num, by norm_num⟩, rfl, admissible_tag_pair W hB0 hg_le⟩
    · simp [cardSpecOfPiece]
    · simp [cardSpecOfPiece]
    · intro _; rfl
    · intro pt hpt; simp [cardSpecOfPiece] at hpt
    · simp [cardSpecOfPiece]

/-! ### Section 5c: Simplicity (`cardPoly_closed`) and `cardPoly` -/

/-- Monotone chain simplicity helper: if a sequence of `Plane` points has non-decreasing
coordinate `c` (linear functional `f : Plane →ₗ[ℝ] ℝ`), never stays constant for 2 steps
(`f (p k) < f (p (k + 2))`), and adjacent equal-`f` vertices are distinct, then all vertices
are distinct and all non-adjacent edges are disjoint. -/
private lemma monotone_chain_disjoint {L : ℕ} (p : ℕ → Plane) (f : Plane →ₗ[ℝ] ℝ)
    (hmono : ∀ k, k < L → f (p k) ≤ f (p (k + 1)))
    (hstrict2 : ∀ k, k + 1 < L → f (p k) < f (p (k + 2)))
    (hneq : ∀ k, k < L → f (p k) = f (p (k + 1)) → p k ≠ p (k + 1)) :
    (∀ i j, i < j → j ≤ L → p i ≠ p j) ∧
    (∀ i j, i + 1 < j → j < L →
      Disjoint (segment ℝ (p i) (p (i + 1))) (segment ℝ (p j) (p (j + 1)))) := by
  have hle_of_le : ∀ a b, a ≤ b → b ≤ L → f (p a) ≤ f (p b) := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m hle ih => exact le_trans (ih (by omega)) (hmono m (by omega))
  have hseg_le : ∀ k, k < L → ∀ x ∈ segment ℝ (p k) (p (k + 1)),
      f (p k) ≤ f x ∧ f x ≤ f (p (k + 1)) := by
    intro k hk x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hm := hmono k hk
    constructor <;> nlinarith
  constructor
  · intro i j hij hj heq
    by_cases h1 : i + 1 = j
    · subst h1
      exact hneq i (by omega) (congrArg f heq) heq
    · have hlt : f (p i) < f (p j) :=
        lt_of_lt_of_le (hstrict2 i (by omega)) (hle_of_le (i + 2) j (by omega) hj)
      rw [heq] at hlt; exact lt_irrefl _ hlt
  · intro i j hij hj
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hb1 := hseg_le i (by omega) x hx1
    have hb2 := hseg_le j (by omega) x hx2
    by_cases h2 : i + 2 < j
    · have hlt : f (p (i + 1)) < f (p j) :=
        lt_of_lt_of_le (hstrict2 (i + 1) (by omega)) (hle_of_le (i + 3) j (by omega) (by omega))
      linarith
    · have hjeq : j = i + 2 := by omega
      subst hjeq
      have h12 : f (p (i + 1)) ≤ f (p (i + 2)) := hmono (i + 1) (by omega)
      rcases lt_or_eq_of_le h12 with hlt | heq
      · linarith
      · -- `f (p (i+1)) = f (p (i+2))`, so `f (p i) < f (p (i+1))` and `f (p (i+2)) < f (p (i+3))`.
        have hlt1 : f (p i) < f (p (i + 1)) := by
          have := hstrict2 i (by omega); linarith
        have hlt2 : f (p (i + 2)) < f (p (i + 3)) := by
          have := hstrict2 (i + 1) (by omega); linarith
        have hx_eq1 : x = p (i + 1) := by
          rw [segment_eq_image] at hx1
          rcases hx1 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hf : (1 - t) * f (p i) + t * f (p (i + 1)) = f (p (i + 1)) := by
            have hfx : f ((1 - t) • p i + t • p (i + 1)) = f (p (i + 1)) := by linarith
            simpa [map_add, map_smul, smul_eq_mul] using hfx
          have ht_eq : t = 1 := by nlinarith
          rw [ht_eq]; simp
        have hx_eq2 : x = p (i + 2) := by
          rw [segment_eq_image] at hx2
          rcases hx2 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hf : (1 - t) * f (p (i + 2)) + t * f (p (i + 3)) = f (p (i + 2)) := by
            have hfx : f ((1 - t) • p (i + 2) + t • p (i + 3)) = f (p (i + 2)) := by linarith
            simpa [map_add, map_smul, smul_eq_mul] using hfx
          have ht_eq : t = 0 := by nlinarith
          rw [ht_eq]; simp
        exact hneq (i + 1) (by omega) heq (hx_eq1.symm.trans hx_eq2)

/-- Linear functional extracting the `g`-frame `u`-coordinate of a `Plane` point. -/
noncomputable def gCoordULin (g : GaussianRat) : Plane →ₗ[ℝ] ℝ where
  toFun p := (g.re : ℝ) * p 0 + (g.im : ℝ) * p 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

/-- Linear functional extracting the `g`-frame `v`-coordinate of a `Plane` point. -/
noncomputable def gCoordVLin (g : GaussianRat) : Plane →ₗ[ℝ] ℝ where
  toFun p := -(g.im : ℝ) * p 0 + (g.re : ℝ) * p 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

lemma gCoordULin_c2p (g q : GaussianRat) :
    gCoordULin g (c2p q.toComplex) = (gCoordU g q : ℝ) := by
  simp [gCoordULin, gCoordU, VPort.qdot, c2p, GaussianRat.toComplex]

lemma gCoordVLin_c2p (g q : GaussianRat) :
    gCoordVLin g (c2p q.toComplex) = (gCoordV g q : ℝ) := by
  simp [gCoordVLin, gCoordV, VPort.qdot, c2p, GaussianRat.toComplex]

lemma gCoordULin_gPt {g : GaussianRat} (hg : g.normSq = 1) (u v : ℚ) :
    gCoordULin g (c2p (gPt g u v).toComplex) = (u : ℝ) := by
  rw [gCoordULin_c2p, gCoordU_gPt hg]

lemma gCoordVLin_gPt {g : GaussianRat} (hg : g.normSq = 1) (u v : ℚ) :
    gCoordVLin g (c2p (gPt g u v).toComplex) = (v : ℝ) := by
  rw [gCoordVLin_c2p, gCoordV_gPt hg]

/-- General `g`-frame perturbation bound for `VPort.tunedVert P a g k`:
rotating back by `g⁻¹` puts `tunedVert` within `1/50` of `(1/10) * P.verts k`. -/
lemma tunedVert_gCoord_dist_lt (P : VPort.Prototype7) {a g : GaussianRat}
    (hp : VPort.AdmissibleParams a g) (k : Fin 7) :
    |(gCoordU g (VPort.tunedVert P a g k) : ℝ) - ((P.verts k).1 : ℝ) / 10| < 1 / 50 ∧
    |(gCoordV g (VPort.tunedVert P a g k) : ℝ) - ((P.verts k).2 : ℝ) / 10| < 1 / 50 := by
  have hg_norm : ‖g.toComplex‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hns : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = 1 := by
      have hgu := hp.g_unit
      unfold GaussianRat.normSq at hgu
      exact_mod_cast hgu
    simp only [GaussianRat.toComplex, hns, Real.sqrt_one]
  have h1 := VPort.tuned_vertex_perturbation P hp k
  have h2 := VPort.norm_nomVert_lt P k
  have hua : ‖VPort.unitFrame a‖ = 1 := VPort.norm_unitFrame hp.a_ne_zero
  have hua_sub : ‖VPort.unitFrame a - 1‖ ≤ 1 / 10 ^ 6 := by
    have hre := VPort.unitFrame_re hp.a_ne_zero
    have him := VPort.unitFrame_im a
    set θ := Complex.arg a.toComplex
    have hsq : ‖VPort.unitFrame a - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hre, him]
      have hcs := Real.sin_sq_add_cos_sq θ; nlinarith
    have hcos := Forcing.one_sub_cos_le_half_sq θ
    have hle : ‖VPort.unitFrame a - 1‖ ^ 2 ≤ θ ^ 2 := by linarith
    have habs : ‖VPort.unitFrame a - 1‖ ≤ |θ| := by
      nlinarith [sq_abs θ, norm_nonneg (VPort.unitFrame a - 1), abs_nonneg θ]
    exact le_trans habs hp.arg_a_le
  have hg_sub : ‖starRingEnd ℂ g.toComplex - 1‖ ≤ 1 / 10 ^ 6 := by
    have h1' : starRingEnd ℂ g.toComplex - 1 = starRingEnd ℂ (g.toComplex - 1) := by simp
    rw [h1', Complex.norm_conj]
    exact le_trans (Toolkit.norm_unit_sub_one_le_abs_arg hg_norm) hp.arg_g_le
  have hrel_sub : ‖starRingEnd ℂ g.toComplex * VPort.unitFrame a - 1‖ ≤ 2 / 10 ^ 6 := by
    have hrew : starRingEnd ℂ g.toComplex * VPort.unitFrame a - 1 =
        (starRingEnd ℂ g.toComplex - 1) * VPort.unitFrame a + (VPort.unitFrame a - 1) := by ring
    rw [hrew]
    calc ‖(starRingEnd ℂ g.toComplex - 1) * VPort.unitFrame a + (VPort.unitFrame a - 1)‖
        ≤ ‖(starRingEnd ℂ g.toComplex - 1) * VPort.unitFrame a‖ + ‖VPort.unitFrame a - 1‖ := norm_add_le _ _
      _ = ‖starRingEnd ℂ g.toComplex - 1‖ * ‖VPort.unitFrame a‖ + ‖VPort.unitFrame a - 1‖ := by rw [norm_mul]
      _ ≤ 2 / 10 ^ 6 := by rw [hua, mul_one]; linarith
  have hsc : starRingEnd ℂ g.toComplex * (VPort.tunedVert P a g k).toComplex =
      (1 / 10 : ℝ) • (starRingEnd ℂ g.toComplex * VPort.unitFrame a * VPort.unitFrameVertUnscaled P a g k) := by
    unfold VPort.tunedVert VPort.unitFrameVertUnscaled
    have hmul : VPort.unitFrame a * (starRingEnd ℂ (VPort.unitFrame a) *
        (VPort.tunedVertUnscaled P a g k).toComplex) = (VPort.tunedVertUnscaled P a g k).toComplex := by
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hua]; simp
    have : starRingEnd ℂ g.toComplex * VPort.unitFrame a *
        (starRingEnd ℂ (VPort.unitFrame a) * (VPort.tunedVertUnscaled P a g k).toComplex) =
        starRingEnd ℂ g.toComplex * (VPort.tunedVertUnscaled P a g k).toComplex := by
      rw [mul_assoc, hmul]
    rw [this]
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  set w : ℂ := starRingEnd ℂ g.toComplex * (VPort.tunedVert P a g k).toComplex
  set v0 : ℂ := (1 / 10 : ℝ) • VPort.intPairToComplex (P.verts k)
  have hdist : ‖w - v0‖ < 1 / 50 := by
    have hrew : w - v0 = (1 / 10 : ℝ) • (
        (starRingEnd ℂ g.toComplex * VPort.unitFrame a) *
          (VPort.unitFrameVertUnscaled P a g k - VPort.intPairToComplex (P.verts k)) +
        (starRingEnd ℂ g.toComplex * VPort.unitFrame a - 1) * VPort.intPairToComplex (P.verts k)) := by
      rw [hsc]; dsimp only [v0]; simp [Complex.real_smul]; ring
    rw [hrew, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hnorm_prod : ‖starRingEnd ℂ g.toComplex * VPort.unitFrame a‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, hg_norm, hua, mul_one]
    have htri := norm_add_le
      ((starRingEnd ℂ g.toComplex * VPort.unitFrame a) *
        (VPort.unitFrameVertUnscaled P a g k - VPort.intPairToComplex (P.verts k)))
      ((starRingEnd ℂ g.toComplex * VPort.unitFrame a - 1) * VPort.intPairToComplex (P.verts k))
    rw [norm_mul, hnorm_prod, one_mul, norm_mul] at htri
    have hmul2 : ‖starRingEnd ℂ g.toComplex * VPort.unitFrame a - 1‖ * ‖VPort.intPairToComplex (P.verts k)‖ ≤
        (2 / 10 ^ 6) * 216 := mul_le_mul hrel_sub (le_of_lt h2) (norm_nonneg _) (by norm_num)
    linarith
  have hwre : w.re = (gCoordU g (VPort.tunedVert P a g k) : ℝ) := by
    simp [w, gCoordU, VPort.qdot, GaussianRat.toComplex]
  have hwim : w.im = (gCoordV g (VPort.tunedVert P a g k) : ℝ) := by
    simp [w, gCoordV, VPort.qdot, GaussianRat.toComplex]; ring
  have hv0re : v0.re = ((P.verts k).1 : ℝ) / 10 := by
    simp [v0, VPort.intPairToComplex]; ring
  have hv0im : v0.im = ((P.verts k).2 : ℝ) / 10 := by
    simp [v0, VPort.intPairToComplex]; ring
  constructor
  · have := Complex.abs_re_le_norm (w - v0)
    rw [Complex.sub_re, hwre, hv0re] at this; linarith
  · have := Complex.abs_im_le_norm (w - v0)
    rw [Complex.sub_im, hwim, hv0im] at this; linarith

/-- Exact `g`-frame line incidence for non-designated supports of `VPort.tunedVert P a g k`. -/
lemma dot_tunedVert_g_curr (P : VPort.Prototype7) {a g : GaussianRat}
    (hp : VPort.AdmissibleParams a g) (k : Fin 7) (hne : k ≠ P.desigIdx) :
    VPort.dot (VPort.intPairToComplex (P.supports k).n)
      (starRingEnd ℂ g.toComplex * (VPort.tunedVert P a g k).toComplex) =
      (VPort.tunedRhs P k : ℝ) / 10 := by
  have h := VPort.dot_unitFrameVertUnscaled_curr P hp k
  have hsc : (VPort.tunedVert P a g k).toComplex =
      (1 / 10 : ℝ) • (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a g k) := by
    unfold VPort.tunedVert VPort.unitFrameVertUnscaled
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, VPort.norm_unitFrame hp.a_ne_zero]
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  have hn : VPort.unitFrameNormal P a g k =
      starRingEnd ℂ (VPort.unitFrame a) * (g.toComplex * VPort.intPairToComplex (P.supports k).n) := by
    unfold VPort.unitFrameNormal VPort.relRot
    rw [if_neg hne]; ring
  rw [hsc, mul_smul_comm, VPort.dot_smul_right]
  have h2 : VPort.dot (VPort.intPairToComplex (P.supports k).n)
      (starRingEnd ℂ g.toComplex * (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a g k)) =
      (VPort.tunedRhs P k : ℝ) := by
    rw [← h, hn, VPort.dot_mul_left, starRingEnd_self_apply, VPort.dot_mul_left]
  rw [h2]; ring

lemma dot_tunedVert_g_prev (P : VPort.Prototype7) {a g : GaussianRat}
    (hp : VPort.AdmissibleParams a g) (k : Fin 7) (hne : VPort.prev7 k ≠ P.desigIdx) :
    VPort.dot (VPort.intPairToComplex (P.supports (VPort.prev7 k)).n)
      (starRingEnd ℂ g.toComplex * (VPort.tunedVert P a g k).toComplex) =
      (VPort.tunedRhs P (VPort.prev7 k) : ℝ) / 10 := by
  have h := VPort.dot_unitFrameVertUnscaled_prev P hp k
  have hsc : (VPort.tunedVert P a g k).toComplex =
      (1 / 10 : ℝ) • (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a g k) := by
    unfold VPort.tunedVert VPort.unitFrameVertUnscaled
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, VPort.norm_unitFrame hp.a_ne_zero]
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  have hn : VPort.unitFrameNormal P a g (VPort.prev7 k) =
      starRingEnd ℂ (VPort.unitFrame a) * (g.toComplex * VPort.intPairToComplex (P.supports (VPort.prev7 k)).n) := by
    unfold VPort.unitFrameNormal VPort.relRot
    rw [if_neg hne]; ring
  rw [hsc, mul_smul_comm, VPort.dot_smul_right]
  have h2 : VPort.dot (VPort.intPairToComplex (P.supports (VPort.prev7 k)).n)
      (starRingEnd ℂ g.toComplex * (VPort.unitFrame a * VPort.unitFrameVertUnscaled P a g k)) =
      (VPort.tunedRhs P (VPort.prev7 k) : ℝ) := by
    rw [← h, hn, VPort.dot_mul_left, starRingEnd_self_apply, VPort.dot_mul_left]
  rw [h2]; ring

private def boxSepZ (b1 b2 : ℤ × ℤ × ℤ × ℤ) : Bool :=
  b1.2.1 < b2.1 || b2.2.1 < b1.1 || b1.2.2.2 < b2.2.2.1 || b2.2.2.2 < b1.2.2.1

/-- Scaled integer `(1000 ×)` relative `g`-coordinate bounding boxes for the 15 internal edges
of `outPortVertQ` (for `vTop - vp ∈ [-22.1, -21.9]`). -/
def outPortEdgeBoxZ : Fin 15 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩  => (-12020, -12020, -22100, -7998)
  | ⟨1, _⟩  => (-12020, -7980,  -7998,  -7998)
  | ⟨2, _⟩  => (-8020,  -2180,  -8020,  -2180)
  | ⟨3, _⟩  => (-2320,  -2180,  -2220,  -2002)
  | ⟨4, _⟩  => (-12020, -2280,  -2002,  -2002)
  | ⟨5, _⟩  => (-12020, -12020, -2002,  2002)
  | ⟨6, _⟩  => (-12020, -2280,  2002,   2002)
  | ⟨7, _⟩  => (-2320,  -2180,  2002,   2220)
  | ⟨8, _⟩  => (-8020,  -2180,  2180,   8020)
  | ⟨9, _⟩  => (-12020, -7980,  7998,   7998)
  | ⟨10, _⟩ => (-12020, -12020, 7998,   17978)
  | ⟨11, _⟩ => (-12022, -12020, 17978,  17980)
  | ⟨12, _⟩ => (-29978, -12022, 17980,  17980)
  | ⟨13, _⟩ => (-29980, -29978, 17978,  17980)
  | ⟨14, _⟩ => (-29980, -29980, -22100, 17978)

private lemma outPortEdgeBoxZ_sep :
    ∀ a b : Fin 15, a.1 + 1 < b.1 → boxSepZ (outPortEdgeBoxZ a) (outPortEdgeBoxZ b) = true := by
  decide

/-- Scaled integer `(1000 ×)` relative `g`-coordinate bounding boxes for the 15 internal edges
of `inPortVertQ` (for `vBot - vp ∈ [67.9, 68.1]`). -/
def inPortEdgeBoxZ : Fin 15 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩  => (20,    20,    8998,   68100)
  | ⟨1, _⟩  => (-8720, 20,    8998,   8998)
  | ⟨2, _⟩  => (-8820, -8680, 8780,   9020)
  | ⟨3, _⟩  => (-8820, -2980, 2980,   8820)
  | ⟨4, _⟩  => (-3020, 20,    3002,   3002)
  | ⟨5, _⟩  => (20,    20,    -3002,  3002)
  | ⟨6, _⟩  => (-3020, 20,    -3002,  -3002)
  | ⟨7, _⟩  => (-8820, -2980, -8820,  -2980)
  | ⟨8, _⟩  => (-8820, -8680, -9020,  -8780)
  | ⟨9, _⟩  => (-8720, 20,    -8998,  -8998)
  | ⟨10, _⟩ => (20,    20,    -19978, -8998)
  | ⟨11, _⟩ => (20,    22,    -19980, -19978)
  | ⟨12, _⟩ => (22,    29978, -19980, -19980)
  | ⟨13, _⟩ => (29978, 29980, -19980, -19978)
  | ⟨14, _⟩ => (29980, 29980, -19978, 68100)

private lemma inPortEdgeBoxZ_sep :
    ∀ a b : Fin 15, a.1 + 1 < b.1 → boxSepZ (inPortEdgeBoxZ a) (inPortEdgeBoxZ b) = true := by
  decide

/-- Disjointness of two segments whose `g`-frame coordinates relative to `p` lie in `boxSepZ`-separated boxes. -/
private lemma disjoint_segment_of_gBoxSepZ {g p : GaussianRat}
    {a1 b1 a2 b2 : Plane} {B1 B2 : ℤ × ℤ × ℤ × ℤ}
    (hsep : boxSepZ B1 B2 = true)
    (h1 : ∀ x ∈ segment ℝ a1 b1,
      (B1.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g p : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g p : ℝ)) ≤ (B1.2.1 : ℝ) ∧
      (B1.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g p : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g p : ℝ)) ≤ (B1.2.2.2 : ℝ))
    (h2 : ∀ x ∈ segment ℝ a2 b2,
      (B2.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g p : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g p : ℝ)) ≤ (B2.2.1 : ℝ) ∧
      (B2.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g p : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g p : ℝ)) ≤ (B2.2.2.2 : ℝ)) :
    Disjoint (segment ℝ a1 b1) (segment ℝ a2 b2) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hb1 := h1 x hx1
  have hb2 := h2 x hx2
  unfold boxSepZ at hsep
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsep
  rcases hsep with ((h | h) | h) | h
  · have : (B1.2.1 : ℝ) < (B2.1 : ℝ) := by exact_mod_cast h
    linarith
  · have : (B2.2.1 : ℝ) < (B1.1 : ℝ) := by exact_mod_cast h
    linarith
  · have : (B1.2.2.2 : ℝ) < (B2.2.2.1 : ℝ) := by exact_mod_cast h
    linarith
  · have : (B2.2.2.2 : ℝ) < (B1.2.2.1 : ℝ) := by exact_mod_cast h
    linarith

/-- Segment endpoints in a `g`-frame box imply the entire segment lies in that box. -/
private lemma seg_mem_gBoxZ {g p : GaussianRat} {a b : Plane} {B : ℤ × ℤ × ℤ × ℤ}
    (ha : (B.1 : ℝ) ≤ 1000 * (gCoordULin g a - (gCoordU g p : ℝ)) ∧
          1000 * (gCoordULin g a - (gCoordU g p : ℝ)) ≤ (B.2.1 : ℝ) ∧
          (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g a - (gCoordV g p : ℝ)) ∧
          1000 * (gCoordVLin g a - (gCoordV g p : ℝ)) ≤ (B.2.2.2 : ℝ))
    (hb : (B.1 : ℝ) ≤ 1000 * (gCoordULin g b - (gCoordU g p : ℝ)) ∧
          1000 * (gCoordULin g b - (gCoordU g p : ℝ)) ≤ (B.2.1 : ℝ) ∧
          (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g b - (gCoordV g p : ℝ)) ∧
          1000 * (gCoordVLin g b - (gCoordV g p : ℝ)) ≤ (B.2.2.2 : ℝ)) :
    ∀ x ∈ segment ℝ a b,
      (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g p : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g p : ℝ)) ≤ (B.2.1 : ℝ) ∧
      (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g p : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g p : ℝ)) ≤ (B.2.2.2 : ℝ) := by
  intro x hx
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hu : gCoordULin g ((1 - t) • a + t • b) - (gCoordU g p : ℝ) =
      (1 - t) * (gCoordULin g a - (gCoordU g p : ℝ)) + t * (gCoordULin g b - (gCoordU g p : ℝ)) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hv : gCoordVLin g ((1 - t) • a + t • b) - (gCoordV g p : ℝ) =
      (1 - t) * (gCoordVLin g a - (gCoordV g p : ℝ)) + t * (gCoordVLin g b - (gCoordV g p : ℝ)) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hu, hv]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Helper: `g`-frame `det` in terms of `gCoordULin` and `gCoordVLin` (for unit `g`). -/
private lemma det_eq_gCoord {g : GaussianRat} (hg : g.normSq = 1) (p0 p1 p2 : Plane) :
    Plane.det (p1 - p0) (p2 - p0) =
      (gCoordULin g p1 - gCoordULin g p0) * (gCoordVLin g p2 - gCoordVLin g p0) -
      (gCoordVLin g p1 - gCoordVLin g p0) * (gCoordULin g p2 - gCoordULin g p0) := by
  have hns : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = 1 := by
    unfold GaussianRat.normSq at hg; exact_mod_cast hg
  simp only [Plane.det, PiLp.sub_apply, gCoordULin, gCoordVLin, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination -(((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0)) * hns)

/-- Helper: relative `g`-coordinates of `p + q`. -/
private lemma gCoordU_add_sub (g p q : GaussianRat) :
    gCoordULin g (c2p (p + q).toComplex) - (gCoordU g p : ℝ) = (gCoordU g q : ℝ) := by
  rw [gCoordULin_c2p]; unfold gCoordU VPort.qdot
  change ((g.re * (p.re + q.re) + g.im * (p.im + q.im) : ℚ) : ℝ) - ((g.re * p.re + g.im * p.im : ℚ) : ℝ) = _
  push_cast; ring

private lemma gCoordV_add_sub (g p q : GaussianRat) :
    gCoordVLin g (c2p (p + q).toComplex) - (gCoordV g p : ℝ) = (gCoordV g q : ℝ) := by
  rw [gCoordVLin_c2p]; unfold gCoordV VPort.qdot
  change (((-g.im) * (p.re + q.re) + g.re * (p.im + q.im) : ℚ) : ℝ) - (((-g.im) * p.re + g.re * p.im : ℚ) : ℝ) = _
  push_cast; ring

/-- Exact `g`-frame `v`-coordinates for the 4 horizontal-support vertices of `outPortVertQ`. -/
private lemma outPort_exact_v {a g : GaussianRat} (hp : VPort.AdmissibleParams a g) :
    (gCoordV g (VPort.tunedVert VPort.protoOutLower a g ⟨4, by omega⟩) : ℝ) = -7998 / 1000 ∧
    (gCoordV g (VPort.tunedVert VPort.protoOutLower a g ⟨6, by omega⟩) : ℝ) = -2002 / 1000 ∧
    (gCoordV g (VPort.tunedVert VPort.protoOutUpper a g ⟨1, by omega⟩) : ℝ) = 2002 / 1000 ∧
    (gCoordV g (VPort.tunedVert VPort.protoOutUpper a g ⟨3, by omega⟩) : ℝ) = 7998 / 1000 := by
  have hwim : ∀ q : GaussianRat, (starRingEnd ℂ g.toComplex * q.toComplex).im = (gCoordV g q : ℝ) := fun q => by
    simp [gCoordV, VPort.qdot, GaussianRat.toComplex]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := dot_tunedVert_g_prev VPort.protoOutLower hp ⟨4, by omega⟩ (by decide)
    have hsup : VPort.protoOutLower.supports (VPort.prev7 ⟨4, by omega⟩) = ⟨(0, -1), 80⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutLower (VPort.prev7 ⟨4, by omega⟩) = 80 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoOutLower a g 4) : ℝ) = _; linarith
  · have h := dot_tunedVert_g_curr VPort.protoOutLower hp ⟨6, by omega⟩ (by decide)
    have hsup : VPort.protoOutLower.supports ⟨6, by omega⟩ = ⟨(0, 1), -20⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutLower ⟨6, by omega⟩ = -20 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoOutLower a g 6) : ℝ) = _; linarith
  · have h := dot_tunedVert_g_prev VPort.protoOutUpper hp ⟨1, by omega⟩ (by decide)
    have hsup : VPort.protoOutUpper.supports (VPort.prev7 ⟨1, by omega⟩) = ⟨(0, -1), -20⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutUpper (VPort.prev7 ⟨1, by omega⟩) = -20 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoOutUpper a g 1) : ℝ) = _; linarith
  · have h := dot_tunedVert_g_curr VPort.protoOutUpper hp ⟨3, by omega⟩ (by decide)
    have hsup : VPort.protoOutUpper.supports ⟨3, by omega⟩ = ⟨(0, 1), 80⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoOutUpper ⟨3, by omega⟩ = 80 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoOutUpper a g 3) : ℝ) = _; linarith

/-- Exact `g`-frame `v`-coordinates for the 4 horizontal-support vertices of `inPortVertQ`. -/
private lemma inPort_exact_v {a g : GaussianRat} (hp : VPort.AdmissibleParams a g) :
    (gCoordV g (VPort.tunedVert VPort.protoInUpper a g ⟨5, by omega⟩) : ℝ) = 8998 / 1000 ∧
    (gCoordV g (VPort.tunedVert VPort.protoInUpper a g ⟨0, by omega⟩) : ℝ) = 3002 / 1000 ∧
    (gCoordV g (VPort.tunedVert VPort.protoInLower a g ⟨0, by omega⟩) : ℝ) = -3002 / 1000 ∧
    (gCoordV g (VPort.tunedVert VPort.protoInLower a g ⟨2, by omega⟩) : ℝ) = -8998 / 1000 := by
  have hwim : ∀ q : GaussianRat, (starRingEnd ℂ g.toComplex * q.toComplex).im = (gCoordV g q : ℝ) := fun q => by
    simp [gCoordV, VPort.qdot, GaussianRat.toComplex]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := dot_tunedVert_g_prev VPort.protoInUpper hp ⟨5, by omega⟩ (by decide)
    have hsup : VPort.protoInUpper.supports (VPort.prev7 ⟨5, by omega⟩) = ⟨(0, 1), 90⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoInUpper (VPort.prev7 ⟨5, by omega⟩) = 90 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoInUpper a g 5) : ℝ) = _; linarith
  · have h := dot_tunedVert_g_curr VPort.protoInUpper hp ⟨0, by omega⟩ (by decide)
    have hsup : VPort.protoInUpper.supports ⟨0, by omega⟩ = ⟨(0, -1), -30⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoInUpper ⟨0, by omega⟩ = -30 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoInUpper a g 0) : ℝ) = _; linarith
  · have h := dot_tunedVert_g_prev VPort.protoInLower hp ⟨0, by omega⟩ (by decide)
    have hsup : VPort.protoInLower.supports (VPort.prev7 ⟨0, by omega⟩) = ⟨(0, 1), -30⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoInLower (VPort.prev7 ⟨0, by omega⟩) = -30 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoInLower a g 0) : ℝ) = _; linarith
  · have h := dot_tunedVert_g_curr VPort.protoInLower hp ⟨2, by omega⟩ (by decide)
    have hsup : VPort.protoInLower.supports ⟨2, by omega⟩ = ⟨(0, -1), 90⟩ := by decide
    have hrhs : VPort.tunedRhs VPort.protoInLower ⟨2, by omega⟩ = 90 - 1 / 50 := by
      unfold VPort.tunedRhs; rw [if_neg (by decide), hsup]; norm_num [VPort.intLinf]
    rw [hsup, hrhs] at h; unfold VPort.dot VPort.intPairToComplex at h
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add] at h
    rw [hwim] at h; push_cast at h
    change (gCoordV g (VPort.tunedVert VPort.protoInLower a g 2) : ℝ) = _; linarith

set_option maxHeartbeats 600000 in
/-- Internal simplicity, corners, and bounding box of an output V-port module `outPortVertQ`. -/
lemma outPort_module_simple {g : GaussianRat} {vTop : ℚ} {pt : CardPortSpec}
    (hp : VPort.AdmissibleParams pt.a g)
    (hvTop : (-22100 : ℝ) ≤ 1000 * ((vTop : ℝ) - (gCoordV g pt.apex : ℝ)) ∧
             1000 * ((vTop : ℝ) - (gCoordV g pt.apex : ℝ)) ≤ -21900) :
    let v : Fin 16 → Plane := fun k => c2p (outPortVertQ g vTop pt k).toComplex
    (∀ a : Fin 15, ∀ x ∈ segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩),
      let B := outPortEdgeBoxZ a
      (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ≤ (B.2.1 : ℝ) ∧
      (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ≤ (B.2.2.2 : ℝ)) ∧
    (∀ a b : Fin 15, a.1 + 1 < b.1 →
      Disjoint (segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩))
               (segment ℝ (v ⟨b.1, by omega⟩) (v ⟨b.1 + 1, by omega⟩))) ∧
    (∀ (k : Fin 16) (_hk1 : 1 ≤ k.1) (_hk2 : k.1 ≤ 14),
      Plane.det (v ⟨k.1 + 1, by omega⟩ - v k) (v ⟨k.1 - 1, by have := k.2; omega⟩ - v k) ≠ 0) ∧
    (∀ i j : Fin 16, i ≠ j → v i ≠ v j) := by
  intro v
  have hgu : g.normSq = 1 := hp.g_unit
  have ⟨hv4, hv6, hv1, hv3⟩ := outPort_exact_v hp
  have hd4 := tunedVert_gCoord_dist_lt VPort.protoOutLower hp ⟨4, by omega⟩
  have hd5 := tunedVert_gCoord_dist_lt VPort.protoOutLower hp ⟨5, by omega⟩
  have hd6 := tunedVert_gCoord_dist_lt VPort.protoOutLower hp ⟨6, by omega⟩
  have hu1 := tunedVert_gCoord_dist_lt VPort.protoOutUpper hp ⟨1, by omega⟩
  have hu2 := tunedVert_gCoord_dist_lt VPort.protoOutUpper hp ⟨2, by omega⟩
  have hu3 := tunedVert_gCoord_dist_lt VPort.protoOutUpper hp ⟨3, by omega⟩
  have hnv : ∀ (P : VPort.Prototype7) (k : Fin 7) (a b : ℤ),
      P.verts k = (a, b) → ((P.verts k).1 : ℝ) / 10 = (a : ℝ) / 10 ∧ ((P.verts k).2 : ℝ) / 10 = (b : ℝ) / 10 := by
    intro P k a b h; rw [h]; exact ⟨rfl, rfl⟩
  have ⟨hd4x, _⟩ := hnv VPort.protoOutLower ⟨4, by omega⟩ (-80) (-80) (by decide)
  have ⟨hd5x, hd5y⟩ := hnv VPort.protoOutLower ⟨5, by omega⟩ (-22) (-22) (by decide)
  have ⟨hd6x, _⟩ := hnv VPort.protoOutLower ⟨6, by omega⟩ (-23) (-20) (by decide)
  have ⟨hu1x, _⟩ := hnv VPort.protoOutUpper ⟨1, by omega⟩ (-23) 20 (by decide)
  have ⟨hu2x, hu2y⟩ := hnv VPort.protoOutUpper ⟨2, by omega⟩ (-22) 22 (by decide)
  have ⟨hu3x, _⟩ := hnv VPort.protoOutUpper ⟨3, by omega⟩ (-80) 80 (by decide)
  rw [hd4x] at hd4; rw [hd5x, hd5y] at hd5; rw [hd6x] at hd6
  rw [hu1x] at hu1; rw [hu2x, hu2y] at hu2; rw [hu3x] at hu3
  have hd4u := abs_lt.mp hd4.1; have hd5u := abs_lt.mp hd5.1; have hd5v := abs_lt.mp hd5.2; have hd6u := abs_lt.mp hd6.1
  have hu1u := abs_lt.mp hu1.1; have hu2u := abs_lt.mp hu2.1; have hu2v := abs_lt.mp hu2.2; have hu3u := abs_lt.mp hu3.1
  let ru (k : Fin 16) : ℝ := gCoordULin g (v k) - (gCoordU g pt.apex : ℝ)
  let rv (k : Fin 16) : ℝ := gCoordVLin g (v k) - (gCoordV g pt.apex : ℝ)
  have hru0 : ru ⟨0, by omega⟩ = -1202 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv0 : rv ⟨0, by omega⟩ = (vTop : ℝ) - (gCoordV g pt.apex : ℝ) := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru1 : ru ⟨1, by omega⟩ = -1202 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv1 : rv ⟨1, by omega⟩ = -7998 / 1000 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru2 : ru ⟨2, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoOutLower pt.a g ⟨4, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv2 : rv ⟨2, by omega⟩ = -7998 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv4
  have hru3 : ru ⟨3, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoOutLower pt.a g ⟨5, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv3 : rv ⟨3, by omega⟩ = (gCoordV g (VPort.tunedVert VPort.protoOutLower pt.a g ⟨5, by omega⟩) : ℝ) :=
    gCoordV_add_sub g pt.apex _
  have hru4 : ru ⟨4, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoOutLower pt.a g ⟨6, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv4 : rv ⟨4, by omega⟩ = -2002 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv6
  have hru5 : ru ⟨5, by omega⟩ = -1202 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv5 : rv ⟨5, by omega⟩ = -2002 / 1000 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru6 : ru ⟨6, by omega⟩ = -1202 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv6 : rv ⟨6, by omega⟩ = 2002 / 1000 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru7 : ru ⟨7, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoOutUpper pt.a g ⟨1, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv7 : rv ⟨7, by omega⟩ = 2002 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv1
  have hru8 : ru ⟨8, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoOutUpper pt.a g ⟨2, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv8 : rv ⟨8, by omega⟩ = (gCoordV g (VPort.tunedVert VPort.protoOutUpper pt.a g ⟨2, by omega⟩) : ℝ) :=
    gCoordV_add_sub g pt.apex _
  have hru9 : ru ⟨9, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoOutUpper pt.a g ⟨3, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv9 : rv ⟨9, by omega⟩ = 7998 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv3
  rw [← hru2] at hd4u; rw [← hru3] at hd5u; rw [← hrv3] at hd5v; rw [← hru4] at hd6u
  rw [← hru7] at hu1u; rw [← hru8] at hu2u; rw [← hrv8] at hu2v; rw [← hru9] at hu3u
  simp only [Int.cast_neg, Int.cast_ofNat] at hd4u hd5u hd5v hd6u hu1u hu2u hu2v hu3u
  have hru10 : ru ⟨10, by omega⟩ = -1202 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv10 : rv ⟨10, by omega⟩ = 7998 / 1000 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru11 : ru ⟨11, by omega⟩ = -1202 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv11 : rv ⟨11, by omega⟩ = 17978 / 1000 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru12 : ru ⟨12, by omega⟩ = -12022 / 1000 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv12 : rv ⟨12, by omega⟩ = 1798 / 100 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru13 : ru ⟨13, by omega⟩ = -29978 / 1000 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv13 : rv ⟨13, by omega⟩ = 1798 / 100 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru14 : ru ⟨14, by omega⟩ = -2998 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv14 : rv ⟨14, by omega⟩ = 17978 / 1000 := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hru15 : ru ⟨15, by omega⟩ = -2998 / 100 := by simp [ru, v, outPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv15 : rv ⟨15, by omega⟩ = (vTop : ℝ) - (gCoordV g pt.apex : ℝ) := by simp [rv, v, outPortVertQ, gCoordVLin_gPt hgu]
  have hseg : ∀ (i j : Fin 16) (B : ℤ × ℤ × ℤ × ℤ),
      ((B.1 : ℝ) ≤ 1000 * ru i ∧ 1000 * ru i ≤ (B.2.1 : ℝ) ∧
       (B.2.2.1 : ℝ) ≤ 1000 * rv i ∧ 1000 * rv i ≤ (B.2.2.2 : ℝ)) →
      ((B.1 : ℝ) ≤ 1000 * ru j ∧ 1000 * ru j ≤ (B.2.1 : ℝ) ∧
       (B.2.2.1 : ℝ) ≤ 1000 * rv j ∧ 1000 * rv j ≤ (B.2.2.2 : ℝ)) →
      ∀ x ∈ segment ℝ (v i) (v j),
        (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ∧
        1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ≤ (B.2.1 : ℝ) ∧
        (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ∧
        1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ≤ (B.2.2.2 : ℝ) :=
    fun _ _ _ ha hb => seg_mem_gBoxZ ha hb
  have hrew : ∀ i j : Fin 16,
      (gCoordULin g (v i) - gCoordULin g (v j)) = ru i - ru j ∧
      (gCoordVLin g (v i) - gCoordVLin g (v j)) = rv i - rv j := fun i j => by
    dsimp only [ru, rv]; constructor <;> ring
  have hveq : ∀ i j : Fin 16, v i = v j → ru i = ru j ∧ rv i = rv j := fun i j h => by
    dsimp only [ru, rv]; rw [h]; exact ⟨rfl, rfl⟩
  clear_value ru rv
  clear hv4 hv6 hv1 hv3 hd4 hd5 hd6 hu1 hu2 hu3 hd4x hd5x hd5y hd6x hu1x hu2x hu2y hu3x
    hru2 hru3 hrv3 hru4 hru7 hru8 hrv8 hru9
  have hbox : ∀ a : Fin 15, ∀ x ∈ segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩),
      let B := outPortEdgeBoxZ a
      (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ≤ (B.2.1 : ℝ) ∧
      (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ≤ (B.2.2.2 : ℝ) := by
    intro a; rcases a with ⟨av, hav⟩
    interval_cases av
    · exact hseg ⟨0, by omega⟩ ⟨1, by omega⟩ _
        (by rw [hru0, hrv0]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by norm_num, by norm_num, by linarith [hvTop.1], by linarith [hvTop.2]⟩)
        (by rw [hru1, hrv1]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨1, by omega⟩ ⟨2, by omega⟩ _
        (by rw [hru1, hrv1]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hrv2]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd4u.1], by linarith [hd4u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨2, by omega⟩ ⟨3, by omega⟩ _
        (by rw [hrv2]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd4u.1], by linarith [hd4u.2], by norm_num, by norm_num⟩)
        (by dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd5u.1], by linarith [hd5u.2], by linarith [hd5v.1], by linarith [hd5v.2]⟩)
    · exact hseg ⟨3, by omega⟩ ⟨4, by omega⟩ _
        (by dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd5u.1], by linarith [hd5u.2], by linarith [hd5v.1], by linarith [hd5v.2]⟩)
        (by rw [hrv4]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd6u.1], by linarith [hd6u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨4, by omega⟩ ⟨5, by omega⟩ _
        (by rw [hrv4]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd6u.1], by linarith [hd6u.2], by norm_num, by norm_num⟩)
        (by rw [hru5, hrv5]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨5, by omega⟩ ⟨6, by omega⟩ _
        (by rw [hru5, hrv5]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hru6, hrv6]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨6, by omega⟩ ⟨7, by omega⟩ _
        (by rw [hru6, hrv6]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hrv7]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu1u.1], by linarith [hu1u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨7, by omega⟩ ⟨8, by omega⟩ _
        (by rw [hrv7]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu1u.1], by linarith [hu1u.2], by norm_num, by norm_num⟩)
        (by dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu2u.1], by linarith [hu2u.2], by linarith [hu2v.1], by linarith [hu2v.2]⟩)
    · exact hseg ⟨8, by omega⟩ ⟨9, by omega⟩ _
        (by dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu2u.1], by linarith [hu2u.2], by linarith [hu2v.1], by linarith [hu2v.2]⟩)
        (by rw [hrv9]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu3u.1], by linarith [hu3u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨9, by omega⟩ ⟨10, by omega⟩ _
        (by rw [hrv9]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu3u.1], by linarith [hu3u.2], by norm_num, by norm_num⟩)
        (by rw [hru10, hrv10]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨10, by omega⟩ ⟨11, by omega⟩ _
        (by rw [hru10, hrv10]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hru11, hrv11]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨11, by omega⟩ ⟨12, by omega⟩ _
        (by rw [hru11, hrv11]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hru12, hrv12]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨12, by omega⟩ ⟨13, by omega⟩ _
        (by rw [hru12, hrv12]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hru13, hrv13]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨13, by omega⟩ ⟨14, by omega⟩ _
        (by rw [hru13, hrv13]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hru14, hrv14]; dsimp only [outPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨14, by omega⟩ ⟨15, by omega⟩ _
        (by rw [hru14, hrv14]; dsimp only [outPortEdgeBoxZ]; norm_num)
        (by rw [hru15, hrv15]; dsimp only [outPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by norm_num, by norm_num, by linarith [hvTop.1], by linarith [hvTop.2]⟩)
  have hdisj : ∀ a b : Fin 15, a.1 + 1 < b.1 →
      Disjoint (segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩))
               (segment ℝ (v ⟨b.1, by omega⟩) (v ⟨b.1 + 1, by omega⟩)) :=
    fun a b hab => disjoint_segment_of_gBoxSepZ (outPortEdgeBoxZ_sep a b hab) (hbox a) (hbox b)
  have hdet : ∀ (k : Fin 16) (_hk1 : 1 ≤ k.1) (_hk2 : k.1 ≤ 14),
      Plane.det (v ⟨k.1 + 1, by omega⟩ - v k) (v ⟨k.1 - 1, by have := k.2; omega⟩ - v k) ≠ 0 := by
    intro k hk1 hk2
    rw [det_eq_gCoord hgu]
    rw [(hrew _ _).1, (hrew _ _).2, (hrew _ _).1, (hrew _ _).2]
    rcases k with ⟨kv, hkv⟩; dsimp only at hk1 hk2 ⊢
    interval_cases kv
    · rw [hru1, hrv0, hrv1, hrv2, hru0]; nlinarith only [hvTop.2, hd4u.1]
    · rw [hrv1, hrv2, hru1]; nlinarith only [hd4u.1, hd4u.2, hd5u.1, hd5u.2, hd5v.1, hd5v.2]
    · rw [hrv2, hrv4]; nlinarith only [hd4u.1, hd4u.2, hd5u.1, hd5u.2, hd5v.1, hd5v.2, hd6u.1, hd6u.2]
    · rw [hru5, hrv4, hrv5]; nlinarith only [hd5u.1, hd5u.2, hd5v.1, hd5v.2, hd6u.1, hd6u.2]
    · rw [hru6, hru5, hrv4, hrv5, hrv6]; nlinarith only [hd6u.1]
    · rw [hru6, hrv5, hrv6, hrv7, hru5]; nlinarith only [hu1u.1]
    · rw [hru6, hrv6, hrv7]; nlinarith only [hu1u.1, hu1u.2, hu2u.1, hu2u.2, hu2v.1, hu2v.2]
    · rw [hrv7, hrv9]; nlinarith only [hu1u.1, hu1u.2, hu2u.1, hu2u.2, hu2v.1, hu2v.2, hu3u.1, hu3u.2]
    · rw [hru10, hrv9, hrv10]; nlinarith only [hu2u.1, hu2u.2, hu2v.1, hu2v.2, hu3u.1, hu3u.2]
    · rw [hru11, hru10, hrv9, hrv10, hrv11]; nlinarith only [hu3u.1]
    · rw [hru12, hru11, hrv10, hrv11, hrv12, hru10]; norm_num
    · rw [hru13, hru12, hrv11, hrv12, hrv13, hru11]; norm_num
    · rw [hru14, hru13, hrv12, hrv13, hrv14, hru12]; norm_num
    · rw [hru15, hru14, hrv13, hrv14, hrv15, hru13]; nlinarith only [hvTop.2]
  have hinj : ∀ i j : Fin 16, i ≠ j → v i ≠ v j := by
    have hlt : ∀ i j : Fin 16, i.1 < j.1 → v i ≠ v j := by
      intro i j hij heq
      by_cases h1 : i.1 + 1 = j.1
      · have hpair : ru i ≠ ru j ∨ rv i ≠ rv j := by
          rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; dsimp only at h1 ⊢
          have hj_eq : jv = iv + 1 := by omega
          subst hj_eq
          have hiv15 : iv < 15 := by omega
          interval_cases iv <;>
            first
            | (right; linarith only [hrv0, hrv1, hvTop.2])
            | (left; linarith only [hru1, hd4u.1])
            | (left; linarith only [hd4u.2, hd5u.1])
            | (right; linarith only [hrv4, hd5v.2])
            | (left; linarith only [hru5, hd6u.1])
            | (right; linarith only [hrv5, hrv6])
            | (left; linarith only [hru6, hu1u.1])
            | (right; linarith only [hrv7, hu2v.1])
            | (left; linarith only [hu2u.1, hu3u.2])
            | (left; linarith only [hru10, hu3u.1])
            | (right; linarith only [hrv10, hrv11])
            | (left; linarith only [hru11, hru12])
            | (left; linarith only [hru12, hru13])
            | (left; linarith only [hru13, hru14])
            | (right; linarith only [hrv14, hrv15, hvTop.2])
        rcases hpair with hu | hv'
        · exact hu (hveq i j heq).1
        · exact hv' (hveq i j heq).2
      · by_cases hj15 : j.1 < 15
        · have hd := hdisj ⟨i.1, by omega⟩ ⟨j.1, hj15⟩ (show i.1 + 1 < j.1 by omega)
          exact Set.disjoint_left.mp hd (left_mem_segment ℝ _ _) (heq ▸ left_mem_segment ℝ _ _)
        · have hj_eq : j = ⟨15, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
          rw [hj_eq] at heq hij
          by_cases hi13 : i.1 < 13
          · have hd := hdisj ⟨i.1, by omega⟩ ⟨14, by omega⟩ (show (⟨i.1, by omega⟩ : Fin 15).1 + 1 < (⟨14, by omega⟩ : Fin 15).1 by dsimp; omega)
            exact Set.disjoint_left.mp hd (left_mem_segment ℝ _ _) (heq ▸ right_mem_segment ℝ _ _)
          · have hrv_ne : rv i ≠ rv ⟨15, by omega⟩ := by
              rcases i with ⟨iv, hiv⟩; dsimp only at hi13 hij ⊢
              have hi15 : iv < 15 := hij
              interval_cases iv
              · linarith only [hrv13, hrv15, hvTop.2]
              · linarith only [hrv14, hrv15, hvTop.2]
            exact hrv_ne (hveq i ⟨15, by omega⟩ heq).2
    intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  exact ⟨hbox, hdisj, hdet, hinj⟩

set_option maxHeartbeats 600000 in
/-- Internal simplicity, corners, and bounding box of an input V-port module `inPortVertQ`. -/
lemma inPort_module_simple {g : GaussianRat} {vBot : ℚ} {pt : CardPortSpec}
    (hp : VPort.AdmissibleParams pt.a g)
    (hvBot : (67900 : ℝ) ≤ 1000 * ((vBot : ℝ) - (gCoordV g pt.apex : ℝ)) ∧
             1000 * ((vBot : ℝ) - (gCoordV g pt.apex : ℝ)) ≤ 68100) :
    let v : Fin 16 → Plane := fun k => c2p (inPortVertQ g vBot pt k).toComplex
    (∀ a : Fin 15, ∀ x ∈ segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩),
      let B := inPortEdgeBoxZ a
      (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ≤ (B.2.1 : ℝ) ∧
      (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ≤ (B.2.2.2 : ℝ)) ∧
    (∀ a b : Fin 15, a.1 + 1 < b.1 →
      Disjoint (segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩))
               (segment ℝ (v ⟨b.1, by omega⟩) (v ⟨b.1 + 1, by omega⟩))) ∧
    (∀ (k : Fin 16) (_hk1 : 1 ≤ k.1) (_hk2 : k.1 ≤ 14),
      Plane.det (v ⟨k.1 + 1, by omega⟩ - v k) (v ⟨k.1 - 1, by have := k.2; omega⟩ - v k) ≠ 0) ∧
    (∀ i j : Fin 16, i ≠ j → v i ≠ v j) := by
  intro v
  have hgu : g.normSq = 1 := hp.g_unit
  have ⟨hv5, hv0u, hv0d, hv2d⟩ := inPort_exact_v hp
  have hu5 := tunedVert_gCoord_dist_lt VPort.protoInUpper hp ⟨5, by omega⟩
  have hu6 := tunedVert_gCoord_dist_lt VPort.protoInUpper hp ⟨6, by omega⟩
  have hu0 := tunedVert_gCoord_dist_lt VPort.protoInUpper hp ⟨0, by omega⟩
  have hd0 := tunedVert_gCoord_dist_lt VPort.protoInLower hp ⟨0, by omega⟩
  have hd1 := tunedVert_gCoord_dist_lt VPort.protoInLower hp ⟨1, by omega⟩
  have hd2 := tunedVert_gCoord_dist_lt VPort.protoInLower hp ⟨2, by omega⟩
  have hnv : ∀ (P : VPort.Prototype7) (k : Fin 7) (a b : ℤ),
      P.verts k = (a, b) → ((P.verts k).1 : ℝ) / 10 = (a : ℝ) / 10 ∧ ((P.verts k).2 : ℝ) / 10 = (b : ℝ) / 10 := by
    intro P k a b h; rw [h]; exact ⟨rfl, rfl⟩
  have ⟨hu5x, _⟩ := hnv VPort.protoInUpper ⟨5, by omega⟩ (-87) 90 (by decide)
  have ⟨hu6x, hu6y⟩ := hnv VPort.protoInUpper ⟨6, by omega⟩ (-88) 88 (by decide)
  have ⟨hu0x, _⟩ := hnv VPort.protoInUpper ⟨0, by omega⟩ (-30) 30 (by decide)
  have ⟨hd0x, _⟩ := hnv VPort.protoInLower ⟨0, by omega⟩ (-30) (-30) (by decide)
  have ⟨hd1x, hd1y⟩ := hnv VPort.protoInLower ⟨1, by omega⟩ (-88) (-88) (by decide)
  have ⟨hd2x, _⟩ := hnv VPort.protoInLower ⟨2, by omega⟩ (-87) (-90) (by decide)
  rw [hu5x] at hu5; rw [hu6x, hu6y] at hu6; rw [hu0x] at hu0
  rw [hd0x] at hd0; rw [hd1x, hd1y] at hd1; rw [hd2x] at hd2
  have hu5u := abs_lt.mp hu5.1; have hu6u := abs_lt.mp hu6.1; have hu6v := abs_lt.mp hu6.2; have hu0u := abs_lt.mp hu0.1
  have hd0u := abs_lt.mp hd0.1; have hd1u := abs_lt.mp hd1.1; have hd1v := abs_lt.mp hd1.2; have hd2u := abs_lt.mp hd2.1
  let ru (k : Fin 16) : ℝ := gCoordULin g (v k) - (gCoordU g pt.apex : ℝ)
  let rv (k : Fin 16) : ℝ := gCoordVLin g (v k) - (gCoordV g pt.apex : ℝ)
  have hru0 : ru ⟨0, by omega⟩ = 2 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv0 : rv ⟨0, by omega⟩ = (vBot : ℝ) - (gCoordV g pt.apex : ℝ) := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]
  have hru1 : ru ⟨1, by omega⟩ = 2 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv1 : rv ⟨1, by omega⟩ = 8998 / 1000 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]
  have hru2 : ru ⟨2, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoInUpper pt.a g ⟨5, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv2 : rv ⟨2, by omega⟩ = 8998 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv5
  have hru3 : ru ⟨3, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoInUpper pt.a g ⟨6, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv3 : rv ⟨3, by omega⟩ = (gCoordV g (VPort.tunedVert VPort.protoInUpper pt.a g ⟨6, by omega⟩) : ℝ) :=
    gCoordV_add_sub g pt.apex _
  have hru4 : ru ⟨4, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoInUpper pt.a g ⟨0, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv4 : rv ⟨4, by omega⟩ = 3002 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv0u
  have hru5 : ru ⟨5, by omega⟩ = 2 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv5 : rv ⟨5, by omega⟩ = 3002 / 1000 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]
  have hru6 : ru ⟨6, by omega⟩ = 2 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv6 : rv ⟨6, by omega⟩ = -3002 / 1000 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru7 : ru ⟨7, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoInLower pt.a g ⟨0, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv7 : rv ⟨7, by omega⟩ = -3002 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv0d
  have hru8 : ru ⟨8, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoInLower pt.a g ⟨1, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv8 : rv ⟨8, by omega⟩ = (gCoordV g (VPort.tunedVert VPort.protoInLower pt.a g ⟨1, by omega⟩) : ℝ) :=
    gCoordV_add_sub g pt.apex _
  have hru9 : ru ⟨9, by omega⟩ = (gCoordU g (VPort.tunedVert VPort.protoInLower pt.a g ⟨2, by omega⟩) : ℝ) :=
    gCoordU_add_sub g pt.apex _
  have hrv9 : rv ⟨9, by omega⟩ = -8998 / 1000 := (gCoordV_add_sub g pt.apex _).trans hv2d
  rw [← hru2] at hu5u; rw [← hru3] at hu6u; rw [← hrv3] at hu6v; rw [← hru4] at hu0u
  rw [← hru7] at hd0u; rw [← hru8] at hd1u; rw [← hrv8] at hd1v; rw [← hru9] at hd2u
  simp only [Int.cast_neg, Int.cast_ofNat] at hu5u hu6u hu6v hu0u hd0u hd1u hd1v hd2u
  have hru10 : ru ⟨10, by omega⟩ = 2 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv10 : rv ⟨10, by omega⟩ = -8998 / 1000 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru11 : ru ⟨11, by omega⟩ = 2 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv11 : rv ⟨11, by omega⟩ = -19978 / 1000 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru12 : ru ⟨12, by omega⟩ = 22 / 1000 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv12 : rv ⟨12, by omega⟩ = -1998 / 100 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru13 : ru ⟨13, by omega⟩ = 29978 / 1000 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]; ring
  have hrv13 : rv ⟨13, by omega⟩ = -1998 / 100 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru14 : ru ⟨14, by omega⟩ = 2998 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv14 : rv ⟨14, by omega⟩ = -19978 / 1000 := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]; ring
  have hru15 : ru ⟨15, by omega⟩ = 2998 / 100 := by simp [ru, v, inPortVertQ, gCoordULin_gPt hgu]
  have hrv15 : rv ⟨15, by omega⟩ = (vBot : ℝ) - (gCoordV g pt.apex : ℝ) := by simp [rv, v, inPortVertQ, gCoordVLin_gPt hgu]
  have hseg : ∀ (i j : Fin 16) (B : ℤ × ℤ × ℤ × ℤ),
      ((B.1 : ℝ) ≤ 1000 * ru i ∧ 1000 * ru i ≤ (B.2.1 : ℝ) ∧
       (B.2.2.1 : ℝ) ≤ 1000 * rv i ∧ 1000 * rv i ≤ (B.2.2.2 : ℝ)) →
      ((B.1 : ℝ) ≤ 1000 * ru j ∧ 1000 * ru j ≤ (B.2.1 : ℝ) ∧
       (B.2.2.1 : ℝ) ≤ 1000 * rv j ∧ 1000 * rv j ≤ (B.2.2.2 : ℝ)) →
      ∀ x ∈ segment ℝ (v i) (v j),
        (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ∧
        1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ≤ (B.2.1 : ℝ) ∧
        (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ∧
        1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ≤ (B.2.2.2 : ℝ) :=
    fun _ _ _ ha hb => seg_mem_gBoxZ ha hb
  have hrew : ∀ i j : Fin 16,
      (gCoordULin g (v i) - gCoordULin g (v j)) = ru i - ru j ∧
      (gCoordVLin g (v i) - gCoordVLin g (v j)) = rv i - rv j := fun i j => by
    dsimp only [ru, rv]; constructor <;> ring
  have hveq : ∀ i j : Fin 16, v i = v j → ru i = ru j ∧ rv i = rv j := fun i j h => by
    dsimp only [ru, rv]; rw [h]; exact ⟨rfl, rfl⟩
  clear_value ru rv
  clear hv5 hv0u hv0d hv2d hu5 hu6 hu0 hd0 hd1 hd2 hu5x hu6x hu6y hu0x hd0x hd1x hd1y hd2x
    hru2 hru3 hrv3 hru4 hru7 hru8 hrv8 hru9
  have hbox : ∀ a : Fin 15, ∀ x ∈ segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩),
      let B := inPortEdgeBoxZ a
      (B.1 : ℝ) ≤ 1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ∧
      1000 * (gCoordULin g x - (gCoordU g pt.apex : ℝ)) ≤ (B.2.1 : ℝ) ∧
      (B.2.2.1 : ℝ) ≤ 1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ∧
      1000 * (gCoordVLin g x - (gCoordV g pt.apex : ℝ)) ≤ (B.2.2.2 : ℝ) := by
    intro a; rcases a with ⟨av, hav⟩
    interval_cases av
    · exact hseg ⟨0, by omega⟩ ⟨1, by omega⟩ _
        (by rw [hru0, hrv0]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_ofNat]; exact ⟨by norm_num, by norm_num, by linarith [hvBot.1], by linarith [hvBot.2]⟩)
        (by rw [hru1, hrv1]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨1, by omega⟩ ⟨2, by omega⟩ _
        (by rw [hru1, hrv1]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hrv2]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu5u.1], by linarith [hu5u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨2, by omega⟩ ⟨3, by omega⟩ _
        (by rw [hrv2]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu5u.1], by linarith [hu5u.2], by norm_num, by norm_num⟩)
        (by dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu6u.1], by linarith [hu6u.2], by linarith [hu6v.1], by linarith [hu6v.2]⟩)
    · exact hseg ⟨3, by omega⟩ ⟨4, by omega⟩ _
        (by dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu6u.1], by linarith [hu6u.2], by linarith [hu6v.1], by linarith [hu6v.2]⟩)
        (by rw [hrv4]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu0u.1], by linarith [hu0u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨4, by omega⟩ ⟨5, by omega⟩ _
        (by rw [hrv4]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hu0u.1], by linarith [hu0u.2], by norm_num, by norm_num⟩)
        (by rw [hru5, hrv5]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨5, by omega⟩ ⟨6, by omega⟩ _
        (by rw [hru5, hrv5]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hru6, hrv6]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨6, by omega⟩ ⟨7, by omega⟩ _
        (by rw [hru6, hrv6]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hrv7]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd0u.1], by linarith [hd0u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨7, by omega⟩ ⟨8, by omega⟩ _
        (by rw [hrv7]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd0u.1], by linarith [hd0u.2], by norm_num, by norm_num⟩)
        (by dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd1u.1], by linarith [hd1u.2], by linarith [hd1v.1], by linarith [hd1v.2]⟩)
    · exact hseg ⟨8, by omega⟩ ⟨9, by omega⟩ _
        (by dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd1u.1], by linarith [hd1u.2], by linarith [hd1v.1], by linarith [hd1v.2]⟩)
        (by rw [hrv9]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd2u.1], by linarith [hd2u.2], by norm_num, by norm_num⟩)
    · exact hseg ⟨9, by omega⟩ ⟨10, by omega⟩ _
        (by rw [hrv9]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith [hd2u.1], by linarith [hd2u.2], by norm_num, by norm_num⟩)
        (by rw [hru10, hrv10]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨10, by omega⟩ ⟨11, by omega⟩ _
        (by rw [hru10, hrv10]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hru11, hrv11]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨11, by omega⟩ ⟨12, by omega⟩ _
        (by rw [hru11, hrv11]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hru12, hrv12]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨12, by omega⟩ ⟨13, by omega⟩ _
        (by rw [hru12, hrv12]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hru13, hrv13]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨13, by omega⟩ ⟨14, by omega⟩ _
        (by rw [hru13, hrv13]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hru14, hrv14]; dsimp only [inPortEdgeBoxZ]; norm_num)
    · exact hseg ⟨14, by omega⟩ ⟨15, by omega⟩ _
        (by rw [hru14, hrv14]; dsimp only [inPortEdgeBoxZ]; norm_num)
        (by rw [hru15, hrv15]; dsimp only [inPortEdgeBoxZ]; simp only [Int.cast_neg, Int.cast_ofNat]; exact ⟨by norm_num, by norm_num, by linarith [hvBot.1], by linarith [hvBot.2]⟩)
  have hdisj : ∀ a b : Fin 15, a.1 + 1 < b.1 →
      Disjoint (segment ℝ (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩))
               (segment ℝ (v ⟨b.1, by omega⟩) (v ⟨b.1 + 1, by omega⟩)) :=
    fun a b hab => disjoint_segment_of_gBoxSepZ (inPortEdgeBoxZ_sep a b hab) (hbox a) (hbox b)
  have hdet : ∀ (k : Fin 16) (_hk1 : 1 ≤ k.1) (_hk2 : k.1 ≤ 14),
      Plane.det (v ⟨k.1 + 1, by omega⟩ - v k) (v ⟨k.1 - 1, by have := k.2; omega⟩ - v k) ≠ 0 := by
    intro k hk1 hk2
    rw [det_eq_gCoord hgu]
    rw [(hrew _ _).1, (hrew _ _).2, (hrew _ _).1, (hrew _ _).2]
    rcases k with ⟨kv, hkv⟩; dsimp only at hk1 hk2 ⊢
    interval_cases kv
    · rw [hru1, hrv0, hrv1, hrv2, hru0]; nlinarith only [hvBot.1, hu5u.2]
    · rw [hrv1, hrv2, hru1]; nlinarith only [hu5u.1, hu5u.2, hu6u.1, hu6u.2, hu6v.1, hu6v.2]
    · rw [hrv2, hrv4]; nlinarith only [hu5u.1, hu5u.2, hu6u.1, hu6u.2, hu6v.1, hu6v.2, hu0u.1, hu0u.2]
    · rw [hru5, hrv4, hrv5]; nlinarith only [hu6u.1, hu6u.2, hu6v.1, hu6v.2, hu0u.1, hu0u.2]
    · rw [hru6, hru5, hrv4, hrv5, hrv6]; nlinarith only [hu0u.2]
    · rw [hru6, hrv5, hrv6, hrv7, hru5]; nlinarith only [hd0u.2]
    · rw [hru6, hrv6, hrv7]; nlinarith only [hd0u.1, hd0u.2, hd1u.1, hd1u.2, hd1v.1, hd1v.2]
    · rw [hrv7, hrv9]; nlinarith only [hd0u.1, hd0u.2, hd1u.1, hd1u.2, hd1v.1, hd1v.2, hd2u.1, hd2u.2]
    · rw [hru10, hrv9, hrv10]; nlinarith only [hd1u.1, hd1u.2, hd1v.1, hd1v.2, hd2u.1, hd2u.2]
    · rw [hru11, hru10, hrv9, hrv10, hrv11]; nlinarith only [hd2u.2]
    · rw [hru12, hru11, hrv10, hrv11, hrv12, hru10]; norm_num
    · rw [hru13, hru12, hrv11, hrv12, hrv13, hru11]; norm_num
    · rw [hru14, hru13, hrv12, hrv13, hrv14, hru12]; norm_num
    · rw [hru15, hru14, hrv13, hrv14, hrv15, hru13]; nlinarith only [hvBot.1]
  have hinj : ∀ i j : Fin 16, i ≠ j → v i ≠ v j := by
    have hlt : ∀ i j : Fin 16, i.1 < j.1 → v i ≠ v j := by
      intro i j hij heq
      by_cases h1 : i.1 + 1 = j.1
      · have hpair : ru i ≠ ru j ∨ rv i ≠ rv j := by
          rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; dsimp only at h1 ⊢
          have hj_eq : jv = iv + 1 := by omega
          subst hj_eq
          have hiv15 : iv < 15 := by omega
          interval_cases iv <;>
            first
            | (right; linarith only [hrv0, hrv1, hvBot.1])
            | (left; linarith only [hru1, hu5u.2])
            | (right; linarith only [hrv2, hu6v.2])
            | (left; linarith only [hu6u.2, hu0u.1])
            | (left; linarith only [hru5, hu0u.2])
            | (right; linarith only [hrv5, hrv6])
            | (left; linarith only [hru6, hd0u.2])
            | (left; linarith only [hd0u.1, hd1u.2])
            | (right; linarith only [hrv9, hd1v.1])
            | (left; linarith only [hru10, hd2u.2])
            | (right; linarith only [hrv10, hrv11])
            | (left; linarith only [hru11, hru12])
            | (left; linarith only [hru12, hru13])
            | (left; linarith only [hru13, hru14])
            | (right; linarith only [hrv14, hrv15, hvBot.1])
        rcases hpair with hu | hv'
        · exact hu (hveq i j heq).1
        · exact hv' (hveq i j heq).2
      · by_cases hj15 : j.1 < 15
        · have hd := hdisj ⟨i.1, by omega⟩ ⟨j.1, hj15⟩ (show i.1 + 1 < j.1 by omega)
          exact Set.disjoint_left.mp hd (left_mem_segment ℝ _ _) (heq ▸ left_mem_segment ℝ _ _)
        · have hj_eq : j = ⟨15, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
          rw [hj_eq] at heq hij
          by_cases hi13 : i.1 < 13
          · have hd := hdisj ⟨i.1, by omega⟩ ⟨14, by omega⟩ (show (⟨i.1, by omega⟩ : Fin 15).1 + 1 < (⟨14, by omega⟩ : Fin 15).1 by dsimp; omega)
            exact Set.disjoint_left.mp hd (left_mem_segment ℝ _ _) (heq ▸ right_mem_segment ℝ _ _)
          · have hrv_ne : rv i ≠ rv ⟨15, by omega⟩ := by
              rcases i with ⟨iv, hiv⟩; dsimp only at hi13 hij ⊢
              have hi15 : iv < 15 := hij
              interval_cases iv
              · linarith only [hrv13, hrv15, hvBot.1]
              · linarith only [hrv14, hrv15, hvBot.1]
            exact hrv_ne (hveq i ⟨15, by omega⟩ heq).2
    intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  exact ⟨hbox, hdisj, hdet, hinj⟩

/-- Real/imaginary bounds on `S.g` from `ValidCardSpec S`. -/
lemma validCardSpec_g_bounds {S : CardSpec} (hS : ValidCardSpec S) :
    1 - 1 / 10 ^ 12 ≤ (S.g.re : ℝ) ∧ (S.g.re : ℝ) ≤ 1 ∧ |(S.g.im : ℝ)| ≤ 1 / 10 ^ 6 := by
  have hg_norm : ‖S.g.toComplex‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hgu := hS.g_unit; unfold GaussianRat.normSq at hgu
    have hns : (S.g.re : ℝ) ^ 2 + (S.g.im : ℝ) ^ 2 = 1 := by exact_mod_cast hgu
    simp only [GaussianRat.toComplex, hns, Real.sqrt_one]
  have hre : (S.g.re : ℝ) = Real.cos (Complex.arg S.g.toComplex) :=
    Toolkit.unit_re_eq_cos_arg hg_norm
  have him : (S.g.im : ℝ) = Real.sin (Complex.arg S.g.toComplex) :=
    Toolkit.unit_im_eq_sin_arg hg_norm
  have harg := hS.g_arg
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    have hc := Forcing.one_sub_cos_le_half_sq (Complex.arg S.g.toComplex)
    have hsq : (Complex.arg S.g.toComplex) ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) harg 2
    linarith [show (1 / 10 ^ 6 : ℝ) ^ 2 / 2 ≤ 1 / 10 ^ 12 by norm_num]
  · rw [hre]; exact Real.cos_le_one _
  · rw [him]; exact le_trans Real.abs_sin_le_abs harg

/-- Chamber-coordinate approximation for `gPt g (slabU g j + dx) (slabV g j + dy)`. -/
private lemma gPt_slab_chamber_approx {S : CardSpec} (hS : ValidCardSpec S) (j : ℕ) (dx dy : ℚ) :
    let z := gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)
    |(z.re : ℝ) - (dx : ℝ)| ≤ (1 / 10 ^ 6) * (|(dx : ℝ)| + |(dy : ℝ)|) ∧
    |(z.im : ℝ) - ((4000 * (j : ℝ) + 2000) + (dy : ℝ))| ≤ (1 / 10 ^ 6) * (|(dx : ℝ)| + |(dy : ℝ)|) := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hgu := hS.g_unit
  have hsplit : gPt S.g (slabU S.g j + dx) (slabV S.g j + dy) =
      slabCenterQ j + gPt S.g dx dy := by
    have hc : gPt S.g (slabU S.g j) (slabV S.g j) = slabCenterQ j :=
      gPt_gCoord hgu (slabCenterQ j)
    rw [← hc]
    ext <;> simp [gPt] <;> ring
  dsimp only
  rw [hsplit]
  have hre_eq : ((slabCenterQ j + gPt S.g dx dy).re : ℝ) - (dx : ℝ) =
      (dx : ℝ) * ((S.g.re : ℝ) - 1) - (dy : ℝ) * (S.g.im : ℝ) := by
    simp [slabCenterQ, gPt]; ring
  have him_eq : ((slabCenterQ j + gPt S.g dx dy).im : ℝ) - (4000 * (j : ℝ) + 2000 + (dy : ℝ)) =
      (dx : ℝ) * (S.g.im : ℝ) + (dy : ℝ) * ((S.g.re : ℝ) - 1) := by
    simp [slabCenterQ, gPt]; ring
  have hre_diff : |(S.g.re : ℝ) - 1| ≤ 1 / 10 ^ 6 := by
    rw [abs_le]; constructor <;> linarith
  have h1 : |(dx : ℝ) * ((S.g.re : ℝ) - 1)| ≤ (1 / 10 ^ 6) * |(dx : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hre_diff (abs_nonneg _)
  have h2 : |(dy : ℝ) * (S.g.im : ℝ)| ≤ (1 / 10 ^ 6) * |(dy : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right him_le (abs_nonneg _)
  have h3 : |(dx : ℝ) * (S.g.im : ℝ)| ≤ (1 / 10 ^ 6) * |(dx : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right him_le (abs_nonneg _)
  have h4 : |(dy : ℝ) * ((S.g.re : ℝ) - 1)| ≤ (1 / 10 ^ 6) * |(dy : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hre_diff (abs_nonneg _)
  constructor
  · rw [hre_eq]
    calc |(dx : ℝ) * ((S.g.re : ℝ) - 1) - (dy : ℝ) * (S.g.im : ℝ)|
        ≤ |(dx : ℝ) * ((S.g.re : ℝ) - 1)| + |(dy : ℝ) * (S.g.im : ℝ)| := abs_sub _ _
      _ ≤ (1 / 10 ^ 6) * (|(dx : ℝ)| + |(dy : ℝ)|) := by linarith
  · rw [him_eq]
    calc |(dx : ℝ) * (S.g.im : ℝ) + (dy : ℝ) * ((S.g.re : ℝ) - 1)|
        ≤ |(dx : ℝ) * (S.g.im : ℝ)| + |(dy : ℝ) * ((S.g.re : ℝ) - 1)| := abs_add_le _ _
      _ ≤ (1 / 10 ^ 6) * (|(dx : ℝ)| + |(dy : ℝ)|) := by linarith

/-- Top-port relative `v`-coordinate bound `hvTop` for any output port of a `ValidCardSpec`. -/
lemma validCardSpec_outPort_hvTop {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.outPorts) :
    (-22100 : ℝ) ≤ 1000 * ((vTopLast S : ℝ) - (gCoordV S.g pt.apex : ℝ)) ∧
    1000 * ((vTopLast S : ℝ) - (gCoordV S.g pt.apex : ℝ)) ≤ -21900 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hnotTerm : S.isTerminal = false := by
    cases ht : S.isTerminal
    · rfl
    · rw [hS.outPorts_term ht] at hpt; cases hpt
  obtain ⟨⟨hax_lo, hax_hi⟩, hay, _⟩ := hS.outPorts_props pt hpt
  have hM1 := hS.M_ge
  have hM2 : ((2 * S.M - 1 : ℕ) : ℝ) = 2 * (S.M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * S.M)]; push_cast; ring
  have hdiff : (vTopLast S : ℝ) - (gCoordV S.g pt.apex : ℝ) =
      (S.g.re : ℝ) * ((8000 * (S.M : ℝ) - (pt.apex.im : ℝ)) - 2000) +
      197798 / 100 + (S.g.im : ℝ) * (pt.apex.re : ℝ) := by
    unfold vTopLast slabV slabCenterQ gCoordV VPort.qdot
    rw [hnotTerm]; simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast; rw [hM2]; ring
  rw [hdiff]
  have hax_abs : |(pt.apex.re : ℝ)| ≤ 2201 := by
    have hlo : (-2201 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hax_lo
    have hhi : (pt.apex.re : ℝ) ≤ -1799 := by exact_mod_cast hax_hi
    rw [abs_le]; constructor <;> linarith
  have hgx : |(S.g.im : ℝ) * (pt.apex.re : ℝ)| ≤ 2201 / 10 ^ 6 := by
    rw [abs_mul]
    have h1 := mul_le_mul him_le hax_abs (abs_nonneg _) (by norm_num)
    linarith
  have hgx' := abs_le.mp hgx
  have hay' := abs_le.mp hay
  constructor <;> nlinarith

/-- Bottom-port relative `v`-coordinate bound `hvBot` for any input port of a `ValidCardSpec`. -/
lemma validCardSpec_inPort_hvBot {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.inPorts) :
    (67900 : ℝ) ≤ 1000 * ((vBot0 S.g : ℝ) - (gCoordV S.g pt.apex : ℝ)) ∧
    1000 * ((vBot0 S.g : ℝ) - (gCoordV S.g pt.apex : ℝ)) ≤ 68100 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  obtain ⟨⟨hax_lo, hax_hi⟩, hay, _⟩ := hS.inPorts_props pt hpt
  have hdiff : (vBot0 S.g : ℝ) - (gCoordV S.g pt.apex : ℝ) =
      (S.g.re : ℝ) * 2000 - 193198 / 100 + (S.g.im : ℝ) * (pt.apex.re : ℝ) := by
    unfold vBot0 slabV slabCenterQ gCoordV VPort.qdot
    rw [hay]; push_cast; ring
  rw [hdiff]
  have hax_abs : |(pt.apex.re : ℝ)| ≤ 2200 := by
    have hlo : (-2200 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hax_lo
    have hhi : (pt.apex.re : ℝ) ≤ -1800 := by exact_mod_cast hax_hi
    rw [abs_le]; constructor <;> linarith
  have hgx : |(S.g.im : ℝ) * (pt.apex.re : ℝ)| ≤ 2200 / 10 ^ 6 := by
    rw [abs_mul]
    have h1 := mul_le_mul him_le hax_abs (abs_nonneg _) (by norm_num)
    linarith
  have hgx' := abs_le.mp hgx
  constructor <;> nlinarith

/-! ### Section 5d: Polynomial Bit-Size Bound for `cardVertQ` -/

private lemma word_tau0_bitLen_le (W : PairedReturnWord) :
    gaussianRatBitLen W.tau0 ≤ Sized.bitSize W := by
  change gaussianRatBitLen W.tau0 ≤ 1 + W.n + gaussianRatBitLen W.tau0 + _
  omega

private lemma word_entry_bitLen_le (W : PairedReturnWord) (i : Fin W.n) :
    gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
    gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
    gaussianRatBitLen (W.tau i) ≤ Sized.bitSize W := by
  have hsum : (gaussianRatBitLen (W.fwd i false).v + gaussianRatBitLen (W.fwd i false).d +
      gaussianRatBitLen (W.fwd i true).v + gaussianRatBitLen (W.fwd i true).d +
      gaussianRatBitLen (W.tau i)) ≤
      ∑ j : Fin W.n, (gaussianRatBitLen (W.fwd j false).v + gaussianRatBitLen (W.fwd j false).d +
        gaussianRatBitLen (W.fwd j true).v + gaussianRatBitLen (W.fwd j true).d +
        gaussianRatBitLen (W.tau j)) :=
    Finset.single_le_sum (f := fun j : Fin W.n =>
      gaussianRatBitLen (W.fwd j false).v + gaussianRatBitLen (W.fwd j false).d +
      gaussianRatBitLen (W.fwd j true).v + gaussianRatBitLen (W.fwd j true).d +
      gaussianRatBitLen (W.tau j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change _ ≤ 1 + W.n + gaussianRatBitLen W.tau0 + _
  omega

private lemma gaussianRatBitLen_conj_eq (z : GaussianRat) :
    gaussianRatBitLen z.conj = gaussianRatBitLen z := by
  unfold GaussianRat.conj gaussianRatBitLen; dsimp only; rw [ratBitLen_neg]

private lemma cardConstList_bound :
    ∃ B : ℕ, 100 ≤ B ∧ ∀ q ∈ ([
      (0 : ℚ), 1, 2, -2, -1, 2 / 1000, -2 / 1000, 300198 / 100, 300098 / 100,
      -300198 / 100, -300098 / 100, 193198 / 100, 2000, 2050, 201798 / 100, 197798 / 100,
      3209, 3210, -3211, 3000, 3500, 4000, -2000, -2200, -1800,
      1202 / 100, 2998 / 100, 2 / 100, 7998 / 1000, 2002 / 1000, 17978 / 1000, 1798 / 100,
      8998 / 1000, 3002 / 1000, 19978 / 1000, 1998 / 100] : List ℚ), ratBitLen q ≤ B := by
  let L : List ℚ := [
    (0 : ℚ), 1, 2, -2, -1, 2 / 1000, -2 / 1000, 300198 / 100, 300098 / 100,
    -300198 / 100, -300098 / 100, 193198 / 100, 2000, 2050, 201798 / 100, 197798 / 100,
    3209, 3210, -3211, 3000, 3500, 4000, -2000, -2200, -1800,
    1202 / 100, 2998 / 100, 2 / 100, 7998 / 1000, 2002 / 1000, 17978 / 1000, 1798 / 100,
    8998 / 1000, 3002 / 1000, 19978 / 1000, 1998 / 100]
  exact ⟨(L.map ratBitLen).sum + 100, Nat.le_add_left _ _, fun q hq =>
    Nat.le_trans (List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)) (Nat.le_add_right _ _)⟩

set_option maxHeartbeats 600000 in
/-- Uniform linear bit-size bound on every vertex of `cardVertQ (cardSpecOfPiece W p)`. -/
private lemma cardVertQ_bitLen_le :
    ∃ B_c : ℕ, 1 ≤ B_c ∧ ∀ (W : PairedReturnWord) (p : Forcing.PieceId W)
      (i : ZMod (cardPolyM (cardSpecOfPiece W p) + 3)),
      gaussianRatBitLen (cardVertQ (cardSpecOfPiece W p) i) ≤ B_c * (Sized.bitSize W + 1) := by
  obtain ⟨Cou, hCou⟩ := gaussianRatBitLen_tunedVert_const VPort.protoOutUpper
  obtain ⟨Cod, hCod⟩ := gaussianRatBitLen_tunedVert_const VPort.protoOutLower
  obtain ⟨Ciu, hCiu⟩ := gaussianRatBitLen_tunedVert_const VPort.protoInUpper
  obtain ⟨Cid, hCid⟩ := gaussianRatBitLen_tunedVert_const VPort.protoInLower
  obtain ⟨B0, hB0_ge, hB0⟩ := cardConstList_bound
  set C_t : ℕ := Cou + Cod + Ciu + Cid + 1
  set B_c : ℕ := 10 ^ 6 * C_t * B0
  refine ⟨B_c, by
    have h1 : 1 ≤ C_t := by omega
    have h2 : 1 ≤ B0 := by omega
    have h3 : 1 ≤ C_t * B0 := Nat.mul_le_mul h1 h2
    have : B_c = 10 ^ 6 * (C_t * B0) := by dsimp [B_c]; ring
    omega, fun W p => ?_⟩
  set S := Sized.bitSize W
  have hWn : W.n ≤ S := word_n_le_bitSize W
  have htag_le : ∀ m, m ≤ 2 * W.pieceCount → gaussianRatBitLen (tagRotQ W m) ≤ 100 * (S + 42) := fun m hm => by
    have hm' : m ≤ 4 * W.n + 4 := by unfold PairedReturnWord.pieceCount at hm; omega
    have h1 := gaussianRatBitLen_tagRotQ_le W hm'
    have h2 : natBitLen (W.n + 1) ≤ S + 2 :=
      le_trans (natBitLen_mono (by omega : W.n + 1 ≤ S + 1)) (natBitLen_le_self_add_one (S + 1))
    omega
  set cs := cardSpecOfPiece W p
  intro i
  have hB0_le_Bc : 10 ^ 6 * B0 ≤ B_c := by
    have h1 : 1 ≤ C_t := by omega
    calc 10 ^ 6 * B0 = 10 ^ 6 * 1 * B0 := by ring
      _ ≤ 10 ^ 6 * C_t * B0 := Nat.mul_le_mul_right B0 (Nat.mul_le_mul_left _ h1)
  have hCt_le_Bc : 10 ^ 6 * C_t * B0 = B_c := rfl
  have hg_le : gaussianRatBitLen cs.g ≤ 100 * (S + 42) + 2 * B0 := by
    have hge : cs.g = tagRotQ W (pieceTagIdx W p) ∨ cs.g = 1 := by
      cases p <;> simp [cs, cardSpecOfPiece]
    rcases hge with h | h
    · rw [h]; have := htag_le _ (pieceTagIdx_le W p); omega
    · rw [h]
      have h1 := hB0 1 (by simp); have h0 := hB0 0 (by simp)
      change ratBitLen (1 : ℚ) + ratBitLen (0 : ℚ) ≤ _; omega
  have hM_eq : cs.M = halfSlabCount W := by cases p <;> rfl
  have hnat_le : ∀ j : ℕ, j ≤ 2 * cs.M →
      ratBitLen ((4000 * j + 2000 : ℕ) : ℚ) ≤ S + 60 := fun j hj => by
    have h1 := ratBitLen_natCast_le (4000 * j + 2000)
    have h2 : 4000 * j + 2000 ≤ 4 * 10 ^ 15 * (S + 1) := by
      rw [hM_eq] at hj; unfold halfSlabCount at hj
      have : 4000 * j + 2000 ≤ 4000 * (2 * (25 * 10 ^ 10 * (W.n + 1))) + 2000 := by omega
      have : W.n + 1 ≤ S + 1 := by omega
      nlinarith
    have h3 := natBitLen_mono h2
    have h4 := natBitLen_mul_le (4 * 10 ^ 15) (S + 1)
    have h5 := natBitLen_le_self_add_one (S + 1)
    have hc : natBitLen (4 * 10 ^ 15) ≤ 53 := by decide
    omega
  have hslab_le : ∀ j : ℕ, j ≤ 2 * cs.M →
      ratBitLen (slabU cs.g j) ≤ 1020 * (S + 1) + 600 * B0 ∧
      ratBitLen (slabV cs.g j) ≤ 1020 * (S + 1) + 600 * B0 := fun j hj => by
    have h0 := hB0 0 (by simp)
    have hsc : gaussianRatBitLen (slabCenterQ j) ≤ S + 60 + B0 := by
      unfold slabCenterQ gaussianRatBitLen; dsimp only
      have := hnat_le j hj; omega
    have hu := ratBitLen_gCoordU_le cs.g (slabCenterQ j)
    have hv := ratBitLen_gCoordV_le cs.g (slabCenterQ j)
    unfold slabU slabV
    constructor <;> omega
  have hgPt_ok : ∀ u v : ℚ,
      ratBitLen u ≤ 15000 * (S + 1) + 5000 * B0 →
      ratBitLen v ≤ 15000 * (S + 1) + 5000 * B0 →
      gaussianRatBitLen (gPt cs.g u v) ≤ B_c * (S + 1) := fun u v hu hv => by
    have h1 := gaussianRatBitLen_gPt_le cs.g u v
    have h2 : 20 * (ratBitLen u + ratBitLen v + gaussianRatBitLen cs.g + 1) ≤ 10 ^ 6 * B0 * (S + 1) := by
      nlinarith only [hu, hv, hg_le, hB0_ge]
    exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_right (S + 1) hB0_le_Bc)
  have huR_ev_le : ∀ j, j ≤ 2 * cs.M → ratBitLen (uR_ev cs.g j) ≤ 3000 * (S + 1) + 2000 * B0 := fun j hj => by
    unfold uR_ev
    have h1 := ratBitLen_add_le (slabU cs.g j) (300198 / 100)
    have h2 := (hslab_le j hj).1
    have h3 := hB0 (300198 / 100) (by simp)
    omega
  have huR_od_le : ∀ j, j ≤ 2 * cs.M → ratBitLen (uR_od cs.g j) ≤ 3000 * (S + 1) + 2000 * B0 := fun j hj => by
    unfold uR_od
    have h1 := ratBitLen_add_le (slabU cs.g j) (300098 / 100)
    have h2 := (hslab_le j hj).1
    have h3 := hB0 (300098 / 100) (by simp)
    omega
  have huL_ev_le : ∀ j, j ≤ 2 * cs.M → ratBitLen (uL_ev cs.g j) ≤ 3000 * (S + 1) + 2000 * B0 := fun j hj => by
    unfold uL_ev
    have h1 := ratBitLen_sub_le (slabU cs.g j) (300198 / 100)
    have h2 := (hslab_le j hj).1
    have h3 := hB0 (300198 / 100) (by simp)
    omega
  have huL_od_le : ∀ j, j ≤ 2 * cs.M → ratBitLen (uL_od cs.g j) ≤ 3000 * (S + 1) + 2000 * B0 := fun j hj => by
    unfold uL_od
    have h1 := ratBitLen_sub_le (slabU cs.g j) (300098 / 100)
    have h2 := (hslab_le j hj).1
    have h3 := hB0 (300098 / 100) (by simp)
    omega
  have hvBot0_le : ratBitLen (vBot0 cs.g) ≤ 3000 * (S + 1) + 2000 * B0 := by
    unfold vBot0
    have h1 := ratBitLen_sub_le (slabV cs.g 0) (193198 / 100)
    have h2 := (hslab_le 0 (Nat.zero_le _)).2
    have h3 := hB0 (193198 / 100) (by simp)
    omega
  have hvBotEv_le : ∀ j, j ≤ 2 * cs.M → ratBitLen (vBotEv cs.g j) ≤ 3000 * (S + 1) + 2000 * B0 := fun j hj => by
    unfold vBotEv
    have h1 := ratBitLen_sub_le (slabV cs.g j) 2000
    have h2 := (hslab_le j hj).2
    have h3 := hB0 2000 (by simp)
    omega
  have hvTopEv_le : ∀ j, j ≤ 2 * cs.M → ratBitLen (vTopEv cs.g j) ≤ 3000 * (S + 1) + 2000 * B0 := fun j hj => by
    unfold vTopEv
    have h1 := ratBitLen_add_le (slabV cs.g j) 2050
    have h2 := (hslab_le j hj).2
    have h3 := hB0 2050 (by simp)
    omega
  have hvTopLast_le : ratBitLen (vTopLast cs) ≤ 3000 * (S + 1) + 2000 * B0 := by
    unfold vTopLast
    have h2 := (hslab_le (2 * cs.M - 1) (by omega)).2
    split_ifs
    · have h1 := ratBitLen_add_le (slabV cs.g (2 * cs.M - 1)) (201798 / 100)
      have h3 := hB0 (201798 / 100) (by simp); omega
    · have h1 := ratBitLen_add_le (slabV cs.g (2 * cs.M - 1)) (197798 / 100)
      have h3 := hB0 (197798 / 100) (by simp); omega
  have hadd_c : ∀ q c : ℚ, ratBitLen q ≤ 3000 * (S + 1) + 2000 * B0 → ratBitLen c ≤ B0 →
      ratBitLen (q + c) ≤ 15000 * (S + 1) + 5000 * B0 ∧
      ratBitLen (q - c) ≤ 15000 * (S + 1) + 5000 * B0 := fun q c hq hc =>
    ⟨le_trans (ratBitLen_add_le q c) (by omega), le_trans (ratBitLen_sub_le q c) (by omega)⟩
  have hc2 : ratBitLen (2 / 1000 : ℚ) ≤ B0 := hB0 (2 / 1000) (by simp)
  -- Bound on probes:
  have hrpx_le : ratBitLen cs.rightProbeX ≤ B0 := by
    cases p <;> dsimp [cs, cardSpecOfPiece]
    · exact hB0 3210 (by simp)
    · exact hB0 3210 (by simp)
    · exact hB0 3210 (by simp)
    · exact hB0 3209 (by simp)
  have hrp_le : ∀ h ∈ cs.rightProbes, ratBitLen h ≤ B0 := by
    intro h hh; cases p <;> dsimp [cs, cardSpecOfPiece] at hh
    · cases hh
    · split_ifs at hh <;> simp at hh; subst hh; exact hB0 3500 (by simp)
    · simp at hh; subst hh; exact hB0 3500 (by simp)
    · simp at hh; rcases hh with rfl | rfl
      · exact hB0 3000 (by simp)
      · exact hB0 4000 (by simp)
  have hlp_le : ∀ h ∈ cs.leftProbes, ratBitLen h ≤ B0 := by
    intro h hh; cases p <;> dsimp [cs, cardSpecOfPiece] at hh <;> simp at hh
    rcases hh with rfl | rfl
    · exact hB0 4000 (by simp)
    · exact hB0 3000 (by simp)
  -- Bound on `pt.apex` and `pt.a` for all ports in `cs.inPorts` and `cs.outPorts`:
  have hH_bl : ratBitLen (heightNat W : ℚ) ≤ S + 60 := by
    have h1 := ratBitLen_natCast_le (heightNat W)
    have h2 : heightNat W ≤ 4 * 10 ^ 15 * (S + 1) := by
      unfold heightNat; omega
    have h3 := natBitLen_mono h2
    have h4 := natBitLen_mul_le (4 * 10 ^ 15) (S + 1)
    have h5 := natBitLen_le_self_add_one (S + 1)
    have hc : natBitLen (4 * 10 ^ 15) ≤ 53 := by decide
    omega
  have hport_bounds : ∀ pt : CardPortSpec, (pt ∈ cs.inPorts ∨ pt ∈ cs.outPorts) →
      gaussianRatBitLen pt.apex ≤ 20 * (S + 1) + 4 * B0 ∧
      gaussianRatBitLen pt.a ≤ 600 * (S + 1) + 40 * B0 + 50000 := by
    intro pt hpt
    have h0 := hB0 0 (by simp); have hm20 := hB0 (-2000) (by simp)
    have hm22 := hB0 (-2200) (by simp); have hm18 := hB0 (-1800) (by simp)
    have hshift_bl : ∀ k, ratBitLen (-2000 + sShiftQ k) ≤ B0 := fun k => by
      unfold sShiftQ; split_ifs
      · convert hm18 using 2; norm_num
      · convert hm22 using 2; norm_num
    cases p with
    | frame =>
      rcases hpt with h | h <;> simp [cs, cardSpecOfPiece] at h
      subst h
      have h1 := htag_le 1 (by unfold PairedReturnWord.pieceCount; omega)
      exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
    | card j a =>
      have hj := word_entry_bitLen_le W j
      have hfv : gaussianRatBitLen (W.fwd j a).v ≤ S := by cases a <;> omega
      have hfd : gaussianRatBitLen (W.fwd j a).d ≤ S := by cases a <;> omega
      have hrv : gaussianRatBitLen (W.retMotion j a).v ≤ 4 * (S + S) := by
        unfold PairedReturnWord.retMotion; dsimp only
        have horig : gaussianRatBitLen (W.fwd j (!a)).v.conj ≤ S := by
          rw [gaussianRatBitLen_conj_eq]; cases a <;> simp <;> omega
        split_ifs
        · have hm := gaussianRatBitLen_mul_le (W.fwd j (!a)).v.conj (W.tau j)
          omega
        · omega
      rcases hpt with h | h <;> dsimp [cs, cardSpecOfPiece] at h
      · have hsub : pt = ⟨⟨-2000, 0⟩, tagRotQ W (j.1 + 1)⟩ ∨
            pt = ⟨⟨-2000 + sShiftQ (j.1 + 1), 0⟩, tagRotQ W (W.n + 2 + j.1 + 1)⟩ := by
          split_ifs at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h.symm
        rcases hsub with rfl | rfl
        · have ht := htag_le (j.1 + 1) (by unfold PairedReturnWord.pieceCount; omega)
          exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
        · have ht := htag_le (W.n + 2 + j.1 + 1) (by unfold PairedReturnWord.pieceCount; omega)
          have hs := hshift_bl (j.1 + 1)
          exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
      · have hsub : pt = ⟨⟨-2000, (heightNat W : ℚ)⟩ + (W.fwd j a).d, (W.fwd j a).v * tagRotQ W (j.1 + 2)⟩ ∨
            pt = ⟨⟨-2000 + sShiftQ (j.1 + 1), (heightNat W : ℚ)⟩, (W.retMotion j a).v * tagRotQ W (W.n + 2 + j.1)⟩ := by
          split_ifs at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h.symm
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h
        rcases hsub with rfl | rfl
        · have ht := htag_le (j.1 + 2) (by unfold PairedReturnWord.pieceCount; omega)
          have ha := gaussianRatBitLen_add_le ⟨-2000, (heightNat W : ℚ)⟩ (W.fwd j a).d
          have hm := gaussianRatBitLen_mul_le (W.fwd j a).v (tagRotQ W (j.1 + 2))
          have hbase : gaussianRatBitLen ⟨-2000, (heightNat W : ℚ)⟩ ≤ B0 + S + 60 := by
            unfold gaussianRatBitLen; dsimp; omega
          exact ⟨by dsimp; omega, by dsimp; omega⟩
        · have ht := htag_le (W.n + 2 + j.1) (by unfold PairedReturnWord.pieceCount; omega)
          have hm := gaussianRatBitLen_mul_le (W.retMotion j a).v (tagRotQ W (W.n + 2 + j.1))
          have hs := hshift_bl (j.1 + 1)
          exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
    | turn =>
      rcases hpt with h | h <;> simp [cs, cardSpecOfPiece] at h <;> subst h
      · have ht := htag_le (W.n + 1) (by unfold PairedReturnWord.pieceCount; omega)
        exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
      · have ht := htag_le (2 * W.n + 2) (by unfold PairedReturnWord.pieceCount; omega)
        have htv : gaussianRatBitLen W.turnMotion.v ≤ S := word_tau0_bitLen_le W
        have hm := gaussianRatBitLen_mul_le W.turnMotion.v (tagRotQ W (2 * W.n + 2))
        exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
    | terminal =>
      rcases hpt with h | h <;> simp [cs, cardSpecOfPiece] at h
      subst h
      have ht := htag_le (W.n + 2) (by unfold PairedReturnWord.pieceCount; omega)
      exact ⟨by unfold gaussianRatBitLen; dsimp; omega, by dsimp; omega⟩
  -- Helper for tuned V-port vertices:
  have htuned_ok : ∀ (P : VPort.Prototype7) (C_p : ℕ),
      (∀ a g k, gaussianRatBitLen (VPort.tunedVert P a g k) ≤ C_p * (gaussianRatBitLen a + gaussianRatBitLen g + 1)) →
      C_p ≤ C_t →
      ∀ pt : CardPortSpec, (pt ∈ cs.inPorts ∨ pt ∈ cs.outPorts) → ∀ k : Fin 7,
      gaussianRatBitLen (pt.apex + VPort.tunedVert P pt.a cs.g k) ≤ B_c * (S + 1) := by
    intro P C_p hCp hCp_le pt hpt k
    obtain ⟨hap, ha⟩ := hport_bounds pt hpt
    have hadd := gaussianRatBitLen_add_le pt.apex (VPort.tunedVert P pt.a cs.g k)
    have ht := hCp pt.a cs.g k
    have hsum : gaussianRatBitLen pt.a + gaussianRatBitLen cs.g + 1 ≤ 1000 * B0 * (S + 1) := by
      nlinarith only [ha, hg_le, hB0_ge]
    have hmul : C_p * (gaussianRatBitLen pt.a + gaussianRatBitLen cs.g + 1) ≤ C_t * (1000 * B0 * (S + 1)) :=
      Nat.mul_le_mul hCp_le hsum
    have hap_le : gaussianRatBitLen pt.apex ≤ 1000 * B0 * (S + 1) := by nlinarith only [hap, hB0_ge]
    have h1 : 1 ≤ C_t := by omega
    have hap_le2 : gaussianRatBitLen pt.apex ≤ C_t * (1000 * B0 * (S + 1)) :=
      le_trans hap_le (Nat.le_mul_of_pos_left _ (by omega))
    have hfin : 2 * (C_t * (1000 * B0 * (S + 1)) + C_t * (1000 * B0 * (S + 1))) ≤ B_c * (S + 1) := by
      rw [← hCt_le_Bc]; ring_nf; omega
    omega
  -- Now bound `cardVertQ cs i` across all 6 blocks:
  have hM1 : 1 ≤ cs.M := by rw [hM_eq]; unfold halfSlabCount; omega
  unfold cardVertQ; dsimp only
  by_cases h0 : i.val < cardB0 cs
  · rw [dif_pos h0]
    by_cases h0a : i.val = 0
    · rw [dif_pos h0a]; exact hgPt_ok _ _ (hadd_c _ _ (huR_ev_le 0 (by omega)) hc2).2 (le_trans hvBot0_le (by omega))
    rw [dif_neg h0a]
    by_cases h0b : i.val = 1
    · rw [dif_pos h0b]; exact hgPt_ok _ _ (le_trans (huR_ev_le 0 (by omega)) (by omega)) (hadd_c _ _ hvBot0_le hc2).1
    rw [dif_neg h0b]
    by_cases hpr : i.val < 2 + 5 * cs.rightProbes.length
    · rw [dif_pos hpr]
      set h := cs.rightProbes[(i.val - 2) / 5]'(by omega)
      have hh : ratBitLen h ≤ B0 := hrp_le h (List.getElem_mem _)
      have htip_bl : gaussianRatBitLen ⟨cs.rightProbeX, h⟩ ≤ 2 * B0 := by
        unfold gaussianRatBitLen; dsimp; omega
      have huT := ratBitLen_gCoordU_le cs.g ⟨cs.rightProbeX, h⟩
      have hvT := ratBitLen_gCoordV_le cs.g ⟨cs.rightProbeX, h⟩
      have hc1 := hB0 1 (by simp); have hc2' := hB0 2 (by simp)
      unfold rightProbeVertQ; dsimp only
      match (i.val - 2) % 5 with
      | 0 =>
        have hv := ratBitLen_sub_le (gCoordV cs.g ⟨cs.rightProbeX, h⟩) 2
        exact hgPt_ok _ _ (le_trans (huR_ev_le 0 (by omega)) (by omega)) (by omega)
      | 1 =>
        have hu := ratBitLen_sub_le (gCoordU cs.g ⟨cs.rightProbeX, h⟩) 1
        have hv := ratBitLen_sub_le (gCoordV cs.g ⟨cs.rightProbeX, h⟩) 2
        exact hgPt_ok _ _ (by omega) (by omega)
      | 2 =>
        have h1 : gaussianRatBitLen ⟨cs.rightProbeX, h⟩ ≤ 10 ^ 6 * B0 * (S + 1) := by nlinarith only [htip_bl, hB0_ge]
        exact le_trans h1 (Nat.mul_le_mul_right (S + 1) hB0_le_Bc)
      | 3 =>
        have hu := ratBitLen_sub_le (gCoordU cs.g ⟨cs.rightProbeX, h⟩) 1
        have hv := ratBitLen_add_le (gCoordV cs.g ⟨cs.rightProbeX, h⟩) 2
        exact hgPt_ok _ _ (by omega) (by omega)
      | _ + 4 =>
        have hv := ratBitLen_add_le (gCoordV cs.g ⟨cs.rightProbeX, h⟩) 2
        exact hgPt_ok _ _ (le_trans (huR_ev_le 0 (by omega)) (by omega)) (by omega)
    rw [dif_neg hpr]
    by_cases h0c : i.val = 2 + 5 * cs.rightProbes.length
    · rw [if_pos h0c]; exact hgPt_ok _ _ (le_trans (huR_ev_le 0 (by omega)) (by omega)) (hadd_c _ _ (hvTopEv_le 0 (by omega)) hc2).2
    rw [if_neg h0c]
    by_cases h0d : i.val = 3 + 5 * cs.rightProbes.length
    · rw [if_pos h0d]; exact hgPt_ok _ _ (hadd_c _ _ (huR_ev_le 0 (by omega)) hc2).2 (le_trans (hvTopEv_le 0 (by omega)) (by omega))
    rw [if_neg h0d]
    exact hgPt_ok _ _ (le_trans (huR_od_le 1 (by omega)) (by omega)) (le_trans (hvTopEv_le 0 (by omega)) (by omega))
  rw [dif_neg h0]
  by_cases h1 : i.val < cardB0 cs + cardB1 cs
  · rw [dif_pos h1]
    have hm_le : 1 + (i.val - cardB0 cs) / 6 ≤ cs.M - 1 := by unfold cardB1 at h1; omega
    match (i.val - cardB0 cs) % 6 with
    | 0 => exact hgPt_ok _ _ (le_trans (huR_od_le _ (by omega)) (by omega)) (le_trans (hvBotEv_le _ (by omega)) (by omega))
    | 1 => exact hgPt_ok _ _ (hadd_c _ _ (huR_ev_le _ (by omega)) hc2).2 (le_trans (hvBotEv_le _ (by omega)) (by omega))
    | 2 => exact hgPt_ok _ _ (le_trans (huR_ev_le _ (by omega)) (by omega)) (hadd_c _ _ (hvBotEv_le _ (by omega)) hc2).1
    | 3 => exact hgPt_ok _ _ (le_trans (huR_ev_le _ (by omega)) (by omega)) (hadd_c _ _ (hvTopEv_le _ (by omega)) hc2).2
    | 4 => exact hgPt_ok _ _ (hadd_c _ _ (huR_ev_le _ (by omega)) hc2).2 (le_trans (hvTopEv_le _ (by omega)) (by omega))
    | _ + 5 => exact hgPt_ok _ _ (le_trans (huR_od_le _ (by omega)) (by omega)) (le_trans (hvTopEv_le _ (by omega)) (by omega))
  rw [dif_neg h1]
  by_cases h2 : i.val < cardB0 cs + cardB1 cs + cardB2 cs
  · rw [dif_pos h2]
    by_cases h2a : i.val - (cardB0 cs + cardB1 cs) = 0
    · rw [dif_pos h2a]; exact hgPt_ok _ _ (le_trans (huR_od_le _ (by omega)) (by omega)) (hadd_c _ _ hvTopLast_le hc2).2
    rw [dif_neg h2a]
    by_cases h2b : i.val - (cardB0 cs + cardB1 cs) = 1
    · rw [dif_pos h2b]; exact hgPt_ok _ _ (hadd_c _ _ (huR_od_le _ (by omega)) hc2).2 (le_trans hvTopLast_le (by omega))
    rw [dif_neg h2b]
    by_cases hpo : i.val - (cardB0 cs + cardB1 cs) < 2 + 16 * cs.outPorts.length
    · rw [dif_pos hpo]
      set pt := cs.outPorts[(i.val - (cardB0 cs + cardB1 cs) - 2) / 16]'(by omega)
      have hpt : pt ∈ cs.outPorts := List.getElem_mem _
      obtain ⟨hap, _⟩ := hport_bounds pt (Or.inr hpt)
      have hup := ratBitLen_gCoordU_le cs.g pt.apex
      have hvp := ratBitLen_gCoordV_le cs.g pt.apex
      have huR_bl : ratBitLen (gCoordU cs.g pt.apex - 1202 / 100) ≤ 3000 * (S + 1) + 2000 * B0 := by
        have := ratBitLen_sub_le (gCoordU cs.g pt.apex) (1202 / 100); have := hB0 (1202 / 100) (by simp); omega
      have huL_bl : ratBitLen (gCoordU cs.g pt.apex - 2998 / 100) ≤ 3000 * (S + 1) + 2000 * B0 := by
        have := ratBitLen_sub_le (gCoordU cs.g pt.apex) (2998 / 100); have := hB0 (2998 / 100) (by simp); omega
      have hvp_bl : ratBitLen (gCoordV cs.g pt.apex) ≤ 3000 * (S + 1) + 2000 * B0 := by omega
      unfold outPortVertQ; dsimp only
      match (i.val - (cardB0 cs + cardB1 cs) - 2) % 16 with
      | 0 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (le_trans hvTopLast_le (by omega))
      | 1 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (7998 / 1000) (by simp))).2
      | 2 => exact htuned_ok VPort.protoOutLower Cod hCod (by omega) pt (Or.inr hpt) ⟨4, by omega⟩
      | 3 => exact htuned_ok VPort.protoOutLower Cod hCod (by omega) pt (Or.inr hpt) ⟨5, by omega⟩
      | 4 => exact htuned_ok VPort.protoOutLower Cod hCod (by omega) pt (Or.inr hpt) ⟨6, by omega⟩
      | 5 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (2002 / 1000) (by simp))).2
      | 6 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (2002 / 1000) (by simp))).1
      | 7 => exact htuned_ok VPort.protoOutUpper Cou hCou (by omega) pt (Or.inr hpt) ⟨1, by omega⟩
      | 8 => exact htuned_ok VPort.protoOutUpper Cou hCou (by omega) pt (Or.inr hpt) ⟨2, by omega⟩
      | 9 => exact htuned_ok VPort.protoOutUpper Cou hCou (by omega) pt (Or.inr hpt) ⟨3, by omega⟩
      | 10 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (7998 / 1000) (by simp))).1
      | 11 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (17978 / 1000) (by simp))).1
      | 12 => exact hgPt_ok _ _ (hadd_c _ _ huR_bl hc2).2 (hadd_c _ _ hvp_bl (hB0 (1798 / 100) (by simp))).1
      | 13 => exact hgPt_ok _ _ (hadd_c _ _ huL_bl hc2).1 (hadd_c _ _ hvp_bl (hB0 (1798 / 100) (by simp))).1
      | 14 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (17978 / 1000) (by simp))).1
      | _ + 15 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (le_trans hvTopLast_le (by omega))
    rw [dif_neg hpo]
    by_cases h2c : i.val - (cardB0 cs + cardB1 cs) = 2 + 16 * cs.outPorts.length
    · rw [if_pos h2c]; exact hgPt_ok _ _ (hadd_c _ _ (huL_od_le _ (by omega)) hc2).1 (le_trans hvTopLast_le (by omega))
    rw [if_neg h2c]
    exact hgPt_ok _ _ (le_trans (huL_od_le _ (by omega)) (by omega)) (hadd_c _ _ hvTopLast_le hc2).2
  rw [dif_neg h2]
  by_cases h3 : i.val < cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs
  · rw [dif_pos h3]
    match (i.val - (cardB0 cs + cardB1 cs + cardB2 cs)) % 6 with
    | 0 => exact hgPt_ok _ _ (le_trans (huL_od_le _ (by omega)) (by omega)) (le_trans (hvTopEv_le _ (by omega)) (by omega))
    | 1 => exact hgPt_ok _ _ (hadd_c _ _ (huL_ev_le _ (by omega)) hc2).1 (le_trans (hvTopEv_le _ (by omega)) (by omega))
    | 2 => exact hgPt_ok _ _ (le_trans (huL_ev_le _ (by omega)) (by omega)) (hadd_c _ _ (hvTopEv_le _ (by omega)) hc2).2
    | 3 => exact hgPt_ok _ _ (le_trans (huL_ev_le _ (by omega)) (by omega)) (hadd_c _ _ (hvBotEv_le _ (by omega)) hc2).1
    | 4 => exact hgPt_ok _ _ (hadd_c _ _ (huL_ev_le _ (by omega)) hc2).1 (le_trans (hvBotEv_le _ (by omega)) (by omega))
    | _ + 5 => exact hgPt_ok _ _ (le_trans (huL_od_le _ (by omega)) (by omega)) (le_trans (hvBotEv_le _ (by omega)) (by omega))
  rw [dif_neg h3]
  by_cases h4 : i.val < cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs + cardB4 cs
  · rw [dif_pos h4]
    by_cases h4a : i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) = 0
    · rw [dif_pos h4a]; exact hgPt_ok _ _ (le_trans (huL_od_le 1 (by omega)) (by omega)) (le_trans (hvTopEv_le 0 (by omega)) (by omega))
    rw [dif_neg h4a]
    by_cases h4b : i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) = 1
    · rw [dif_pos h4b]; exact hgPt_ok _ _ (hadd_c _ _ (huL_ev_le 0 (by omega)) hc2).1 (le_trans (hvTopEv_le 0 (by omega)) (by omega))
    rw [dif_neg h4b]
    by_cases h4c : i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) = 2
    · rw [dif_pos h4c]; exact hgPt_ok _ _ (le_trans (huL_ev_le 0 (by omega)) (by omega)) (hadd_c _ _ (hvTopEv_le 0 (by omega)) hc2).2
    rw [dif_neg h4c]
    by_cases hpl : i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) < 3 + 5 * cs.leftProbes.length
    · rw [dif_pos hpl]
      set h := cs.leftProbes[(i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) - 3) / 5]'(by omega)
      have hh : ratBitLen h ≤ B0 := hlp_le h (List.getElem_mem _)
      have hm3211 := hB0 (-3211) (by simp)
      have htip_bl : gaussianRatBitLen ⟨-3211, h⟩ ≤ 2 * B0 := by unfold gaussianRatBitLen; dsimp; omega
      have huT := ratBitLen_gCoordU_le cs.g ⟨-3211, h⟩
      have hvT := ratBitLen_gCoordV_le cs.g ⟨-3211, h⟩
      have hc1 := hB0 1 (by simp); have hc2' := hB0 2 (by simp)
      unfold leftProbeVertQ; dsimp only
      match (i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) - 3) % 5 with
      | 0 =>
        have hv := ratBitLen_add_le (gCoordV cs.g ⟨-3211, h⟩) 2
        exact hgPt_ok _ _ (le_trans (huL_ev_le 0 (by omega)) (by omega)) (by omega)
      | 1 =>
        have hu := ratBitLen_add_le (gCoordU cs.g ⟨-3211, h⟩) 1
        have hv := ratBitLen_add_le (gCoordV cs.g ⟨-3211, h⟩) 2
        exact hgPt_ok _ _ (by omega) (by omega)
      | 2 =>
        have h1 : gaussianRatBitLen ⟨-3211, h⟩ ≤ 10 ^ 6 * B0 * (S + 1) := by nlinarith only [htip_bl, hB0_ge]
        exact le_trans h1 (Nat.mul_le_mul_right (S + 1) hB0_le_Bc)
      | 3 =>
        have hu := ratBitLen_add_le (gCoordU cs.g ⟨-3211, h⟩) 1
        have hv := ratBitLen_sub_le (gCoordV cs.g ⟨-3211, h⟩) 2
        exact hgPt_ok _ _ (by omega) (by omega)
      | _ + 4 =>
        have hv := ratBitLen_sub_le (gCoordV cs.g ⟨-3211, h⟩) 2
        exact hgPt_ok _ _ (le_trans (huL_ev_le 0 (by omega)) (by omega)) (by omega)
    rw [dif_neg hpl]
    by_cases h4d : i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs) = 3 + 5 * cs.leftProbes.length
    · rw [if_pos h4d]; exact hgPt_ok _ _ (le_trans (huL_ev_le 0 (by omega)) (by omega)) (hadd_c _ _ hvBot0_le hc2).1
    rw [if_neg h4d]
    exact hgPt_ok _ _ (hadd_c _ _ (huL_ev_le 0 (by omega)) hc2).1 (le_trans hvBot0_le (by omega))
  · rw [dif_neg h4]
    set k := i.val - (cardB0 cs + cardB1 cs + cardB2 cs + cardB3 cs + cardB4 cs)
    set pt := cs.inPorts[k / 16]'(by
      have hlt : i.val < cardVertCount cs := by rw [← cardPolyM_add_three]; exact i.val_lt
      unfold cardVertCount cardB5 at hlt; dsimp only [k]; omega)
    have hpt : pt ∈ cs.inPorts := List.getElem_mem _
    obtain ⟨hap, _⟩ := hport_bounds pt (Or.inl hpt)
    have hup := ratBitLen_gCoordU_le cs.g pt.apex
    have hvp := ratBitLen_gCoordV_le cs.g pt.apex
    have huL_bl : ratBitLen (gCoordU cs.g pt.apex + 2 / 100) ≤ 3000 * (S + 1) + 2000 * B0 := by
      have := ratBitLen_add_le (gCoordU cs.g pt.apex) (2 / 100); have := hB0 (2 / 100) (by simp); omega
    have huR_bl : ratBitLen (gCoordU cs.g pt.apex + 2998 / 100) ≤ 3000 * (S + 1) + 2000 * B0 := by
      have := ratBitLen_add_le (gCoordU cs.g pt.apex) (2998 / 100); have := hB0 (2998 / 100) (by simp); omega
    have hvp_bl : ratBitLen (gCoordV cs.g pt.apex) ≤ 3000 * (S + 1) + 2000 * B0 := by omega
    unfold inPortVertQ; dsimp only
    match k % 16 with
    | 0 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (le_trans hvBot0_le (by omega))
    | 1 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (8998 / 1000) (by simp))).1
    | 2 => exact htuned_ok VPort.protoInUpper Ciu hCiu (by omega) pt (Or.inl hpt) ⟨5, by omega⟩
    | 3 => exact htuned_ok VPort.protoInUpper Ciu hCiu (by omega) pt (Or.inl hpt) ⟨6, by omega⟩
    | 4 => exact htuned_ok VPort.protoInUpper Ciu hCiu (by omega) pt (Or.inl hpt) ⟨0, by omega⟩
    | 5 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (3002 / 1000) (by simp))).1
    | 6 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (3002 / 1000) (by simp))).2
    | 7 => exact htuned_ok VPort.protoInLower Cid hCid (by omega) pt (Or.inl hpt) ⟨0, by omega⟩
    | 8 => exact htuned_ok VPort.protoInLower Cid hCid (by omega) pt (Or.inl hpt) ⟨1, by omega⟩
    | 9 => exact htuned_ok VPort.protoInLower Cid hCid (by omega) pt (Or.inl hpt) ⟨2, by omega⟩
    | 10 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (8998 / 1000) (by simp))).2
    | 11 => exact hgPt_ok _ _ (le_trans huL_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (19978 / 1000) (by simp))).2
    | 12 => exact hgPt_ok _ _ (hadd_c _ _ huL_bl hc2).1 (hadd_c _ _ hvp_bl (hB0 (1998 / 100) (by simp))).2
    | 13 => exact hgPt_ok _ _ (hadd_c _ _ huR_bl hc2).2 (hadd_c _ _ hvp_bl (hB0 (1998 / 100) (by simp))).2
    | 14 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (hadd_c _ _ hvp_bl (hB0 (19978 / 1000) (by simp))).2
    | _ + 15 => exact hgPt_ok _ _ (le_trans huR_bl (by omega)) (le_trans hvBot0_le (by omega))

private lemma cardVertCount_le (W : PairedReturnWord) (p : Forcing.PieceId W) :
    cardVertCount (cardSpecOfPiece W p) ≤ 10 ^ 13 * (Sized.bitSize W + 1) := by
  have hWn : W.n ≤ Sized.bitSize W := word_n_le_bitSize W
  set cs := cardSpecOfPiece W p
  have hM : cs.M = 25 * 10 ^ 10 * (W.n + 1) := by cases p <;> rfl
  have hnr : cs.rightProbes.length ≤ 2 := by
    cases p <;> dsimp [cs, cardSpecOfPiece] <;> (try split_ifs) <;> simp
  have hnl : cs.leftProbes.length ≤ 2 := by
    cases p <;> dsimp [cs, cardSpecOfPiece] <;> simp
  have hno : cs.outPorts.length ≤ 2 := by
    cases p <;> dsimp [cs, cardSpecOfPiece] <;> (try split_ifs) <;> simp
  have hni : cs.inPorts.length ≤ 2 := by
    cases p <;> dsimp [cs, cardSpecOfPiece] <;> (try split_ifs) <;> simp
  unfold cardVertCount cardB0 cardB1 cardB2 cardB3 cardB4 cardB5
  omega

/-! ### Section 5e: Simplicity of `cardPoly S`, `pairedWordToConn`, and Polynomial Size Bound -/

/-- `Plane` coordinates of the `k`-th vertex of `cardVertQ S`. -/
noncomputable def cardVertP (S : CardSpec) (k : ℕ) : Plane :=
  c2p (cardVertQ S (k : ZMod (cardPolyM S + 3))).toComplex

private lemma cardVertP_zmod (S : CardSpec) (i : ZMod (cardPolyM S + 3)) :
    c2p (cardVertQ S i).toComplex = cardVertP S i.val := by
  unfold cardVertP; rw [ZMod.natCast_zmod_val]

private lemma cardVertQ_natCast_val (S : CardSpec) {k : ℕ} (hk : k < cardVertCount S) :
    ((k : ZMod (cardPolyM S + 3)).val) = k := by
  have hk' : k < cardPolyM S + 3 := by rw [cardPolyM_add_three]; exact hk
  exact ZMod.val_natCast_of_lt hk'

private lemma slabU_eq (g : GaussianRat) (j : ℕ) :
    (slabU g j : ℝ) = (g.im : ℝ) * (4000 * (j : ℝ) + 2000) := by
  unfold slabU slabCenterQ gCoordU VPort.qdot; push_cast; ring

private lemma slabV_eq (g : GaussianRat) (j : ℕ) :
    (slabV g j : ℝ) = (g.re : ℝ) * (4000 * (j : ℝ) + 2000) := by
  unfold slabV slabCenterQ gCoordV VPort.qdot; push_cast; ring

private lemma det_gPt_ne_zero {g : GaussianRat} (hg : g.normSq = 1) {u0 v0 u1 v1 u2 v2 : ℚ}
    (h : ((u1 : ℝ) - (u0 : ℝ)) * ((v2 : ℝ) - (v0 : ℝ)) -
         ((v1 : ℝ) - (v0 : ℝ)) * ((u2 : ℝ) - (u0 : ℝ)) ≠ 0) :
    Plane.det (c2p (gPt g u1 v1).toComplex - c2p (gPt g u0 v0).toComplex)
              (c2p (gPt g u2 v2).toComplex - c2p (gPt g u0 v0).toComplex) ≠ 0 := by
  rw [det_gPt hg]; push_cast; exact h

private lemma rightProbe_gCoord_bounds {S : CardSpec} (hS : ValidCardSpec S) {h : ℚ}
    (hh : h = 3000 ∨ h = 3500 ∨ h = 4000) :
    let uTip := gCoordU S.g ⟨S.rightProbeX, h⟩
    let vTip := gCoordV S.g ⟨S.rightProbeX, h⟩
    (3208.9 : ℝ) ≤ (uTip : ℝ) ∧ (uTip : ℝ) ≤ 3210.1 ∧
    (h : ℝ) - 0.01 ≤ (vTip : ℝ) ∧ (vTip : ℝ) ≤ (h : ℝ) + 0.01 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have ⟨hx_lo, hx_hi⟩ := hS.rightProbeX_bounds
  have hx_lo' : (3209 : ℝ) ≤ (S.rightProbeX : ℝ) := by exact_mod_cast hx_lo
  have hx_hi' : (S.rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hx_hi
  have hh_lo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with rfl | rfl | rfl <;> norm_num
  have hh_hi : (h : ℝ) ≤ 4000 := by rcases hh with rfl | rfl | rfl <;> norm_num
  have him' := abs_le.mp him_le
  dsimp only
  have hu : (gCoordU S.g ⟨S.rightProbeX, h⟩ : ℝ) = (S.g.re : ℝ) * (S.rightProbeX : ℝ) + (S.g.im : ℝ) * (h : ℝ) := by
    unfold gCoordU VPort.qdot; push_cast; ring
  have hv : (gCoordV S.g ⟨S.rightProbeX, h⟩ : ℝ) = -(S.g.im : ℝ) * (S.rightProbeX : ℝ) + (S.g.re : ℝ) * (h : ℝ) := by
    unfold gCoordV VPort.qdot; push_cast; ring
  rw [hu, hv]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma leftProbe_gCoord_bounds {S : CardSpec} (hS : ValidCardSpec S) {h : ℚ}
    (hh : h = 3000 ∨ h = 4000) :
    let uTip := gCoordU S.g ⟨-3211, h⟩
    let vTip := gCoordV S.g ⟨-3211, h⟩
    (-3211.1 : ℝ) ≤ (uTip : ℝ) ∧ (uTip : ℝ) ≤ -3210.9 ∧
    (h : ℝ) - 0.01 ≤ (vTip : ℝ) ∧ (vTip : ℝ) ≤ (h : ℝ) + 0.01 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hh_lo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with rfl | rfl <;> norm_num
  have hh_hi : (h : ℝ) ≤ 4000 := by rcases hh with rfl | rfl <;> norm_num
  have him' := abs_le.mp him_le
  dsimp only
  have hu : (gCoordU S.g ⟨-3211, h⟩ : ℝ) = (S.g.re : ℝ) * (-3211) + (S.g.im : ℝ) * (h : ℝ) := by
    unfold gCoordU VPort.qdot; push_cast; ring
  have hv : (gCoordV S.g ⟨-3211, h⟩ : ℝ) = -(S.g.im : ℝ) * (-3211) + (S.g.re : ℝ) * (h : ℝ) := by
    unfold gCoordV VPort.qdot; push_cast; ring
  rw [hu, hv]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma cardVertQ_right_gPt_x_gt {S : CardSpec} (hS : ValidCardSpec S)
    (j : ℕ) (dx dy : ℚ) (hdx : 3000.9 ≤ (dx : ℝ) ∧ (dx : ℝ) ≤ 3002) (hdy : |(dy : ℝ)| ≤ 2055) :
    3000.5 < (c2p (gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).toComplex) 0 := by
  have h := (gPt_slab_chamber_approx hS j dx dy).1
  have habs : |(dx : ℝ)| ≤ 3002 := by rw [abs_le]; constructor <;> linarith
  have h1 := abs_le.mp h
  change 3000.5 < ((gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).re : ℝ)
  nlinarith

private lemma cardVertQ_left_gPt_x_lt {S : CardSpec} (hS : ValidCardSpec S)
    (j : ℕ) (dx dy : ℚ) (hdx : -3002 ≤ (dx : ℝ) ∧ (dx : ℝ) ≤ -3000.9) (hdy : |(dy : ℝ)| ≤ 2055) :
    (c2p (gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).toComplex) 0 < -3000.5 := by
  have h := (gPt_slab_chamber_approx hS j dx dy).1
  have habs : |(dx : ℝ)| ≤ 3002 := by rw [abs_le]; constructor <;> linarith
  have h1 := abs_le.mp h
  change ((gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).re : ℝ) < -3000.5
  nlinarith

/-- Fast O(1) evaluation of `cardVertQ S` on each of the 6 blocks without unfolding the whole `dite`. -/
private lemma cardVertQ_b0 {S : CardSpec} {k : ℕ} (hk : k < cardB0 S) :
    cardVertQ S (k : ZMod (cardPolyM S + 3)) =
      if h0 : k = 0 then gPt S.g (uR_ev S.g 0 - 2 / 1000) (vBot0 S.g)
      else if h1 : k = 1 then gPt S.g (uR_ev S.g 0) (vBot0 S.g + 2 / 1000)
      else if hpr : k < 2 + 5 * S.rightProbes.length then
        rightProbeVertQ S.g S.rightProbeX (S.rightProbes[(k - 2) / 5]'(by omega)) ⟨(k - 2) % 5, Nat.mod_lt _ (by omega)⟩
      else if k = 2 + 5 * S.rightProbes.length then gPt S.g (uR_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)
      else if k = 3 + 5 * S.rightProbes.length then gPt S.g (uR_ev S.g 0 - 2 / 1000) (vTopEv S.g 0)
      else gPt S.g (uR_od S.g 1) (vTopEv S.g 0) := by
  have hlt : k < cardVertCount S := by unfold cardVertCount; omega
  have hval := cardVertQ_natCast_val S hlt
  unfold cardVertQ; dsimp only
  rw [dif_pos (by omega)]
  by_cases h0 : k = 0
  · rw [dif_pos (by omega), dif_pos h0]
  rw [dif_neg (by omega), dif_neg h0]
  by_cases h1 : k = 1
  · rw [dif_pos (by omega), dif_pos h1]
  rw [dif_neg (by omega), dif_neg h1]
  by_cases hpr : k < 2 + 5 * S.rightProbes.length
  · rw [dif_pos (by omega), dif_pos hpr]; simp only [hval]
  rw [dif_neg (by omega), dif_neg hpr]; simp only [hval]

private lemma cardVertQ_b1 {S : CardSpec} {k : ℕ} (hk0 : cardB0 S ≤ k) (hk1 : k < cardB0 S + cardB1 S) :
    cardVertQ S (k : ZMod (cardPolyM S + 3)) =
      let j := k - cardB0 S
      let m := 1 + j / 6
      match j % 6 with
      | 0 => gPt S.g (uR_od S.g (2 * m - 1)) (vBotEv S.g (2 * m))
      | 1 => gPt S.g (uR_ev S.g (2 * m) - 2 / 1000) (vBotEv S.g (2 * m))
      | 2 => gPt S.g (uR_ev S.g (2 * m)) (vBotEv S.g (2 * m) + 2 / 1000)
      | 3 => gPt S.g (uR_ev S.g (2 * m)) (vTopEv S.g (2 * m) - 2 / 1000)
      | 4 => gPt S.g (uR_ev S.g (2 * m) - 2 / 1000) (vTopEv S.g (2 * m))
      | _ => gPt S.g (uR_od S.g (2 * m + 1)) (vTopEv S.g (2 * m)) := by
  have hlt : k < cardVertCount S := by unfold cardVertCount; omega
  have hval := cardVertQ_natCast_val S hlt
  unfold cardVertQ; dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]; simp only [hval]

lemma cardVertQ_b2 {S : CardSpec} {k : ℕ}
    (hk0 : cardB0 S + cardB1 S ≤ k) (hk1 : k < cardB0 S + cardB1 S + cardB2 S) :
    cardVertQ S (k : ZMod (cardPolyM S + 3)) =
      let j := k - (cardB0 S + cardB1 S)
      let vt := vTopLast S
      if h0 : j = 0 then gPt S.g (uR_od S.g (2 * S.M - 1)) (vt - 2 / 1000)
      else if h1 : j = 1 then gPt S.g (uR_od S.g (2 * S.M - 1) - 2 / 1000) vt
      else if hpo : j < 2 + 16 * S.outPorts.length then
        outPortVertQ S.g vt (S.outPorts[(j - 2) / 16]'(by omega)) ⟨(j - 2) % 16, Nat.mod_lt _ (by omega)⟩
      else if j = 2 + 16 * S.outPorts.length then gPt S.g (uL_od S.g (2 * S.M - 1) + 2 / 1000) vt
      else gPt S.g (uL_od S.g (2 * S.M - 1)) (vt - 2 / 1000) := by
  have hlt : k < cardVertCount S := by unfold cardVertCount; omega
  have hval := cardVertQ_natCast_val S hlt
  unfold cardVertQ; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  by_cases h0 : k - (cardB0 S + cardB1 S) = 0
  · rw [dif_pos (by omega), dif_pos h0]
  rw [dif_neg (by omega), dif_neg h0]
  by_cases h1 : k - (cardB0 S + cardB1 S) = 1
  · rw [dif_pos (by omega), dif_pos h1]
  rw [dif_neg (by omega), dif_neg h1]
  by_cases hpo : k - (cardB0 S + cardB1 S) < 2 + 16 * S.outPorts.length
  · rw [dif_pos (by omega), dif_pos hpo]; simp only [hval]
  rw [dif_neg (by omega), dif_neg hpo]; simp only [hval]

private lemma cardVertQ_b3 {S : CardSpec} {k : ℕ}
    (hk0 : cardB0 S + cardB1 S + cardB2 S ≤ k) (hk1 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S) :
    cardVertQ S (k : ZMod (cardPolyM S + 3)) =
      let j := k - (cardB0 S + cardB1 S + cardB2 S)
      let m := S.M - 1 - j / 6
      match j % 6 with
      | 0 => gPt S.g (uL_od S.g (2 * m + 1)) (vTopEv S.g (2 * m))
      | 1 => gPt S.g (uL_ev S.g (2 * m) + 2 / 1000) (vTopEv S.g (2 * m))
      | 2 => gPt S.g (uL_ev S.g (2 * m)) (vTopEv S.g (2 * m) - 2 / 1000)
      | 3 => gPt S.g (uL_ev S.g (2 * m)) (vBotEv S.g (2 * m) + 2 / 1000)
      | 4 => gPt S.g (uL_ev S.g (2 * m) + 2 / 1000) (vBotEv S.g (2 * m))
      | _ => gPt S.g (uL_od S.g (2 * m - 1)) (vBotEv S.g (2 * m)) := by
  have hlt : k < cardVertCount S := by unfold cardVertCount; omega
  have hval := cardVertQ_natCast_val S hlt
  unfold cardVertQ; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; simp only [hval]

private lemma cardVertQ_b4 {S : CardSpec} {k : ℕ}
    (hk0 : cardB0 S + cardB1 S + cardB2 S + cardB3 S ≤ k)
    (hk1 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S) :
    cardVertQ S (k : ZMod (cardPolyM S + 3)) =
      let j := k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S)
      if h0 : j = 0 then gPt S.g (uL_od S.g 1) (vTopEv S.g 0)
      else if h1 : j = 1 then gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)
      else if h2 : j = 2 then gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)
      else if hpl : j < 3 + 5 * S.leftProbes.length then
        leftProbeVertQ S.g (S.leftProbes[(j - 3) / 5]'(by omega)) ⟨(j - 3) % 5, Nat.mod_lt _ (by omega)⟩
      else if j = 3 + 5 * S.leftProbes.length then gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)
      else gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g) := by
  have hlt : k < cardVertCount S := by unfold cardVertCount; omega
  have hval := cardVertQ_natCast_val S hlt
  unfold cardVertQ; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  by_cases h0 : k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) = 0
  · rw [dif_pos (by omega), dif_pos h0]
  rw [dif_neg (by omega), dif_neg h0]
  by_cases h1 : k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) = 1
  · rw [dif_pos (by omega), dif_pos h1]
  rw [dif_neg (by omega), dif_neg h1]
  by_cases h2 : k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) = 2
  · rw [dif_pos (by omega), dif_pos h2]
  rw [dif_neg (by omega), dif_neg h2]
  by_cases hpl : k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) < 3 + 5 * S.leftProbes.length
  · rw [dif_pos (by omega), dif_pos hpl]; simp only [hval]
  rw [dif_neg (by omega), dif_neg hpl]; simp only [hval]

lemma cardVertQ_b5 {S : CardSpec} {k : ℕ}
    (hk0 : cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S ≤ k) (hk1 : k < cardVertCount S) :
    cardVertQ S (k : ZMod (cardPolyM S + 3)) =
      let j := k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)
      inPortVertQ S.g (vBot0 S.g) (S.inPorts[j / 16]'(by unfold cardVertCount cardB5 at hk1; omega))
        ⟨j % 16, Nat.mod_lt _ (by omega)⟩ := by
  have hval := cardVertQ_natCast_val S hk1
  unfold cardVertQ; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega)]
  simp only [hval]

private lemma slabU_step_abs {S : CardSpec} (hS : ValidCardSpec S) (j : ℕ) :
    |(slabU S.g (j + 1) : ℝ) - (slabU S.g j : ℝ)| ≤ 4 / 1000 := by
  have ⟨_, _, him⟩ := validCardSpec_g_bounds hS
  rw [slabU_eq, slabU_eq]
  have h1 : (S.g.im : ℝ) * (4000 * ((j + 1 : ℕ) : ℝ) + 2000) - (S.g.im : ℝ) * (4000 * (j : ℝ) + 2000) =
      (S.g.im : ℝ) * 4000 := by push_cast; ring
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4000)]
  linarith

private lemma slabV_step_bounds {S : CardSpec} (hS : ValidCardSpec S) (j : ℕ) :
    (3999.99 : ℝ) ≤ (slabV S.g (j + 1) : ℝ) - (slabV S.g j : ℝ) ∧
    (slabV S.g (j + 1) : ℝ) - (slabV S.g j : ℝ) ≤ 4000 := by
  have ⟨hre_lo, hre_hi, _⟩ := validCardSpec_g_bounds hS
  rw [slabV_eq, slabV_eq]
  have h1 : (S.g.re : ℝ) * (4000 * ((j + 1 : ℕ) : ℝ) + 2000) - (S.g.re : ℝ) * (4000 * (j : ℝ) + 2000) =
      (S.g.re : ℝ) * 4000 := by push_cast; ring
  rw [h1]; constructor <;> nlinarith

private lemma slabV_mono {S : CardSpec} (hS : ValidCardSpec S) {a b : ℕ} (hab : a ≤ b) :
    (3999.99 : ℝ) * ((b - a : ℕ) : ℝ) ≤ (slabV S.g b : ℝ) - (slabV S.g a : ℝ) := by
  have ⟨hre_lo, _, _⟩ := validCardSpec_g_bounds hS
  rw [slabV_eq, slabV_eq]
  have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hsub]
  have h1 : (S.g.re : ℝ) * (4000 * (b : ℝ) + 2000) - (S.g.re : ℝ) * (4000 * (a : ℝ) + 2000) =
      (S.g.re : ℝ) * 4000 * ((b : ℝ) - (a : ℝ)) := by ring
  rw [h1]
  have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  nlinarith

lemma vBot0_bounds {S : CardSpec} (hS : ValidCardSpec S) :
    (68 : ℝ) ≤ (vBot0 S.g : ℝ) ∧ (vBot0 S.g : ℝ) ≤ 68.03 := by
  have ⟨hre_lo, hre_hi, _⟩ := validCardSpec_g_bounds hS
  have h1 : (vBot0 S.g : ℝ) = (S.g.re : ℝ) * 2000 - 193198 / 100 := by
    unfold vBot0; rw [Rat.cast_sub, slabV_eq]; push_cast; ring
  rw [h1]; constructor <;> nlinarith

lemma vTopEv0_bounds {S : CardSpec} (hS : ValidCardSpec S) :
    (4049.99 : ℝ) ≤ (vTopEv S.g 0 : ℝ) ∧ (vTopEv S.g 0 : ℝ) ≤ 4050.01 := by
  have ⟨hre_lo, hre_hi, _⟩ := validCardSpec_g_bounds hS
  have h1 : (vTopEv S.g 0 : ℝ) = (S.g.re : ℝ) * 2000 + 2050 := by
    unfold vTopEv; rw [Rat.cast_add, slabV_eq]; push_cast; ring
  rw [h1]; constructor <;> nlinarith

lemma vTopLast_sub_vTopEv_ge {S : CardSpec} (hS : ValidCardSpec S) {m : ℕ} (hm : m < S.M) :
    (vTopEv S.g (2 * m) : ℝ) + 3900 ≤ (vTopLast S : ℝ) := by
  have hle : 2 * m + 1 ≤ 2 * S.M - 1 := by omega
  have hsv := slabV_mono hS (show 2 * m ≤ 2 * S.M - 1 by omega)
  have hdiff : (1 : ℝ) ≤ ((2 * S.M - 1 - 2 * m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * S.M - 1 - 2 * m by omega)
  have hvt : (slabV S.g (2 * S.M - 1) : ℝ) + 197798 / 100 ≤ (vTopLast S : ℝ) := by
    unfold vTopLast; split_ifs <;> (push_cast; linarith)
  have hvte : (vTopEv S.g (2 * m) : ℝ) = (slabV S.g (2 * m) : ℝ) + 2050 := by
    unfold vTopEv; push_cast; rfl
  nlinarith

private lemma uR_ev_gt_uR_od {S : CardSpec} (hS : ValidCardSpec S) {j k : ℕ} (hjk : k = j + 1 ∨ j = k + 1) :
    (uR_od S.g k : ℝ) + 0.99 < (uR_ev S.g j : ℝ) - 2 / 1000 := by
  have hstep : |(slabU S.g j : ℝ) - (slabU S.g k : ℝ)| ≤ 4 / 1000 := by
    rcases hjk with rfl | rfl
    · rw [abs_sub_comm]; exact slabU_step_abs hS j
    · exact slabU_step_abs hS k
  have habs := abs_le.mp hstep
  have h1 : (uR_ev S.g j : ℝ) = (slabU S.g j : ℝ) + 300198 / 100 := by unfold uR_ev; push_cast; rfl
  have h2 : (uR_od S.g k : ℝ) = (slabU S.g k : ℝ) + 300098 / 100 := by unfold uR_od; push_cast; rfl
  linarith

private lemma uL_ev_lt_uL_od {S : CardSpec} (hS : ValidCardSpec S) {j k : ℕ} (hjk : k = j + 1 ∨ j = k + 1) :
    (uL_ev S.g j : ℝ) + 2 / 1000 + 0.99 < (uL_od S.g k : ℝ) := by
  have hstep : |(slabU S.g j : ℝ) - (slabU S.g k : ℝ)| ≤ 4 / 1000 := by
    rcases hjk with rfl | rfl
    · rw [abs_sub_comm]; exact slabU_step_abs hS j
    · exact slabU_step_abs hS k
  have habs := abs_le.mp hstep
  have h1 : (uL_ev S.g j : ℝ) = (slabU S.g j : ℝ) - 300198 / 100 := by unfold uL_ev; push_cast; rfl
  have h2 : (uL_od S.g k : ℝ) = (slabU S.g k : ℝ) - 300098 / 100 := by unfold uL_od; push_cast; rfl
  linarith

private lemma uR_ev0_bounds {S : CardSpec} (hS : ValidCardSpec S) :
    (3001.97 : ℝ) ≤ (uR_ev S.g 0 : ℝ) ∧ (uR_ev S.g 0 : ℝ) ≤ 3001.99 := by
  have ⟨_, _, him⟩ := validCardSpec_g_bounds hS
  have him' := abs_le.mp him
  have h1 : (uR_ev S.g 0 : ℝ) = (S.g.im : ℝ) * 2000 + 300198 / 100 := by
    unfold uR_ev; rw [Rat.cast_add, slabU_eq]; push_cast; ring
  rw [h1]; constructor <;> nlinarith

private lemma uL_ev0_bounds {S : CardSpec} (hS : ValidCardSpec S) :
    (-3001.99 : ℝ) ≤ (uL_ev S.g 0 : ℝ) ∧ (uL_ev S.g 0 : ℝ) ≤ -3001.97 := by
  have ⟨_, _, him⟩ := validCardSpec_g_bounds hS
  have him' := abs_le.mp him
  have h1 : (uL_ev S.g 0 : ℝ) = (S.g.im : ℝ) * 2000 - 300198 / 100 := by
    unfold uL_ev; rw [Rat.cast_sub, slabU_eq]; push_cast; ring
  rw [h1]; constructor <;> nlinarith

private lemma vBotEv_sub_vTopEv_ge {S : CardSpec} (hS : ValidCardSpec S) (m : ℕ) :
    (vTopEv S.g (2 * m) : ℝ) + 3900 ≤ (vBotEv S.g (2 * (m + 1)) : ℝ) := by
  have hsv := slabV_mono hS (show 2 * m ≤ 2 * (m + 1) by omega)
  have h2 : ((2 * (m + 1) - 2 * m : ℕ) : ℝ) = 2 := by
    have : 2 * (m + 1) - 2 * m = 2 := by omega
    rw [this]; norm_num
  rw [h2] at hsv
  have h1 : (vTopEv S.g (2 * m) : ℝ) = (slabV S.g (2 * m) : ℝ) + 2050 := by unfold vTopEv; push_cast; rfl
  have h3 : (vBotEv S.g (2 * (m + 1)) : ℝ) = (slabV S.g (2 * (m + 1)) : ℝ) - 2000 := by unfold vBotEv; push_cast; rfl
  linarith

private lemma vTopEv_sub_vBotEv {S : CardSpec} (j : ℕ) :
    (vTopEv S.g j : ℝ) - (vBotEv S.g j : ℝ) = 4050 := by
  unfold vTopEv vBotEv; push_cast; ring

private lemma vBotEv_ge_vBot0 {S : CardSpec} (hS : ValidCardSpec S) {m : ℕ} (hm : 1 ≤ m) :
    (vBot0 S.g : ℝ) + 5000 ≤ (vBotEv S.g (2 * m) : ℝ) := by
  have hsv := slabV_mono hS (show 0 ≤ 2 * m by omega)
  have h2 : (2 : ℝ) ≤ ((2 * m - 0 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * m - 0 by omega)
  have h1 : (vBot0 S.g : ℝ) = (slabV S.g 0 : ℝ) - 193198 / 100 := by unfold vBot0; push_cast; rfl
  have h3 : (vBotEv S.g (2 * m) : ℝ) = (slabV S.g (2 * m) : ℝ) - 2000 := by unfold vBotEv; push_cast; rfl
  nlinarith

set_option maxHeartbeats 600000 in
/-- Coordinate bounds along the Right Chain `0 ≤ k ≤ cardB0 S + cardB1 S`. -/
lemma cardVert_rightChain_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {k : ℕ} (hk : k ≤ cardB0 S + cardB1 S) :
    3000.5 < (cardVertP S k) 0 ∧
    (vBot0 S.g : ℝ) ≤ gCoordVLin S.g (cardVertP S k) ∧
    gCoordVLin S.g (cardVertP S k) ≤ (vTopLast S : ℝ) - 2 / 1000 ∧
    (1 ≤ k → (vBot0 S.g : ℝ) + 2 / 1000 ≤ gCoordVLin S.g (cardVertP S k)) ∧
    (k < cardB0 S + cardB1 S → gCoordVLin S.g (cardVertP S k) ≤ (vTopLast S : ℝ) - 3900) := by
  have hg := hS.g_unit
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have hvt0 := vTopLast_sub_vTopEv_ge hS (show 0 < S.M by exact hS.M_ge)
  unfold cardVertP
  by_cases h0 : k < cardB0 S
  · rw [cardVertQ_b0 h0]
    by_cases hk0 : k = 0
    · rw [dif_pos hk0]
      have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vBot0 S.g)).toComplex) 0 := by
        have h1 : uR_ev S.g 0 - 2 / 1000 = slabU S.g 0 + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
        have h2 : vBot0 S.g = slabV S.g 0 + (-193198 / 100) := by unfold vBot0; ring
        rw [h1, h2]; exact cardVertQ_right_gPt_x_gt hS 0 _ _ (by norm_num) (by norm_num)
      rw [gCoordVLin_gPt hg]
      refine ⟨hx, le_rfl, by linarith, fun h => by omega, fun _ => by linarith⟩
    rw [dif_neg hk0]
    by_cases hk1 : k = 1
    · rw [dif_pos hk1]
      have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex) 0 := by
        have h1 : uR_ev S.g 0 = slabU S.g 0 + (300198 / 100) := by unfold uR_ev; ring
        have h2 : vBot0 S.g + 2 / 1000 = slabV S.g 0 + (-193198 / 100 + 2 / 1000) := by unfold vBot0; ring
        rw [h1, h2]; exact cardVertQ_right_gPt_x_gt hS 0 _ _ (by norm_num) (by norm_num)
      rw [gCoordVLin_gPt hg]; push_cast
      refine ⟨hx, by linarith, by linarith, fun _ => le_rfl, fun _ => by linarith⟩
    rw [dif_neg hk1]
    by_cases hpr : k < 2 + 5 * S.rightProbes.length
    · rw [dif_pos hpr]
      set h := S.rightProbes[(k - 2) / 5]'(by omega)
      have hh : h = 3000 ∨ h = 3500 ∨ h = 4000 := hS.rightProbes_mem h (List.getElem_mem _)
      have hh_lo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
      have hh_hi : (h : ℝ) ≤ 4000 := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
      obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := rightProbe_gCoord_bounds hS hh
      have hx_tip : (3209 : ℝ) ≤ (S.rightProbeX : ℝ) := by exact_mod_cast hS.rightProbeX_bounds.1
      have hsub : ∀ dv : ℚ, |(dv : ℝ)| ≤ 2 →
          3000.5 < (c2p (gPt S.g (uR_ev S.g 0) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv)).toComplex) 0 := by
        intro dv hdv
        have h1 : uR_ev S.g 0 = slabU S.g 0 + (300198 / 100) := by unfold uR_ev; ring
        have h2 : gCoordV S.g ⟨S.rightProbeX, h⟩ + dv = slabV S.g 0 + (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv - slabV S.g 0) := by ring
        rw [h1, h2]
        apply cardVertQ_right_gPt_x_gt hS 0 _ _ (by norm_num)
        have hsv0 : (slabV S.g 0 : ℝ) = (S.g.re : ℝ) * 2000 := by rw [slabV_eq]; ring
        have hdv' := abs_le.mp hdv
        rw [abs_le]; push_cast; rw [hsv0]; constructor <;> nlinarith
      have hsub1 : ∀ dv : ℚ, |(dv : ℝ)| ≤ 2 →
          3000.5 < (c2p (gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ - 1) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv)).toComplex) 0 := by
        intro dv hdv
        have heq : gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ - 1) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv) =
            ⟨S.rightProbeX, h⟩ + gPt S.g (-1) dv := by
          conv_rhs => rw [← gPt_gCoord hg ⟨S.rightProbeX, h⟩]
          unfold gPt; ext <;> simp <;> ring
        rw [heq]
        change 3000.5 < (((⟨S.rightProbeX, h⟩ + gPt S.g (-1) dv).re : ℚ) : ℝ)
        have hre_add : ((⟨S.rightProbeX, h⟩ + gPt S.g (-1) dv).re : ℝ) =
            (S.rightProbeX : ℝ) - (S.g.re : ℝ) - (dv : ℝ) * (S.g.im : ℝ) := by
          unfold gPt; simp only [GaussianRat.add_re]; push_cast; ring
        rw [hre_add]
        have hdv' := abs_le.mp hdv
        have him' := abs_le.mp him_le
        nlinarith
      have hsub_all : ∀ sub : Fin 5,
          3000.5 < (c2p (rightProbeVertQ S.g S.rightProbeX h sub).toComplex) 0 ∧
          (vBot0 S.g : ℝ) ≤ gCoordVLin S.g (c2p (rightProbeVertQ S.g S.rightProbeX h sub).toComplex) ∧
          gCoordVLin S.g (c2p (rightProbeVertQ S.g S.rightProbeX h sub).toComplex) ≤ (vTopLast S : ℝ) - 2 / 1000 ∧
          (1 ≤ k → (vBot0 S.g : ℝ) + 2 / 1000 ≤ gCoordVLin S.g (c2p (rightProbeVertQ S.g S.rightProbeX h sub).toComplex)) ∧
          (k < cardB0 S + cardB1 S → gCoordVLin S.g (c2p (rightProbeVertQ S.g S.rightProbeX h sub).toComplex) ≤ (vTopLast S : ℝ) - 3900) := by
        intro sub; rcases sub with ⟨r5, hr5⟩; interval_cases r5
        · simp only [rightProbeVertQ]
          have hx := hsub (-2) (by norm_num)
          rw [show gCoordV S.g ⟨S.rightProbeX, h⟩ - 2 = gCoordV S.g ⟨S.rightProbeX, h⟩ + (-2) by ring]
          rw [gCoordVLin_gPt hg]; push_cast
          refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · simp only [rightProbeVertQ]
          have hx := hsub1 (-2) (by norm_num)
          rw [show gCoordV S.g ⟨S.rightProbeX, h⟩ - 2 = gCoordV S.g ⟨S.rightProbeX, h⟩ + (-2) by ring]
          rw [gCoordVLin_gPt hg]; push_cast
          refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · simp only [rightProbeVertQ]
          have hx : 3000.5 < (c2p (⟨S.rightProbeX, h⟩ : GaussianRat).toComplex) 0 := by
            change 3000.5 < (S.rightProbeX : ℝ); linarith
          rw [gCoordVLin_c2p]
          refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · simp only [rightProbeVertQ]
          have hx := hsub1 2 (by norm_num)
          rw [gCoordVLin_gPt hg]; push_cast
          refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · simp only [rightProbeVertQ]
          have hx := hsub 2 (by norm_num)
          rw [gCoordVLin_gPt hg]; push_cast
          refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      exact hsub_all ⟨(k - 2) % 5, Nat.mod_lt _ (by omega)⟩
    rw [dif_neg hpr]
    by_cases h2 : k = 2 + 5 * S.rightProbes.length
    · rw [if_pos h2]
      have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex) 0 := by
        have h1 : uR_ev S.g 0 = slabU S.g 0 + (300198 / 100) := by unfold uR_ev; ring
        have h2' : vTopEv S.g 0 - 2 / 1000 = slabV S.g 0 + (2050 - 2 / 1000) := by unfold vTopEv; ring
        rw [h1, h2']; exact cardVertQ_right_gPt_x_gt hS 0 _ _ (by norm_num) (by norm_num)
      rw [gCoordVLin_gPt hg]; push_cast
      refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
    rw [if_neg h2]
    by_cases h3 : k = 3 + 5 * S.rightProbes.length
    · rw [if_pos h3]
      have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vTopEv S.g 0)).toComplex) 0 := by
        have h1 : uR_ev S.g 0 - 2 / 1000 = slabU S.g 0 + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
        have h2' : vTopEv S.g 0 = slabV S.g 0 + 2050 := by unfold vTopEv; ring
        rw [h1, h2']; exact cardVertQ_right_gPt_x_gt hS 0 _ _ (by norm_num) (by norm_num)
      rw [gCoordVLin_gPt hg]
      refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
    rw [if_neg h3]
    have hx : 3000.5 < (c2p (gPt S.g (uR_od S.g 1) (vTopEv S.g 0)).toComplex) 0 := by
      have h1 : uR_od S.g 1 = slabU S.g 1 + (300098 / 100) := by unfold uR_od; ring
      have h2' : vTopEv S.g 0 = slabV S.g 1 + (vTopEv S.g 0 - slabV S.g 1) := by ring
      rw [h1, h2']
      apply cardVertQ_right_gPt_x_gt hS 1 _ _ (by norm_num)
      have hst := slabV_step_bounds hS 0
      have h3' : (vTopEv S.g 0 : ℝ) - (slabV S.g 1 : ℝ) = 2050 - ((slabV S.g 1 : ℝ) - (slabV S.g 0 : ℝ)) := by
        unfold vTopEv; push_cast; ring
      rw [abs_le]; push_cast; rw [h3']; constructor <;> linarith
    rw [gCoordVLin_gPt hg]
    refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
  · by_cases h1 : k < cardB0 S + cardB1 S
    · rw [cardVertQ_b1 (by omega) h1]
      dsimp only
      set m := 1 + (k - cardB0 S) / 6
      have hm_lt : m < S.M := by unfold cardB1 at h1; omega
      have hm_ge : 1 ≤ m := by omega
      have hvb_ge := vBotEv_ge_vBot0 hS hm_ge
      have hvt_m := vTopLast_sub_vTopEv_ge hS hm_lt
      have hvdiff := vTopEv_sub_vBotEv (S := S) (2 * m)
      have hstep_prev := slabV_step_bounds hS (2 * m - 1)
      have hstep_next := slabV_step_bounds hS (2 * m)
      have h2m_sub : 2 * m - 1 + 1 = 2 * m := by omega
      rw [h2m_sub] at hstep_prev
      have hmod6 : (k - cardB0 S) % 6 < 6 := Nat.mod_lt _ (by omega)
      generalize hrm6 : (k - cardB0 S) % 6 = r6 at hmod6 ⊢
      interval_cases r6 <;> simp only
      · have hx : 3000.5 < (c2p (gPt S.g (uR_od S.g (2 * m - 1)) (vBotEv S.g (2 * m))).toComplex) 0 := by
          have ha : uR_od S.g (2 * m - 1) = slabU S.g (2 * m - 1) + (300098 / 100) := by unfold uR_od; ring
          have hb : vBotEv S.g (2 * m) = slabV S.g (2 * m - 1) + (vBotEv S.g (2 * m) - slabV S.g (2 * m - 1)) := by ring
          rw [ha, hb]
          apply cardVertQ_right_gPt_x_gt hS (2 * m - 1) _ _ (by norm_num)
          have h3' : (vBotEv S.g (2 * m) : ℝ) - (slabV S.g (2 * m - 1) : ℝ) =
              ((slabV S.g (2 * m) : ℝ) - (slabV S.g (2 * m - 1) : ℝ)) - 2000 := by unfold vBotEv; push_cast; ring
          rw [abs_le]; push_cast; rw [h3']; constructor <;> linarith
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g (2 * m) - 2 / 1000) (vBotEv S.g (2 * m))).toComplex) 0 := by
          have ha : uR_ev S.g (2 * m) - 2 / 1000 = slabU S.g (2 * m) + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
          have hb : vBotEv S.g (2 * m) = slabV S.g (2 * m) + (-2000) := by unfold vBotEv; ring
          rw [ha, hb]; exact cardVertQ_right_gPt_x_gt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g (2 * m)) (vBotEv S.g (2 * m) + 2 / 1000)).toComplex) 0 := by
          have ha : uR_ev S.g (2 * m) = slabU S.g (2 * m) + (300198 / 100) := by unfold uR_ev; ring
          have hb : vBotEv S.g (2 * m) + 2 / 1000 = slabV S.g (2 * m) + (-2000 + 2 / 1000) := by unfold vBotEv; ring
          rw [ha, hb]; exact cardVertQ_right_gPt_x_gt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]; push_cast
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g (2 * m)) (vTopEv S.g (2 * m) - 2 / 1000)).toComplex) 0 := by
          have ha : uR_ev S.g (2 * m) = slabU S.g (2 * m) + (300198 / 100) := by unfold uR_ev; ring
          have hb : vTopEv S.g (2 * m) - 2 / 1000 = slabV S.g (2 * m) + (2050 - 2 / 1000) := by unfold vTopEv; ring
          rw [ha, hb]; exact cardVertQ_right_gPt_x_gt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]; push_cast
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : 3000.5 < (c2p (gPt S.g (uR_ev S.g (2 * m) - 2 / 1000) (vTopEv S.g (2 * m))).toComplex) 0 := by
          have ha : uR_ev S.g (2 * m) - 2 / 1000 = slabU S.g (2 * m) + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
          have hb : vTopEv S.g (2 * m) = slabV S.g (2 * m) + 2050 := by unfold vTopEv; ring
          rw [ha, hb]; exact cardVertQ_right_gPt_x_gt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : 3000.5 < (c2p (gPt S.g (uR_od S.g (2 * m + 1)) (vTopEv S.g (2 * m))).toComplex) 0 := by
          have ha : uR_od S.g (2 * m + 1) = slabU S.g (2 * m + 1) + (300098 / 100) := by unfold uR_od; ring
          have hb : vTopEv S.g (2 * m) = slabV S.g (2 * m + 1) + (vTopEv S.g (2 * m) - slabV S.g (2 * m + 1)) := by ring
          rw [ha, hb]
          apply cardVertQ_right_gPt_x_gt hS (2 * m + 1) _ _ (by norm_num)
          have h3' : (vTopEv S.g (2 * m) : ℝ) - (slabV S.g (2 * m + 1) : ℝ) =
              2050 - ((slabV S.g (2 * m + 1) : ℝ) - (slabV S.g (2 * m) : ℝ)) := by unfold vTopEv; push_cast; ring
          rw [abs_le]; push_cast; rw [h3']; constructor <;> linarith
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
    · have hk_eq : k = cardB0 S + cardB1 S := by omega
      have hlt2 : k < cardB0 S + cardB1 S + cardB2 S := by unfold cardB2; omega
      rw [cardVertQ_b2 (by omega) hlt2]
      dsimp only
      rw [dif_pos (by omega)]
      have hx : 3000.5 < (c2p (gPt S.g (uR_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex) 0 := by
        have ha : uR_od S.g (2 * S.M - 1) = slabU S.g (2 * S.M - 1) + (300098 / 100) := by unfold uR_od; ring
        have hb : vTopLast S - 2 / 1000 = slabV S.g (2 * S.M - 1) +
            ((if S.isTerminal then 201798 / 100 else 197798 / 100) - 2 / 1000) := by unfold vTopLast; ring
        rw [ha, hb]
        apply cardVertQ_right_gPt_x_gt hS (2 * S.M - 1) _ _ (by norm_num)
        split_ifs <;> norm_num
      rw [gCoordVLin_gPt hg]; push_cast
      refine ⟨hx, by linarith, le_rfl, fun _ => by linarith, fun h => by omega⟩

/-- Helper: `v`-coordinate of `cardVertP S (cardB0 S + cardB1 S)` is `vTopLast S - 2/1000`. -/
private lemma cardVertP_b1_v {S : CardSpec} (hS : ValidCardSpec S) :
    gCoordVLin S.g (cardVertP S (cardB0 S + cardB1 S)) = (vTopLast S : ℝ) - 2 / 1000 := by
  have hlt2 : cardB0 S + cardB1 S < cardB0 S + cardB1 S + cardB2 S := by unfold cardB2; omega
  unfold cardVertP; rw [cardVertQ_b2 le_rfl hlt2]; dsimp only
  rw [dif_pos (by omega), gCoordVLin_gPt hS.g_unit]; push_cast; rfl

/-- Helper: `v`-coordinate of the first vertex after `k = 4 + 5 * rp` (i.e. `k = cardB0 S`). -/
private lemma cardVertP_b0_end_v_gt {S : CardSpec} (hS : ValidCardSpec S) :
    (vTopEv S.g 0 : ℝ) + 3800 < gCoordVLin S.g (cardVertP S (cardB0 S)) := by
  by_cases hM : 1 < S.M
  · have hlt : cardB0 S < cardB0 S + cardB1 S := by unfold cardB1; omega
    unfold cardVertP; rw [cardVertQ_b1 le_rfl hlt]; dsimp only
    rw [Nat.sub_self]; simp only [Nat.zero_mod, Nat.zero_div, add_zero, mul_one]
    rw [gCoordVLin_gPt hS.g_unit]
    have h1 := vBotEv_sub_vTopEv_ge hS 0
    simpa using (by linarith : (vTopEv S.g 0 : ℝ) + 3800 < (vBotEv S.g 2 : ℝ))
  · have hb1 : cardB1 S = 0 := by unfold cardB1; omega
    rw [show cardB0 S = cardB0 S + cardB1 S by omega, cardVertP_b1_v hS]
    have h1 := vTopLast_sub_vTopEv_ge hS (show 0 < S.M by exact hS.M_ge)
    linarith

/-- Step-wise monotonicity along the Right Chain `0 .. cardB0 S + cardB1 S`:
either `v` strictly increases, or `v` stays constant with distinct `u` and strictly increases at the next step. -/
private lemma cardVert_rightChain_step {S : CardSpec} (hS : ValidCardSpec S) :
    ∀ k, k < cardB0 S + cardB1 S →
      gCoordVLin S.g (cardVertP S k) < gCoordVLin S.g (cardVertP S (k + 1)) ∨
      (gCoordVLin S.g (cardVertP S k) = gCoordVLin S.g (cardVertP S (k + 1)) ∧
       cardVertP S k ≠ cardVertP S (k + 1) ∧
       (k + 1 < cardB0 S + cardB1 S →
        gCoordVLin S.g (cardVertP S (k + 1)) < gCoordVLin S.g (cardVertP S (k + 2)))) := by
  have hg := hS.g_unit
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have huR0 := uR_ev0_bounds hS
  have hne_u : ∀ a b : Plane, gCoordULin S.g a ≠ gCoordULin S.g b → a ≠ b :=
    fun a b h heq => h (congrArg _ heq)
  intro k hk
  by_cases h0 : k < cardB0 S
  · by_cases hk0 : k = 0
    · subst hk0; left
      unfold cardVertP
      rw [cardVertQ_b0 (by unfold cardB0; omega), cardVertQ_b0 (by unfold cardB0; omega)]
      rw [dif_pos rfl, dif_neg (by omega), dif_pos rfl, gCoordVLin_gPt hg, gCoordVLin_gPt hg]
      push_cast; linarith
    · by_cases hk1 : k = 1
      · subst hk1; left
        unfold cardVertP
        rw [cardVertQ_b0 (by unfold cardB0; omega), cardVertQ_b0 (by unfold cardB0; omega)]
        rw [dif_neg (by omega), dif_pos rfl, dif_neg (by omega), dif_neg (by omega)]
        rw [gCoordVLin_gPt hg]; push_cast
        by_cases hpr : 2 < 2 + 5 * S.rightProbes.length
        · rw [dif_pos hpr]; simp only [rightProbeVertQ, Fin.val_zero]
          rw [gCoordVLin_gPt hg]; push_cast
          have hmem : S.rightProbes[0]'(by omega) ∈ S.rightProbes := List.getElem_mem _
          have hh := hS.rightProbes_mem _ hmem
          have hlo : (3000 : ℝ) ≤ (S.rightProbes[0]'(by omega) : ℝ) := by
            rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
          have hpb := rightProbe_gCoord_bounds hS hh
          linarith [hpb.2.2.1]
        · rw [dif_neg hpr, if_pos (by omega), gCoordVLin_gPt hg]; push_cast; linarith
      · by_cases hpr : k < 2 + 5 * S.rightProbes.length
        · set p := (k - 2) / 5 with hp_def
          set r := (k - 2) % 5 with hr_def
          have hp_lt : p < S.rightProbes.length := by omega
          have hr_lt : r < 5 := Nat.mod_lt _ (by omega)
          set h := S.rightProbes[p]'hp_lt
          have hh := hS.rightProbes_mem h (List.getElem_mem _)
          have hlo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
          have hhi : (h : ℝ) ≤ 4000 := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
          obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := rightProbe_gCoord_bounds hS hh
          have hpk : cardVertP S k = c2p (rightProbeVertQ S.g S.rightProbeX h ⟨r, hr_lt⟩).toComplex := by
            unfold cardVertP; rw [cardVertQ_b0 h0, dif_neg hk0, dif_neg hk1, dif_pos hpr]
          have hpr_step : ∀ d : ℕ, (hd : r + d < 5) →
              cardVertP S (k + d) = c2p (rightProbeVertQ S.g S.rightProbeX h ⟨r + d, hd⟩).toComplex := by
            intro d hd
            have hdm := Nat.div_add_mod (k - 2) 5
            have hkd : k - 2 + d = 5 * p + (r + d) := by rw [hp_def, hr_def]; omega
            have h5p : 5 * p + (r + d) < 5 * S.rightProbes.length := by omega
            have h0d : k + d < cardB0 S := by unfold cardB0; omega
            have hprd : k + d < 2 + 5 * S.rightProbes.length := by omega
            unfold cardVertP; rw [cardVertQ_b0 h0d, dif_neg (by omega), dif_neg (by omega), dif_pos hprd]
            have hdiv : (k + d - 2) / 5 = p := by omega
            have hmod : (k + d - 2) % 5 = r + d := by omega
            congr 2; simp only [h, hdiv]; congr 1; exact Fin.ext hmod
          interval_cases r
          · -- sub 0 → sub 1 (horiz), sub 1 → sub 2 (strict)
            have hpk1 := hpr_step 1 (by omega)
            have hpk2 := hpr_step 2 (by omega)
            right; rw [hpk, hpk1, hpk2]; simp only [rightProbeVertQ]
            refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                    hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                    fun _ => by rw [gCoordVLin_gPt hg, gCoordVLin_c2p]; push_cast; linarith⟩
          · -- sub 1 → sub 2 (strict)
            have hpk1 := hpr_step 1 (by omega)
            left; rw [hpk, hpk1]; simp only [rightProbeVertQ]
            rw [gCoordVLin_gPt hg, gCoordVLin_c2p]; push_cast; linarith
          · -- sub 2 → sub 3 (strict)
            have hpk1 := hpr_step 1 (by omega)
            left; rw [hpk, hpk1]; simp only [rightProbeVertQ]
            rw [gCoordVLin_c2p, gCoordVLin_gPt hg]; push_cast; linarith
          · -- sub 3 → sub 4 (horiz), sub 4 → next (strict)
            have hpk1 := hpr_step 1 (by omega)
            right; rw [hpk, hpk1]; simp only [rightProbeVertQ]
            refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                    hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                    fun _ => ?_⟩
            rw [gCoordVLin_gPt hg]; push_cast
            have h02 : k + 2 < cardB0 S := by unfold cardB0; omega
            unfold cardVertP; rw [cardVertQ_b0 h02, dif_neg (by omega), dif_neg (by omega)]
            by_cases hpr2 : k + 2 < 2 + 5 * S.rightProbes.length
            · rw [dif_pos hpr2]
              have hdiv : (k + 2 - 2) / 5 = p + 1 := by omega
              have hmod : (k + 2 - 2) % 5 = 0 := by omega
              have hp1_lt : p + 1 < S.rightProbes.length := by omega
              set h2 := S.rightProbes[p + 1]'hp1_lt
              have hh2 := hS.rightProbes_mem h2 (List.getElem_mem _)
              have hpb2 := rightProbe_gCoord_bounds hS hh2
              have hsep : (h : ℝ) + 500 ≤ (h2 : ℝ) := by
                have hpw := List.pairwise_iff_getElem.mp hS.rightProbes_sorted p (p + 1) hp_lt hp1_lt (by omega)
                exact_mod_cast hpw
              have heq2 : rightProbeVertQ S.g S.rightProbeX (S.rightProbes[(k + 2 - 2) / 5]'(by omega))
                  ⟨(k + 2 - 2) % 5, Nat.mod_lt _ (by omega)⟩ =
                  rightProbeVertQ S.g S.rightProbeX h2 ⟨0, by omega⟩ := by
                congr 1; · congr 1
                · exact Fin.ext (by dsimp; omega)
              rw [heq2]; simp only [rightProbeVertQ]
              rw [gCoordVLin_gPt hg]; push_cast; linarith [hpb2.2.2.1]
            · rw [dif_neg hpr2, if_pos (by omega), gCoordVLin_gPt hg]; push_cast; linarith
          · -- sub 4 → next (strict)
            left; rw [hpk]; simp only [rightProbeVertQ]
            rw [gCoordVLin_gPt hg]; push_cast
            have h01 : k + 1 < cardB0 S := by unfold cardB0; omega
            unfold cardVertP; rw [cardVertQ_b0 h01, dif_neg (by omega), dif_neg (by omega)]
            by_cases hpr1 : k + 1 < 2 + 5 * S.rightProbes.length
            · rw [dif_pos hpr1]
              have hp1_lt : p + 1 < S.rightProbes.length := by omega
              set h2 := S.rightProbes[p + 1]'hp1_lt
              have hh2 := hS.rightProbes_mem h2 (List.getElem_mem _)
              have hpb2 := rightProbe_gCoord_bounds hS hh2
              have hsep : (h : ℝ) + 500 ≤ (h2 : ℝ) := by
                have hpw := List.pairwise_iff_getElem.mp hS.rightProbes_sorted p (p + 1) hp_lt hp1_lt (by omega)
                exact_mod_cast hpw
              have heq1 : rightProbeVertQ S.g S.rightProbeX (S.rightProbes[(k + 1 - 2) / 5]'(by omega))
                  ⟨(k + 1 - 2) % 5, Nat.mod_lt _ (by omega)⟩ =
                  rightProbeVertQ S.g S.rightProbeX h2 ⟨0, by omega⟩ := by
                congr 1; · congr 1; omega
                · exact Fin.ext (by dsimp; omega)
              rw [heq1]; simp only [rightProbeVertQ]
              rw [gCoordVLin_gPt hg]; push_cast; linarith [hpb2.2.2.1]
            · rw [dif_neg hpr1, if_pos (by omega), gCoordVLin_gPt hg]; push_cast; linarith
        · -- end of Block 0: `k ∈ {2+5rp, 3+5rp, 4+5rp}`
          by_cases hk2 : k = 2 + 5 * S.rightProbes.length
          · left; unfold cardVertP
            rw [cardVertQ_b0 h0, cardVertQ_b0 (by unfold cardB0; omega)]
            rw [dif_neg hk0, dif_neg hk1, dif_neg hpr, if_pos hk2]
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
            rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
          · by_cases hk3 : k = 3 + 5 * S.rightProbes.length
            · right
              have hpk : cardVertP S k = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vTopEv S.g 0)).toComplex := by
                unfold cardVertP; rw [cardVertQ_b0 h0, dif_neg hk0, dif_neg hk1, dif_neg hpr, if_neg hk2, if_pos hk3]
              have hpk1 : cardVertP S (k + 1) = c2p (gPt S.g (uR_od S.g 1) (vTopEv S.g 0)).toComplex := by
                unfold cardVertP
                rw [cardVertQ_b0 (by unfold cardB0; omega), dif_neg (by omega), dif_neg (by omega),
                    dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hk2_eq : k + 2 = cardB0 S := by unfold cardB0; omega
              rw [hpk, hpk1, hk2_eq]
              have hu := uR_ev_gt_uR_od hS (show (1 : ℕ) = 0 + 1 ∨ 0 = 1 + 1 by left; rfl)
              refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                      hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                      fun _ => by rw [gCoordVLin_gPt hg]; linarith [cardVertP_b0_end_v_gt hS]⟩
            · left
              have hk4 : k + 1 = cardB0 S := by unfold cardB0 at h0 ⊢; omega
              have hpk : cardVertP S k = c2p (gPt S.g (uR_od S.g 1) (vTopEv S.g 0)).toComplex := by
                unfold cardVertP; rw [cardVertQ_b0 h0, dif_neg hk0, dif_neg hk1, dif_neg hpr, if_neg hk2, if_neg hk3]
              rw [hpk, hk4, gCoordVLin_gPt hg]
              linarith [cardVertP_b0_end_v_gt hS]
  · -- Block 1: `cardB0 S ≤ k < cardB0 S + cardB1 S`
    set j := k - cardB0 S with hj_def
    set m := 1 + j / 6 with hm_def
    set r := j % 6 with hr_def
    have hm_lt : m < S.M := by unfold cardB1 at hk; omega
    have hr_lt : r < 6 := Nat.mod_lt _ (by omega)
    have hpk_fn : ∀ (k' : ℕ), cardB0 S ≤ k' → k' < cardB0 S + cardB1 S →
        cardVertP S k' = c2p (
          let j' := k' - cardB0 S; let m' := 1 + j' / 6
          match j' % 6 with
          | 0 => gPt S.g (uR_od S.g (2 * m' - 1)) (vBotEv S.g (2 * m'))
          | 1 => gPt S.g (uR_ev S.g (2 * m') - 2 / 1000) (vBotEv S.g (2 * m'))
          | 2 => gPt S.g (uR_ev S.g (2 * m')) (vBotEv S.g (2 * m') + 2 / 1000)
          | 3 => gPt S.g (uR_ev S.g (2 * m')) (vTopEv S.g (2 * m') - 2 / 1000)
          | 4 => gPt S.g (uR_ev S.g (2 * m') - 2 / 1000) (vTopEv S.g (2 * m'))
          | _ => gPt S.g (uR_od S.g (2 * m' + 1)) (vTopEv S.g (2 * m'))).toComplex :=
      fun k' ha hb => by unfold cardVertP; rw [cardVertQ_b1 ha hb]
    have hvdiff := vTopEv_sub_vBotEv (S := S) (2 * m)
    have hnext_gt : ∀ k_end : ℕ, k_end = cardB0 S + 6 * (m - 1) + 6 →
        (vTopEv S.g (2 * m) : ℝ) + 3800 < gCoordVLin S.g (cardVertP S k_end) := by
      intro k_end hke
      by_cases hlt_end : k_end < cardB0 S + cardB1 S
      · rw [hpk_fn k_end (by omega) hlt_end]; dsimp only
        have hmod0 : (k_end - cardB0 S) % 6 = 0 := by omega
        have hdiv : 1 + (k_end - cardB0 S) / 6 = m + 1 := by omega
        rw [hmod0, hdiv]; simp only; rw [gCoordVLin_gPt hg]
        linarith [vBotEv_sub_vTopEv_ge hS m]
      · have heq_end : k_end = cardB0 S + cardB1 S := by unfold cardB1 at hk hlt_end ⊢; omega
        rw [heq_end, cardVertP_b1_v hS]
        linarith [vTopLast_sub_vTopEv_ge hS hm_lt]
    interval_cases r
    · -- r = 0 → 1 (horiz), 1 → 2 (strict)
      right
      rw [hpk_fn k (by omega) hk, hpk_fn (k + 1) (by omega) (by unfold cardB1 at hk ⊢; omega),
          hpk_fn (k + 2) (by omega) (by unfold cardB1 at hk ⊢; omega)]
      dsimp only
      rw [show (k - cardB0 S) % 6 = 0 by omega, show (k + 1 - cardB0 S) % 6 = 1 by omega,
          show (k + 2 - cardB0 S) % 6 = 2 by omega, show 1 + (k - cardB0 S) / 6 = m by omega,
          show 1 + (k + 1 - cardB0 S) / 6 = m by omega, show 1 + (k + 2 - cardB0 S) / 6 = m by omega]
      simp only
      have hu := uR_ev_gt_uR_od hS (show 2 * m - 1 = 2 * m + 1 ∨ 2 * m = (2 * m - 1) + 1 by right; omega)
      refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
              hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
              fun _ => by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith⟩
    · -- r = 1 → 2 (strict)
      left
      rw [hpk_fn k (by omega) hk, hpk_fn (k + 1) (by omega) (by unfold cardB1 at hk ⊢; omega)]
      dsimp only
      rw [show (k - cardB0 S) % 6 = 1 by omega, show (k + 1 - cardB0 S) % 6 = 2 by omega,
          show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
      simp only; rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
    · -- r = 2 → 3 (strict)
      left
      rw [hpk_fn k (by omega) hk, hpk_fn (k + 1) (by omega) (by unfold cardB1 at hk ⊢; omega)]
      dsimp only
      rw [show (k - cardB0 S) % 6 = 2 by omega, show (k + 1 - cardB0 S) % 6 = 3 by omega,
          show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
      simp only; rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
    · -- r = 3 → 4 (strict)
      left
      rw [hpk_fn k (by omega) hk, hpk_fn (k + 1) (by omega) (by unfold cardB1 at hk ⊢; omega)]
      dsimp only
      rw [show (k - cardB0 S) % 6 = 3 by omega, show (k + 1 - cardB0 S) % 6 = 4 by omega,
          show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
      simp only; rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
    · -- r = 4 → 5 (horiz), 5 → next (strict)
      right
      rw [hpk_fn k (by omega) hk, hpk_fn (k + 1) (by omega) (by unfold cardB1 at hk ⊢; omega)]
      dsimp only
      rw [show (k - cardB0 S) % 6 = 4 by omega, show (k + 1 - cardB0 S) % 6 = 5 by omega,
          show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
      simp only
      have hu := uR_ev_gt_uR_od hS (show 2 * m + 1 = 2 * m + 1 ∨ 2 * m = (2 * m + 1) + 1 by left; rfl)
      refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
              hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
              fun _ => by rw [gCoordVLin_gPt hg]; linarith [hnext_gt (k + 2) (by omega)]⟩
    · -- r = 5 → next (strict)
      left
      rw [hpk_fn k (by omega) hk]; dsimp only
      rw [show (k - cardB0 S) % 6 = 5 by omega, show 1 + (k - cardB0 S) / 6 = m by omega]
      simp only; rw [gCoordVLin_gPt hg]
      linarith [hnext_gt (k + 1) (by omega)]

/-- Vertex injectivity and non-adjacent edge disjointness along the Right Chain `0 .. b1`. -/
private lemma cardVert_rightChain_disjoint {S : CardSpec} (hS : ValidCardSpec S) :
    (∀ i j, i < j → j ≤ cardB0 S + cardB1 S → cardVertP S i ≠ cardVertP S j) ∧
    (∀ i j, i + 1 < j → j < cardB0 S + cardB1 S →
      Disjoint (segment ℝ (cardVertP S i) (cardVertP S (i + 1)))
               (segment ℝ (cardVertP S j) (cardVertP S (j + 1)))) := by
  have hs := cardVert_rightChain_step hS
  have hmono : ∀ k, k < cardB0 S + cardB1 S →
      gCoordVLin S.g (cardVertP S k) ≤ gCoordVLin S.g (cardVertP S (k + 1)) := fun k hk => by
    rcases hs k hk with h | ⟨h, _, _⟩ <;> linarith
  exact monotone_chain_disjoint (cardVertP S) (gCoordVLin S.g) hmono
    (fun k hk => by
      rcases hs k (by omega) with h | ⟨h1, _, h2⟩
      · exact lt_of_lt_of_le h (hmono (k + 1) hk)
      · exact lt_of_eq_of_lt h1 (h2 hk))
    (fun k hk heq => by
      rcases hs k hk with h | ⟨_, hne, _⟩
      · linarith
      · exact hne)

/-- Helper: `v`-coordinate of `cardVertP S (b2 - 1)` is `vTopLast S - 2/1000`. -/
private lemma cardVertP_b2_sub1_eq {S : CardSpec} :
    cardVertP S (cardB0 S + cardB1 S + cardB2 S - 1) =
      c2p (gPt S.g (uL_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex := by
  have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
  unfold cardVertP
  rw [cardVertQ_b2 (by omega) (by omega)]; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by unfold cardB2; omega), if_neg (by unfold cardB2; omega)]

set_option maxHeartbeats 600000 in
/-- Coordinate bounds along the Left Chain `b2 - 1 ≤ k ≤ b4 - 1`. -/
lemma cardVert_leftChain_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {k : ℕ} (hk0 : cardB0 S + cardB1 S + cardB2 S - 1 ≤ k)
    (hk1 : k ≤ cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S - 1) :
    (cardVertP S k) 0 < -3000.5 ∧
    (vBot0 S.g : ℝ) ≤ gCoordVLin S.g (cardVertP S k) ∧
    gCoordVLin S.g (cardVertP S k) ≤ (vTopLast S : ℝ) - 2 / 1000 ∧
    (k < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S - 1 →
      (vBot0 S.g : ℝ) + 2 / 1000 ≤ gCoordVLin S.g (cardVertP S k)) ∧
    (cardB0 S + cardB1 S + cardB2 S ≤ k →
      gCoordVLin S.g (cardVertP S k) ≤ (vTopLast S : ℝ) - 3900) := by
  have hg := hS.g_unit
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have hvt0 := vTopLast_sub_vTopEv_ge hS (show 0 < S.M by exact hS.M_ge)
  have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
  have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
  by_cases hstart : k = cardB0 S + cardB1 S + cardB2 S - 1
  · rw [hstart, cardVertP_b2_sub1_eq]
    have hx : (c2p (gPt S.g (uL_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex) 0 < -3000.5 := by
      have ha : uL_od S.g (2 * S.M - 1) = slabU S.g (2 * S.M - 1) + (-300098 / 100) := by unfold uL_od; ring
      have hb : vTopLast S - 2 / 1000 = slabV S.g (2 * S.M - 1) +
          ((if S.isTerminal then 201798 / 100 else 197798 / 100) - 2 / 1000) := by unfold vTopLast; ring
      rw [ha, hb]
      apply cardVertQ_left_gPt_x_lt hS (2 * S.M - 1) _ _ (by norm_num)
      split_ifs <;> norm_num
    rw [gCoordVLin_gPt hg]; push_cast
    refine ⟨hx, by linarith, le_rfl, fun _ => by linarith, fun h => by omega⟩
  · by_cases h3 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S
    · unfold cardVertP; rw [cardVertQ_b3 (by omega) h3]; dsimp only
      set m := S.M - 1 - (k - (cardB0 S + cardB1 S + cardB2 S)) / 6
      have hm_lt : m < S.M := by have := hS.M_ge; omega
      have hm_ge : 1 ≤ m := by unfold cardB3 at h3; omega
      have hvb_ge := vBotEv_ge_vBot0 hS hm_ge
      have hvt_m := vTopLast_sub_vTopEv_ge hS hm_lt
      have hvdiff := vTopEv_sub_vBotEv (S := S) (2 * m)
      have hstep_prev := slabV_step_bounds hS (2 * m - 1)
      have hstep_next := slabV_step_bounds hS (2 * m)
      have h2m_sub : 2 * m - 1 + 1 = 2 * m := by omega
      rw [h2m_sub] at hstep_prev
      have hmod6 : (k - (cardB0 S + cardB1 S + cardB2 S)) % 6 < 6 := Nat.mod_lt _ (by omega)
      generalize hrm6 : (k - (cardB0 S + cardB1 S + cardB2 S)) % 6 = r6 at hmod6 ⊢
      interval_cases r6 <;> simp only
      · have hx : (c2p (gPt S.g (uL_od S.g (2 * m + 1)) (vTopEv S.g (2 * m))).toComplex) 0 < -3000.5 := by
          have ha : uL_od S.g (2 * m + 1) = slabU S.g (2 * m + 1) + (-300098 / 100) := by unfold uL_od; ring
          have hb : vTopEv S.g (2 * m) = slabV S.g (2 * m + 1) + (vTopEv S.g (2 * m) - slabV S.g (2 * m + 1)) := by ring
          rw [ha, hb]
          apply cardVertQ_left_gPt_x_lt hS (2 * m + 1) _ _ (by norm_num)
          have h3' : (vTopEv S.g (2 * m) : ℝ) - (slabV S.g (2 * m + 1) : ℝ) =
              2050 - ((slabV S.g (2 * m + 1) : ℝ) - (slabV S.g (2 * m) : ℝ)) := by unfold vTopEv; push_cast; ring
          rw [abs_le]; push_cast; rw [h3']; constructor <;> linarith
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : (c2p (gPt S.g (uL_ev S.g (2 * m) + 2 / 1000) (vTopEv S.g (2 * m))).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g (2 * m) + 2 / 1000 = slabU S.g (2 * m) + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
          have hb : vTopEv S.g (2 * m) = slabV S.g (2 * m) + 2050 := by unfold vTopEv; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : (c2p (gPt S.g (uL_ev S.g (2 * m)) (vTopEv S.g (2 * m) - 2 / 1000)).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g (2 * m) = slabU S.g (2 * m) + (-300198 / 100) := by unfold uL_ev; ring
          have hb : vTopEv S.g (2 * m) - 2 / 1000 = slabV S.g (2 * m) + (2050 - 2 / 1000) := by unfold vTopEv; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]; push_cast
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : (c2p (gPt S.g (uL_ev S.g (2 * m)) (vBotEv S.g (2 * m) + 2 / 1000)).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g (2 * m) = slabU S.g (2 * m) + (-300198 / 100) := by unfold uL_ev; ring
          have hb : vBotEv S.g (2 * m) + 2 / 1000 = slabV S.g (2 * m) + (-2000 + 2 / 1000) := by unfold vBotEv; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]; push_cast
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : (c2p (gPt S.g (uL_ev S.g (2 * m) + 2 / 1000) (vBotEv S.g (2 * m))).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g (2 * m) + 2 / 1000 = slabU S.g (2 * m) + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
          have hb : vBotEv S.g (2 * m) = slabV S.g (2 * m) + (-2000) := by unfold vBotEv; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS (2 * m) _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · have hx : (c2p (gPt S.g (uL_od S.g (2 * m - 1)) (vBotEv S.g (2 * m))).toComplex) 0 < -3000.5 := by
          have ha : uL_od S.g (2 * m - 1) = slabU S.g (2 * m - 1) + (-300098 / 100) := by unfold uL_od; ring
          have hb : vBotEv S.g (2 * m) = slabV S.g (2 * m - 1) + (vBotEv S.g (2 * m) - slabV S.g (2 * m - 1)) := by ring
          rw [ha, hb]
          apply cardVertQ_left_gPt_x_lt hS (2 * m - 1) _ _ (by norm_num)
          have h3' : (vBotEv S.g (2 * m) : ℝ) - (slabV S.g (2 * m - 1) : ℝ) =
              ((slabV S.g (2 * m) : ℝ) - (slabV S.g (2 * m - 1) : ℝ)) - 2000 := by unfold vBotEv; push_cast; ring
          rw [abs_le]; push_cast; rw [h3']; constructor <;> linarith
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
    · -- Block 4
      unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
      set j := k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) with hj_def
      by_cases hj0 : j = 0
      · rw [dif_pos hj0]
        have hx : (c2p (gPt S.g (uL_od S.g 1) (vTopEv S.g 0)).toComplex) 0 < -3000.5 := by
          have ha : uL_od S.g 1 = slabU S.g 1 + (-300098 / 100) := by unfold uL_od; ring
          have hb : vTopEv S.g 0 = slabV S.g 1 + (vTopEv S.g 0 - slabV S.g 1) := by ring
          rw [ha, hb]
          apply cardVertQ_left_gPt_x_lt hS 1 _ _ (by norm_num)
          have hst := slabV_step_bounds hS 0
          have h3' : (vTopEv S.g 0 : ℝ) - (slabV S.g 1 : ℝ) = 2050 - ((slabV S.g 1 : ℝ) - (slabV S.g 0 : ℝ)) := by
            unfold vTopEv; push_cast; ring
          rw [abs_le]; push_cast; rw [h3']; constructor <;> linarith
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      rw [dif_neg hj0]
      by_cases hj1 : j = 1
      · rw [dif_pos hj1]
        have hx : (c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g 0 + 2 / 1000 = slabU S.g 0 + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
          have hb : vTopEv S.g 0 = slabV S.g 0 + 2050 := by unfold vTopEv; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS 0 _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      rw [dif_neg hj1]
      by_cases hj2 : j = 2
      · rw [dif_pos hj2]
        have hx : (c2p (gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g 0 = slabU S.g 0 + (-300198 / 100) := by unfold uL_ev; ring
          have hb : vTopEv S.g 0 - 2 / 1000 = slabV S.g 0 + (2050 - 2 / 1000) := by unfold vTopEv; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS 0 _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]; push_cast
        refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      rw [dif_neg hj2]
      by_cases hpl : j < 3 + 5 * S.leftProbes.length
      · rw [dif_pos hpl]
        set h := S.leftProbes[(j - 3) / 5]'(by omega)
        have hh := hS.leftProbes_mem h (List.getElem_mem _)
        have hh_lo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with h' | h' <;> (rw [h']; norm_num)
        have hh_hi : (h : ℝ) ≤ 4000 := by rcases hh with h' | h' <;> (rw [h']; norm_num)
        obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := leftProbe_gCoord_bounds hS hh
        have hsub : ∀ dv : ℚ, |(dv : ℝ)| ≤ 2 →
            (c2p (gPt S.g (uL_ev S.g 0) (gCoordV S.g ⟨-3211, h⟩ + dv)).toComplex) 0 < -3000.5 := by
          intro dv hdv
          have ha : uL_ev S.g 0 = slabU S.g 0 + (-300198 / 100) := by unfold uL_ev; ring
          have hb : gCoordV S.g ⟨-3211, h⟩ + dv = slabV S.g 0 + (gCoordV S.g ⟨-3211, h⟩ + dv - slabV S.g 0) := by ring
          rw [ha, hb]
          apply cardVertQ_left_gPt_x_lt hS 0 _ _ (by norm_num)
          have hsv0 : (slabV S.g 0 : ℝ) = (S.g.re : ℝ) * 2000 := by rw [slabV_eq]; ring
          have hdv' := abs_le.mp hdv
          rw [abs_le]; push_cast; rw [hsv0]; constructor <;> nlinarith
        have hsub1 : ∀ dv : ℚ, |(dv : ℝ)| ≤ 2 →
            (c2p (gPt S.g (gCoordU S.g ⟨-3211, h⟩ + 1) (gCoordV S.g ⟨-3211, h⟩ + dv)).toComplex) 0 < -3000.5 := by
          intro dv hdv
          have heq : gPt S.g (gCoordU S.g ⟨-3211, h⟩ + 1) (gCoordV S.g ⟨-3211, h⟩ + dv) =
              ⟨-3211, h⟩ + gPt S.g 1 dv := by
            conv_rhs => rw [← gPt_gCoord hg ⟨-3211, h⟩]
            unfold gPt; ext <;> simp <;> ring
          rw [heq]
          change (((⟨-3211, h⟩ + gPt S.g 1 dv).re : ℚ) : ℝ) < -3000.5
          have hre_add : ((⟨-3211, h⟩ + gPt S.g 1 dv).re : ℝ) =
              -3211 + (S.g.re : ℝ) - (dv : ℝ) * (S.g.im : ℝ) := by
            unfold gPt; simp only [GaussianRat.add_re]; push_cast; ring
          rw [hre_add]
          have hdv' := abs_le.mp hdv; have him' := abs_le.mp him_le; nlinarith
        have hsub_all : ∀ sub : Fin 5,
            (c2p (leftProbeVertQ S.g h sub).toComplex) 0 < -3000.5 ∧
            (vBot0 S.g : ℝ) ≤ gCoordVLin S.g (c2p (leftProbeVertQ S.g h sub).toComplex) ∧
            gCoordVLin S.g (c2p (leftProbeVertQ S.g h sub).toComplex) ≤ (vTopLast S : ℝ) - 2 / 1000 ∧
            (k < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S - 1 →
              (vBot0 S.g : ℝ) + 2 / 1000 ≤ gCoordVLin S.g (c2p (leftProbeVertQ S.g h sub).toComplex)) ∧
            (cardB0 S + cardB1 S + cardB2 S ≤ k →
              gCoordVLin S.g (c2p (leftProbeVertQ S.g h sub).toComplex) ≤ (vTopLast S : ℝ) - 3900) := by
          intro sub; rcases sub with ⟨r5, hr5⟩; interval_cases r5
          · simp only [leftProbeVertQ]
            have hx := hsub 2 (by norm_num)
            rw [gCoordVLin_gPt hg]; push_cast
            refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
          · simp only [leftProbeVertQ]
            have hx := hsub1 2 (by norm_num)
            rw [gCoordVLin_gPt hg]; push_cast
            refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
          · simp only [leftProbeVertQ]
            have hx : (c2p (⟨-3211, h⟩ : GaussianRat).toComplex) 0 < -3000.5 := by
              change ((-3211 : ℚ) : ℝ) < -3000.5; norm_num
            rw [gCoordVLin_c2p]
            refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
          · simp only [leftProbeVertQ]
            have hx := hsub1 (-2) (by norm_num)
            rw [show gCoordV S.g ⟨-3211, h⟩ - 2 = gCoordV S.g ⟨-3211, h⟩ + (-2) by ring]
            rw [gCoordVLin_gPt hg]; push_cast
            refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
          · simp only [leftProbeVertQ]
            have hx := hsub (-2) (by norm_num)
            rw [show gCoordV S.g ⟨-3211, h⟩ - 2 = gCoordV S.g ⟨-3211, h⟩ + (-2) by ring]
            rw [gCoordVLin_gPt hg]; push_cast
            refine ⟨hx, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
        exact hsub_all ⟨(j - 3) % 5, Nat.mod_lt _ (by omega)⟩
      rw [dif_neg hpl]
      by_cases hj3 : j = 3 + 5 * S.leftProbes.length
      · rw [if_pos hj3]
        have hx : (c2p (gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g 0 = slabU S.g 0 + (-300198 / 100) := by unfold uL_ev; ring
          have hb : vBot0 S.g + 2 / 1000 = slabV S.g 0 + (-193198 / 100 + 2 / 1000) := by unfold vBot0; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS 0 _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]; push_cast
        refine ⟨hx, by linarith, by linarith, fun _ => le_rfl, fun _ => by linarith⟩
      · rw [if_neg hj3]
        have hx : (c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex) 0 < -3000.5 := by
          have ha : uL_ev S.g 0 + 2 / 1000 = slabU S.g 0 + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
          have hb : vBot0 S.g = slabV S.g 0 + (-193198 / 100) := by unfold vBot0; ring
          rw [ha, hb]; exact cardVertQ_left_gPt_x_lt hS 0 _ _ (by norm_num) (by norm_num)
        rw [gCoordVLin_gPt hg]
        refine ⟨hx, le_rfl, by linarith, fun h => by unfold cardB4 at h; omega, fun _ => by linarith⟩

/-- Helper: `v`-coordinate of the first vertex of Block 4 (`k = b3`) is `vTopEv 0`. -/
private lemma cardVertP_b3_v {S : CardSpec} (hS : ValidCardSpec S) :
    gCoordVLin S.g (cardVertP S (cardB0 S + cardB1 S + cardB2 S + cardB3 S)) = (vTopEv S.g 0 : ℝ) := by
  have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
  unfold cardVertP
  rw [cardVertQ_b4 le_rfl (by omega)]; dsimp only
  rw [dif_pos (by omega), gCoordVLin_gPt hS.g_unit]

set_option maxHeartbeats 600000 in
/-- Step-wise monotonicity (`v` decreasing) along the Left Chain `b2 - 1 .. b4 - 1`. -/
private lemma cardVert_leftChain_step {S : CardSpec} (hS : ValidCardSpec S) :
    let b2 := cardB0 S + cardB1 S + cardB2 S
    let b4 := b2 + cardB3 S + cardB4 S
    ∀ k, b2 - 1 ≤ k → k < b4 - 1 →
      gCoordVLin S.g (cardVertP S (k + 1)) < gCoordVLin S.g (cardVertP S k) ∨
      (gCoordVLin S.g (cardVertP S (k + 1)) = gCoordVLin S.g (cardVertP S k) ∧
       cardVertP S k ≠ cardVertP S (k + 1) ∧
       (k + 1 < b4 - 1 →
        gCoordVLin S.g (cardVertP S (k + 2)) < gCoordVLin S.g (cardVertP S (k + 1)))) := by
  have hg := hS.g_unit
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have huL0 := uL_ev0_bounds hS
  have hb2_ge : 4 ≤ cardB2 S := by unfold cardB2; omega
  have hb4_ge : 5 ≤ cardB4 S := by unfold cardB4; omega
  have hne_u : ∀ a b : Plane, gCoordULin S.g a ≠ gCoordULin S.g b → a ≠ b :=
    fun a b h heq => h (congrArg _ heq)
  dsimp only
  set b2 := cardB0 S + cardB1 S + cardB2 S with hb2_def
  set b3 := b2 + cardB3 S with hb3_def
  set b4 := b3 + cardB4 S with hb4_def
  intro k hk0 hk1
  by_cases hstart : k = b2 - 1
  · -- `k = b2 - 1 → k + 1 = b2`: strictly decreasing from `vTopLast - 2/1000` to `vTopEv (2*(M-1))`
    left
    have hk1_eq : k + 1 = b2 := by omega
    rw [hk1_eq, hstart, cardVertP_b2_sub1_eq, gCoordVLin_gPt hg]; push_cast
    by_cases hM : 1 < S.M
    · have hlt3 : b2 < b3 := by unfold cardB3 at hb3_def; omega
      unfold cardVertP; rw [cardVertQ_b3 (by omega) (by omega)]; dsimp only
      rw [show b2 - (cardB0 S + cardB1 S + cardB2 S) = 0 by omega]
      simp only [Nat.zero_mod, Nat.zero_div, Nat.sub_zero, gCoordVLin_gPt hg]
      have hvt := vTopLast_sub_vTopEv_ge hS (show S.M - 1 < S.M by have := hS.M_ge; omega)
      linarith
    · have hb3_eq : b3 = b2 := by unfold cardB3 at hb3_def; have := hS.M_ge; omega
      rw [← hb3_eq, cardVertP_b3_v hS]
      have hvt := vTopLast_sub_vTopEv_ge hS (show 0 < S.M by exact hS.M_ge)
      linarith
  · by_cases h3 : k < b3
    · -- Block 3: `b2 ≤ k < b3`
      set j := k - b2 with hj_def
      set m := S.M - 1 - j / 6 with hm_def
      set r := j % 6 with hr_def
      have hm_lt : m < S.M := by have := hS.M_ge; omega
      have hm_ge : 1 ≤ m := by unfold cardB3 at hb3_def; omega
      have hr_lt : r < 6 := Nat.mod_lt _ (by omega)
      have hpk_fn : ∀ (k' : ℕ), b2 ≤ k' → k' < b3 →
          cardVertP S k' = c2p (
            let j' := k' - b2; let m' := S.M - 1 - j' / 6
            match j' % 6 with
            | 0 => gPt S.g (uL_od S.g (2 * m' + 1)) (vTopEv S.g (2 * m'))
            | 1 => gPt S.g (uL_ev S.g (2 * m') + 2 / 1000) (vTopEv S.g (2 * m'))
            | 2 => gPt S.g (uL_ev S.g (2 * m')) (vTopEv S.g (2 * m') - 2 / 1000)
            | 3 => gPt S.g (uL_ev S.g (2 * m')) (vBotEv S.g (2 * m') + 2 / 1000)
            | 4 => gPt S.g (uL_ev S.g (2 * m') + 2 / 1000) (vBotEv S.g (2 * m'))
            | _ => gPt S.g (uL_od S.g (2 * m' - 1)) (vBotEv S.g (2 * m'))).toComplex :=
        fun k' ha hb => by unfold cardVertP; rw [cardVertQ_b3 (by omega) (by omega)]
      have hvdiff := vTopEv_sub_vBotEv (S := S) (2 * m)
      have hnext_lt : ∀ k_end : ℕ, k_end = b2 + 6 * (j / 6) + 6 →
          gCoordVLin S.g (cardVertP S k_end) + 3800 < (vBotEv S.g (2 * m) : ℝ) := by
        intro k_end hke
        by_cases hlt_end : k_end < b3
        · rw [hpk_fn k_end (by omega) hlt_end]; dsimp only
          have hmod0 : (k_end - b2) % 6 = 0 := by omega
          have hdiv : S.M - 1 - (k_end - b2) / 6 = m - 1 := by omega
          rw [hmod0, hdiv]; simp only; rw [gCoordVLin_gPt hg]
          have hstep := vBotEv_sub_vTopEv_ge hS (m - 1)
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1] at hstep; linarith
        · have heq_end : k_end = b3 := by unfold cardB3 at hb3_def; omega
          have hm1 : m = 1 := by unfold cardB3 at hb3_def; omega
          rw [heq_end, cardVertP_b3_v hS, hm1]
          linarith [vBotEv_sub_vTopEv_ge hS 0]
      interval_cases r
      · -- r = 0 → 1 (horiz), 1 → 2 (down)
        right
        rw [hpk_fn k (by omega) h3, hpk_fn (k + 1) (by omega) (by unfold cardB3 at hb3_def; omega),
            hpk_fn (k + 2) (by omega) (by unfold cardB3 at hb3_def; omega)]
        dsimp only
        rw [show (k - b2) % 6 = 0 by omega, show (k + 1 - b2) % 6 = 1 by omega,
            show (k + 2 - b2) % 6 = 2 by omega, show S.M - 1 - (k - b2) / 6 = m by omega,
            show S.M - 1 - (k + 1 - b2) / 6 = m by omega, show S.M - 1 - (k + 2 - b2) / 6 = m by omega]
        simp only
        have hu := uL_ev_lt_uL_od hS (show 2 * m + 1 = 2 * m + 1 ∨ 2 * m = (2 * m + 1) + 1 by left; rfl)
        refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                fun _ => by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith⟩
      · -- r = 1 → 2 (down)
        left
        rw [hpk_fn k (by omega) h3, hpk_fn (k + 1) (by omega) (by unfold cardB3 at hb3_def; omega)]
        dsimp only
        rw [show (k - b2) % 6 = 1 by omega, show (k + 1 - b2) % 6 = 2 by omega,
            show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
        simp only; rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
      · -- r = 2 → 3 (down)
        left
        rw [hpk_fn k (by omega) h3, hpk_fn (k + 1) (by omega) (by unfold cardB3 at hb3_def; omega)]
        dsimp only
        rw [show (k - b2) % 6 = 2 by omega, show (k + 1 - b2) % 6 = 3 by omega,
            show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
        simp only; rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
      · -- r = 3 → 4 (down)
        left
        rw [hpk_fn k (by omega) h3, hpk_fn (k + 1) (by omega) (by unfold cardB3 at hb3_def; omega)]
        dsimp only
        rw [show (k - b2) % 6 = 3 by omega, show (k + 1 - b2) % 6 = 4 by omega,
            show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
        simp only; rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
      · -- r = 4 → 5 (horiz), 5 → next (down)
        right
        rw [hpk_fn k (by omega) h3, hpk_fn (k + 1) (by omega) (by unfold cardB3 at hb3_def; omega)]
        dsimp only
        rw [show (k - b2) % 6 = 4 by omega, show (k + 1 - b2) % 6 = 5 by omega,
            show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
        simp only
        have hu := uL_ev_lt_uL_od hS (show 2 * m - 1 = 2 * m + 1 ∨ 2 * m = (2 * m - 1) + 1 by right; omega)
        refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                fun _ => by rw [gCoordVLin_gPt hg]; linarith [hnext_lt (k + 2) (by omega)]⟩
      · -- r = 5 → next (down)
        left
        rw [hpk_fn k (by omega) h3]; dsimp only
        rw [show (k - b2) % 6 = 5 by omega, show S.M - 1 - (k - b2) / 6 = m by omega]
        simp only; rw [gCoordVLin_gPt hg]
        linarith [hnext_lt (k + 1) (by omega)]
    · -- Block 4: `b3 ≤ k < b4 - 1`
      set j := k - b3 with hj_def
      have hj_lt : j < cardB4 S - 1 := by omega
      have hpk_b4 : ∀ k', b3 ≤ k' → k' < b4 →
          cardVertP S k' = c2p (
            let j' := k' - b3
            if h0 : j' = 0 then gPt S.g (uL_od S.g 1) (vTopEv S.g 0)
            else if h1 : j' = 1 then gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)
            else if h2 : j' = 2 then gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)
            else if hpl : j' < 3 + 5 * S.leftProbes.length then
              leftProbeVertQ S.g (S.leftProbes[(j' - 3) / 5]'(by omega)) ⟨(j' - 3) % 5, Nat.mod_lt _ (by omega)⟩
            else if j' = 3 + 5 * S.leftProbes.length then gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)
            else gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex :=
        fun k' ha hb => by unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]
      by_cases hj0 : j = 0
      · -- j = 0 → 1 (horiz), 1 → 2 (down)
        have hpk0 : cardVertP S k = c2p (gPt S.g (uL_od S.g 1) (vTopEv S.g 0)).toComplex := by
          rw [hpk_b4 k (by omega) (by omega)]; dsimp only; rw [dif_pos (by omega)]
        have hpk1 : cardVertP S (k + 1) = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)).toComplex := by
          rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
        have hpk2 : cardVertP S (k + 2) = c2p (gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
          rw [hpk_b4 (k + 2) (by omega) (by omega)]; dsimp only
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        right; rw [hpk0, hpk1, hpk2]
        have hu := uL_ev_lt_uL_od hS (show (1 : ℕ) = 0 + 1 ∨ 0 = 1 + 1 by left; rfl)
        refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                fun _ => by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith⟩
      · by_cases hj1 : j = 1
        · left
          have hpk1 : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)).toComplex := by
            rw [hpk_b4 k (by omega) (by omega)]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
          have hpk2 : cardVertP S (k + 1) = c2p (gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
            rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          rw [hpk1, hpk2, gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith
        · by_cases hj2 : j = 2
          · left
            have hpk2 : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
              rw [hpk_b4 k (by omega) (by omega)]; dsimp only
              rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            rw [hpk2, gCoordVLin_gPt hg]; push_cast
            rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            by_cases hpl : k + 1 - b3 < 3 + 5 * S.leftProbes.length
            · rw [dif_pos hpl]
              have hdiv0 : (k + 1 - b3 - 3) / 5 = 0 := by omega
              have hmod0 : (k + 1 - b3 - 3) % 5 = 0 := by omega
              have h0lt : 0 < S.leftProbes.length := by omega
              have hh := hS.leftProbes_mem (S.leftProbes[0]'h0lt) (List.getElem_mem _)
              have hhi : (S.leftProbes[0]'h0lt : ℝ) ≤ 4000 := by rcases hh with h' | h' <;> (rw [h']; norm_num)
              have hpb := leftProbe_gCoord_bounds hS hh
              have heq0 : leftProbeVertQ S.g (S.leftProbes[(k + 1 - b3 - 3) / 5]'(by omega))
                  ⟨(k + 1 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ =
                  leftProbeVertQ S.g (S.leftProbes[0]'h0lt) ⟨0, by omega⟩ := by
                simp only [hdiv0]; congr 1; exact Fin.ext hmod0
              rw [heq0]; simp only [leftProbeVertQ, gCoordVLin_gPt hg]; push_cast; linarith [hpb.2.2.2]
            · rw [dif_neg hpl, if_pos (by omega), gCoordVLin_gPt hg]; push_cast; linarith
          · by_cases hpl : j < 3 + 5 * S.leftProbes.length
            · set p := (j - 3) / 5 with hp_def
              set r := (j - 3) % 5 with hr_def
              have hp_lt : p < S.leftProbes.length := by omega
              have hr_lt : r < 5 := Nat.mod_lt _ (by omega)
              set h := S.leftProbes[p]'hp_lt
              have hh := hS.leftProbes_mem h (List.getElem_mem _)
              have hlo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with h' | h' <;> (rw [h']; norm_num)
              have hhi : (h : ℝ) ≤ 4000 := by rcases hh with h' | h' <;> (rw [h']; norm_num)
              obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := leftProbe_gCoord_bounds hS hh
              have hpl_step : ∀ d : ℕ, (hd : r + d < 5) →
                  cardVertP S (k + d) = c2p (leftProbeVertQ S.g h ⟨r + d, hd⟩).toComplex := by
                intro d hd
                have hdm := Nat.div_add_mod (j - 3) 5
                have hjd : j - 3 + d = 5 * p + (r + d) := by rw [hp_def, hr_def]; omega
                have h5p : 5 * p + (r + d) < 5 * S.leftProbes.length := by omega
                have hlt_d : k + d < b4 := by unfold cardB4 at hb4_def; omega
                have hpld : k + d - b3 < 3 + 5 * S.leftProbes.length := by omega
                rw [hpk_b4 (k + d) (by omega) hlt_d]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hpld]
                have hdiv : (k + d - b3 - 3) / 5 = p := by omega
                have hmod : (k + d - b3 - 3) % 5 = r + d := by omega
                congr 2; simp only [h, hdiv]; congr 1; exact Fin.ext hmod
              have hpk := hpl_step 0 (by omega)
              simp only [Nat.add_zero] at hpk
              interval_cases r
              · -- sub 0 → 1 (horiz), 1 → 2 (down)
                have hpk1 := hpl_step 1 (by omega)
                have hpk2 := hpl_step 2 (by omega)
                right; rw [hpk, hpk1, hpk2]; simp only [leftProbeVertQ]
                refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                        hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                        fun _ => by rw [gCoordVLin_c2p, gCoordVLin_gPt hg]; push_cast; linarith⟩
              · -- sub 1 → 2 (down)
                have hpk1 := hpl_step 1 (by omega)
                left; rw [hpk, hpk1]; simp only [leftProbeVertQ]
                rw [gCoordVLin_c2p, gCoordVLin_gPt hg]; push_cast; linarith
              · -- sub 2 → 3 (down)
                have hpk1 := hpl_step 1 (by omega)
                left; rw [hpk, hpk1]; simp only [leftProbeVertQ]
                rw [gCoordVLin_gPt hg, gCoordVLin_c2p]; push_cast; linarith
              · -- sub 3 → 4 (horiz), 4 → next (down)
                have hpk1 := hpl_step 1 (by omega)
                right; rw [hpk, hpk1]; simp only [leftProbeVertQ]
                refine ⟨by rw [gCoordVLin_gPt hg, gCoordVLin_gPt hg],
                        hne_u _ _ (by rw [gCoordULin_gPt hg, gCoordULin_gPt hg]; push_cast; linarith),
                        fun _ => ?_⟩
                rw [gCoordVLin_gPt hg]; push_cast
                rw [hpk_b4 (k + 2) (by omega) (by unfold cardB4 at hb4_def; omega)]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                by_cases hpl2 : k + 2 - b3 < 3 + 5 * S.leftProbes.length
                · rw [dif_pos hpl2]
                  have hdiv : (k + 2 - b3 - 3) / 5 = p + 1 := by omega
                  have hmod : (k + 2 - b3 - 3) % 5 = 0 := by omega
                  have hp1_lt : p + 1 < S.leftProbes.length := by omega
                  set h2 := S.leftProbes[p + 1]'hp1_lt
                  have hh2 := hS.leftProbes_mem h2 (List.getElem_mem _)
                  have hpb2 := leftProbe_gCoord_bounds hS hh2
                  have hsep : (h2 : ℝ) + 500 ≤ (h : ℝ) := by
                    have hpw := List.pairwise_iff_getElem.mp hS.leftProbes_sorted p (p + 1) hp_lt hp1_lt (by omega)
                    exact_mod_cast hpw
                  have heq2 : leftProbeVertQ S.g (S.leftProbes[(k + 2 - b3 - 3) / 5]'(by omega))
                      ⟨(k + 2 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ =
                      leftProbeVertQ S.g h2 ⟨0, by omega⟩ := by
                    simp only [h2, hdiv]; congr 1; exact Fin.ext hmod
                  rw [heq2]; simp only [leftProbeVertQ, gCoordVLin_gPt hg]; push_cast; linarith [hpb2.2.2.2]
                · rw [dif_neg hpl2, if_pos (by omega), gCoordVLin_gPt hg]; push_cast; linarith
              · -- sub 4 → next (down)
                left; rw [hpk]; simp only [leftProbeVertQ]
                rw [gCoordVLin_gPt hg]; push_cast
                rw [hpk_b4 (k + 1) (by omega) (by unfold cardB4 at hb4_def; omega)]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                by_cases hpl1 : k + 1 - b3 < 3 + 5 * S.leftProbes.length
                · rw [dif_pos hpl1]
                  have hdiv : (k + 1 - b3 - 3) / 5 = p + 1 := by omega
                  have hmod : (k + 1 - b3 - 3) % 5 = 0 := by omega
                  have hp1_lt : p + 1 < S.leftProbes.length := by omega
                  set h2 := S.leftProbes[p + 1]'hp1_lt
                  have hh2 := hS.leftProbes_mem h2 (List.getElem_mem _)
                  have hpb2 := leftProbe_gCoord_bounds hS hh2
                  have hsep : (h2 : ℝ) + 500 ≤ (h : ℝ) := by
                    have hpw := List.pairwise_iff_getElem.mp hS.leftProbes_sorted p (p + 1) hp_lt hp1_lt (by omega)
                    exact_mod_cast hpw
                  have heq1 : leftProbeVertQ S.g (S.leftProbes[(k + 1 - b3 - 3) / 5]'(by omega))
                      ⟨(k + 1 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ =
                      leftProbeVertQ S.g h2 ⟨0, by omega⟩ := by
                    simp only [h2, hdiv]; congr 1; exact Fin.ext hmod
                  rw [heq1]; simp only [leftProbeVertQ, gCoordVLin_gPt hg]; push_cast; linarith [hpb2.2.2.2]
                · rw [dif_neg hpl1, if_pos (by omega), gCoordVLin_gPt hg]; push_cast; linarith
            · -- `j = 3 + 5 * lp → 4 + 5 * lp` (strictly down by 2/1000)
              left
              have hj3 : j = 3 + 5 * S.leftProbes.length := by unfold cardB4 at hj_lt; omega
              have hpk : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex := by
                rw [hpk_b4 k (by omega) (by omega)]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
              have hpk1 : cardVertP S (k + 1) = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex := by
                rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
              rw [hpk, hpk1, gCoordVLin_gPt hg, gCoordVLin_gPt hg]; push_cast; linarith

/-- Vertex injectivity and non-adjacent edge disjointness along the Left Chain `b2 - 1 .. b4 - 1`. -/
private lemma cardVert_leftChain_disjoint {S : CardSpec} (hS : ValidCardSpec S) :
    let b2 := cardB0 S + cardB1 S + cardB2 S
    let b4 := b2 + cardB3 S + cardB4 S
    (∀ i j, b2 - 1 ≤ i → i < j → j ≤ b4 - 1 → cardVertP S i ≠ cardVertP S j) ∧
    (∀ i j, b2 - 1 ≤ i → i + 1 < j → j < b4 - 1 →
      Disjoint (segment ℝ (cardVertP S i) (cardVertP S (i + 1)))
               (segment ℝ (cardVertP S j) (cardVertP S (j + 1)))) := by
  dsimp only
  set b2 := cardB0 S + cardB1 S + cardB2 S with hb2_def
  set b4 := b2 + cardB3 S + cardB4 S with hb4_def
  have hb2_ge : 4 ≤ cardB2 S := by unfold cardB2; omega
  have hb4_ge : 5 ≤ cardB4 S := by unfold cardB4; omega
  have hs := cardVert_leftChain_step hS
  set L := cardB3 S + cardB4 S with hL_def
  let p : ℕ → Plane := fun t => cardVertP S (b2 - 1 + t)
  let f : Plane →ₗ[ℝ] ℝ := -gCoordVLin S.g
  have hmono : ∀ t, t < L → f (p t) ≤ f (p (t + 1)) := fun t ht => by
    simp only [f, p, LinearMap.neg_apply, neg_le_neg_iff]
    have hst := hs (b2 - 1 + t) (by omega) (by omega)
    rw [show b2 - 1 + (t + 1) = b2 - 1 + t + 1 by omega]
    rcases hst with h | ⟨h, _, _⟩ <;> linarith
  have hmc := monotone_chain_disjoint p f hmono
    (fun t ht => by
      simp only [f, p, LinearMap.neg_apply, neg_lt_neg_iff]
      have hst := hs (b2 - 1 + t) (by omega) (by omega)
      rw [show b2 - 1 + (t + 2) = b2 - 1 + t + 2 by omega]
      rcases hst with h | ⟨h1, _, h2⟩
      · have hm1 := hmono (t + 1) ht
        simp only [f, p, LinearMap.neg_apply, neg_le_neg_iff] at hm1
        rw [show b2 - 1 + (t + 1) = b2 - 1 + t + 1 by omega,
            show b2 - 1 + (t + 1 + 1) = b2 - 1 + t + 2 by omega] at hm1
        linarith
      · rw [← h1]; exact h2 (by omega))
    (fun t ht heq => by
      simp only [f, p, LinearMap.neg_apply, neg_inj] at heq
      have hst := hs (b2 - 1 + t) (by omega) (by omega)
      dsimp only [p]
      rw [show b2 - 1 + (t + 1) = b2 - 1 + t + 1 by omega] at heq ⊢
      rcases hst with h | ⟨_, hne, _⟩
      · linarith
      · exact hne)
  refine ⟨fun i j hi hij hj => ?_, fun i j hi hij hj => ?_⟩
  · have h := hmc.1 (i - (b2 - 1)) (j - (b2 - 1)) (by omega) (by omega)
    simp only [p, show b2 - 1 + (i - (b2 - 1)) = i by omega,
               show b2 - 1 + (j - (b2 - 1)) = j by omega] at h
    exact h
  · have h := hmc.2 (i - (b2 - 1)) (j - (b2 - 1)) (by omega) (by omega)
    simp only [p, show b2 - 1 + (i - (b2 - 1)) = i by omega,
               show b2 - 1 + (i - (b2 - 1) + 1) = i + 1 by omega,
               show b2 - 1 + (j - (b2 - 1)) = j by omega,
               show b2 - 1 + (j - (b2 - 1) + 1) = j + 1 by omega] at h
    exact h

lemma outPortEdgeBoxZ_u_range :
    ∀ a : Fin 15, -29980 ≤ (outPortEdgeBoxZ a).1 ∧ (outPortEdgeBoxZ a).2.1 ≤ -2180 := by decide

private lemma outPortEdgeBoxZ_mid_v :
    ∀ a : Fin 15, 1 ≤ a.1 → a.1 ≤ 13 → -8020 ≤ (outPortEdgeBoxZ a).2.2.1 := by decide

lemma inPortEdgeBoxZ_u_range :
    ∀ a : Fin 15, -8820 ≤ (inPortEdgeBoxZ a).1 ∧ (inPortEdgeBoxZ a).2.1 ≤ 29980 := by decide

private lemma inPortEdgeBoxZ_mid_v :
    ∀ a : Fin 15, 1 ≤ a.1 → a.1 ≤ 13 → (inPortEdgeBoxZ a).2.2.2 ≤ 9020 := by decide

private lemma validCardSpec_outPort_u_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.outPorts) :
    -2201.01 ≤ (gCoordU S.g pt.apex : ℝ) - (slabU S.g (2 * S.M - 1) : ℝ) ∧
    (gCoordU S.g pt.apex : ℝ) - (slabU S.g (2 * S.M - 1) : ℝ) ≤ -1798.99 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  obtain ⟨⟨hax_lo, hax_hi⟩, hay, _⟩ := hS.outPorts_props pt hpt
  have hM1 := hS.M_ge
  have hM2 : ((2 * S.M - 1 : ℕ) : ℝ) = 2 * (S.M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * S.M)]; push_cast; ring
  have hdiff : (gCoordU S.g pt.apex : ℝ) - (slabU S.g (2 * S.M - 1) : ℝ) =
      (S.g.re : ℝ) * (pt.apex.re : ℝ) + (S.g.im : ℝ) * ((pt.apex.im : ℝ) - 8000 * (S.M : ℝ) + 2000) := by
    rw [slabU_eq, hM2]; unfold gCoordU VPort.qdot; push_cast; ring
  rw [hdiff]
  have hlo : (-2201 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hax_lo
  have hhi : (pt.apex.re : ℝ) ≤ -1799 := by exact_mod_cast hax_hi
  have hay' := abs_le.mp hay
  have him' := abs_le.mp him_le
  constructor <;> nlinarith

private lemma validCardSpec_outPorts_sep {S : CardSpec} (hS : ValidCardSpec S)
    {a b : ℕ} (ha : a < S.outPorts.length) (hb : b < S.outPorts.length) (hab : a < b) :
    (gCoordU S.g (S.outPorts[b]'hb).apex : ℝ) + 198.9 ≤ (gCoordU S.g (S.outPorts[a]'ha).apex : ℝ) := by
  have ⟨hre_lo, _, him_le⟩ := validCardSpec_g_bounds hS
  have hpw := List.pairwise_iff_getElem.mp hS.outPorts_sorted a b ha hb hab
  have hre_sep : ((S.outPorts[b]'hb).apex.re : ℝ) + 199 ≤ ((S.outPorts[a]'ha).apex.re : ℝ) := by exact_mod_cast hpw
  have haya := (hS.outPorts_props _ (List.getElem_mem ha)).2.1
  have hayb := (hS.outPorts_props _ (List.getElem_mem hb)).2.1
  have hdiff : (gCoordU S.g (S.outPorts[a]'ha).apex : ℝ) - (gCoordU S.g (S.outPorts[b]'hb).apex : ℝ) =
      (S.g.re : ℝ) * (((S.outPorts[a]'ha).apex.re : ℝ) - ((S.outPorts[b]'hb).apex.re : ℝ)) +
      (S.g.im : ℝ) * ((((S.outPorts[a]'ha).apex.im : ℝ) - 8000 * (S.M : ℝ)) -
                      (((S.outPorts[b]'hb).apex.im : ℝ) - 8000 * (S.M : ℝ))) := by
    unfold gCoordU VPort.qdot; push_cast; ring
  have haya' := abs_le.mp haya; have hayb' := abs_le.mp hayb; have him' := abs_le.mp him_le
  nlinarith

private lemma validCardSpec_inPort_u_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.inPorts) :
    -2200.01 ≤ (gCoordU S.g pt.apex : ℝ) - (slabU S.g 0 : ℝ) ∧
    (gCoordU S.g pt.apex : ℝ) - (slabU S.g 0 : ℝ) ≤ -1799.99 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  obtain ⟨⟨hax_lo, hax_hi⟩, hay, _⟩ := hS.inPorts_props pt hpt
  have hdiff : (gCoordU S.g pt.apex : ℝ) - (slabU S.g 0 : ℝ) =
      (S.g.re : ℝ) * (pt.apex.re : ℝ) - (S.g.im : ℝ) * 2000 := by
    rw [slabU_eq]; unfold gCoordU VPort.qdot; rw [hay]; push_cast; ring
  rw [hdiff]
  have hlo : (-2200 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hax_lo
  have hhi : (pt.apex.re : ℝ) ≤ -1800 := by exact_mod_cast hax_hi
  have him' := abs_le.mp him_le
  constructor <;> nlinarith

private lemma validCardSpec_inPorts_sep {S : CardSpec} (hS : ValidCardSpec S)
    {a b : ℕ} (ha : a < S.inPorts.length) (hb : b < S.inPorts.length) (hab : a < b) :
    (gCoordU S.g (S.inPorts[a]'ha).apex : ℝ) + 198.9 ≤ (gCoordU S.g (S.inPorts[b]'hb).apex : ℝ) := by
  have ⟨hre_lo, _, _⟩ := validCardSpec_g_bounds hS
  have hpw := List.pairwise_iff_getElem.mp hS.inPorts_sorted a b ha hb hab
  have hre_sep : ((S.inPorts[a]'ha).apex.re : ℝ) + 199 ≤ ((S.inPorts[b]'hb).apex.re : ℝ) := by exact_mod_cast hpw
  have haya := (hS.inPorts_props _ (List.getElem_mem ha)).2.1
  have hayb := (hS.inPorts_props _ (List.getElem_mem hb)).2.1
  have hdiff : (gCoordU S.g (S.inPorts[b]'hb).apex : ℝ) - (gCoordU S.g (S.inPorts[a]'ha).apex : ℝ) =
      (S.g.re : ℝ) * (((S.inPorts[b]'hb).apex.re : ℝ) - ((S.inPorts[a]'ha).apex.re : ℝ)) := by
    unfold gCoordU VPort.qdot; rw [haya, hayb]; push_cast; ring
  nlinarith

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

/-- Helper: disjointness of two segments separated by a linear functional. -/
private lemma disjoint_segment_of_lin_sep (f : Plane →ₗ[ℝ] ℝ) {a1 b1 a2 b2 : Plane}
    (h : max (f a1) (f b1) < min (f a2) (f b2)) :
    Disjoint (segment ℝ a1 b1) (segment ℝ a2 b2) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := (seg_lin_bounds f hx1).2
  have h2 := (seg_lin_bounds f hx2).1
  linarith

/-- Generic constructor for `Schoenflies.ClosedPolygon m` (`1 ≤ m`) when vertex injectivity
follows automatically from non-collinearity at every corner and pairwise non-adjacent edge disjointness. -/
private lemma inj_of_corner_disjoint {m : ℕ} (v : ZMod (m + 3) → Plane)
    (hcorner : ∀ i : ZMod (m + 3), Plane.det (v (i - 1) - v i) (v (i + 1) - v i) ≠ 0)
    (hdisj : ∀ {i j : ZMod (m + 3)}, i.val < j.val → j ≠ i + 1 → i ≠ j + 1 →
      Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  by_cases h1 : j = i + 1
  · subst h1
    have hc := hcorner i
    rw [hij, sub_self] at hc
    exact hc (by unfold Plane.det; simp)
  · by_cases h2 : i = j + 1
    · subst h2
      have hc := hcorner j
      rw [← hij, sub_self] at hc
      exact hc (by unfold Plane.det; simp)
    · have hval_ne : i.val ≠ j.val := fun h => hne ((ZMod.val_injective (m + 3)) h)
      have hd : Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1))) := by
        rcases Nat.lt_or_gt_of_ne hval_ne with h | h
        · exact hdisj h h1 h2
        · exact (hdisj h h2 h1).symm
      exact Set.disjoint_left.mp hd (left_mem_segment ℝ _ _) (hij ▸ left_mem_segment ℝ _ _)

/-- Helper: `v`-coordinate lower bound on every vertex of an output V-port module. -/
private lemma outPortVertQ_v_ge {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.outPorts) (sub : Fin 16) :
    (vTopLast S : ℝ) ≤ gCoordVLin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) ∧
    (gCoordU S.g pt.apex : ℝ) - 29.98 ≤ gCoordULin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) ∧
    gCoordULin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) ≤ (gCoordU S.g pt.apex : ℝ) - 2.18 := by
  have hms := outPort_module_simple (hS.outPorts_props pt hpt).2.2 (validCardSpec_outPort_hvTop hS hpt)
  have hhv := validCardSpec_outPort_hvTop hS hpt
  by_cases h15 : sub.1 < 15
  · have hbox := hms.1 ⟨sub.1, h15⟩ _ (left_mem_segment ℝ _ _)
    have hur := outPortEdgeBoxZ_u_range ⟨sub.1, h15⟩
    have hlo_u : (-29980 : ℝ) ≤ ((outPortEdgeBoxZ ⟨sub.1, h15⟩).1 : ℝ) := by exact_mod_cast hur.1
    have hhi_u : ((outPortEdgeBoxZ ⟨sub.1, h15⟩).2.1 : ℝ) ≤ -2180 := by exact_mod_cast hur.2
    have hbox_v : ∀ a : Fin 15, a.1 = 0 ∨ a.1 = 14 ∨ -8020 ≤ (outPortEdgeBoxZ a).2.2.1 := by decide
    have hv_lo : (vTopLast S : ℝ) ≤ gCoordVLin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) := by
      rcases hbox_v ⟨sub.1, h15⟩ with h0 | h14 | hmid
      · have hsub0 : sub = ⟨0, by omega⟩ := Fin.ext (by dsimp at h0 ⊢; exact h0)
        rw [hsub0]; simp only [outPortVertQ, gCoordVLin_gPt hS.g_unit]; exact le_rfl
      · have hsub14 : sub = ⟨14, by omega⟩ := Fin.ext (by dsimp at h14 ⊢; exact h14)
        rw [hsub14]; simp only [outPortVertQ, gCoordVLin_gPt hS.g_unit]; push_cast; linarith [hhv.2]
      · have hm : (-8020 : ℝ) ≤ ((outPortEdgeBoxZ ⟨sub.1, h15⟩).2.2.1 : ℝ) := by exact_mod_cast hmid
        linarith [hbox.2.2.1, hhv.2]
    exact ⟨hv_lo, by linarith [hbox.1], by linarith [hbox.2.1]⟩
  · have hsub15 : sub = ⟨15, by omega⟩ := Fin.ext (by have := sub.2; dsimp; omega)
    rw [hsub15]; simp only [outPortVertQ, gCoordVLin_gPt hS.g_unit, gCoordULin_gPt hS.g_unit]
    push_cast; refine ⟨le_rfl, by linarith, by linarith⟩

/-- Helper: `v`-coordinate upper bound and `u`-range on every vertex of an input V-port module. -/
private lemma inPortVertQ_v_le {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.inPorts) (sub : Fin 16) :
    gCoordVLin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) ≤ (vBot0 S.g : ℝ) ∧
    (gCoordU S.g pt.apex : ℝ) - 8.82 ≤ gCoordULin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) ∧
    gCoordULin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) ≤ (gCoordU S.g pt.apex : ℝ) + 29.98 := by
  have hms := inPort_module_simple (hS.inPorts_props pt hpt).2.2 (validCardSpec_inPort_hvBot hS hpt)
  have hhv := validCardSpec_inPort_hvBot hS hpt
  by_cases h15 : sub.1 < 15
  · have hbox := hms.1 ⟨sub.1, h15⟩ _ (left_mem_segment ℝ _ _)
    have hur := inPortEdgeBoxZ_u_range ⟨sub.1, h15⟩
    have hlo_u : (-8820 : ℝ) ≤ ((inPortEdgeBoxZ ⟨sub.1, h15⟩).1 : ℝ) := by exact_mod_cast hur.1
    have hhi_u : ((inPortEdgeBoxZ ⟨sub.1, h15⟩).2.1 : ℝ) ≤ 29980 := by exact_mod_cast hur.2
    have hbox_v : ∀ a : Fin 15, a.1 = 0 ∨ a.1 = 14 ∨ (inPortEdgeBoxZ a).2.2.2 ≤ 9020 := by decide
    have hv_hi : gCoordVLin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) ≤ (vBot0 S.g : ℝ) := by
      rcases hbox_v ⟨sub.1, h15⟩ with h0 | h14 | hmid
      · have hsub0 : sub = ⟨0, by omega⟩ := Fin.ext (by dsimp at h0 ⊢; exact h0)
        rw [hsub0]; simp only [inPortVertQ, gCoordVLin_gPt hS.g_unit]; exact le_rfl
      · have hsub14 : sub = ⟨14, by omega⟩ := Fin.ext (by dsimp at h14 ⊢; exact h14)
        rw [hsub14]; simp only [inPortVertQ, gCoordVLin_gPt hS.g_unit]; push_cast; linarith [hhv.1]
      · have hm : ((inPortEdgeBoxZ ⟨sub.1, h15⟩).2.2.2 : ℝ) ≤ 9020 := by exact_mod_cast hmid
        linarith [hbox.2.2.2, hhv.1]
    exact ⟨hv_hi, by linarith [hbox.1], by linarith [hbox.2.1]⟩
  · have hsub15 : sub = ⟨15, by omega⟩ := Fin.ext (by have := sub.2; dsimp; omega)
    rw [hsub15]; simp only [inPortVertQ, gCoordVLin_gPt hS.g_unit, gCoordULin_gPt hS.g_unit]
    push_cast; refine ⟨le_rfl, by linarith, by linarith⟩

/-- `v`-coordinate lower bounds along the Top Chain `b1 ≤ k ≤ b2 - 1`. -/
lemma cardVert_topChain_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {k : ℕ} (hk0 : cardB0 S + cardB1 S ≤ k) (hk1 : k < cardB0 S + cardB1 S + cardB2 S) :
    (vTopLast S : ℝ) - 2 / 1000 ≤ gCoordVLin S.g (cardVertP S k) ∧
    (cardB0 S + cardB1 S < k → k < cardB0 S + cardB1 S + cardB2 S - 1 →
      (vTopLast S : ℝ) ≤ gCoordVLin S.g (cardVertP S k)) := by
  have hg := hS.g_unit
  unfold cardVertP; rw [cardVertQ_b2 hk0 hk1]; dsimp only
  set j := k - (cardB0 S + cardB1 S) with hj_def
  by_cases hj0 : j = 0
  · rw [dif_pos hj0, gCoordVLin_gPt hg]; push_cast; exact ⟨le_rfl, fun h => by omega⟩
  rw [dif_neg hj0]
  by_cases hj1 : j = 1
  · rw [dif_pos hj1, gCoordVLin_gPt hg]; exact ⟨by linarith, fun _ _ => le_rfl⟩
  rw [dif_neg hj1]
  by_cases hpo : j < 2 + 16 * S.outPorts.length
  · rw [dif_pos hpo]
    have hv := (outPortVertQ_v_ge hS (List.getElem_mem (show (j - 2) / 16 < S.outPorts.length by omega))
      ⟨(j - 2) % 16, Nat.mod_lt _ (by omega)⟩).1
    exact ⟨by linarith, fun _ _ => hv⟩
  rw [dif_neg hpo]
  by_cases hj2 : j = 2 + 16 * S.outPorts.length
  · rw [if_pos hj2, gCoordVLin_gPt hg]; exact ⟨by linarith, fun _ _ => le_rfl⟩
  rw [if_neg hj2, gCoordVLin_gPt hg]; push_cast
  exact ⟨le_rfl, fun _ h => by unfold cardB2 at h hk1; omega⟩

/-- `v`-coordinate upper bounds and `u`-range along the Bottom Chain `b4 - 1 ≤ k < N` or `k = 0`. -/
lemma cardVert_botChain_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {k : ℕ} (hk : k = 0 ∨ (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S - 1 ≤ k ∧ k < cardVertCount S)) :
    gCoordVLin S.g (cardVertP S k) ≤ (vBot0 S.g : ℝ) ∧
    (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S ≤ k → k < cardVertCount S →
      (uL_ev S.g 0 : ℝ) + 700 < gCoordULin S.g (cardVertP S k) ∧
      gCoordULin S.g (cardVertP S k) < (uR_ev S.g 0 : ℝ) - 4700) := by
  have hg := hS.g_unit
  rcases hk with rfl | ⟨hk0, hk1⟩
  · unfold cardVertP; rw [cardVertQ_b0 (by unfold cardB0; omega), dif_pos rfl, gCoordVLin_gPt hg]
    exact ⟨le_rfl, fun h => by unfold cardB0 at h; omega⟩
  · by_cases hpre : k = cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S - 1
    · have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
      unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
      rw [dif_neg (by unfold cardB4 at hpre; omega), dif_neg (by unfold cardB4 at hpre; omega),
          dif_neg (by unfold cardB4 at hpre; omega), dif_neg (by unfold cardB4 at hpre; omega),
          if_neg (by unfold cardB4 at hpre; omega), gCoordVLin_gPt hg]
      exact ⟨le_rfl, fun h => by omega⟩
    · unfold cardVertP; rw [cardVertQ_b5 (by omega) hk1]; dsimp only
      set pt := S.inPorts[(k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) / 16]'(by
        unfold cardVertCount cardB5 at hk1; omega)
      have hpt : pt ∈ S.inPorts := List.getElem_mem _
      have hv := inPortVertQ_v_le hS hpt
        ⟨(k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16, Nat.mod_lt _ (by omega)⟩
      have hub := validCardSpec_inPort_u_bounds hS hpt
      have huL : (uL_ev S.g 0 : ℝ) = (slabU S.g 0 : ℝ) - 300198 / 100 := by unfold uL_ev; push_cast; rfl
      have huR : (uR_ev S.g 0 : ℝ) = (slabU S.g 0 : ℝ) + 300198 / 100 := by unfold uR_ev; push_cast; rfl
      exact ⟨hv.1, fun _ _ => ⟨by linarith, by linarith⟩⟩

set_option maxHeartbeats 600000 in
/-- Non-adjacent edge disjointness within the Top Chain `b1 .. b2 - 2`. -/
private lemma cardVert_topChain_disjoint {S : CardSpec} (hS : ValidCardSpec S) :
    let b1 := cardB0 S + cardB1 S
    ∀ j1 j2 : ℕ, j1 + 1 < j2 → j2 < cardB2 S - 1 →
      Disjoint (segment ℝ (cardVertP S (b1 + j1)) (cardVertP S (b1 + j1 + 1)))
               (segment ℝ (cardVertP S (b1 + j2)) (cardVertP S (b1 + j2 + 1))) := by
  dsimp only
  set b1 := cardB0 S + cardB1 S with hb1_def
  have hg := hS.g_unit
  have hlen_le := hS.outPorts_len
  have huR_eq : (uR_od S.g (2 * S.M - 1) : ℝ) = (slabU S.g (2 * S.M - 1) : ℝ) + 300098 / 100 := by
    unfold uR_od; push_cast; rfl
  have huL_eq : (uL_od S.g (2 * S.M - 1) : ℝ) = (slabU S.g (2 * S.M - 1) : ℝ) - 300098 / 100 := by
    unfold uL_od; push_cast; rfl
  have hpt_u : ∀ (q : ℕ) (hq : q < S.outPorts.length),
      -2201.01 ≤ (gCoordU S.g (S.outPorts[q]'hq).apex : ℝ) - (slabU S.g (2 * S.M - 1) : ℝ) ∧
      (gCoordU S.g (S.outPorts[q]'hq).apex : ℝ) - (slabU S.g (2 * S.M - 1) : ℝ) ≤ -1798.99 :=
    fun q hq => validCardSpec_outPort_u_bounds hS (List.getElem_mem hq)
  -- Vertex evaluation on Block 2 (`0 ≤ j < cardB2 S`):
  have hvp0 : cardVertP S (b1 + 0) = c2p (gPt S.g (uR_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only; rw [dif_pos (by omega)]
  have hvp1 : cardVertP S (b1 + 1) = c2p (gPt S.g (uR_od S.g (2 * S.M - 1) - 2 / 1000) (vTopLast S)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_pos (by omega)]
  have hvp_port : ∀ (q : ℕ) (hq : q < S.outPorts.length) (a : ℕ) (ha : a < 16),
      cardVertP S (b1 + (2 + 16 * q + a)) =
        c2p (outPortVertQ S.g (vTopLast S) (S.outPorts[q]'hq) ⟨a, ha⟩).toComplex := by
    intro q hq a ha
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hdiv : (b1 + (2 + 16 * q + a) - (cardB0 S + cardB1 S) - 2) / 16 = q := by omega
    have hmod : (b1 + (2 + 16 * q + a) - (cardB0 S + cardB1 S) - 2) % 16 = a := by omega
    congr 2; simp only [hdiv]; congr 1; exact Fin.ext hmod
  have hvp_end1 : cardVertP S (b1 + (2 + 16 * S.outPorts.length)) =
      c2p (gPt S.g (uL_od S.g (2 * S.M - 1) + 2 / 1000) (vTopLast S)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
  have hvp_end2 : cardVertP S (b1 + (3 + 16 * S.outPorts.length)) =
      c2p (gPt S.g (uL_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  -- Helper: `u`-upper bound for any edge `j ≥ 2`:
  have hedge_u_hi_ge2 : ∀ j, 2 ≤ j → j < cardB2 S - 1 → ∀ x ∈ segment ℝ (cardVertP S (b1 + j)) (cardVertP S (b1 + j + 1)),
      gCoordULin S.g x ≤ (slabU S.g (2 * S.M - 1) : ℝ) - 1800 := by
    intro j hj2 hjlt x hx
    have hpt_u_end : ∀ k, 2 ≤ k → k < cardB2 S → gCoordULin S.g (cardVertP S (b1 + k)) ≤ (slabU S.g (2 * S.M - 1) : ℝ) - 1800 := by
      intro k hk2 hklt
      by_cases hpo : k < 2 + 16 * S.outPorts.length
      · have hq : (k - 2) / 16 < S.outPorts.length := by omega
        have ha : (k - 2) % 16 < 16 := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (k - 2) 16
        have hkeq : b1 + k = b1 + (2 + 16 * ((k - 2) / 16) + (k - 2) % 16) := by omega
        rw [hkeq, hvp_port _ hq _ ha]
        have h1 := (outPortVertQ_v_ge hS (List.getElem_mem hq) ⟨(k - 2) % 16, ha⟩).2.2
        have h2 := (hpt_u _ hq).2; linarith
      · by_cases he1 : k = 2 + 16 * S.outPorts.length
        · rw [he1, hvp_end1, gCoordULin_gPt hg]; push_cast; linarith
        · have he2 : k = 3 + 16 * S.outPorts.length := by unfold cardB2 at hklt; omega
          rw [he2, hvp_end2, gCoordULin_gPt hg]; linarith
    have h1 := (seg_lin_bounds (gCoordULin S.g) hx).2
    have ha := hpt_u_end j hj2 (by omega)
    have hb := hpt_u_end (j + 1) (by omega) (by omega)
    rw [show b1 + j + 1 = b1 + (j + 1) by omega] at h1
    linarith [max_le ha hb]
  -- Helper: `u`-lower bound for any edge `j ≤ 16 * len`:
  have hedge_u_lo_le : ∀ j, j ≤ 16 * S.outPorts.length → j < cardB2 S - 1 →
      ∀ x ∈ segment ℝ (cardVertP S (b1 + j)) (cardVertP S (b1 + j + 1)),
      (slabU S.g (2 * S.M - 1) : ℝ) - 2232 ≤ gCoordULin S.g x := by
    intro j hjle hjlt x hx
    have hpt_u_lo : ∀ k, k < 2 + 16 * S.outPorts.length →
        (slabU S.g (2 * S.M - 1) : ℝ) - 2232 ≤ gCoordULin S.g (cardVertP S (b1 + k)) := by
      intro k hklt
      by_cases hk0 : k = 0
      · rw [hk0, hvp0, gCoordULin_gPt hg]; linarith
      · by_cases hk1 : k = 1
        · rw [hk1, hvp1, gCoordULin_gPt hg]; push_cast; linarith
        · have hq : (k - 2) / 16 < S.outPorts.length := by omega
          have ha : (k - 2) % 16 < 16 := Nat.mod_lt _ (by omega)
          have hdm := Nat.div_add_mod (k - 2) 16
          have hkeq : b1 + k = b1 + (2 + 16 * ((k - 2) / 16) + (k - 2) % 16) := by omega
          rw [hkeq, hvp_port _ hq _ ha]
          have h1 := (outPortVertQ_v_ge hS (List.getElem_mem hq) ⟨(k - 2) % 16, ha⟩).2.1
          have h2 := (hpt_u _ hq).1; linarith
    have h1 := (seg_lin_bounds (gCoordULin S.g) hx).1
    have ha := hpt_u_lo j (by omega)
    have hb := hpt_u_lo (j + 1) (by omega)
    rw [show b1 + j + 1 = b1 + (j + 1) by omega] at h1
    linarith [le_min ha hb]
  -- Helper: port edge `(q, a)` (`a < 15`) properties:
  have hport_edge : ∀ (q : ℕ) (hq : q < S.outPorts.length) (a : ℕ) (ha : a < 15),
      let pt := S.outPorts[q]'hq
      (∀ x ∈ segment ℝ (cardVertP S (b1 + (2 + 16 * q + a))) (cardVertP S (b1 + (2 + 16 * q + a) + 1)),
        (gCoordU S.g pt.apex : ℝ) - 29.98 ≤ gCoordULin S.g x ∧
        gCoordULin S.g x ≤ (gCoordU S.g pt.apex : ℝ) - 2.18 ∧
        (a = 0 → gCoordULin S.g x = (gCoordU S.g pt.apex : ℝ) - 1202 / 100) ∧
        (a = 14 → gCoordULin S.g x = (gCoordU S.g pt.apex : ℝ) - 2998 / 100) ∧
        (1 ≤ a → a ≤ 13 → (vTopLast S : ℝ) + 10 ≤ gCoordVLin S.g x)) := by
    intro q hq a ha pt x hx
    have hpt : pt ∈ S.outPorts := List.getElem_mem hq
    have hms := outPort_module_simple (hS.outPorts_props pt hpt).2.2 (validCardSpec_outPort_hvTop hS hpt)
    have hhv := validCardSpec_outPort_hvTop hS hpt
    rw [show b1 + (2 + 16 * q + a) + 1 = b1 + (2 + 16 * q + (a + 1)) by omega,
        hvp_port q hq a (by omega), hvp_port q hq (a + 1) (by omega)] at hx
    have hbox := hms.1 ⟨a, ha⟩ x hx
    have hur := outPortEdgeBoxZ_u_range ⟨a, ha⟩
    have hlo_u : (-29980 : ℝ) ≤ ((outPortEdgeBoxZ ⟨a, ha⟩).1 : ℝ) := by exact_mod_cast hur.1
    have hhi_u : ((outPortEdgeBoxZ ⟨a, ha⟩).2.1 : ℝ) ≤ -2180 := by exact_mod_cast hur.2
    refine ⟨by linarith [hbox.1], by linarith [hbox.2.1], ?_, ?_, ?_⟩
    · intro ha0; subst ha0
      have hb1 : ((outPortEdgeBoxZ ⟨0, ha⟩).1 : ℝ) = -12020 := by norm_num [outPortEdgeBoxZ]
      have hb2 : ((outPortEdgeBoxZ ⟨0, ha⟩).2.1 : ℝ) = -12020 := by norm_num [outPortEdgeBoxZ]
      linarith [hbox.1, hbox.2.1]
    · intro ha14; subst ha14
      have hb1 : ((outPortEdgeBoxZ ⟨14, ha⟩).1 : ℝ) = -29980 := by norm_num [outPortEdgeBoxZ]
      have hb2 : ((outPortEdgeBoxZ ⟨14, ha⟩).2.1 : ℝ) = -29980 := by norm_num [outPortEdgeBoxZ]
      linarith [hbox.1, hbox.2.1]
    · intro ha1 ha13
      have hmv : (-8020 : ℝ) ≤ ((outPortEdgeBoxZ ⟨a, ha⟩).2.2.1 : ℝ) := by
        exact_mod_cast outPortEdgeBoxZ_mid_v ⟨a, ha⟩ ha1 ha13
      linarith [hbox.2.2.1, hhv.2]
  -- Now prove disjointness for all `j1 + 1 < j2 < cardB2 S - 1`:
  intro j1 j2 hj12 hj2
  have hb2_sub : cardB2 S - 1 = 3 + 16 * S.outPorts.length := by unfold cardB2; omega
  -- Case 1: `j1 = 0`
  by_cases hj1_0 : j1 = 0
  · subst hj1_0
    rw [Set.disjoint_left]; intro x hx1 hx2
    have h1 := (seg_lin_bounds (gCoordULin S.g) hx1).1
    rw [show b1 + 0 + 1 = b1 + 1 by omega, hvp0, hvp1, gCoordULin_gPt hg, gCoordULin_gPt hg] at h1
    have h2 := hedge_u_hi_ge2 j2 (by omega) hj2 x hx2
    have hmin : (uR_od S.g (2 * S.M - 1) : ℝ) - 2 / 1000 ≤
        min (uR_od S.g (2 * S.M - 1) : ℝ) ((uR_od S.g (2 * S.M - 1) - 2 / 1000 : ℚ) : ℝ) := by
      push_cast; exact le_min (by linarith) le_rfl
    linarith
  -- Case 2: `j2 = 2 + 16 * len` (left chamfer)
  by_cases hj2_last : j2 = 2 + 16 * S.outPorts.length
  · subst hj2_last
    rw [Set.disjoint_left]; intro x hx1 hx2
    have h1 := hedge_u_lo_le j1 (by omega) (by omega) x hx1
    have h2 := (seg_lin_bounds (gCoordULin S.g) hx2).2
    rw [show b1 + (2 + 16 * S.outPorts.length) + 1 = b1 + (3 + 16 * S.outPorts.length) by omega,
        hvp_end1, hvp_end2, gCoordULin_gPt hg, gCoordULin_gPt hg] at h2
    have hmax : max ((uL_od S.g (2 * S.M - 1) + 2 / 1000 : ℚ) : ℝ) (uL_od S.g (2 * S.M - 1) : ℝ) ≤
        (uL_od S.g (2 * S.M - 1) : ℝ) + 2 / 1000 := by
      push_cast; exact max_le le_rfl (by linarith)
    linarith
  -- Now `1 ≤ j1`, `j2 < 2 + 16 * len` (so `1 ≤ S.outPorts.length`):
  have hlen_pos : 1 ≤ S.outPorts.length := by omega
  -- Case 3: `j1 = 1` (first bridge: `v = vt`, `u ≥ up_0 - 12.02`):
  by_cases hj1_1 : j1 = 1
  · subst hj1_1
    have h0lt : 0 < S.outPorts.length := by omega
    have hq2 : (j2 - 2) / 16 < S.outPorts.length := by omega
    have ha2 : (j2 - 2) % 16 < 16 := Nat.mod_lt _ (by omega)
    have hdm2 := Nat.div_add_mod (j2 - 2) 16
    set q2 := (j2 - 2) / 16 with hq2_def
    set a2 := (j2 - 2) % 16 with ha2_def
    have hj2_eq : b1 + j2 = b1 + (2 + 16 * q2 + a2) := by omega
    rw [Set.disjoint_left]; intro x hx1 hx2
    -- Bridge `j1 = 1` has `v = vt` and `u ≥ up_0 - 12.02`:
    have hb1_v : gCoordVLin S.g x = (vTopLast S : ℝ) := by
      have hv := seg_lin_bounds (gCoordVLin S.g) hx1
      rw [show b1 + 1 + 1 = b1 + (2 + 16 * 0 + 0) by omega, hvp1, hvp_port 0 h0lt 0 (by omega)] at hv
      simp only [outPortVertQ, gCoordVLin_gPt hg] at hv
      linarith [min_eq_left (le_refl (vTopLast S : ℝ)), max_eq_left (le_refl (vTopLast S : ℝ))]
    have hb1_u : (gCoordU S.g (S.outPorts[0]'h0lt).apex : ℝ) - 1202 / 100 ≤ gCoordULin S.g x := by
      have hu := (seg_lin_bounds (gCoordULin S.g) hx1).1
      rw [show b1 + 1 + 1 = b1 + (2 + 16 * 0 + 0) by omega, hvp1, hvp_port 0 h0lt 0 (by omega)] at hu
      simp only [outPortVertQ, gCoordULin_gPt hg] at hu
      have hp0u := (hpt_u 0 h0lt).2
      have hmin : (gCoordU S.g (S.outPorts[0]'h0lt).apex : ℝ) - 1202 / 100 ≤
          min ((uR_od S.g (2 * S.M - 1) - 2 / 1000 : ℚ) : ℝ)
              ((gCoordU S.g (S.outPorts[0]'h0lt).apex - 1202 / 100 : ℚ) : ℝ) := by
        push_cast; exact le_min (by linarith) le_rfl
      linarith
    rw [hj2_eq] at hx2
    by_cases ha2_15 : a2 < 15
    · have hpe := hport_edge q2 hq2 a2 ha2_15 x hx2
      by_cases hq2_0 : q2 = 0
      · have ha2_ge1 : 1 ≤ a2 := by omega
        have hup_eq : (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) = (gCoordU S.g (S.outPorts[0]'h0lt).apex : ℝ) := by
          simp only [hq2_0]
        by_cases ha2_14 : a2 = 14
        · have := hpe.2.2.2.1 ha2_14; linarith
        · have := hpe.2.2.2.2 ha2_ge1 (by omega); linarith
      · have hsep := validCardSpec_outPorts_sep hS h0lt hq2 (by omega)
        linarith [hpe.2.1]
    · have ha2_eq : a2 = 15 := by omega
      rw [ha2_eq] at hx2
      -- `j2` is bridge after port `q2`: both endpoints have `u ≤ up_{q2} - 29.98 ≤ up_0 - 29.98`:
      have hu2 := (seg_lin_bounds (gCoordULin S.g) hx2).2
      have hu_left : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q2 + 15))) =
          (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2998 / 100 := by
        rw [hvp_port q2 hq2 15 (by omega)]; simp only [outPortVertQ, gCoordULin_gPt hg]; push_cast; rfl
      have hu_right : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q2 + 15) + 1)) ≤
          (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2998 / 100 := by
        by_cases hq2_next : q2 + 1 < S.outPorts.length
        · rw [show b1 + (2 + 16 * q2 + 15) + 1 = b1 + (2 + 16 * (q2 + 1) + 0) by omega,
              hvp_port (q2 + 1) hq2_next 0 (by omega)]
          simp only [outPortVertQ, gCoordULin_gPt hg]; push_cast
          linarith [validCardSpec_outPorts_sep hS hq2 hq2_next (by omega)]
        · rw [show b1 + (2 + 16 * q2 + 15) + 1 = b1 + (2 + 16 * S.outPorts.length) by omega,
              hvp_end1, gCoordULin_gPt hg]; push_cast
          linarith [(hpt_u q2 hq2).1]
      have hq2_le : (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) ≤ (gCoordU S.g (S.outPorts[0]'h0lt).apex : ℝ) := by
        by_cases hq0 : q2 = 0
        · simp only [hq0]; exact le_rfl
        · linarith [validCardSpec_outPorts_sep hS h0lt hq2 (by omega)]
      linarith [max_le (le_of_eq hu_left) hu_right]
  -- Case 4: `2 ≤ j1 < j2 < 2 + 16 * len`
  set q1 := (j1 - 2) / 16 with hq1_def
  set a1 := (j1 - 2) % 16 with ha1_def
  set q2 := (j2 - 2) / 16 with hq2_def
  set a2 := (j2 - 2) % 16 with ha2_def
  have hq1 : q1 < S.outPorts.length := by omega
  have hq2 : q2 < S.outPorts.length := by omega
  have ha1 : a1 < 16 := Nat.mod_lt _ (by omega)
  have ha2 : a2 < 16 := Nat.mod_lt _ (by omega)
  have hdm1 := Nat.div_add_mod (j1 - 2) 16
  have hdm2 := Nat.div_add_mod (j2 - 2) 16
  have hj1_eq : b1 + j1 = b1 + (2 + 16 * q1 + a1) := by omega
  have hj2_eq : b1 + j2 = b1 + (2 + 16 * q2 + a2) := by omega
  rw [hj1_eq, hj2_eq]
  by_cases hqq : q1 = q2
  · rw [← hqq]
    by_cases ha2_15 : a2 < 15
    · -- Same port module, non-adjacent internal edges `a1 + 1 < a2 < 15`:
      rw [show b1 + (2 + 16 * q1 + a1) + 1 = b1 + (2 + 16 * q1 + (a1 + 1)) by omega,
          show b1 + (2 + 16 * q1 + a2) + 1 = b1 + (2 + 16 * q1 + (a2 + 1)) by omega,
          hvp_port q1 hq1 a1 (by omega), hvp_port q1 hq1 (a1 + 1) (by omega),
          hvp_port q1 hq1 a2 (by omega), hvp_port q1 hq1 (a2 + 1) (by omega)]
      have hms := outPort_module_simple (hS.outPorts_props _ (List.getElem_mem hq1)).2.2
        (validCardSpec_outPort_hvTop hS (List.getElem_mem hq1))
      exact hms.2.1 ⟨a1, by omega⟩ ⟨a2, ha2_15⟩ (by dsimp; omega)
    · -- `a2 = 15` (bridge after `q1`) and `a1 ≤ 13`:
      have ha2_eq : a2 = 15 := by omega
      rw [ha2_eq]
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hpe1 := hport_edge q1 hq1 a1 (by omega) x hx1
      have hv2 : gCoordVLin S.g x = (vTopLast S : ℝ) := by
        have hv := seg_lin_bounds (gCoordVLin S.g) hx2
        have hvl : gCoordVLin S.g (cardVertP S (b1 + (2 + 16 * q1 + 15))) = (vTopLast S : ℝ) := by
          rw [hvp_port q1 hq1 15 (by omega)]; simp only [outPortVertQ, gCoordVLin_gPt hg]
        have hvr : gCoordVLin S.g (cardVertP S (b1 + (2 + 16 * q1 + 15) + 1)) = (vTopLast S : ℝ) := by
          by_cases hqn : q1 + 1 < S.outPorts.length
          · rw [show b1 + (2 + 16 * q1 + 15) + 1 = b1 + (2 + 16 * (q1 + 1) + 0) by omega,
                hvp_port (q1 + 1) hqn 0 (by omega)]; simp only [outPortVertQ, gCoordVLin_gPt hg]
          · rw [show b1 + (2 + 16 * q1 + 15) + 1 = b1 + (2 + 16 * S.outPorts.length) by omega,
                hvp_end1, gCoordVLin_gPt hg]
        rw [hvl, hvr, min_self, max_self] at hv; linarith
      have hu2 : gCoordULin S.g x ≤ (gCoordU S.g (S.outPorts[q1]'hq1).apex : ℝ) - 2998 / 100 := by
        have hu := (seg_lin_bounds (gCoordULin S.g) hx2).2
        have hul : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q1 + 15))) =
            (gCoordU S.g (S.outPorts[q1]'hq1).apex : ℝ) - 2998 / 100 := by
          rw [hvp_port q1 hq1 15 (by omega)]; simp only [outPortVertQ, gCoordULin_gPt hg]; push_cast; rfl
        have hur : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q1 + 15) + 1)) ≤
            (gCoordU S.g (S.outPorts[q1]'hq1).apex : ℝ) - 2998 / 100 := by
          by_cases hqn : q1 + 1 < S.outPorts.length
          · rw [show b1 + (2 + 16 * q1 + 15) + 1 = b1 + (2 + 16 * (q1 + 1) + 0) by omega,
                hvp_port (q1 + 1) hqn 0 (by omega)]; simp only [outPortVertQ, gCoordULin_gPt hg]; push_cast
            linarith [validCardSpec_outPorts_sep hS hq1 hqn (by omega)]
          · rw [show b1 + (2 + 16 * q1 + 15) + 1 = b1 + (2 + 16 * S.outPorts.length) by omega,
                hvp_end1, gCoordULin_gPt hg]; push_cast; linarith [(hpt_u q1 hq1).1]
        linarith [max_le (le_of_eq hul) hur]
      by_cases ha1_0 : a1 = 0
      · have := hpe1.2.2.1 ha1_0; linarith
      · have := hpe1.2.2.2.2 (by omega) (by omega); linarith
  · -- Different port modules `q1 < q2` (since `len ≤ 2`, `q1 = 0, q2 = 1`):
    have hq12 : q1 < q2 := by omega
    have hsep := validCardSpec_outPorts_sep hS hq1 hq2 hq12
    rw [Set.disjoint_left]; intro x hx1 hx2
    -- Upper bound on `u` for edge `j2` (port `q2` or bridge after `q2`):
    have hu2_le : gCoordULin S.g x ≤ (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2.18 := by
      by_cases ha2_15 : a2 < 15
      · exact (hport_edge q2 hq2 a2 ha2_15 x hx2).2.1
      · have ha2_eq : a2 = 15 := by omega
        rw [ha2_eq] at hx2
        have hu := (seg_lin_bounds (gCoordULin S.g) hx2).2
        have hul : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q2 + 15))) =
            (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2998 / 100 := by
          rw [hvp_port q2 hq2 15 (by omega)]; simp only [outPortVertQ, gCoordULin_gPt hg]; push_cast; rfl
        have hur : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q2 + 15) + 1)) ≤
            (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2998 / 100 := by
          have hq2_last : q2 + 1 = S.outPorts.length := by omega
          rw [show b1 + (2 + 16 * q2 + 15) + 1 = b1 + (2 + 16 * S.outPorts.length) by omega,
              hvp_end1, gCoordULin_gPt hg]; push_cast; linarith [(hpt_u q2 hq2).1]
        linarith [max_le (le_of_eq hul) hur]
    by_cases ha1_15 : a1 < 15
    · have hu1 := (hport_edge q1 hq1 a1 ha1_15 x hx1).1
      linarith
    · -- `a1 = 15` (`q1 = 0, q2 = 1`, bridge from `up_0 - 29.98` to `up_1 - 12.02`, so `a2 ≥ 1`):
      have ha1_eq : a1 = 15 := by omega
      have hq1_0 : q1 + 1 = q2 := by omega
      rw [ha1_eq] at hx1
      have hv1 : gCoordVLin S.g x = (vTopLast S : ℝ) := by
        have hv := seg_lin_bounds (gCoordVLin S.g) hx1
        rw [show b1 + (2 + 16 * q1 + 15) + 1 = b1 + (2 + 16 * q2 + 0) by omega,
            hvp_port q1 hq1 15 (by omega), hvp_port q2 hq2 0 (by omega)] at hv
        simp only [outPortVertQ, gCoordVLin_gPt hg, min_self, max_self] at hv; linarith
      have hu1 : (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 1202 / 100 ≤ gCoordULin S.g x := by
        have hu := (seg_lin_bounds (gCoordULin S.g) hx1).1
        rw [show b1 + (2 + 16 * q1 + 15) + 1 = b1 + (2 + 16 * q2 + 0) by omega,
            hvp_port q1 hq1 15 (by omega), hvp_port q2 hq2 0 (by omega)] at hu
        simp only [outPortVertQ, gCoordULin_gPt hg] at hu
        have hmin : (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 1202 / 100 ≤
            min ((gCoordU S.g (S.outPorts[q1]'hq1).apex - 2998 / 100 : ℚ) : ℝ)
                ((gCoordU S.g (S.outPorts[q2]'hq2).apex - 1202 / 100 : ℚ) : ℝ) := by
          push_cast; exact le_min (by linarith) le_rfl
        linarith
      by_cases ha2_15 : a2 < 15
      · have hpe2 := hport_edge q2 hq2 a2 ha2_15 x hx2
        by_cases ha2_14 : a2 = 14
        · have := hpe2.2.2.2.1 ha2_14; linarith
        · have := hpe2.2.2.2.2 (by omega) (by omega); linarith
      · have ha2_eq : a2 = 15 := by omega
        rw [ha2_eq] at hx2
        have hu2 := (seg_lin_bounds (gCoordULin S.g) hx2).2
        have hul : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q2 + 15))) =
            (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2998 / 100 := by
          rw [hvp_port q2 hq2 15 (by omega)]; simp only [outPortVertQ, gCoordULin_gPt hg]; push_cast; rfl
        have hur : gCoordULin S.g (cardVertP S (b1 + (2 + 16 * q2 + 15) + 1)) ≤
            (gCoordU S.g (S.outPorts[q2]'hq2).apex : ℝ) - 2998 / 100 := by
          have hq2_last : q2 + 1 = S.outPorts.length := by omega
          rw [show b1 + (2 + 16 * q2 + 15) + 1 = b1 + (2 + 16 * S.outPorts.length) by omega,
              hvp_end1, gCoordULin_gPt hg]; push_cast; linarith [(hpt_u q2 hq2).1]
        linarith [max_le (le_of_eq hul) hur]

set_option maxHeartbeats 600000 in
/-- Non-adjacent edge disjointness within the Bottom Chain `b4 - 1 .. N - 1` (with edge `N - 1` wrapping to `0`). -/
private lemma cardVert_botChain_disjoint {S : CardSpec} (hS : ValidCardSpec S) :
    let b4 := cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S
    ∀ j1 j2 : ℕ, j1 + 1 < j2 → j2 ≤ 16 * S.inPorts.length →
      Disjoint
        (segment ℝ (cardVertP S (b4 - 1 + j1)) (cardVertP S ((b4 - 1 + j1 + 1) % cardVertCount S)))
        (segment ℝ (cardVertP S (b4 - 1 + j2)) (cardVertP S ((b4 - 1 + j2 + 1) % cardVertCount S))) := by
  dsimp only
  set b4 := cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S with hb4_def
  have hb4_ge : 5 ≤ cardB4 S := by unfold cardB4; omega
  have hN_eq : cardVertCount S = b4 + 16 * S.inPorts.length := by unfold cardVertCount cardB5; omega
  have hg := hS.g_unit
  have ⟨hlen_ge, hlen_le⟩ := hS.inPorts_len
  have huL_eq : (uL_ev S.g 0 : ℝ) = (slabU S.g 0 : ℝ) - 300198 / 100 := by unfold uL_ev; push_cast; rfl
  have huR_eq : (uR_ev S.g 0 : ℝ) = (slabU S.g 0 : ℝ) + 300198 / 100 := by unfold uR_ev; push_cast; rfl
  have hpt_u : ∀ (q : ℕ) (hq : q < S.inPorts.length),
      -2200.01 ≤ (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) - (slabU S.g 0 : ℝ) ∧
      (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) - (slabU S.g 0 : ℝ) ≤ -1799.99 :=
    fun q hq => validCardSpec_inPort_u_bounds hS (List.getElem_mem hq)
  have hvp_start : cardVertP S (b4 - 1) = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
    rw [dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
        dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
        if_neg (by unfold cardB4 at hb4_def; omega)]
  have hvp_end : cardVertP S 0 = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vBot0 S.g)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b0 (by unfold cardB0; omega), dif_pos rfl]
  have hvp_port : ∀ (q : ℕ) (hq : q < S.inPorts.length) (a : ℕ) (ha : a < 16),
      cardVertP S (b4 + 16 * q + a) = c2p (inPortVertQ S.g (vBot0 S.g) (S.inPorts[q]'hq) ⟨a, ha⟩).toComplex := by
    intro q hq a ha
    unfold cardVertP; rw [cardVertQ_b5 (by omega) (by omega)]; dsimp only
    have hdiv : (b4 + 16 * q + a - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) / 16 = q := by omega
    have hmod : (b4 + 16 * q + a - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16 = a := by omega
    congr 2; simp only [hdiv]; congr 1; exact Fin.ext hmod
  have hmod_lt : ∀ k, k < cardVertCount S → k % cardVertCount S = k := fun k hk => Nat.mod_eq_of_lt hk
  have hport_edge : ∀ (q : ℕ) (hq : q < S.inPorts.length) (a : ℕ) (ha : a < 15),
      let pt := S.inPorts[q]'hq
      ∀ x ∈ segment ℝ (cardVertP S (b4 + 16 * q + a)) (cardVertP S (b4 + 16 * q + (a + 1))),
        (gCoordU S.g pt.apex : ℝ) - 8.82 ≤ gCoordULin S.g x ∧
        gCoordULin S.g x ≤ (gCoordU S.g pt.apex : ℝ) + 29.98 ∧
        (a = 0 → gCoordULin S.g x = (gCoordU S.g pt.apex : ℝ) + 2 / 100) ∧
        (a = 14 → gCoordULin S.g x = (gCoordU S.g pt.apex : ℝ) + 2998 / 100) ∧
        (1 ≤ a → a ≤ 13 → gCoordVLin S.g x ≤ (vBot0 S.g : ℝ) - 50) := by
    intro q hq a ha pt x hx
    have hpt : pt ∈ S.inPorts := List.getElem_mem hq
    have hms := inPort_module_simple (hS.inPorts_props pt hpt).2.2 (validCardSpec_inPort_hvBot hS hpt)
    have hhv := validCardSpec_inPort_hvBot hS hpt
    rw [hvp_port q hq a (by omega), hvp_port q hq (a + 1) (by omega)] at hx
    have hbox := hms.1 ⟨a, ha⟩ x hx
    have hur := inPortEdgeBoxZ_u_range ⟨a, ha⟩
    have hlo_u : (-8820 : ℝ) ≤ ((inPortEdgeBoxZ ⟨a, ha⟩).1 : ℝ) := by exact_mod_cast hur.1
    have hhi_u : ((inPortEdgeBoxZ ⟨a, ha⟩).2.1 : ℝ) ≤ 29980 := by exact_mod_cast hur.2
    refine ⟨by linarith [hbox.1], by linarith [hbox.2.1], ?_, ?_, ?_⟩
    · intro ha0; subst ha0
      have hb1 : ((inPortEdgeBoxZ ⟨0, ha⟩).1 : ℝ) = 20 := by norm_num [inPortEdgeBoxZ]
      have hb2 : ((inPortEdgeBoxZ ⟨0, ha⟩).2.1 : ℝ) = 20 := by norm_num [inPortEdgeBoxZ]
      linarith [hbox.1, hbox.2.1]
    · intro ha14; subst ha14
      have hb1 : ((inPortEdgeBoxZ ⟨14, ha⟩).1 : ℝ) = 29980 := by norm_num [inPortEdgeBoxZ]
      have hb2 : ((inPortEdgeBoxZ ⟨14, ha⟩).2.1 : ℝ) = 29980 := by norm_num [inPortEdgeBoxZ]
      linarith [hbox.1, hbox.2.1]
    · intro ha1 ha13
      have hmv : ((inPortEdgeBoxZ ⟨a, ha⟩).2.2.2 : ℝ) ≤ 9020 := by
        exact_mod_cast inPortEdgeBoxZ_mid_v ⟨a, ha⟩ ha1 ha13
      linarith [hbox.2.2.2, hhv.1]
  -- Helper: bridge after port `q` (`j = 16 * q + 16`):
  have hbridge_after : ∀ (q : ℕ) (hq : q < S.inPorts.length) (x : Plane),
      x ∈ segment ℝ (cardVertP S (b4 + 16 * q + 15))
                    (cardVertP S ((b4 + 16 * q + 16) % cardVertCount S)) →
      gCoordVLin S.g x = (vBot0 S.g : ℝ) ∧
      (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2998 / 100 ≤ gCoordULin S.g x ∧
      (∀ (hnext : q + 1 < S.inPorts.length),
        gCoordULin S.g x ≤ (gCoordU S.g (S.inPorts[q + 1]'hnext).apex : ℝ) + 2 / 100) := by
    intro q hq x hx
    have hvl : gCoordVLin S.g (cardVertP S (b4 + 16 * q + 15)) = (vBot0 S.g : ℝ) := by
      rw [hvp_port q hq 15 (by omega)]; simp only [inPortVertQ, gCoordVLin_gPt hg]
    have hul : gCoordULin S.g (cardVertP S (b4 + 16 * q + 15)) =
        (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2998 / 100 := by
      rw [hvp_port q hq 15 (by omega)]; simp only [inPortVertQ, gCoordULin_gPt hg]; push_cast; rfl
    by_cases hqn : q + 1 < S.inPorts.length
    · have hmod : (b4 + 16 * q + 16) % cardVertCount S = b4 + 16 * (q + 1) + 0 := by
        rw [hmod_lt _ (by omega)]; omega
      rw [hmod] at hx
      have hvr : gCoordVLin S.g (cardVertP S (b4 + 16 * (q + 1) + 0)) = (vBot0 S.g : ℝ) := by
        rw [hvp_port (q + 1) hqn 0 (by omega)]; simp only [inPortVertQ, gCoordVLin_gPt hg]
      have hur : gCoordULin S.g (cardVertP S (b4 + 16 * (q + 1) + 0)) =
          (gCoordU S.g (S.inPorts[q + 1]'hqn).apex : ℝ) + 2 / 100 := by
        rw [hvp_port (q + 1) hqn 0 (by omega)]; simp only [inPortVertQ, gCoordULin_gPt hg]; push_cast; rfl
      have hv := seg_lin_bounds (gCoordVLin S.g) hx
      have hu := seg_lin_bounds (gCoordULin S.g) hx
      have hsep := validCardSpec_inPorts_sep hS hq hqn (by omega)
      rw [hvl, hvr, min_self, max_self] at hv
      rw [hul, hur] at hu
      refine ⟨by linarith, by linarith [le_min (le_refl _) (by linarith : (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2998 / 100 ≤ (gCoordU S.g (S.inPorts[q + 1]'hqn).apex : ℝ) + 2 / 100)],
              fun _ => by linarith [max_le (by linarith : (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2998 / 100 ≤ (gCoordU S.g (S.inPorts[q + 1]'hqn).apex : ℝ) + 2 / 100) (le_refl _)]⟩
    · have hmod : (b4 + 16 * q + 16) % cardVertCount S = 0 := by
        have heq : b4 + 16 * q + 16 = cardVertCount S := by omega
        rw [heq, Nat.mod_self]
      rw [hmod] at hx
      have hvr : gCoordVLin S.g (cardVertP S 0) = (vBot0 S.g : ℝ) := by
        rw [hvp_end, gCoordVLin_gPt hg]
      have hur : gCoordULin S.g (cardVertP S 0) = (uR_ev S.g 0 : ℝ) - 2 / 1000 := by
        rw [hvp_end, gCoordULin_gPt hg]; push_cast; rfl
      have hv := seg_lin_bounds (gCoordVLin S.g) hx
      have hu := seg_lin_bounds (gCoordULin S.g) hx
      rw [hvl, hvr, min_self, max_self] at hv
      rw [hul, hur] at hu
      have hpu := (hpt_u q hq).2
      refine ⟨by linarith,
              by linarith [le_min (le_refl _) (by linarith : (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2998 / 100 ≤ (uR_ev S.g 0 : ℝ) - 2 / 1000)],
              fun h => absurd h hqn⟩
  -- Now prove disjointness for all `j1 + 1 < j2 ≤ 16 * len`:
  intro j1 j2 hj12 hj2
  -- Case 1: `j1 = 0` (left bridge from `uL_ev 0 + 2/1000` to `inPorts[0]`):
  by_cases hj1_0 : j1 = 0
  · subst hj1_0
    have h0lt : 0 < S.inPorts.length := by omega
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hmod1 : (b4 - 1 + 0 + 1) % cardVertCount S = b4 + 16 * 0 + 0 := by
      rw [hmod_lt _ (by omega)]; omega
    rw [Nat.add_zero, hmod1] at hx1
    have hv1 : gCoordVLin S.g x = (vBot0 S.g : ℝ) := by
      have hv := seg_lin_bounds (gCoordVLin S.g) hx1
      rw [hvp_start, hvp_port 0 h0lt 0 (by omega)] at hv
      simp only [inPortVertQ, gCoordVLin_gPt hg, min_self, max_self] at hv; linarith
    have hu1 : gCoordULin S.g x ≤ (gCoordU S.g (S.inPorts[0]'h0lt).apex : ℝ) + 2 / 100 := by
      have hu := (seg_lin_bounds (gCoordULin S.g) hx1).2
      rw [hvp_start, hvp_port 0 h0lt 0 (by omega)] at hu
      simp only [inPortVertQ, gCoordULin_gPt hg] at hu
      have hp0u := (hpt_u 0 h0lt).1
      have hmax : max ((uL_ev S.g 0 + 2 / 1000 : ℚ) : ℝ) ((gCoordU S.g (S.inPorts[0]'h0lt).apex + 2 / 100 : ℚ) : ℝ) ≤
          (gCoordU S.g (S.inPorts[0]'h0lt).apex : ℝ) + 2 / 100 := by
        push_cast; exact max_le (by linarith) le_rfl
      linarith
    set q2 := (j2 - 1) / 16 with hq2_def
    set a2 := (j2 - 1) % 16 with ha2_def
    have hq2 : q2 < S.inPorts.length := by omega
    have ha2 : a2 < 16 := Nat.mod_lt _ (by omega)
    have hdm2 := Nat.div_add_mod (j2 - 1) 16
    by_cases ha2_15 : a2 < 15
    · have hj2a : b4 - 1 + j2 = b4 + 16 * q2 + a2 := by omega
      have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = b4 + 16 * q2 + (a2 + 1) := by
        rw [hmod_lt _ (by omega)]; omega
      rw [hj2b, hj2a] at hx2
      have hpe := hport_edge q2 hq2 a2 ha2_15 x hx2
      by_cases hq2_0 : q2 = 0
      · have hup_eq : (gCoordU S.g (S.inPorts[q2]'hq2).apex : ℝ) = (gCoordU S.g (S.inPorts[0]'h0lt).apex : ℝ) := by
          simp only [hq2_0]
        by_cases ha2_14 : a2 = 14
        · have := hpe.2.2.2.1 ha2_14; linarith
        · have := hpe.2.2.2.2 (by omega) (by omega); linarith
      · have hsep := validCardSpec_inPorts_sep hS h0lt hq2 (by omega)
        linarith [hpe.1]
    · have ha2_eq : a2 = 15 := by omega
      have hj2a : b4 - 1 + j2 = b4 + 16 * q2 + 15 := by omega
      have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = (b4 + 16 * q2 + 16) % cardVertCount S := by congr 1; omega
      rw [hj2b, hj2a] at hx2
      have hbr := hbridge_after q2 hq2 x hx2
      have hq2_ge : (gCoordU S.g (S.inPorts[0]'h0lt).apex : ℝ) ≤ (gCoordU S.g (S.inPorts[q2]'hq2).apex : ℝ) := by
        by_cases hq0 : q2 = 0
        · simp only [hq0]; exact le_rfl
        · linarith [validCardSpec_inPorts_sep hS h0lt hq2 (by omega)]
      linarith [hbr.2.1]
  -- Case 2: `1 ≤ j1`, `j1 + 1 < j2 ≤ 16 * len`:
  set q1 := (j1 - 1) / 16 with hq1_def
  set a1 := (j1 - 1) % 16 with ha1_def
  set q2 := (j2 - 1) / 16 with hq2_def
  set a2 := (j2 - 1) % 16 with ha2_def
  have hq1 : q1 < S.inPorts.length := by omega
  have hq2 : q2 < S.inPorts.length := by omega
  have ha1 : a1 < 16 := Nat.mod_lt _ (by omega)
  have ha2 : a2 < 16 := Nat.mod_lt _ (by omega)
  have hdm1 := Nat.div_add_mod (j1 - 1) 16
  have hdm2 := Nat.div_add_mod (j2 - 1) 16
  by_cases hqq : q1 = q2
  · by_cases ha2_15 : a2 < 15
    · have hj1a : b4 - 1 + j1 = b4 + 16 * q1 + a1 := by omega
      have hj1b : (b4 - 1 + j1 + 1) % cardVertCount S = b4 + 16 * q1 + (a1 + 1) := by rw [hmod_lt _ (by omega)]; omega
      have hj2a : b4 - 1 + j2 = b4 + 16 * q1 + a2 := by omega
      have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = b4 + 16 * q1 + (a2 + 1) := by rw [hmod_lt _ (by omega)]; omega
      rw [hj1b, hj1a, hj2b, hj2a, hvp_port q1 hq1 a1 (by omega), hvp_port q1 hq1 (a1 + 1) (by omega),
          hvp_port q1 hq1 a2 (by omega), hvp_port q1 hq1 (a2 + 1) (by omega)]
      have hms := inPort_module_simple (hS.inPorts_props _ (List.getElem_mem hq1)).2.2
        (validCardSpec_inPort_hvBot hS (List.getElem_mem hq1))
      exact hms.2.1 ⟨a1, by omega⟩ ⟨a2, ha2_15⟩ (by dsimp; omega)
    · have ha2_eq : a2 = 15 := by omega
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hj1a : b4 - 1 + j1 = b4 + 16 * q1 + a1 := by omega
      have hj1b : (b4 - 1 + j1 + 1) % cardVertCount S = b4 + 16 * q1 + (a1 + 1) := by rw [hmod_lt _ (by omega)]; omega
      have hj2a : b4 - 1 + j2 = b4 + 16 * q1 + 15 := by omega
      have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = (b4 + 16 * q1 + 16) % cardVertCount S := by congr 1; omega
      rw [hj1b, hj1a] at hx1; rw [hj2b, hj2a] at hx2
      have hpe1 := hport_edge q1 hq1 a1 (by omega) x hx1
      have hbr2 := hbridge_after q1 hq1 x hx2
      by_cases ha1_0 : a1 = 0
      · have := hpe1.2.2.1 ha1_0; linarith [hbr2.2.1]
      · have := hpe1.2.2.2.2 (by omega) (by omega); linarith [hbr2.1]
  · -- Different port modules `q1 < q2` (so `q1 = 0, q2 = 1`):
    have hq12 : q1 < q2 := by omega
    have hsep := validCardSpec_inPorts_sep hS hq1 hq2 hq12
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hu2_ge : (gCoordU S.g (S.inPorts[q2]'hq2).apex : ℝ) - 8.82 ≤ gCoordULin S.g x := by
      by_cases ha2_15 : a2 < 15
      · have hj2a : b4 - 1 + j2 = b4 + 16 * q2 + a2 := by omega
        have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = b4 + 16 * q2 + (a2 + 1) := by rw [hmod_lt _ (by omega)]; omega
        rw [hj2b, hj2a] at hx2
        exact (hport_edge q2 hq2 a2 ha2_15 x hx2).1
      · have ha2_eq : a2 = 15 := by omega
        have hj2a : b4 - 1 + j2 = b4 + 16 * q2 + 15 := by omega
        have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = (b4 + 16 * q2 + 16) % cardVertCount S := by congr 1; omega
        rw [hj2b, hj2a] at hx2
        linarith [(hbridge_after q2 hq2 x hx2).2.1]
    by_cases ha1_15 : a1 < 15
    · have hj1a : b4 - 1 + j1 = b4 + 16 * q1 + a1 := by omega
      have hj1b : (b4 - 1 + j1 + 1) % cardVertCount S = b4 + 16 * q1 + (a1 + 1) := by rw [hmod_lt _ (by omega)]; omega
      rw [hj1b, hj1a] at hx1
      have hu1 := (hport_edge q1 hq1 a1 ha1_15 x hx1).2.1
      linarith
    · -- `a1 = 15` (bridge between `q1` and `q2`, so `a2 ≥ 1`):
      have ha1_eq : a1 = 15 := by omega
      have hq1_next : q1 + 1 = q2 := by omega
      have hj1a : b4 - 1 + j1 = b4 + 16 * q1 + 15 := by omega
      have hj1b : (b4 - 1 + j1 + 1) % cardVertCount S = (b4 + 16 * q1 + 16) % cardVertCount S := by congr 1; omega
      rw [hj1b, hj1a] at hx1
      have hbr1 := hbridge_after q1 hq1 x hx1
      have hu1 : gCoordULin S.g x ≤ (gCoordU S.g (S.inPorts[q2]'hq2).apex : ℝ) + 2 / 100 := by
        have h := hbr1.2.2 (by omega)
        simpa only [hq1_next] using h
      by_cases ha2_15 : a2 < 15
      · have hj2a : b4 - 1 + j2 = b4 + 16 * q2 + a2 := by omega
        have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = b4 + 16 * q2 + (a2 + 1) := by rw [hmod_lt _ (by omega)]; omega
        rw [hj2b, hj2a] at hx2
        have hpe2 := hport_edge q2 hq2 a2 ha2_15 x hx2
        by_cases ha2_14 : a2 = 14
        · have := hpe2.2.2.2.1 ha2_14; linarith
        · have := hpe2.2.2.2.2 (by omega) (by omega); linarith [hbr1.1]
      · have ha2_eq : a2 = 15 := by omega
        have hj2a : b4 - 1 + j2 = b4 + 16 * q2 + 15 := by omega
        have hj2b : (b4 - 1 + j2 + 1) % cardVertCount S = (b4 + 16 * q2 + 16) % cardVertCount S := by congr 1; omega
        rw [hj2b, hj2a] at hx2
        linarith [(hbridge_after q2 hq2 x hx2).2.1]

/-- Pairwise disjointness of all non-adjacent edges of `cardVertQ S` (`i.val < j.val`). -/
private lemma cardPoly_nonadj_disjoint_lt {S : CardSpec} (hS : ValidCardSpec S)
    {i j : ZMod (cardPolyM S + 3)} (hlt : i.val < j.val) (h1 : j ≠ i + 1) (h2 : i ≠ j + 1) :
    Disjoint (segment ℝ (c2p (cardVertQ S i).toComplex) (c2p (cardVertQ S (i + 1)).toComplex))
             (segment ℝ (c2p (cardVertQ S j).toComplex) (c2p (cardVertQ S (j + 1)).toComplex)) := by
  have hN := cardPolyM_add_three S
  have hi_lt : i.val < cardVertCount S := by rw [← hN]; exact i.val_lt
  have hj_lt : j.val < cardVertCount S := by rw [← hN]; exact j.val_lt
  have hval_add1 : ∀ k : ZMod (cardPolyM S + 3), (k + 1).val = (k.val + 1) % cardVertCount S := fun k => by
    have h1' : (k + 1).val = (k.val + (1 : ZMod (cardPolyM S + 3)).val) % (cardPolyM S + 3) := ZMod.val_add k 1
    have h1v : (1 : ZMod (cardPolyM S + 3)).val = 1 := ZMod.val_one'
    rw [h1', h1v]
    exact congrArg ((k.val + 1) % ·) hN
  have hi1_lt : i.val + 1 < cardVertCount S := by omega
  have hi1_val : (i + 1).val = i.val + 1 := by rw [hval_add1, Nat.mod_eq_of_lt hi1_lt]
  have hij_gap : i.val + 1 < j.val := by
    by_contra hle
    have heq : j.val = i.val + 1 := by omega
    exact h1 (ZMod.val_injective _ (by rw [heq, hi1_val]))
  have hwrap : ¬(i.val = 0 ∧ j.val = cardVertCount S - 1) := by
    rintro ⟨hi0, hjlast⟩
    apply h2; apply ZMod.val_injective
    rw [hval_add1, hi0, hjlast, show cardVertCount S - 1 + 1 = cardVertCount S by have := cardVertCount_ge_14 S; omega,
        Nat.mod_self]
  rw [cardVertP_zmod, cardVertP_zmod, cardVertP_zmod, cardVertP_zmod, hi1_val, hval_add1]
  set b0 := cardB0 S with hb0_def
  set b1 := b0 + cardB1 S with hb1_def
  set b2 := b1 + cardB2 S with hb2_def
  set b3 := b2 + cardB3 S with hb3_def
  set b4 := b3 + cardB4 S with hb4_def
  have hb0_ge : 5 ≤ b0 := by unfold cardB0 at hb0_def; omega
  have hb2_ge : 4 ≤ cardB2 S := by unfold cardB2; omega
  have hb4_ge : 5 ≤ cardB4 S := by unfold cardB4; omega
  have hN_eq : cardVertCount S = b4 + 16 * S.inPorts.length := by unfold cardVertCount cardB5; omega
  have hlen_in := hS.inPorts_len.1
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have hvt0 := vTopLast_sub_vTopEv_ge hS (show 0 < S.M by exact hS.M_ge)
  have hg := hS.g_unit
  -- Coordinate functional `x`-coord:
  let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun p => p 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- Helper for `(j.val + 1) % N`:
  have hj_next_eq : j.val + 1 < cardVertCount S → (j.val + 1) % cardVertCount S = j.val + 1 := Nat.mod_eq_of_lt
  -- Split by which of the 4 chains `i.val` and `j.val` belong to:
  -- R: `0 .. b1 - 1`, T: `b1 .. b2 - 2`, L: `b2 - 1 .. b4 - 2`, B: `b4 - 1 .. N - 1`
  by_cases hiR : i.val < b1
  · -- `i ∈ R`
    by_cases hjR : j.val < b1
    · rw [hj_next_eq (by omega)]
      exact (cardVert_rightChain_disjoint hS).2 i.val j.val hij_gap hjR
    by_cases hjT : j.val < b2 - 1
    · -- `i ∈ R`, `j ∈ T`
      rw [hj_next_eq (by omega)]
      by_cases hi_last : i.val < b1 - 1
      · apply disjoint_segment_of_lin_sep (gCoordVLin S.g)
        have ha := (cardVert_rightChain_bounds hS (show i.val ≤ b1 by omega)).2.2.2.2 (by omega)
        have hb := (cardVert_rightChain_bounds hS (show i.val + 1 ≤ b1 by omega)).2.2.2.2 (by omega)
        have hc := (cardVert_topChain_bounds hS (k := j.val) (by omega) (by omega)).1
        have hd := (cardVert_topChain_bounds hS (k := j.val + 1) (by omega) (by omega)).1
        linarith [max_le ha hb, le_min hc hd]
      · -- `i = b1 - 1`, so `j ≥ b1 + 1` (since `hij_gap`)
        by_cases hj_last : j.val < b2 - 2
        · apply disjoint_segment_of_lin_sep (gCoordVLin S.g)
          have ha := (cardVert_rightChain_bounds hS (show i.val ≤ b1 by omega)).2.2.1
          have hb := (cardVert_rightChain_bounds hS (show i.val + 1 ≤ b1 by omega)).2.2.1
          have hc := (cardVert_topChain_bounds hS (k := j.val) (by omega) (by omega)).2 (by omega) (by omega)
          have hd := (cardVert_topChain_bounds hS (k := j.val + 1) (by omega) (by omega)).2 (by omega) (by omega)
          linarith [max_le ha hb, le_min hc hd]
        · -- `j = b2 - 2` (left top chamfer, `x < -3000.5`) vs `i = b1 - 1` (`x > 3000.5`):
          have hj_eq : j.val = b2 - 2 := by omega
          apply (disjoint_segment_of_lin_sep fx ?_).symm
          have ha := (cardVert_rightChain_bounds hS (show i.val ≤ b1 by omega)).1
          have hb := (cardVert_rightChain_bounds hS (show i.val + 1 ≤ b1 by omega)).1
          have hd := (cardVert_leftChain_bounds hS (k := j.val + 1) (by omega) (by omega)).1
          have hc : (cardVertP S j.val) 0 < -3000.5 := by
            unfold cardVertP; rw [cardVertQ_b2 (by omega) (by omega)]; dsimp only
            rw [dif_neg (by unfold cardB2 at hb2_def; omega), dif_neg (by unfold cardB2 at hb2_def; omega),
                dif_neg (by unfold cardB2 at hb2_def; omega), if_pos (by unfold cardB2 at hb2_def; omega)]
            have h1' : uL_od S.g (2 * S.M - 1) + 2 / 1000 = slabU S.g (2 * S.M - 1) + (-300098 / 100 + 2 / 1000) := by
              unfold uL_od; ring
            have h2' : vTopLast S = slabV S.g (2 * S.M - 1) + (if S.isTerminal then 201798 / 100 else 197798 / 100) := by
              unfold vTopLast; ring
            rw [h1', h2']; apply cardVertQ_left_gPt_x_lt hS (2 * S.M - 1) _ _ (by norm_num); split_ifs <;> norm_num
          change max ((cardVertP S j.val) 0) ((cardVertP S (j.val + 1)) 0) <
                 min ((cardVertP S i.val) 0) ((cardVertP S (i.val + 1)) 0)
          linarith [max_le (le_of_lt hc) (le_of_lt hd), le_min (le_of_lt ha) (le_of_lt hb)]
    by_cases hjL : j.val < b4 - 1
    · -- `i ∈ R` (`x > 3000.5`), `j ∈ L` (`x < -3000.5`)
      rw [hj_next_eq (by omega)]
      apply (disjoint_segment_of_lin_sep fx ?_).symm
      have ha := (cardVert_rightChain_bounds hS (show i.val ≤ b1 by omega)).1
      have hb := (cardVert_rightChain_bounds hS (show i.val + 1 ≤ b1 by omega)).1
      have hc := (cardVert_leftChain_bounds hS (k := j.val) (by omega) (by omega)).1
      have hd := (cardVert_leftChain_bounds hS (k := j.val + 1) (by omega) (by omega)).1
      change max ((cardVertP S j.val) 0) ((cardVertP S (j.val + 1)) 0) <
             min ((cardVertP S i.val) 0) ((cardVertP S (i.val + 1)) 0)
      linarith [max_le (le_of_lt hc) (le_of_lt hd), le_min (le_of_lt ha) (le_of_lt hb)]
    · -- `i ∈ R`, `j ∈ B` (`b4 - 1 ≤ j.val < N`)
      by_cases hi0 : i.val = 0
      · -- `i = 0`, so `j.val < N - 1` (by `hwrap`)! Separated by `u`: `u(j, j+1) < uR_ev 0 - 4700 < uR_ev 0 - 2/1000 ≤ u(0, 1)`
        have hj_not_last : j.val + 1 < cardVertCount S := by omega
        rw [hj_next_eq hj_not_last]
        apply (disjoint_segment_of_lin_sep (gCoordULin S.g) ?_).symm
        have ha : gCoordULin S.g (cardVertP S i.val) = (uR_ev S.g 0 : ℝ) - 2 / 1000 := by
          rw [hi0]; unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_pos rfl, gCoordULin_gPt hg]; push_cast; rfl
        have hb : gCoordULin S.g (cardVertP S (i.val + 1)) = (uR_ev S.g 0 : ℝ) := by
          rw [hi0]; unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_pos rfl, gCoordULin_gPt hg]
        have hu_le : ∀ k, b4 - 1 ≤ k → k < cardVertCount S → gCoordULin S.g (cardVertP S k) < (uR_ev S.g 0 : ℝ) - 4700 := by
          intro k hk0 hk1
          by_cases hkb : k = b4 - 1
          · rw [hkb]; unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
            rw [dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
                dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
                if_neg (by unfold cardB4 at hb4_def; omega), gCoordULin_gPt hg]; push_cast
            have huL0 := uL_ev0_bounds hS; have huR0 := uR_ev0_bounds hS; linarith
          · exact ((cardVert_botChain_bounds hS (Or.inr ⟨hk0, hk1⟩)).2 (by omega) hk1).2
        have hc := hu_le j.val (by omega) hj_lt
        have hd := hu_le (j.val + 1) (by omega) hj_not_last
        linarith [max_le (le_of_lt hc) (le_of_lt hd), le_min (le_of_eq ha.symm) (by linarith : (uR_ev S.g 0 : ℝ) - 2 / 1000 ≤ gCoordULin S.g (cardVertP S (i.val + 1)))]
      · -- `1 ≤ i.val < b1`: `v(i, i+1) ≥ vBot0 + 2/1000 > vBot0 ≥ v(B)`
        apply (disjoint_segment_of_lin_sep (gCoordVLin S.g) ?_).symm
        have ha := (cardVert_rightChain_bounds hS (show i.val ≤ b1 by omega)).2.2.2.1 (by omega)
        have hb := (cardVert_rightChain_bounds hS (show i.val + 1 ≤ b1 by omega)).2.2.2.1 (by omega)
        have hc := (cardVert_botChain_bounds hS (Or.inr ⟨by omega, hj_lt⟩)).1
        have hd : gCoordVLin S.g (cardVertP S ((j.val + 1) % cardVertCount S)) ≤ (vBot0 S.g : ℝ) := by
          by_cases hjl : j.val + 1 < cardVertCount S
          · rw [hj_next_eq hjl]; exact (cardVert_botChain_bounds hS (Or.inr ⟨by omega, hjl⟩)).1
          · have heq : j.val + 1 = cardVertCount S := by omega
            rw [heq, Nat.mod_self]; exact (cardVert_botChain_bounds hS (Or.inl rfl)).1
        linarith [max_le hc hd, le_min ha hb]
  by_cases hiT : i.val < b2 - 1
  · -- `i ∈ T` (`b1 ≤ i.val < b2 - 1`)
    by_cases hjT : j.val < b2 - 1
    · rw [hj_next_eq (by omega)]
      have h := cardVert_topChain_disjoint hS (i.val - b1) (j.val - b1) (by omega) (by omega)
      rw [show b1 + (i.val - b1) = i.val by omega, show b1 + (j.val - b1) = j.val by omega] at h
      exact h
    by_cases hjL : j.val < b4 - 1
    · -- `i ∈ T`, `j ∈ L` (`b2 - 1 ≤ j.val < b4 - 1`)
      rw [hj_next_eq (by omega)]
      by_cases hj_first : j.val = b2 - 1
      · -- `j = b2 - 1` (`x < -3000.5`, `v ≤ vt - 2/1000`), `i < b2 - 2` (by `hij_gap`):
        by_cases hi_first : i.val = b1
        · -- `i = b1` (right top chamfer, `x > 3000.5`) vs `j = b2 - 1` (`x < -3000.5`):
          apply (disjoint_segment_of_lin_sep fx ?_).symm
          have ha := (cardVert_rightChain_bounds hS (show i.val ≤ b1 by omega)).1
          have hb : 3000.5 < (cardVertP S (i.val + 1)) 0 := by
            unfold cardVertP; rw [cardVertQ_b2 (by omega) (by omega)]; dsimp only
            rw [dif_neg (by omega), dif_pos (by omega)]
            have h1' : uR_od S.g (2 * S.M - 1) - 2 / 1000 = slabU S.g (2 * S.M - 1) + (300098 / 100 - 2 / 1000) := by
              unfold uR_od; ring
            have h2' : vTopLast S = slabV S.g (2 * S.M - 1) + (if S.isTerminal then 201798 / 100 else 197798 / 100) := by
              unfold vTopLast; ring
            rw [h1', h2']; apply cardVertQ_right_gPt_x_gt hS (2 * S.M - 1) _ _ (by norm_num); split_ifs <;> norm_num
          have hc := (cardVert_leftChain_bounds hS (k := j.val) (by omega) (by omega)).1
          have hd := (cardVert_leftChain_bounds hS (k := j.val + 1) (by omega) (by omega)).1
          change max ((cardVertP S j.val) 0) ((cardVertP S (j.val + 1)) 0) <
                 min ((cardVertP S i.val) 0) ((cardVertP S (i.val + 1)) 0)
          linarith [max_le (le_of_lt hc) (le_of_lt hd), le_min (le_of_lt ha) (le_of_lt hb)]
        · -- `b1 < i.val < b2 - 2`: `v(i, i+1) ≥ vt > vt - 2/1000 ≥ v(j, j+1)`
          apply (disjoint_segment_of_lin_sep (gCoordVLin S.g) ?_).symm
          have ha := (cardVert_topChain_bounds hS (k := i.val) (by omega) (by omega)).2 (by omega) (by omega)
          have hb := (cardVert_topChain_bounds hS (k := i.val + 1) (by omega) (by omega)).2 (by omega) (by omega)
          have hc := (cardVert_leftChain_bounds hS (k := j.val) (by omega) (by omega)).2.2.1
          have hd := (cardVert_leftChain_bounds hS (k := j.val + 1) (by omega) (by omega)).2.2.1
          linarith [max_le hc hd, le_min ha hb]
      · -- `j.val ≥ b2`: `v(j, j+1) ≤ vt - 3900 < vt - 2/1000 ≤ v(T)`
        apply (disjoint_segment_of_lin_sep (gCoordVLin S.g) ?_).symm
        have ha := (cardVert_topChain_bounds hS (k := i.val) (by omega) (by omega)).1
        have hb := (cardVert_topChain_bounds hS (k := i.val + 1) (by omega) (by omega)).1
        have hc := (cardVert_leftChain_bounds hS (k := j.val) (by omega) (by omega)).2.2.2.2 (by omega)
        have hd := (cardVert_leftChain_bounds hS (k := j.val + 1) (by omega) (by omega)).2.2.2.2 (by omega)
        linarith [max_le hc hd, le_min ha hb]
    · -- `i ∈ T` (`v ≥ vt - 2/1000 > 7900`), `j ∈ B` (`v ≤ vBot0 < 70`)
      apply (disjoint_segment_of_lin_sep (gCoordVLin S.g) ?_).symm
      have ha := (cardVert_topChain_bounds hS (k := i.val) (by omega) (by omega)).1
      have hb := (cardVert_topChain_bounds hS (k := i.val + 1) (by omega) (by omega)).1
      have hc := (cardVert_botChain_bounds hS (Or.inr ⟨by omega, hj_lt⟩)).1
      have hd : gCoordVLin S.g (cardVertP S ((j.val + 1) % cardVertCount S)) ≤ (vBot0 S.g : ℝ) := by
        by_cases hjl : j.val + 1 < cardVertCount S
        · rw [hj_next_eq hjl]; exact (cardVert_botChain_bounds hS (Or.inr ⟨by omega, hjl⟩)).1
        · have heq : j.val + 1 = cardVertCount S := by omega
          rw [heq, Nat.mod_self]; exact (cardVert_botChain_bounds hS (Or.inl rfl)).1
      linarith [max_le hc hd, le_min ha hb]
  by_cases hiL : i.val < b4 - 1
  · -- `i ∈ L` (`b2 - 1 ≤ i.val < b4 - 1`)
    by_cases hjL : j.val < b4 - 1
    · rw [hj_next_eq (by omega)]
      exact (cardVert_leftChain_disjoint hS).2 i.val j.val (by omega) hij_gap hjL
    · -- `i ∈ L`, `j ∈ B` (`b4 - 1 ≤ j.val < N`)
      by_cases hi_last : i.val < b4 - 2
      · -- `v(i, i+1) ≥ vBot0 + 2/1000 > vBot0 ≥ v(B)`
        apply (disjoint_segment_of_lin_sep (gCoordVLin S.g) ?_).symm
        have ha := (cardVert_leftChain_bounds hS (k := i.val) (by omega) (by omega)).2.2.2.1 (by omega)
        have hb := (cardVert_leftChain_bounds hS (k := i.val + 1) (by omega) (by omega)).2.2.2.1 (by omega)
        have hc := (cardVert_botChain_bounds hS (Or.inr ⟨by omega, hj_lt⟩)).1
        have hd : gCoordVLin S.g (cardVertP S ((j.val + 1) % cardVertCount S)) ≤ (vBot0 S.g : ℝ) := by
          by_cases hjl : j.val + 1 < cardVertCount S
          · rw [hj_next_eq hjl]; exact (cardVert_botChain_bounds hS (Or.inr ⟨by omega, hjl⟩)).1
          · have heq : j.val + 1 = cardVertCount S := by omega
            rw [heq, Nat.mod_self]; exact (cardVert_botChain_bounds hS (Or.inl rfl)).1
        linarith [max_le hc hd, le_min ha hb]
      · -- `i = b4 - 2`, so `j ≥ b4` (by `hij_gap`)! Separated by `u`: `u(b4-2, b4-1) ≤ uL_ev 0 + 2/1000 < uL_ev 0 + 700 < u(j, j+1)`
        have hi_eq : i.val = b4 - 2 := by omega
        apply disjoint_segment_of_lin_sep (gCoordULin S.g)
        have ha : gCoordULin S.g (cardVertP S i.val) = (uL_ev S.g 0 : ℝ) := by
          rw [hi_eq]; unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
          rw [dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
              dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
              if_pos (by unfold cardB4 at hb4_def; omega), gCoordULin_gPt hg]
        have hb : gCoordULin S.g (cardVertP S (i.val + 1)) = (uL_ev S.g 0 : ℝ) + 2 / 1000 := by
          rw [show i.val + 1 = b4 - 1 by omega]; unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
          rw [dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
              dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
              if_neg (by unfold cardB4 at hb4_def; omega), gCoordULin_gPt hg]; push_cast; rfl
        have hc := ((cardVert_botChain_bounds hS (Or.inr ⟨by omega, hj_lt⟩)).2 (by omega) hj_lt).1
        have hd : (uL_ev S.g 0 : ℝ) + 700 < gCoordULin S.g (cardVertP S ((j.val + 1) % cardVertCount S)) := by
          by_cases hjl : j.val + 1 < cardVertCount S
          · rw [hj_next_eq hjl]
            exact ((cardVert_botChain_bounds hS (Or.inr ⟨by omega, hjl⟩)).2 (by omega) hjl).1
          · have heq : j.val + 1 = cardVertCount S := by omega
            rw [heq, Nat.mod_self]; unfold cardVertP
            rw [cardVertQ_b0 (by omega), dif_pos rfl, gCoordULin_gPt hg]; push_cast
            have huL0 := uL_ev0_bounds hS; have huR0 := uR_ev0_bounds hS; linarith
        linarith [max_le (by linarith : gCoordULin S.g (cardVertP S i.val) ≤ (uL_ev S.g 0 : ℝ) + 2 / 1000) (le_of_eq hb),
                  le_min (le_of_lt hc) (le_of_lt hd)]
  · -- Both `i, j ∈ B` (`b4 - 1 ≤ i.val < j.val < N`):
    have h := cardVert_botChain_disjoint hS (i.val - (b4 - 1)) (j.val - (b4 - 1)) (by omega) (by omega)
    have hi_eq : b4 - 1 + (i.val - (b4 - 1)) = i.val := by omega
    have hj_eq : b4 - 1 + (j.val - (b4 - 1)) = j.val := by omega
    have hi1_eq : (b4 - 1 + (i.val - (b4 - 1)) + 1) % cardVertCount S = i.val + 1 := by
      rw [hi_eq, Nat.mod_eq_of_lt hi1_lt]
    rw [hi1_eq, hi_eq, hj_eq] at h
    exact h

private lemma det_ne_zero_of_gCoord {g : GaussianRat} (hg : g.normSq = 1) {p0 p1 p2 : Plane}
    (h : (gCoordULin g p1 - gCoordULin g p0) * (gCoordVLin g p2 - gCoordVLin g p0) -
         (gCoordVLin g p1 - gCoordVLin g p0) * (gCoordULin g p2 - gCoordULin g p0) ≠ 0) :
    Plane.det (p1 - p0) (p2 - p0) ≠ 0 := by
  rw [det_eq_gCoord hg]
  intro heq; apply h; linarith

private lemma det_comm_ne_zero {a b : Plane} (h : Plane.det b a ≠ 0) : Plane.det a b ≠ 0 := by
  intro h0; apply h; unfold Plane.det at h0 ⊢; linarith

/-- Helper: `gCoordU` and `gCoordV` of `cardVertP S (cardB0 S)` (first vertex after Block 0). -/
private lemma cardVertP_b0_next_uv {S : CardSpec} (hS : ValidCardSpec S) :
    gCoordULin S.g (cardVertP S (cardB0 S)) = (uR_od S.g 1 : ℝ) ∧
    (vTopEv S.g 0 : ℝ) + 3800 < gCoordVLin S.g (cardVertP S (cardB0 S)) := by
  have hg := hS.g_unit
  refine ⟨?_, cardVertP_b0_end_v_gt hS⟩
  by_cases hM : 1 < S.M
  · unfold cardVertP; rw [cardVertQ_b1 le_rfl (by unfold cardB1; omega)]; dsimp only
    rw [Nat.sub_self]; simp only [Nat.zero_mod, Nat.zero_div, add_zero, mul_one, gCoordULin_gPt hg]
  · have hM1 : S.M = 1 := by have := hS.M_ge; omega
    have hb1 : cardB1 S = 0 := by unfold cardB1; omega
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_pos (by omega), hM1, gCoordULin_gPt hg]

/-- Helper: `gCoordU` and `gCoordV` of `cardVertP S (cardB0 S + cardB1 S - 1)` (last vertex before Block 2). -/
private lemma cardVertP_b1_prev_uv {S : CardSpec} (hS : ValidCardSpec S) :
    gCoordULin S.g (cardVertP S (cardB0 S + cardB1 S - 1)) = (uR_od S.g (2 * S.M - 1) : ℝ) ∧
    gCoordVLin S.g (cardVertP S (cardB0 S + cardB1 S - 1)) < (vTopLast S : ℝ) - 3800 := by
  have hg := hS.g_unit
  have hb0 : 5 ≤ cardB0 S := by unfold cardB0; omega
  refine ⟨?_, by have := (cardVert_rightChain_bounds hS (show cardB0 S + cardB1 S - 1 ≤ cardB0 S + cardB1 S by omega)).2.2.2.2 (by omega); linarith⟩
  by_cases hM : 1 < S.M
  · have hb1 : 6 ≤ cardB1 S := by unfold cardB1; omega
    unfold cardVertP; rw [cardVertQ_b1 (by omega) (by omega)]; dsimp only
    have hmod : (cardB0 S + cardB1 S - 1 - cardB0 S) % 6 = 5 := by unfold cardB1; omega
    have hdiv : 1 + (cardB0 S + cardB1 S - 1 - cardB0 S) / 6 = S.M - 1 := by unfold cardB1; omega
    rw [hmod, hdiv]; simp only [gCoordULin_gPt hg]
    congr 2; omega
  · have hM1 : S.M = 1 := by have := hS.M_ge; omega
    have hb1 : cardB1 S = 0 := by unfold cardB1; omega
    unfold cardVertP; rw [cardVertQ_b0 (by omega)]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by unfold cardB0; omega),
        if_neg (by unfold cardB0; omega), if_neg (by unfold cardB0; omega), gCoordULin_gPt hg, hM1]

/-- Helper: `gCoordU` and `gCoordV` of `cardVertP S (b2)` (first vertex after Block 2). -/
private lemma cardVertP_b2_next_uv {S : CardSpec} (hS : ValidCardSpec S) :
    gCoordULin S.g (cardVertP S (cardB0 S + cardB1 S + cardB2 S)) = (uL_od S.g (2 * S.M - 1) : ℝ) ∧
    gCoordVLin S.g (cardVertP S (cardB0 S + cardB1 S + cardB2 S)) < (vTopLast S : ℝ) - 3800 := by
  have hg := hS.g_unit
  have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
  have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
  refine ⟨?_, by have := (cardVert_leftChain_bounds hS (k := cardB0 S + cardB1 S + cardB2 S) (by omega) (by omega)).2.2.2.2 le_rfl; linarith⟩
  by_cases hM : 1 < S.M
  · unfold cardVertP; rw [cardVertQ_b3 le_rfl (by unfold cardB3; omega)]; dsimp only
    rw [Nat.sub_self]; simp only [Nat.zero_mod, Nat.zero_div, Nat.sub_zero, gCoordULin_gPt hg]
    congr 2; omega
  · have hM1 : S.M = 1 := by have := hS.M_ge; omega
    have hb3 : cardB3 S = 0 := by unfold cardB3; omega
    unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
    rw [dif_pos (by omega), gCoordULin_gPt hg, hM1]

/-- Helper: `gCoordU` and `gCoordV` of `cardVertP S (b3 - 1)` (last vertex before Block 4). -/
private lemma cardVertP_b3_prev_uv {S : CardSpec} (hS : ValidCardSpec S) :
    gCoordULin S.g (cardVertP S (cardB0 S + cardB1 S + cardB2 S + cardB3 S - 1)) = (uL_od S.g 1 : ℝ) ∧
    (vTopEv S.g 0 : ℝ) + 3800 < gCoordVLin S.g (cardVertP S (cardB0 S + cardB1 S + cardB2 S + cardB3 S - 1)) := by
  have hg := hS.g_unit
  have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
  by_cases hM : 1 < S.M
  · have hb3 : 6 ≤ cardB3 S := by unfold cardB3; omega
    unfold cardVertP; rw [cardVertQ_b3 (by omega) (by omega)]; dsimp only
    have hmod : (cardB0 S + cardB1 S + cardB2 S + cardB3 S - 1 - (cardB0 S + cardB1 S + cardB2 S)) % 6 = 5 := by
      unfold cardB3; omega
    have hdiv : S.M - 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S - 1 - (cardB0 S + cardB1 S + cardB2 S)) / 6 = 1 := by
      unfold cardB3; omega
    rw [hmod, hdiv]; simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
    exact ⟨trivial, by linarith [vBotEv_sub_vTopEv_ge hS 0]⟩
  · have hM1 : S.M = 1 := by have := hS.M_ge; omega
    have hb3 : cardB3 S = 0 := by unfold cardB3; omega
    rw [show cardB0 S + cardB1 S + cardB2 S + cardB3 S - 1 = cardB0 S + cardB1 S + cardB2 S - 1 by omega,
        cardVertP_b2_sub1_eq, gCoordULin_gPt hg, gCoordVLin_gPt hg, hM1]
    push_cast
    exact ⟨rfl, by linarith [vTopLast_sub_vTopEv_ge hS (show 0 < S.M by omega)]⟩

/-- Non-collinearity at every corner of Block 0 (`0 ≤ k < cardB0 S`). -/
private lemma cardPoly_corner_b0 {S : CardSpec} (hS : ValidCardSpec S) {k : ℕ} (hk : k < cardB0 S) :
    let prev := if k = 0 then cardVertCount S - 1 else k - 1
    Plane.det (cardVertP S prev - cardVertP S k) (cardVertP S (k + 1) - cardVertP S k) ≠ 0 := by
  dsimp only
  have hg := hS.g_unit
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have huR0 := uR_ev0_bounds hS
  have hb0_ge : 5 ≤ cardB0 S := by unfold cardB0; omega
  have hN_eq : cardVertCount S = cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S + 16 * S.inPorts.length := by
    unfold cardVertCount cardB5; omega
  have hlen_in := hS.inPorts_len.1
  apply det_ne_zero_of_gCoord hg
  by_cases hk0 : k = 0
  · subst hk0; rw [if_pos rfl]
    have hprev : gCoordVLin S.g (cardVertP S (cardVertCount S - 1)) = (vBot0 S.g : ℝ) ∧
        gCoordULin S.g (cardVertP S (cardVertCount S - 1)) < (uR_ev S.g 0 : ℝ) - 4700 := by
      have hlt : cardVertCount S - 1 < cardVertCount S := by omega
      have hge : cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S ≤ cardVertCount S - 1 := by omega
      have hu := ((cardVert_botChain_bounds hS (Or.inr ⟨by omega, hlt⟩)).2 hge hlt).2
      have hv : gCoordVLin S.g (cardVertP S (cardVertCount S - 1)) = (vBot0 S.g : ℝ) := by
        unfold cardVertP; rw [cardVertQ_b5 hge hlt]; dsimp only
        have hmod : (cardVertCount S - 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16 = 15 := by omega
        have heq : (⟨(cardVertCount S - 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16,
            Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨15, by omega⟩ := Fin.ext hmod
        rw [heq]; simp only [inPortVertQ, gCoordVLin_gPt hg]
      exact ⟨hv, hu⟩
    have hc : cardVertP S 0 = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vBot0 S.g)).toComplex := by
      unfold cardVertP; rw [cardVertQ_b0 hk, dif_pos rfl]
    have hn : cardVertP S 1 = c2p (gPt S.g (uR_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex := by
      unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_pos rfl]
    rw [hc, hn, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hprev.1]
    push_cast; nlinarith [hprev.2]
  rw [if_neg hk0]
  by_cases hk1 : k = 1
  · subst hk1
    have hp : cardVertP S 0 = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vBot0 S.g)).toComplex := by
      unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_pos rfl]
    have hc : cardVertP S 1 = c2p (gPt S.g (uR_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex := by
      unfold cardVertP; rw [cardVertQ_b0 hk, dif_neg (by omega), dif_pos rfl]
    have hn : gCoordULin S.g (cardVertP S 2) = (uR_ev S.g 0 : ℝ) ∧
        (vBot0 S.g : ℝ) + 2000 < gCoordVLin S.g (cardVertP S 2) := by
      unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_neg (by omega)]
      by_cases hpr : 2 < 2 + 5 * S.rightProbes.length
      · rw [dif_pos hpr]; simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]
        have hh := hS.rightProbes_mem _ (List.getElem_mem (show 0 < S.rightProbes.length by omega))
        have hlo : (3000 : ℝ) ≤ (S.rightProbes[0]'(by omega) : ℝ) := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
        push_cast; exact ⟨trivial, by linarith [(rightProbe_gCoord_bounds hS hh).2.2.1]⟩
      · rw [dif_neg hpr, if_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
    rw [hp, hc, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn.1]
    push_cast; nlinarith [hn.2]
  by_cases hpr : k < 2 + 5 * S.rightProbes.length
  · set p := (k - 2) / 5 with hp_def
    set r := (k - 2) % 5 with hr_def
    have hp_lt : p < S.rightProbes.length := by omega
    have hr_lt : r < 5 := Nat.mod_lt _ (by omega)
    set h := S.rightProbes[p]'hp_lt
    have hh := hS.rightProbes_mem h (List.getElem_mem _)
    have hlo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
    have hhi : (h : ℝ) ≤ 4000 := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
    obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := rightProbe_gCoord_bounds hS hh
    have hdm := Nat.div_add_mod (k - 2) 5
    have hpk_sub : ∀ k' (r' : Fin 5), k' - 2 = 5 * p + r'.1 → 2 ≤ k' →
        cardVertP S k' = c2p (rightProbeVertQ S.g S.rightProbeX h r').toComplex := by
      intro k' r' hkeq hk2
      have hklt : k' < cardB0 S := by unfold cardB0; omega
      have hpr' : k' < 2 + 5 * S.rightProbes.length := by omega
      unfold cardVertP; rw [cardVertQ_b0 hklt, dif_neg (by omega), dif_neg (by omega), dif_pos hpr']
      have hdiv : (k' - 2) / 5 = p := by omega
      have hmod : (k' - 2) % 5 = r'.1 := by omega
      congr 2; simp only [h, hdiv]; congr 1; exact Fin.ext hmod
    interval_cases r
    · -- sub 0: prev has `u = uR_ev 0, v < vTip - 2`; curr `(uR_ev 0, vTip - 2)`; next `(uTip - 1, vTip - 2)`
      have hc := hpk_sub k ⟨0, by omega⟩ (by dsimp; omega) (by omega)
      have hn := hpk_sub (k + 1) ⟨1, by omega⟩ (by dsimp; omega) (by omega)
      have hp_uv : gCoordULin S.g (cardVertP S (k - 1)) = (uR_ev S.g 0 : ℝ) ∧
          gCoordVLin S.g (cardVertP S (k - 1)) < (gCoordV S.g ⟨S.rightProbeX, h⟩ : ℝ) - 2 := by
        by_cases hp0 : p = 0
        · have hk2 : k - 1 = 1 := by omega
          rw [hk2]; unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_pos rfl,
              gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
        · have hp1 : p - 1 < S.rightProbes.length := by omega
          have hkprev : k - 1 < 2 + 5 * S.rightProbes.length := by omega
          unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hkprev]
          have hdiv : (k - 1 - 2) / 5 = p - 1 := by omega
          have hmod : (k - 1 - 2) % 5 = 4 := by omega
          have hpw := List.pairwise_iff_getElem.mp hS.rightProbes_sorted (p - 1) p hp1 hp_lt (by omega)
          have hsep : (S.rightProbes[p - 1]'hp1 : ℝ) + 500 ≤ (h : ℝ) := by exact_mod_cast hpw
          have hpb1 := rightProbe_gCoord_bounds hS (hS.rightProbes_mem _ (List.getElem_mem hp1))
          have heq : rightProbeVertQ S.g S.rightProbeX (S.rightProbes[(k - 1 - 2) / 5]'(by omega))
              ⟨(k - 1 - 2) % 5, Nat.mod_lt _ (by omega)⟩ =
              rightProbeVertQ S.g S.rightProbeX (S.rightProbes[p - 1]'hp1) ⟨4, by omega⟩ := by
            simp only [hdiv]; congr 1; exact Fin.ext hmod
          rw [heq]; simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨trivial, by linarith [hpb1.2.2.2]⟩
      rw [hc, hn]; simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
      push_cast; nlinarith [hp_uv.2]
    · -- sub 1: `(uR_ev 0, vTip - 2) → (uTip - 1, vTip - 2) → (uTip, vTip)`
      rw [hpk_sub (k - 1) ⟨0, by omega⟩ (by dsimp; omega) (by omega),
          hpk_sub k ⟨1, by omega⟩ (by dsimp; omega) (by omega),
          hpk_sub (k + 1) ⟨2, by omega⟩ (by dsimp; omega) (by omega)]
      simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_c2p, gCoordVLin_c2p]
      push_cast; nlinarith
    · -- sub 2: `(uTip - 1, vTip - 2) → (uTip, vTip) → (uTip - 1, vTip + 2)`
      rw [hpk_sub (k - 1) ⟨1, by omega⟩ (by dsimp; omega) (by omega),
          hpk_sub k ⟨2, by omega⟩ (by dsimp; omega) (by omega),
          hpk_sub (k + 1) ⟨3, by omega⟩ (by dsimp; omega) (by omega)]
      simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_c2p, gCoordVLin_c2p]
      push_cast; norm_num
    · -- sub 3: `(uTip, vTip) → (uTip - 1, vTip + 2) → (uR_ev 0, vTip + 2)`
      rw [hpk_sub (k - 1) ⟨2, by omega⟩ (by dsimp; omega) (by omega),
          hpk_sub k ⟨3, by omega⟩ (by dsimp; omega) (by omega),
          hpk_sub (k + 1) ⟨4, by omega⟩ (by dsimp; omega) (by omega)]
      simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_c2p, gCoordVLin_c2p]
      push_cast; nlinarith
    · -- sub 4: prev `(uTip - 1, vTip + 2)`, curr `(uR_ev 0, vTip + 2)`, next `(uR_ev 0, v_next > vTip + 2)`
      have hp' := hpk_sub (k - 1) ⟨3, by omega⟩ (by dsimp; omega) (by omega)
      have hc := hpk_sub k ⟨4, by omega⟩ (by dsimp; omega) (by omega)
      have hn_uv : gCoordULin S.g (cardVertP S (k + 1)) = (uR_ev S.g 0 : ℝ) ∧
          (gCoordV S.g ⟨S.rightProbeX, h⟩ : ℝ) + 2 < gCoordVLin S.g (cardVertP S (k + 1)) := by
        unfold cardVertP; rw [cardVertQ_b0 (by unfold cardB0; omega), dif_neg (by omega), dif_neg (by omega)]
        by_cases hpr1 : k + 1 < 2 + 5 * S.rightProbes.length
        · rw [dif_pos hpr1]
          have hdiv : (k + 1 - 2) / 5 = p + 1 := by omega
          have hmod : (k + 1 - 2) % 5 = 0 := by omega
          have hp1 : p + 1 < S.rightProbes.length := by omega
          have hpw := List.pairwise_iff_getElem.mp hS.rightProbes_sorted p (p + 1) hp_lt hp1 (by omega)
          have hsep : (h : ℝ) + 500 ≤ (S.rightProbes[p + 1]'hp1 : ℝ) := by exact_mod_cast hpw
          have hpb1 := rightProbe_gCoord_bounds hS (hS.rightProbes_mem _ (List.getElem_mem hp1))
          have heq : rightProbeVertQ S.g S.rightProbeX (S.rightProbes[(k + 1 - 2) / 5]'(by omega))
              ⟨(k + 1 - 2) % 5, Nat.mod_lt _ (by omega)⟩ =
              rightProbeVertQ S.g S.rightProbeX (S.rightProbes[p + 1]'hp1) ⟨0, by omega⟩ := by
            simp only [hdiv]; congr 1; exact Fin.ext hmod
          rw [heq]; simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨trivial, by linarith [hpb1.2.2.1]⟩
        · rw [dif_neg hpr1, if_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
      rw [hp', hc]; simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
      push_cast; nlinarith [hn_uv.2]
  · -- End of Block 0: `k ∈ {2+5rp, 3+5rp, 4+5rp}`
    by_cases hk2 : k = 2 + 5 * S.rightProbes.length
    · have hp_uv : gCoordULin S.g (cardVertP S (k - 1)) = (uR_ev S.g 0 : ℝ) ∧
          gCoordVLin S.g (cardVertP S (k - 1)) < (vTopEv S.g 0 : ℝ) - 2 / 1000 := by
        unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega)]
        by_cases h1 : k - 1 = 1
        · rw [dif_pos h1, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
        · rw [dif_neg h1, dif_pos (by omega)]
          have hp1 : (k - 1 - 2) / 5 < S.rightProbes.length := by omega
          have hmod : (k - 1 - 2) % 5 = 4 := by omega
          have hh := hS.rightProbes_mem _ (List.getElem_mem hp1)
          have hhi : (S.rightProbes[(k - 1 - 2) / 5]'hp1 : ℝ) ≤ 4000 := by rcases hh with h' | h' | h' <;> (rw [h']; norm_num)
          have hpb := rightProbe_gCoord_bounds hS hh
          have heq : (⟨(k - 1 - 2) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨4, by omega⟩ := Fin.ext hmod
          rw [heq]; simp only [rightProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨trivial, by linarith [hpb.2.2.2]⟩
      have hc : cardVertP S k = c2p (gPt S.g (uR_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
        unfold cardVertP; rw [cardVertQ_b0 hk, dif_neg hk0, dif_neg hk1, dif_neg hpr, if_pos hk2]
      have hn : cardVertP S (k + 1) = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vTopEv S.g 0)).toComplex := by
        unfold cardVertP; rw [cardVertQ_b0 (by unfold cardB0; omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hc, hn, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
      push_cast; nlinarith [hp_uv.2]
    · by_cases hk3 : k = 3 + 5 * S.rightProbes.length
      · have hp : cardVertP S (k - 1) = c2p (gPt S.g (uR_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
          unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), if_pos (by omega)]
        have hc : cardVertP S k = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vTopEv S.g 0)).toComplex := by
          unfold cardVertP; rw [cardVertQ_b0 hk, dif_neg hk0, dif_neg hk1, dif_neg hpr, if_neg hk2, if_pos hk3]
        have hn : cardVertP S (k + 1) = c2p (gPt S.g (uR_od S.g 1) (vTopEv S.g 0)).toComplex := by
          unfold cardVertP; rw [cardVertQ_b0 (by unfold cardB0; omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hp, hc, hn, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg,
            gCoordULin_gPt hg, gCoordVLin_gPt hg]
        have hu := uR_ev_gt_uR_od hS (show (1 : ℕ) = 0 + 1 ∨ 0 = 1 + 1 by left; rfl)
        push_cast; nlinarith
      · have hk4 : k = 4 + 5 * S.rightProbes.length := by unfold cardB0 at hk; omega
        have hp : cardVertP S (k - 1) = c2p (gPt S.g (uR_ev S.g 0 - 2 / 1000) (vTopEv S.g 0)).toComplex := by
          unfold cardVertP; rw [cardVertQ_b0 (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hc : cardVertP S k = c2p (gPt S.g (uR_od S.g 1) (vTopEv S.g 0)).toComplex := by
          unfold cardVertP; rw [cardVertQ_b0 hk, dif_neg hk0, dif_neg hk1, dif_neg hpr, if_neg hk2, if_neg hk3]
        have hn := cardVertP_b0_next_uv hS
        rw [show k + 1 = cardB0 S by unfold cardB0; omega, hp, hc,
            gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn.1]
        have hu := uR_ev_gt_uR_od hS (show (1 : ℕ) = 0 + 1 ∨ 0 = 1 + 1 by left; rfl)
        push_cast; nlinarith [hn.2]

/-- Non-collinearity at every corner of Block 1 (`b0 ≤ k < b0 + b1`). -/
private lemma cardPoly_corner_b1 {S : CardSpec} (hS : ValidCardSpec S) {k : ℕ}
    (hk0 : cardB0 S ≤ k) (hk1 : k < cardB0 S + cardB1 S) :
    Plane.det (cardVertP S (k - 1) - cardVertP S k) (cardVertP S (k + 1) - cardVertP S k) ≠ 0 := by
  have hg := hS.g_unit
  set j := k - cardB0 S with hj_def
  set m := 1 + j / 6 with hm_def
  set r := j % 6 with hr_def
  have hm_lt : m < S.M := by unfold cardB1 at hk1; omega
  have hr_lt : r < 6 := Nat.mod_lt _ (by omega)
  have hvdiff := vTopEv_sub_vBotEv (S := S) (2 * m)
  have hdm := Nat.div_add_mod j 6
  have hpk : ∀ k', cardB0 S ≤ k' → k' < cardB0 S + cardB1 S →
      cardVertP S k' = c2p (
        let j' := k' - cardB0 S; let m' := 1 + j' / 6
        match j' % 6 with
        | 0 => gPt S.g (uR_od S.g (2 * m' - 1)) (vBotEv S.g (2 * m'))
        | 1 => gPt S.g (uR_ev S.g (2 * m') - 2 / 1000) (vBotEv S.g (2 * m'))
        | 2 => gPt S.g (uR_ev S.g (2 * m')) (vBotEv S.g (2 * m') + 2 / 1000)
        | 3 => gPt S.g (uR_ev S.g (2 * m')) (vTopEv S.g (2 * m') - 2 / 1000)
        | 4 => gPt S.g (uR_ev S.g (2 * m') - 2 / 1000) (vTopEv S.g (2 * m'))
        | _ => gPt S.g (uR_od S.g (2 * m' + 1)) (vTopEv S.g (2 * m'))).toComplex :=
    fun k' ha hb => by unfold cardVertP; rw [cardVertQ_b1 ha hb]
  apply det_ne_zero_of_gCoord hg
  interval_cases r
  · -- r = 0: prev `(uR_od (2m-1), vTopEv (2m-2))`, curr `(uR_od (2m-1), vBotEv (2m))`, next `(uR_ev (2m) - 2/1000, vBotEv (2m))`
    have hp_uv : gCoordULin S.g (cardVertP S (k - 1)) = (uR_od S.g (2 * m - 1) : ℝ) ∧
        gCoordVLin S.g (cardVertP S (k - 1)) < (vBotEv S.g (2 * m) : ℝ) - 3800 := by
      by_cases hj0 : j = 0
      · have hm1 : m = 1 := by omega
        have hk_eq : k - 1 = cardB0 S - 1 := by omega
        rw [hk_eq, hm1]; unfold cardVertP; rw [cardVertQ_b0 (by unfold cardB0; omega)]
        rw [dif_neg (by unfold cardB0; omega), dif_neg (by unfold cardB0; omega),
            dif_neg (by unfold cardB0; omega), if_neg (by unfold cardB0; omega),
            if_neg (by unfold cardB0; omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]
        exact ⟨rfl, by linarith [vBotEv_sub_vTopEv_ge hS 0]⟩
      · rw [hpk (k - 1) (by omega) (by omega)]; dsimp only
        rw [show (k - 1 - cardB0 S) % 6 = 5 by omega, show 1 + (k - 1 - cardB0 S) / 6 = m - 1 by omega]
        simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
        have hstep := vBotEv_sub_vTopEv_ge hS (m - 1)
        have h1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
        have h2 : m - 1 + 1 = m := by omega
        rw [h2] at hstep; rw [h1]
        exact ⟨rfl, by linarith⟩
    rw [hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB1 at hk1 ⊢; omega)]; dsimp only
    rw [show (k - cardB0 S) % 6 = 0 by omega, show (k + 1 - cardB0 S) % 6 = 1 by omega,
        show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
    have hu := uR_ev_gt_uR_od hS (show 2 * m - 1 = 2 * m + 1 ∨ 2 * m = (2 * m - 1) + 1 by right; omega)
    push_cast; nlinarith [hp_uv.2]
  · -- r = 1
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB1 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - cardB0 S) % 6 = 0 by omega, show (k - cardB0 S) % 6 = 1 by omega,
        show (k + 1 - cardB0 S) % 6 = 2 by omega, show 1 + (k - 1 - cardB0 S) / 6 = m by omega,
        show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
    have hu := uR_ev_gt_uR_od hS (show 2 * m - 1 = 2 * m + 1 ∨ 2 * m = (2 * m - 1) + 1 by right; omega)
    push_cast; nlinarith
  · -- r = 2
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB1 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - cardB0 S) % 6 = 1 by omega, show (k - cardB0 S) % 6 = 2 by omega,
        show (k + 1 - cardB0 S) % 6 = 3 by omega, show 1 + (k - 1 - cardB0 S) / 6 = m by omega,
        show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; nlinarith
  · -- r = 3
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB1 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - cardB0 S) % 6 = 2 by omega, show (k - cardB0 S) % 6 = 3 by omega,
        show (k + 1 - cardB0 S) % 6 = 4 by omega, show 1 + (k - 1 - cardB0 S) / 6 = m by omega,
        show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; nlinarith
  · -- r = 4
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB1 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - cardB0 S) % 6 = 3 by omega, show (k - cardB0 S) % 6 = 4 by omega,
        show (k + 1 - cardB0 S) % 6 = 5 by omega, show 1 + (k - 1 - cardB0 S) / 6 = m by omega,
        show 1 + (k - cardB0 S) / 6 = m by omega, show 1 + (k + 1 - cardB0 S) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
    have hu := uR_ev_gt_uR_od hS (show 2 * m + 1 = 2 * m + 1 ∨ 2 * m = (2 * m + 1) + 1 by left; rfl)
    push_cast; nlinarith
  · -- r = 5: prev `(uR_ev (2m) - 2/1000, vTopEv (2m))`, curr `(uR_od (2m+1), vTopEv (2m))`, next `(uR_od (2m+1), v_next > vTopEv (2m) + 3800)`
    have hn_uv : gCoordULin S.g (cardVertP S (k + 1)) = (uR_od S.g (2 * m + 1) : ℝ) ∧
        (vTopEv S.g (2 * m) : ℝ) + 3800 < gCoordVLin S.g (cardVertP S (k + 1)) := by
      by_cases hlt : k + 1 < cardB0 S + cardB1 S
      · rw [hpk (k + 1) (by omega) hlt]; dsimp only
        rw [show (k + 1 - cardB0 S) % 6 = 0 by omega, show 1 + (k + 1 - cardB0 S) / 6 = m + 1 by omega]
        simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
        have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h1]; exact ⟨rfl, by linarith [vBotEv_sub_vTopEv_ge hS m]⟩
      · have heq : k + 1 = cardB0 S + cardB1 S := by omega
        have hm_last : 2 * m + 1 = 2 * S.M - 1 := by unfold cardB1 at hk1 hlt; omega
        rw [heq]; unfold cardVertP; rw [cardVertQ_b2 le_rfl (by unfold cardB2; omega)]; dsimp only
        rw [dif_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg, hm_last]; push_cast
        exact ⟨rfl, by linarith [vTopLast_sub_vTopEv_ge hS hm_lt]⟩
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1]; dsimp only
    rw [show (k - 1 - cardB0 S) % 6 = 4 by omega, show (k - cardB0 S) % 6 = 5 by omega,
        show 1 + (k - 1 - cardB0 S) / 6 = m by omega, show 1 + (k - cardB0 S) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
    have hu := uR_ev_gt_uR_od hS (show 2 * m + 1 = 2 * m + 1 ∨ 2 * m = (2 * m + 1) + 1 by left; rfl)
    push_cast; nlinarith [hn_uv.2]

/-- Non-collinearity at every corner of Block 2 (`b1 ≤ k < b2`). -/
private lemma cardPoly_corner_b2 {S : CardSpec} (hS : ValidCardSpec S) {k : ℕ}
    (hk0 : cardB0 S + cardB1 S ≤ k) (hk1 : k < cardB0 S + cardB1 S + cardB2 S) :
    Plane.det (cardVertP S (k - 1) - cardVertP S k) (cardVertP S (k + 1) - cardVertP S k) ≠ 0 := by
  have hg := hS.g_unit
  set b1 := cardB0 S + cardB1 S with hb1_def
  set j := k - b1 with hj_def
  have hb0_ge : 5 ≤ cardB0 S := by unfold cardB0; omega
  have huR_eq : (uR_od S.g (2 * S.M - 1) : ℝ) = (slabU S.g (2 * S.M - 1) : ℝ) + 300098 / 100 := by
    unfold uR_od; push_cast; rfl
  have huL_eq : (uL_od S.g (2 * S.M - 1) : ℝ) = (slabU S.g (2 * S.M - 1) : ℝ) - 300098 / 100 := by
    unfold uL_od; push_cast; rfl
  have hvp_port : ∀ (q : ℕ) (hq : q < S.outPorts.length) (a : ℕ) (ha : a < 16),
      cardVertP S (b1 + (2 + 16 * q + a)) =
        c2p (outPortVertQ S.g (vTopLast S) (S.outPorts[q]'hq) ⟨a, ha⟩).toComplex := by
    intro q hq a ha
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hdiv : (b1 + (2 + 16 * q + a) - (cardB0 S + cardB1 S) - 2) / 16 = q := by omega
    have hmod : (b1 + (2 + 16 * q + a) - (cardB0 S + cardB1 S) - 2) % 16 = a := by omega
    congr 2; simp only [hdiv]; congr 1; exact Fin.ext hmod
  have hvp0 : cardVertP S b1 = c2p (gPt S.g (uR_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only; rw [dif_pos (by omega)]
  have hvp1 : cardVertP S (b1 + 1) = c2p (gPt S.g (uR_od S.g (2 * S.M - 1) - 2 / 1000) (vTopLast S)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_pos (by omega)]
  have hvp_e1 : cardVertP S (b1 + (2 + 16 * S.outPorts.length)) =
      c2p (gPt S.g (uL_od S.g (2 * S.M - 1) + 2 / 1000) (vTopLast S)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
  have hvp_e2 : cardVertP S (b1 + (3 + 16 * S.outPorts.length)) =
      c2p (gPt S.g (uL_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex := by
    unfold cardVertP; rw [cardVertQ_b2 (by omega) (by unfold cardB2; omega)]; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  by_cases hj0 : j = 0
  · apply det_ne_zero_of_gCoord hg
    have hp := cardVertP_b1_prev_uv hS
    rw [show k - 1 = cardB0 S + cardB1 S - 1 by omega, show k = b1 by omega, show b1 + 1 = b1 + 1 from rfl,
        hvp0, hvp1, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp.1]
    push_cast; nlinarith [hp.2]
  by_cases hj1 : j = 1
  · apply det_ne_zero_of_gCoord hg
    have hn_uv : gCoordVLin S.g (cardVertP S (b1 + 2)) = (vTopLast S : ℝ) ∧
        gCoordULin S.g (cardVertP S (b1 + 2)) < (uR_od S.g (2 * S.M - 1) : ℝ) - 4700 := by
      by_cases hlen : 0 < S.outPorts.length
      · rw [show b1 + 2 = b1 + (2 + 16 * 0 + 0) by omega, hvp_port 0 hlen 0 (by omega)]
        simp only [outPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
        have hu := (validCardSpec_outPort_u_bounds hS (List.getElem_mem hlen)).2
        exact ⟨trivial, by linarith⟩
      · have hlen0 : S.outPorts.length = 0 := by omega
        rw [show b1 + 2 = b1 + (2 + 16 * S.outPorts.length) by omega, hvp_e1, gCoordULin_gPt hg, gCoordVLin_gPt hg]
        push_cast; exact ⟨rfl, by linarith⟩
    rw [show k - 1 = b1 by omega, show k = b1 + 1 by omega, show b1 + 1 + 1 = b1 + 2 by omega,
        hvp0, hvp1, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
    push_cast; nlinarith [hn_uv.2]
  by_cases hpo : j < 2 + 16 * S.outPorts.length
  · set q := (j - 2) / 16 with hq_def
    set a := (j - 2) % 16 with ha_def
    have hq : q < S.outPorts.length := by omega
    have ha : a < 16 := Nat.mod_lt _ (by omega)
    have hdm := Nat.div_add_mod (j - 2) 16
    have hpt : S.outPorts[q]'hq ∈ S.outPorts := List.getElem_mem hq
    have hhv := validCardSpec_outPort_hvTop hS hpt
    have hpu := validCardSpec_outPort_u_bounds hS hpt
    by_cases ha0 : a = 0
    · apply det_ne_zero_of_gCoord hg
      have hp_uv : gCoordVLin S.g (cardVertP S (k - 1)) = (vTopLast S : ℝ) ∧
          (gCoordU S.g (S.outPorts[q]'hq).apex : ℝ) - 1202 / 100 + 100 < gCoordULin S.g (cardVertP S (k - 1)) := by
        by_cases hq0 : q = 0
        · rw [show k - 1 = b1 + 1 by omega, hvp1, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨rfl, by linarith [hpu.2]⟩
        · have hqp : q - 1 < S.outPorts.length := by omega
          rw [show k - 1 = b1 + (2 + 16 * (q - 1) + 15) by omega, hvp_port (q - 1) hqp 15 (by omega)]
          simp only [outPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          have hsep := validCardSpec_outPorts_sep hS hqp hq (by omega)
          exact ⟨trivial, by linarith⟩
      have hc : cardVertP S k = c2p (outPortVertQ S.g (vTopLast S) (S.outPorts[q]'hq) ⟨0, by omega⟩).toComplex := by
        rw [show k = b1 + (2 + 16 * q + 0) by omega, hvp_port q hq 0 (by omega)]
      have hn : cardVertP S (k + 1) = c2p (outPortVertQ S.g (vTopLast S) (S.outPorts[q]'hq) ⟨1, by omega⟩).toComplex := by
        rw [show k + 1 = b1 + (2 + 16 * q + 1) by omega, hvp_port q hq 1 (by omega)]
      rw [hc, hn]; simp only [outPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
      push_cast; nlinarith [hp_uv.2, hhv.2]
    · by_cases ha15 : a = 15
      · apply det_ne_zero_of_gCoord hg
        have hn_uv : gCoordVLin S.g (cardVertP S (k + 1)) = (vTopLast S : ℝ) ∧
            gCoordULin S.g (cardVertP S (k + 1)) + 100 < (gCoordU S.g (S.outPorts[q]'hq).apex : ℝ) - 2998 / 100 := by
          by_cases hqn : q + 1 < S.outPorts.length
          · rw [show k + 1 = b1 + (2 + 16 * (q + 1) + 0) by omega, hvp_port (q + 1) hqn 0 (by omega)]
            simp only [outPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
            have hsep := validCardSpec_outPorts_sep hS hq hqn (by omega)
            exact ⟨trivial, by linarith⟩
          · rw [show k + 1 = b1 + (2 + 16 * S.outPorts.length) by omega, hvp_e1, gCoordULin_gPt hg, gCoordVLin_gPt hg]
            push_cast; exact ⟨rfl, by linarith [hpu.1]⟩
        have hp' : cardVertP S (k - 1) = c2p (outPortVertQ S.g (vTopLast S) (S.outPorts[q]'hq) ⟨14, by omega⟩).toComplex := by
          rw [show k - 1 = b1 + (2 + 16 * q + 14) by omega, hvp_port q hq 14 (by omega)]
        have hc : cardVertP S k = c2p (outPortVertQ S.g (vTopLast S) (S.outPorts[q]'hq) ⟨15, by omega⟩).toComplex := by
          rw [show k = b1 + (2 + 16 * q + 15) by omega, hvp_port q hq 15 (by omega)]
        rw [hp', hc]; simp only [outPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
        push_cast; nlinarith [hn_uv.2, hhv.2]
      · -- Internal corner `1 ≤ a ≤ 14`: already proved in `outPort_module_simple`!
        have hms := outPort_module_simple (hS.outPorts_props _ hpt).2.2 hhv
        have hc := hms.2.2.1 ⟨a, ha⟩ (by dsimp; omega) (by dsimp; omega)
        rw [show k - 1 = b1 + (2 + 16 * q + (a - 1)) by omega,
            show k = b1 + (2 + 16 * q + a) by omega,
            show b1 + (2 + 16 * q + a) + 1 = b1 + (2 + 16 * q + (a + 1)) by omega,
            hvp_port q hq (a - 1) (by omega), hvp_port q hq a ha, hvp_port q hq (a + 1) (by omega)]
        exact det_comm_ne_zero hc
  · by_cases hje1 : j = 2 + 16 * S.outPorts.length
    · apply det_ne_zero_of_gCoord hg
      have hp_uv : gCoordVLin S.g (cardVertP S (k - 1)) = (vTopLast S : ℝ) ∧
          (uL_od S.g (2 * S.M - 1) : ℝ) + 700 < gCoordULin S.g (cardVertP S (k - 1)) := by
        by_cases hlen : 0 < S.outPorts.length
        · have hql : S.outPorts.length - 1 < S.outPorts.length := by omega
          rw [show k - 1 = b1 + (2 + 16 * (S.outPorts.length - 1) + 15) by omega,
              hvp_port (S.outPorts.length - 1) hql 15 (by omega)]
          simp only [outPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          have hpu := (validCardSpec_outPort_u_bounds hS (List.getElem_mem hql)).1
          exact ⟨trivial, by linarith⟩
        · rw [show k - 1 = b1 + 1 by omega, hvp1, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨rfl, by linarith⟩
      have hc : cardVertP S k = c2p (gPt S.g (uL_od S.g (2 * S.M - 1) + 2 / 1000) (vTopLast S)).toComplex := by
        rw [show k = b1 + (2 + 16 * S.outPorts.length) by omega, hvp_e1]
      have hn : cardVertP S (k + 1) = c2p (gPt S.g (uL_od S.g (2 * S.M - 1)) (vTopLast S - 2 / 1000)).toComplex := by
        rw [show k + 1 = b1 + (3 + 16 * S.outPorts.length) by omega, hvp_e2]
      rw [hc, hn, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
      push_cast; nlinarith [hp_uv.2]
    · apply det_ne_zero_of_gCoord hg
      have hje2 : j = 3 + 16 * S.outPorts.length := by unfold cardB2 at hk1; omega
      have hn := cardVertP_b2_next_uv hS
      rw [show k - 1 = b1 + (2 + 16 * S.outPorts.length) by omega,
          show k = b1 + (3 + 16 * S.outPorts.length) by omega,
          show b1 + (3 + 16 * S.outPorts.length) + 1 = cardB0 S + cardB1 S + cardB2 S by unfold cardB2; omega,
          hvp_e1, hvp_e2, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn.1]
      push_cast; nlinarith [hn.2]

/-- Non-collinearity at every corner of Block 3 (`b2 ≤ k < b3`). -/
private lemma cardPoly_corner_b3 {S : CardSpec} (hS : ValidCardSpec S) {k : ℕ}
    (hk0 : cardB0 S + cardB1 S + cardB2 S ≤ k) (hk1 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S) :
    Plane.det (cardVertP S (k - 1) - cardVertP S k) (cardVertP S (k + 1) - cardVertP S k) ≠ 0 := by
  have hg := hS.g_unit
  set b2 := cardB0 S + cardB1 S + cardB2 S with hb2_def
  set j := k - b2 with hj_def
  set m := S.M - 1 - j / 6 with hm_def
  set r := j % 6 with hr_def
  have hm_lt : m < S.M := by have := hS.M_ge; omega
  have hm_ge : 1 ≤ m := by unfold cardB3 at hk1; omega
  have hr_lt : r < 6 := Nat.mod_lt _ (by omega)
  have hvdiff := vTopEv_sub_vBotEv (S := S) (2 * m)
  have hdm := Nat.div_add_mod j 6
  have hpk : ∀ k', b2 ≤ k' → k' < b2 + cardB3 S →
      cardVertP S k' = c2p (
        let j' := k' - b2; let m' := S.M - 1 - j' / 6
        match j' % 6 with
        | 0 => gPt S.g (uL_od S.g (2 * m' + 1)) (vTopEv S.g (2 * m'))
        | 1 => gPt S.g (uL_ev S.g (2 * m') + 2 / 1000) (vTopEv S.g (2 * m'))
        | 2 => gPt S.g (uL_ev S.g (2 * m')) (vTopEv S.g (2 * m') - 2 / 1000)
        | 3 => gPt S.g (uL_ev S.g (2 * m')) (vBotEv S.g (2 * m') + 2 / 1000)
        | 4 => gPt S.g (uL_ev S.g (2 * m') + 2 / 1000) (vBotEv S.g (2 * m'))
        | _ => gPt S.g (uL_od S.g (2 * m' - 1)) (vBotEv S.g (2 * m'))).toComplex :=
    fun k' ha hb => by unfold cardVertP; rw [cardVertQ_b3 (by omega) (by omega)]
  apply det_ne_zero_of_gCoord hg
  interval_cases r
  · -- r = 0
    have hp_uv : gCoordULin S.g (cardVertP S (k - 1)) = (uL_od S.g (2 * m + 1) : ℝ) ∧
        (vTopEv S.g (2 * m) : ℝ) + 3800 < gCoordVLin S.g (cardVertP S (k - 1)) := by
      by_cases hj0 : j = 0
      · have hm_eq : 2 * m + 1 = 2 * S.M - 1 := by omega
        rw [show k - 1 = cardB0 S + cardB1 S + cardB2 S - 1 by omega, cardVertP_b2_sub1_eq,
            gCoordULin_gPt hg, gCoordVLin_gPt hg, hm_eq]; push_cast
        exact ⟨rfl, by linarith [vTopLast_sub_vTopEv_ge hS hm_lt]⟩
      · rw [hpk (k - 1) (by omega) (by omega)]; dsimp only
        rw [show (k - 1 - b2) % 6 = 5 by omega, show S.M - 1 - (k - 1 - b2) / 6 = m + 1 by omega]
        simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
        have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h1]; exact ⟨rfl, by linarith [vBotEv_sub_vTopEv_ge hS m]⟩
    rw [hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB3 at hk1 ⊢; omega)]; dsimp only
    rw [show (k - b2) % 6 = 0 by omega, show (k + 1 - b2) % 6 = 1 by omega,
        show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
    have hu := uL_ev_lt_uL_od hS (show 2 * m + 1 = 2 * m + 1 ∨ 2 * m = (2 * m + 1) + 1 by left; rfl)
    push_cast; nlinarith [hp_uv.2]
  · -- r = 1
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB3 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - b2) % 6 = 0 by omega, show (k - b2) % 6 = 1 by omega,
        show (k + 1 - b2) % 6 = 2 by omega, show S.M - 1 - (k - 1 - b2) / 6 = m by omega,
        show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
    have hu := uL_ev_lt_uL_od hS (show 2 * m + 1 = 2 * m + 1 ∨ 2 * m = (2 * m + 1) + 1 by left; rfl)
    push_cast; nlinarith
  · -- r = 2
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB3 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - b2) % 6 = 1 by omega, show (k - b2) % 6 = 2 by omega,
        show (k + 1 - b2) % 6 = 3 by omega, show S.M - 1 - (k - 1 - b2) / 6 = m by omega,
        show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; nlinarith
  · -- r = 3
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB3 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - b2) % 6 = 2 by omega, show (k - b2) % 6 = 3 by omega,
        show (k + 1 - b2) % 6 = 4 by omega, show S.M - 1 - (k - 1 - b2) / 6 = m by omega,
        show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; nlinarith
  · -- r = 4
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1, hpk (k + 1) (by omega) (by unfold cardB3 at hk1 ⊢; omega)]
    dsimp only
    rw [show (k - 1 - b2) % 6 = 3 by omega, show (k - b2) % 6 = 4 by omega,
        show (k + 1 - b2) % 6 = 5 by omega, show S.M - 1 - (k - 1 - b2) / 6 = m by omega,
        show S.M - 1 - (k - b2) / 6 = m by omega, show S.M - 1 - (k + 1 - b2) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
    have hu := uL_ev_lt_uL_od hS (show 2 * m - 1 = 2 * m + 1 ∨ 2 * m = (2 * m - 1) + 1 by right; omega)
    push_cast; nlinarith
  · -- r = 5
    have hn_uv : gCoordULin S.g (cardVertP S (k + 1)) = (uL_od S.g (2 * m - 1) : ℝ) ∧
        gCoordVLin S.g (cardVertP S (k + 1)) < (vBotEv S.g (2 * m) : ℝ) - 3800 := by
      by_cases hlt : k + 1 < b2 + cardB3 S
      · rw [hpk (k + 1) (by omega) hlt]; dsimp only
        rw [show (k + 1 - b2) % 6 = 0 by omega, show S.M - 1 - (k + 1 - b2) / 6 = m - 1 by omega]
        simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg]
        have hstep := vBotEv_sub_vTopEv_ge hS (m - 1)
        have h1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
        have h2 : m - 1 + 1 = m := by omega
        rw [h2] at hstep; rw [h1]; exact ⟨rfl, by linarith⟩
      · have heq : k + 1 = b2 + cardB3 S := by omega
        have hm1 : m = 1 := by unfold cardB3 at hk1 hlt; omega
        rw [heq, hm1]; unfold cardVertP; rw [cardVertQ_b4 (by omega) (by unfold cardB4; omega)]; dsimp only
        rw [dif_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]
        exact ⟨rfl, by linarith [vBotEv_sub_vTopEv_ge hS 0]⟩
    rw [hpk (k - 1) (by omega) (by omega), hpk k hk0 hk1]; dsimp only
    rw [show (k - 1 - b2) % 6 = 4 by omega, show (k - b2) % 6 = 5 by omega,
        show S.M - 1 - (k - 1 - b2) / 6 = m by omega, show S.M - 1 - (k - b2) / 6 = m by omega]
    simp only [gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
    have hu := uL_ev_lt_uL_od hS (show 2 * m - 1 = 2 * m + 1 ∨ 2 * m = (2 * m - 1) + 1 by right; omega)
    push_cast; nlinarith [hn_uv.2]

set_option maxHeartbeats 600000 in
/-- Non-collinearity at every corner of Block 4 (`b3 ≤ k < b4`). -/
private lemma cardPoly_corner_b4 {S : CardSpec} (hS : ValidCardSpec S) {k : ℕ}
    (hk0 : cardB0 S + cardB1 S + cardB2 S + cardB3 S ≤ k)
    (hk1 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S) :
    Plane.det (cardVertP S (k - 1) - cardVertP S k) (cardVertP S (k + 1) - cardVertP S k) ≠ 0 := by
  have hg := hS.g_unit
  set b3 := cardB0 S + cardB1 S + cardB2 S + cardB3 S with hb3_def
  set j := k - b3 with hj_def
  have hvBot0 := vBot0_bounds hS
  have hvTop0 := vTopEv0_bounds hS
  have huL0 := uL_ev0_bounds hS
  have hb4_ge : 5 ≤ cardB4 S := by unfold cardB4; omega
  have hpk_b4 : ∀ k', b3 ≤ k' → k' < b3 + cardB4 S →
      cardVertP S k' = c2p (
        let j' := k' - b3
        if h0 : j' = 0 then gPt S.g (uL_od S.g 1) (vTopEv S.g 0)
        else if h1 : j' = 1 then gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)
        else if h2 : j' = 2 then gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)
        else if hpl : j' < 3 + 5 * S.leftProbes.length then
          leftProbeVertQ S.g (S.leftProbes[(j' - 3) / 5]'(by omega)) ⟨(j' - 3) % 5, Nat.mod_lt _ (by omega)⟩
        else if j' = 3 + 5 * S.leftProbes.length then gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)
        else gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex :=
    fun k' ha hb => by unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]
  apply det_ne_zero_of_gCoord hg
  by_cases hj0 : j = 0
  · have hp := cardVertP_b3_prev_uv hS
    have hc : cardVertP S k = c2p (gPt S.g (uL_od S.g 1) (vTopEv S.g 0)).toComplex := by
      rw [hpk_b4 k hk0 hk1]; dsimp only; rw [dif_pos (by omega)]
    have hn : cardVertP S (k + 1) = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)).toComplex := by
      rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
    rw [show k - 1 = cardB0 S + cardB1 S + cardB2 S + cardB3 S - 1 by omega, hc, hn,
        gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp.1]
    have hu := uL_ev_lt_uL_od hS (show (1 : ℕ) = 0 + 1 ∨ 0 = 1 + 1 by left; rfl)
    push_cast; nlinarith [hp.2]
  by_cases hj1 : j = 1
  · have hp : cardVertP S (k - 1) = c2p (gPt S.g (uL_od S.g 1) (vTopEv S.g 0)).toComplex := by
      rw [hpk_b4 (k - 1) (by omega) (by omega)]; dsimp only; rw [dif_pos (by omega)]
    have hc : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)).toComplex := by
      rw [hpk_b4 k hk0 hk1]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
    have hn : cardVertP S (k + 1) = c2p (gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
      rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    rw [hp, hc, hn, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg,
        gCoordULin_gPt hg, gCoordVLin_gPt hg]
    have hu := uL_ev_lt_uL_od hS (show (1 : ℕ) = 0 + 1 ∨ 0 = 1 + 1 by left; rfl)
    push_cast; nlinarith
  by_cases hj2 : j = 2
  · have hp : cardVertP S (k - 1) = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vTopEv S.g 0)).toComplex := by
      rw [hpk_b4 (k - 1) (by omega) (by omega)]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
    have hc : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0) (vTopEv S.g 0 - 2 / 1000)).toComplex := by
      rw [hpk_b4 k hk0 hk1]; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hn_uv : gCoordULin S.g (cardVertP S (k + 1)) = (uL_ev S.g 0 : ℝ) ∧
        gCoordVLin S.g (cardVertP S (k + 1)) < (vTopEv S.g 0 : ℝ) - 2 / 1000 := by
      rw [hpk_b4 (k + 1) (by omega) (by omega)]; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      by_cases hpl : k + 1 - b3 < 3 + 5 * S.leftProbes.length
      · rw [dif_pos hpl]
        have hdiv0 : (k + 1 - b3 - 3) / 5 = 0 := by omega
        have hmod0 : (k + 1 - b3 - 3) % 5 = 0 := by omega
        have h0lt : 0 < S.leftProbes.length := by omega
        have hh := hS.leftProbes_mem _ (List.getElem_mem h0lt)
        have hhi : (S.leftProbes[0]'h0lt : ℝ) ≤ 4000 := by rcases hh with h' | h' <;> (rw [h']; norm_num)
        have hpb := leftProbe_gCoord_bounds hS hh
        have heq0 : leftProbeVertQ S.g (S.leftProbes[(k + 1 - b3 - 3) / 5]'(by omega))
            ⟨(k + 1 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ = leftProbeVertQ S.g (S.leftProbes[0]'h0lt) ⟨0, by omega⟩ := by
          simp only [hdiv0]; congr 1; exact Fin.ext hmod0
        rw [heq0]; simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
        exact ⟨trivial, by linarith [hpb.2.2.2]⟩
      · rw [dif_neg hpl, if_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
    rw [hp, hc, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
    push_cast; nlinarith [hn_uv.2]
  by_cases hpl : j < 3 + 5 * S.leftProbes.length
  · set p := (j - 3) / 5 with hp_def
    set r := (j - 3) % 5 with hr_def
    have hp_lt : p < S.leftProbes.length := by omega
    have hr_lt : r < 5 := Nat.mod_lt _ (by omega)
    set h := S.leftProbes[p]'hp_lt
    have hh := hS.leftProbes_mem h (List.getElem_mem _)
    have hlo : (3000 : ℝ) ≤ (h : ℝ) := by rcases hh with h' | h' <;> (rw [h']; norm_num)
    have hhi : (h : ℝ) ≤ 4000 := by rcases hh with h' | h' <;> (rw [h']; norm_num)
    obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := leftProbe_gCoord_bounds hS hh
    have hdm := Nat.div_add_mod (j - 3) 5
    have hpk_sub : ∀ k' (r' : Fin 5), b3 + 3 ≤ k' → k' - b3 - 3 = 5 * p + r'.1 →
        cardVertP S k' = c2p (leftProbeVertQ S.g h r').toComplex := by
      intro k' r' hk3 hkeq
      have hklt : k' < b3 + cardB4 S := by unfold cardB4; omega
      have hpl' : k' - b3 < 3 + 5 * S.leftProbes.length := by omega
      rw [hpk_b4 k' (by omega) hklt]; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hpl']
      have hdiv : (k' - b3 - 3) / 5 = p := by omega
      have hmod : (k' - b3 - 3) % 5 = r'.1 := by omega
      congr 2; simp only [h, hdiv]; congr 1; exact Fin.ext hmod
    interval_cases r
    · -- sub 0
      have hc := hpk_sub k ⟨0, by omega⟩ (by omega) (by dsimp; omega)
      have hn := hpk_sub (k + 1) ⟨1, by omega⟩ (by omega) (by dsimp; omega)
      have hp_uv : gCoordULin S.g (cardVertP S (k - 1)) = (uL_ev S.g 0 : ℝ) ∧
          (gCoordV S.g ⟨-3211, h⟩ : ℝ) + 2 < gCoordVLin S.g (cardVertP S (k - 1)) := by
        by_cases hp0 : p = 0
        · rw [hpk_b4 (k - 1) (by omega) (by omega)]; dsimp only
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]
          push_cast; exact ⟨rfl, by linarith⟩
        · have hp1 : p - 1 < S.leftProbes.length := by omega
          rw [hpk_b4 (k - 1) (by omega) (by omega)]; dsimp only
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hdiv : (k - 1 - b3 - 3) / 5 = p - 1 := by omega
          have hmod : (k - 1 - b3 - 3) % 5 = 4 := by omega
          have hpw := List.pairwise_iff_getElem.mp hS.leftProbes_sorted (p - 1) p hp1 hp_lt (by omega)
          have hsep : (h : ℝ) + 500 ≤ (S.leftProbes[p - 1]'hp1 : ℝ) := by exact_mod_cast hpw
          have hpb1 := leftProbe_gCoord_bounds hS (hS.leftProbes_mem _ (List.getElem_mem hp1))
          have heq : leftProbeVertQ S.g (S.leftProbes[(k - 1 - b3 - 3) / 5]'(by omega))
              ⟨(k - 1 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ = leftProbeVertQ S.g (S.leftProbes[p - 1]'hp1) ⟨4, by omega⟩ := by
            simp only [hdiv]; congr 1; exact Fin.ext hmod
          rw [heq]; simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨trivial, by linarith [hpb1.2.2.1]⟩
      rw [hc, hn]; simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
      push_cast; nlinarith [hp_uv.2]
    · -- sub 1
      rw [hpk_sub (k - 1) ⟨0, by omega⟩ (by omega) (by dsimp; omega),
          hpk_sub k ⟨1, by omega⟩ (by omega) (by dsimp; omega),
          hpk_sub (k + 1) ⟨2, by omega⟩ (by omega) (by dsimp; omega)]
      simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_c2p, gCoordVLin_c2p]
      push_cast; nlinarith
    · -- sub 2
      rw [hpk_sub (k - 1) ⟨1, by omega⟩ (by omega) (by dsimp; omega),
          hpk_sub k ⟨2, by omega⟩ (by omega) (by dsimp; omega),
          hpk_sub (k + 1) ⟨3, by omega⟩ (by omega) (by dsimp; omega)]
      simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_c2p, gCoordVLin_c2p]
      push_cast; norm_num
    · -- sub 3
      rw [hpk_sub (k - 1) ⟨2, by omega⟩ (by omega) (by dsimp; omega),
          hpk_sub k ⟨3, by omega⟩ (by omega) (by dsimp; omega),
          hpk_sub (k + 1) ⟨4, by omega⟩ (by omega) (by dsimp; omega)]
      simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_c2p, gCoordVLin_c2p]
      push_cast; nlinarith
    · -- sub 4
      have hp' := hpk_sub (k - 1) ⟨3, by omega⟩ (by omega) (by dsimp; omega)
      have hc := hpk_sub k ⟨4, by omega⟩ (by omega) (by dsimp; omega)
      have hn_uv : gCoordULin S.g (cardVertP S (k + 1)) = (uL_ev S.g 0 : ℝ) ∧
          gCoordVLin S.g (cardVertP S (k + 1)) < (gCoordV S.g ⟨-3211, h⟩ : ℝ) - 2 := by
        rw [hpk_b4 (k + 1) (by omega) (by unfold cardB4; omega)]; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        by_cases hpl1 : k + 1 - b3 < 3 + 5 * S.leftProbes.length
        · rw [dif_pos hpl1]
          have hdiv : (k + 1 - b3 - 3) / 5 = p + 1 := by omega
          have hmod : (k + 1 - b3 - 3) % 5 = 0 := by omega
          have hp1 : p + 1 < S.leftProbes.length := by omega
          have hpw := List.pairwise_iff_getElem.mp hS.leftProbes_sorted p (p + 1) hp_lt hp1 (by omega)
          have hsep : (S.leftProbes[p + 1]'hp1 : ℝ) + 500 ≤ (h : ℝ) := by exact_mod_cast hpw
          have hpb1 := leftProbe_gCoord_bounds hS (hS.leftProbes_mem _ (List.getElem_mem hp1))
          have heq : leftProbeVertQ S.g (S.leftProbes[(k + 1 - b3 - 3) / 5]'(by omega))
              ⟨(k + 1 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ = leftProbeVertQ S.g (S.leftProbes[p + 1]'hp1) ⟨0, by omega⟩ := by
            simp only [hdiv]; congr 1; exact Fin.ext hmod
          rw [heq]; simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨trivial, by linarith [hpb1.2.2.2]⟩
        · rw [dif_neg hpl1, if_pos (by omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
      rw [hp', hc]; simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
      push_cast; nlinarith [hn_uv.2]
  · by_cases hj3 : j = 3 + 5 * S.leftProbes.length
    · have hp_uv : gCoordULin S.g (cardVertP S (k - 1)) = (uL_ev S.g 0 : ℝ) ∧
          (vBot0 S.g : ℝ) + 2000 < gCoordVLin S.g (cardVertP S (k - 1)) := by
        rw [hpk_b4 (k - 1) (by omega) (by omega)]; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega)]
        by_cases h2 : k - 1 - b3 = 2
        · rw [dif_pos h2, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast; exact ⟨rfl, by linarith⟩
        · rw [dif_neg h2, dif_pos (by omega)]
          have hp1 : (k - 1 - b3 - 3) / 5 < S.leftProbes.length := by omega
          have hmod : (k - 1 - b3 - 3) % 5 = 4 := by omega
          have hh := hS.leftProbes_mem _ (List.getElem_mem hp1)
          have hlo : (3000 : ℝ) ≤ (S.leftProbes[(k - 1 - b3 - 3) / 5]'hp1 : ℝ) := by rcases hh with h' | h' <;> (rw [h']; norm_num)
          have hpb := leftProbe_gCoord_bounds hS hh
          have heq : (⟨(k - 1 - b3 - 3) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨4, by omega⟩ := Fin.ext hmod
          rw [heq]; simp only [leftProbeVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨trivial, by linarith [hpb.2.2.1]⟩
      have hc : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex := by
        rw [hpk_b4 k hk0 hk1]; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
      have hn : cardVertP S (k + 1) = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex := by
        rw [hpk_b4 (k + 1) (by omega) (by unfold cardB4; omega)]; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
      rw [hc, hn, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
      push_cast; nlinarith [hp_uv.2]
    · have hj4 : j = 4 + 5 * S.leftProbes.length := by unfold cardB4 at hk1; omega
      have hp : cardVertP S (k - 1) = c2p (gPt S.g (uL_ev S.g 0) (vBot0 S.g + 2 / 1000)).toComplex := by
        rw [hpk_b4 (k - 1) (by omega) (by omega)]; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
      have hc : cardVertP S k = c2p (gPt S.g (uL_ev S.g 0 + 2 / 1000) (vBot0 S.g)).toComplex := by
        rw [hpk_b4 k hk0 hk1]; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
      have hn_uv : gCoordVLin S.g (cardVertP S (k + 1)) = (vBot0 S.g : ℝ) ∧
          (uL_ev S.g 0 : ℝ) + 700 < gCoordULin S.g (cardVertP S (k + 1)) := by
        have hltN : k + 1 < cardVertCount S := by
          unfold cardVertCount cardB5; unfold cardB4 at hk1 ⊢; have := hS.inPorts_len.1; omega
        have hge4 : cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S ≤ k + 1 := by unfold cardB4; omega
        have hu := ((cardVert_botChain_bounds hS (Or.inr ⟨by omega, hltN⟩)).2 hge4 hltN).1
        have hv : gCoordVLin S.g (cardVertP S (k + 1)) = (vBot0 S.g : ℝ) := by
          unfold cardVertP; rw [cardVertQ_b5 hge4 hltN]; dsimp only
          have hmod : (k + 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16 = 0 := by unfold cardB4; omega
          have heq : (⟨(k + 1 - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16,
              Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [heq]; simp only [inPortVertQ, gCoordVLin_gPt hg]
        exact ⟨hv, hu⟩
      rw [hp, hc, gCoordULin_gPt hg, gCoordVLin_gPt hg, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
      push_cast; nlinarith [hn_uv.2]

/-- Non-collinearity at every corner of Block 5 (`b4 ≤ k < N`). -/
private lemma cardPoly_corner_b5 {S : CardSpec} (hS : ValidCardSpec S) {k : ℕ}
    (hk0 : cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S ≤ k) (hk1 : k < cardVertCount S) :
    Plane.det (cardVertP S (k - 1) - cardVertP S k)
              (cardVertP S ((k + 1) % cardVertCount S) - cardVertP S k) ≠ 0 := by
  have hg := hS.g_unit
  set b4 := cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S with hb4_def
  have hN_eq : cardVertCount S = b4 + 16 * S.inPorts.length := by unfold cardVertCount cardB5; omega
  have hb4_ge : 5 ≤ cardB4 S := by unfold cardB4; omega
  have huL_eq : (uL_ev S.g 0 : ℝ) = (slabU S.g 0 : ℝ) - 300198 / 100 := by unfold uL_ev; push_cast; rfl
  have huR_eq : (uR_ev S.g 0 : ℝ) = (slabU S.g 0 : ℝ) + 300198 / 100 := by unfold uR_ev; push_cast; rfl
  have hvp_port : ∀ (q : ℕ) (hq : q < S.inPorts.length) (a : ℕ) (ha : a < 16),
      cardVertP S (b4 + 16 * q + a) = c2p (inPortVertQ S.g (vBot0 S.g) (S.inPorts[q]'hq) ⟨a, ha⟩).toComplex := by
    intro q hq a ha
    unfold cardVertP; rw [cardVertQ_b5 (by omega) (by omega)]; dsimp only
    have hdiv : (b4 + 16 * q + a - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) / 16 = q := by omega
    have hmod : (b4 + 16 * q + a - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16 = a := by omega
    congr 2; simp only [hdiv]; congr 1; exact Fin.ext hmod
  set q := (k - b4) / 16 with hq_def
  set a := (k - b4) % 16 with ha_def
  have hq : q < S.inPorts.length := by omega
  have ha : a < 16 := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod (k - b4) 16
  have hpt : S.inPorts[q]'hq ∈ S.inPorts := List.getElem_mem hq
  have hhv := validCardSpec_inPort_hvBot hS hpt
  have hpu := validCardSpec_inPort_u_bounds hS hpt
  by_cases ha0 : a = 0
  · apply det_ne_zero_of_gCoord hg
    have hp_uv : gCoordVLin S.g (cardVertP S (k - 1)) = (vBot0 S.g : ℝ) ∧
        gCoordULin S.g (cardVertP S (k - 1)) + 100 < (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2 / 100 := by
      by_cases hq0 : q = 0
      · rw [show k - 1 = b4 - 1 by omega]; unfold cardVertP; rw [cardVertQ_b4 (by omega) (by omega)]; dsimp only
        rw [dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
            dif_neg (by unfold cardB4 at hb4_def; omega), dif_neg (by unfold cardB4 at hb4_def; omega),
            if_neg (by unfold cardB4 at hb4_def; omega), gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
        exact ⟨rfl, by linarith [hpu.1]⟩
      · have hqp : q - 1 < S.inPorts.length := by omega
        rw [show k - 1 = b4 + 16 * (q - 1) + 15 by omega, hvp_port (q - 1) hqp 15 (by omega)]
        simp only [inPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
        have hsep := validCardSpec_inPorts_sep hS hqp hq (by omega)
        exact ⟨trivial, by linarith⟩
    have hc : cardVertP S k = c2p (inPortVertQ S.g (vBot0 S.g) (S.inPorts[q]'hq) ⟨0, by omega⟩).toComplex := by
      rw [show k = b4 + 16 * q + 0 by omega, hvp_port q hq 0 (by omega)]
    have hn : cardVertP S ((k + 1) % cardVertCount S) =
        c2p (inPortVertQ S.g (vBot0 S.g) (S.inPorts[q]'hq) ⟨1, by omega⟩).toComplex := by
      rw [show (k + 1) % cardVertCount S = b4 + 16 * q + 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          hvp_port q hq 1 (by omega)]
    rw [hc, hn]; simp only [inPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hp_uv.1]
    push_cast; nlinarith [hp_uv.2, hhv.1]
  · by_cases ha15 : a = 15
    · apply det_ne_zero_of_gCoord hg
      have hn_uv : gCoordVLin S.g (cardVertP S ((k + 1) % cardVertCount S)) = (vBot0 S.g : ℝ) ∧
          (gCoordU S.g (S.inPorts[q]'hq).apex : ℝ) + 2998 / 100 + 100 <
            gCoordULin S.g (cardVertP S ((k + 1) % cardVertCount S)) := by
        by_cases hqn : q + 1 < S.inPorts.length
        · rw [show (k + 1) % cardVertCount S = b4 + 16 * (q + 1) + 0 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
              hvp_port (q + 1) hqn 0 (by omega)]
          simp only [inPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          have hsep := validCardSpec_inPorts_sep hS hq hqn (by omega)
          exact ⟨trivial, by linarith⟩
        · have heq : k + 1 = cardVertCount S := by omega
          rw [heq, Nat.mod_self]; unfold cardVertP
          rw [cardVertQ_b0 (by unfold cardB0; omega), dif_pos rfl, gCoordULin_gPt hg, gCoordVLin_gPt hg]; push_cast
          exact ⟨rfl, by linarith [hpu.2]⟩
      have hp' : cardVertP S (k - 1) = c2p (inPortVertQ S.g (vBot0 S.g) (S.inPorts[q]'hq) ⟨14, by omega⟩).toComplex := by
        rw [show k - 1 = b4 + 16 * q + 14 by omega, hvp_port q hq 14 (by omega)]
      have hc : cardVertP S k = c2p (inPortVertQ S.g (vBot0 S.g) (S.inPorts[q]'hq) ⟨15, by omega⟩).toComplex := by
        rw [show k = b4 + 16 * q + 15 by omega, hvp_port q hq 15 (by omega)]
      rw [hp', hc]; simp only [inPortVertQ, gCoordULin_gPt hg, gCoordVLin_gPt hg, hn_uv.1]
      push_cast; nlinarith [hn_uv.2, hhv.1]
    · -- Internal corner `1 ≤ a ≤ 14`: already proved in `inPort_module_simple`!
      have hms := inPort_module_simple (hS.inPorts_props _ hpt).2.2 hhv
      have hc := hms.2.2.1 ⟨a, ha⟩ (by dsimp; omega) (by dsimp; omega)
      rw [show (k + 1) % cardVertCount S = b4 + 16 * q + (a + 1) by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          show k - 1 = b4 + 16 * q + (a - 1) by omega,
          show k = b4 + 16 * q + a by omega,
          hvp_port q hq (a - 1) (by omega), hvp_port q hq a ha, hvp_port q hq (a + 1) (by omega)]
      exact det_comm_ne_zero hc

/-- Non-collinearity at every corner of `cardVertQ S`. -/
private lemma cardPoly_corner {S : CardSpec} (hS : ValidCardSpec S)
    (i : ZMod (cardPolyM S + 3)) :
    Plane.det (c2p (cardVertQ S (i - 1)).toComplex - c2p (cardVertQ S i).toComplex)
              (c2p (cardVertQ S (i + 1)).toComplex - c2p (cardVertQ S i).toComplex) ≠ 0 := by
  have hN := cardPolyM_add_three S
  have hN_ge := cardVertCount_ge_14 S
  have hi_lt : i.val < cardVertCount S := by rw [← hN]; exact i.val_lt
  have hval_add1 : (i + 1).val = (i.val + 1) % cardVertCount S := by
    have h1' := ZMod.val_add i 1
    have h1v : (1 : ZMod (cardPolyM S + 3)).val = 1 := ZMod.val_one'
    rw [h1', h1v]; exact congrArg ((i.val + 1) % ·) hN
  have hval_sub1 : (i - 1).val = if i.val = 0 then cardVertCount S - 1 else i.val - 1 := by
    have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
    have hlt1 : (i - 1).val < cardVertCount S := by rw [← hN]; exact (i - 1).val_lt
    have hadd : ((i - 1) + 1).val = ((i - 1).val + 1) % cardVertCount S := by
      have h1' := ZMod.val_add (i - 1) 1
      have h1v : (1 : ZMod (cardPolyM S + 3)).val = 1 := ZMod.val_one'
      rw [h1', h1v]; exact congrArg (((i - 1).val + 1) % ·) hN
    rw [h1] at hadd
    split_ifs with h0
    · by_contra hne
      have hlt2 : (i - 1).val + 1 < cardVertCount S := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
    · by_cases hlast : (i - 1).val = cardVertCount S - 1
      · rw [hlast, show cardVertCount S - 1 + 1 = cardVertCount S by omega, Nat.mod_self] at hadd; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
  rw [cardVertP_zmod, cardVertP_zmod, cardVertP_zmod, hval_sub1, hval_add1]
  by_cases h0 : i.val < cardB0 S
  · rw [Nat.mod_eq_of_lt (by unfold cardVertCount cardB2 cardB4 cardB5; have := hS.inPorts_len.1; omega)]
    exact cardPoly_corner_b0 hS h0
  rw [if_neg (by unfold cardB0 at h0; omega)]
  by_cases h1 : i.val < cardB0 S + cardB1 S
  · rw [Nat.mod_eq_of_lt (by unfold cardVertCount cardB2 cardB4 cardB5; have := hS.inPorts_len.1; omega)]
    exact cardPoly_corner_b1 hS (by omega) h1
  by_cases h2 : i.val < cardB0 S + cardB1 S + cardB2 S
  · rw [Nat.mod_eq_of_lt (by unfold cardVertCount cardB4 cardB5; have := hS.inPorts_len.1; omega)]
    exact cardPoly_corner_b2 hS (by omega) h2
  by_cases h3 : i.val < cardB0 S + cardB1 S + cardB2 S + cardB3 S
  · rw [Nat.mod_eq_of_lt (by unfold cardVertCount cardB4 cardB5; have := hS.inPorts_len.1; omega)]
    exact cardPoly_corner_b3 hS (by omega) h3
  by_cases h4 : i.val < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S
  · rw [Nat.mod_eq_of_lt (by unfold cardVertCount cardB5; have := hS.inPorts_len.1; omega)]
    exact cardPoly_corner_b4 hS (by omega) h4
  · exact cardPoly_corner_b5 hS (by omega) hi_lt

/-- `cardVertQ S` defines a valid `Schoenflies.ClosedPolygon (cardPolyM S)` for any `ValidCardSpec S`. -/
noncomputable def cardPoly_closed (S : CardSpec) (hS : ValidCardSpec S) :
    Schoenflies.ClosedPolygon (cardPolyM S) :=
  mkClosedPolygon
    (fun i => c2p (cardVertQ S i).toComplex)
    (inj_of_corner_disjoint (fun i => c2p (cardVertQ S i).toComplex)
      (cardPoly_corner hS) (fun h h1 h2 => cardPoly_nonadj_disjoint_lt hS h h1 h2))
    (cardPoly_corner hS)
    (fun h h1 h2 => cardPoly_nonadj_disjoint_lt hS h h1 h2)

/-- The card rational simple polygon for any movable piece `p : Forcing.PieceId W` (`p ≠ .frame`, computable). -/
def cardPoly (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) : RatSimplePolygon where
  m := cardPolyM (cardSpecOfPiece W p)
  verts i := ((cardVertQ (cardSpecOfPiece W p) i).re, (cardVertQ (cardSpecOfPiece W p) i).im)
  isSimple := ⟨cardPoly_closed (cardSpecOfPiece W p) (validCardSpec_ofPiece W hW p hp),
    fun i => c2p_eq_ratPointToPlane (cardVertQ (cardSpecOfPiece W p) i)⟩

@[simp] lemma cardPoly_poly (W : PairedReturnWord) (hW : PairedDataSetting W)
    (p : Forcing.PieceId W) (hp : p ≠ .frame) :
    (cardPoly W hW p hp).poly = cardPoly_closed (cardSpecOfPiece W p) (validCardSpec_ofPiece W hW p hp) :=
  (cardPoly W hW p hp).poly_eq _ fun i => c2p_eq_ratPointToPlane (cardVertQ (cardSpecOfPiece W p) i)

/-- Explicit indexing of `Forcing.PieceId W` by `Fin (2 * W.n + 3)`, with `0 ↦ .frame`. -/
def pieceOfFin (W : PairedReturnWord) (idx : Fin (2 * W.n + 3)) : Forcing.PieceId W :=
  if h0 : idx.1 = 0 then .frame
  else if h1 : idx.1 < 2 * W.n + 1 then
    .card ⟨(idx.1 - 1) / 2, by omega⟩ ((idx.1 - 1) % 2 = 1)
  else if idx.1 = 2 * W.n + 1 then .turn
  else .terminal

/-- Inverse map `Forcing.PieceId W → Fin (2 * W.n + 3)`. -/
def finOfPiece (W : PairedReturnWord) : Forcing.PieceId W → Fin (2 * W.n + 3)
  | .frame => ⟨0, by omega⟩
  | .card i false => ⟨1 + 2 * i.1, by omega⟩
  | .card i true => ⟨2 + 2 * i.1, by omega⟩
  | .turn => ⟨2 * W.n + 1, by omega⟩
  | .terminal => ⟨2 * W.n + 2, by omega⟩

lemma pieceOfFin_finOfPiece (W : PairedReturnWord) (p : Forcing.PieceId W) :
    pieceOfFin W (finOfPiece W p) = p := by
  cases p with
  | frame => simp [finOfPiece, pieceOfFin]
  | card i a =>
    cases a <;> simp only [finOfPiece, pieceOfFin]
    · rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; · exact Fin.ext (by dsimp; omega)
      · simp
    · rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; · exact Fin.ext (by dsimp; omega)
      · simp
  | turn => simp [finOfPiece, pieceOfFin]
  | terminal => simp [finOfPiece, pieceOfFin]

lemma finOfPiece_pieceOfFin (W : PairedReturnWord) (idx : Fin (2 * W.n + 3)) :
    finOfPiece W (pieceOfFin W idx) = idx := by
  unfold pieceOfFin
  split_ifs with h0 h1 h2
  · exact Fin.ext (by dsimp [finOfPiece]; omega)
  · by_cases hm : (idx.1 - 1) % 2 = 1
    · simp only [hm, decide_true, finOfPiece]; exact Fin.ext (by dsimp; omega)
    · simp only [hm, decide_false, finOfPiece]; exact Fin.ext (by dsimp; omega)
  · exact Fin.ext (by dsimp [finOfPiece]; omega)
  · exact Fin.ext (by dsimp [finOfPiece]; omega)

/-- Equivalence `Fin (2 * W.n + 3) ≃ Forcing.PieceId W` with `0 ↦ .frame`. -/
def pieceIdEquiv (W : PairedReturnWord) : Fin (2 * W.n + 3) ≃ Forcing.PieceId W where
  toFun := pieceOfFin W
  invFun := finOfPiece W
  left_inv := finOfPiece_pieceOfFin W
  right_inv := pieceOfFin_finOfPiece W

lemma pieceOfFin_ne_frame {W : PairedReturnWord} {idx : Fin (2 * W.n + 3)} (h : idx.1 ≠ 0) :
    pieceOfFin W idx ≠ .frame := by
  unfold pieceOfFin; rw [dif_neg h]
  split_ifs <;> simp

/-- **Deliverable 1**: The compiled `CONN` instance for any `PairedReturnWord` with `PairedDataSetting W` (computable). -/
def pairedWordToConn (W : PairedReturnWord) (hW : PairedDataSetting W) : ConnInstance where
  n := 2 * W.n + 3
  hn := by omega
  pieces idx :=
    if h : idx.1 = 0 then framePoly W hW
    else cardPoly W hW (pieceOfFin W idx) (pieceOfFin_ne_frame h)

/-- Polynomial bit-size bound on each `cardPoly`. -/
theorem cardPoly_bitSize :
    ∃ C : ℕ, ∀ (W : PairedReturnWord) (hW : PairedDataSetting W)
      (p : Forcing.PieceId W) (hp : p ≠ .frame),
      Sized.bitSize (cardPoly W hW p hp) ≤ C * (Sized.bitSize W + 1) ^ 2 := by
  obtain ⟨B_c, _, hBc⟩ := cardVertQ_bitLen_le
  refine ⟨10 ^ 13 * (B_c + 1), fun W hW p hp => ?_⟩
  have h1 : Sized.bitSize (cardPoly W hW p hp) ≤
      (cardPolyM (cardSpecOfPiece W p) + 3) +
      (cardPolyM (cardSpecOfPiece W p) + 3) * (B_c * (Sized.bitSize W + 1)) :=
    ratSimplePolygon_bitSize_le_of_eq (cardPoly W hW p hp)
      (cardPolyM (cardSpecOfPiece W p)) (B_c * (Sized.bitSize W + 1))
      rfl (cardVertQ (cardSpecOfPiece W p)) (fun _ => rfl) (fun i => hBc W p i)
  have h2 : cardPolyM (cardSpecOfPiece W p) + 3 ≤ 10 ^ 13 * (Sized.bitSize W + 1) := by
    rw [cardPolyM_add_three]; exact cardVertCount_le W p
  have h3 : 1 + B_c * (Sized.bitSize W + 1) ≤ (B_c + 1) * (Sized.bitSize W + 1) := by nlinarith
  calc Sized.bitSize (cardPoly W hW p hp)
      ≤ (cardPolyM (cardSpecOfPiece W p) + 3) +
        (cardPolyM (cardSpecOfPiece W p) + 3) * (B_c * (Sized.bitSize W + 1)) := h1
    _ = (cardPolyM (cardSpecOfPiece W p) + 3) * (1 + B_c * (Sized.bitSize W + 1)) := by ring
    _ ≤ (10 ^ 13 * (Sized.bitSize W + 1)) * ((B_c + 1) * (Sized.bitSize W + 1)) := Nat.mul_le_mul h2 h3
    _ = 10 ^ 13 * (B_c + 1) * (Sized.bitSize W + 1) ^ 2 := by ring

/-- **Deliverable 4b**: Polynomial bit-size bound for `pairedWordToConn`. -/
theorem pairedWordToConn_size_bound :
    ∃ C d : ℕ, ∀ (W : PairedReturnWord) (hW : PairedDataSetting W),
      Sized.bitSize (pairedWordToConn W hW) ≤ C * (Sized.bitSize W + 1) ^ d := by
  obtain ⟨Cf, hCf⟩ := framePoly_bitSize
  obtain ⟨Cc, hCc⟩ := cardPoly_bitSize
  refine ⟨Cf + 3 * Cc + 3, 3, fun W hW => ?_⟩
  set S := Sized.bitSize W
  have hWn : W.n ≤ S := word_n_le_bitSize W
  have hsum : ∑ idx : Fin (2 * W.n + 3), Sized.bitSize ((pairedWordToConn W hW).pieces idx) ≤
      Cf * (S + 1) ^ 3 + (2 * W.n + 3) * (Cc * (S + 1) ^ 2) := by
    have hle : ∀ idx : Fin (2 * W.n + 3),
        Sized.bitSize ((pairedWordToConn W hW).pieces idx) ≤
          (if idx = ⟨0, by omega⟩ then Cf * (S + 1) ^ 3 else 0) + Cc * (S + 1) ^ 2 := by
      intro idx
      dsimp only [pairedWordToConn]
      by_cases h0 : idx.1 = 0
      · have h0' : idx = ⟨0, by omega⟩ := Fin.ext h0
        rw [dif_pos h0, if_pos h0']
        have hf : Sized.bitSize (framePoly W hW) ≤ Cf * (S + 1) ^ 3 := hCf W hW
        omega
      · have h0' : idx ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
        rw [dif_neg h0, if_neg h0']
        have hc : Sized.bitSize (cardPoly W hW (pieceOfFin W idx) (pieceOfFin_ne_frame h0)) ≤ Cc * (S + 1) ^ 2 :=
          hCc W hW (pieceOfFin W idx) (pieceOfFin_ne_frame h0)
        omega
    calc ∑ idx : Fin (2 * W.n + 3), Sized.bitSize ((pairedWordToConn W hW).pieces idx)
        ≤ ∑ idx : Fin (2 * W.n + 3), ((if idx = ⟨0, by omega⟩ then Cf * (S + 1) ^ 3 else 0) + Cc * (S + 1) ^ 2) :=
          Finset.sum_le_sum (fun idx _ => hle idx)
      _ = (∑ idx : Fin (2 * W.n + 3), if idx = ⟨0, by omega⟩ then Cf * (S + 1) ^ 3 else 0) +
          (∑ _idx : Fin (2 * W.n + 3), Cc * (S + 1) ^ 2) := Finset.sum_add_distrib
      _ = Cf * (S + 1) ^ 3 + (2 * W.n + 3) * (Cc * (S + 1) ^ 2) := by
          congr 1
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp
  change (2 * W.n + 3) + ∑ idx : Fin (2 * W.n + 3), Sized.bitSize ((pairedWordToConn W hW).pieces idx) ≤
      (Cf + 3 * Cc + 3) * (S + 1) ^ 3
  have hS1 : 1 ≤ S + 1 := by omega
  have h2n : 2 * W.n + 3 ≤ 3 * (S + 1) := by omega
  have hmul : (2 * W.n + 3) * (Cc * (S + 1) ^ 2) ≤ 3 * Cc * (S + 1) ^ 3 := by
    calc (2 * W.n + 3) * (Cc * (S + 1) ^ 2)
        ≤ 3 * (S + 1) * (Cc * (S + 1) ^ 2) := Nat.mul_le_mul_right _ h2n
      _ = 3 * Cc * (S + 1) ^ 3 := by ring
  have hlin : 2 * W.n + 3 ≤ 3 * (S + 1) ^ 3 := by nlinarith
  nlinarith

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

/-! ### Section 5f Part 2: Universal Half-Plane Contract & Card Bounding Boxes -/

/-- If a nonzero linear functional `f` satisfies `f v ≤ c` on every vertex of a simple polygon `P`,
then `{p | c < f p} ⊆ outside P`, hence `f p ≤ c` on `P.polyRegion` and `f p < c` on `P.polyInt`. -/
lemma polyRegion_le_of_verts_le (P : SimplePolygon) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    (hverts : ∀ i : ZMod (P.m + 3), f (P.poly.vertex i) ≤ c) :
    (∀ p ∈ P.polyRegion, f p ≤ c) ∧ (∀ p ∈ P.polyInt, f p < c) := by
  -- Pick `v : Plane` with `0 < f v` and `‖v‖ > 0`:
  obtain ⟨v0, hv0⟩ : ∃ v0 : Plane, f v0 ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  let v : Plane := if 0 < f v0 then v0 else -v0
  have hfv : 0 < f v := by
    dsimp only [v]; split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hv0)
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, map_zero] at hfv; exact lt_irrefl 0 hfv
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  -- Open half-plane `H = {p | c < f p}` is connected and disjoint from `P.carrier`:
  let H : Set Plane := {p : Plane | c < f p}
  have hH_conn : IsConnected H :=
    (convex_lin_gt f c).isConnected ⟨((|c| + 1) / f v) • v, by
      change c < f (((|c| + 1) / f v) • v)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hfv)]
      linarith [le_abs_self c]⟩
  have hH_disj : Disjoint H P.carrier := by
    rw [Set.disjoint_left]; intro p hpH hpC
    rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hpC
    rcases hpC with ⟨i, hi⟩
    have hseg := (seg_lin_bounds f hi).2
    have hmax := max_le (hverts i) (hverts (i + 1))
    exact not_lt.mpr (le_trans hseg hmax) hpH
  -- Find a uniform norm bound `M` on all vertices of `P`:
  let M : ℝ := ∑ i : ZMod (P.m + 3), ‖P.poly.vertex i‖
  have hM_le : ∀ i : ZMod (P.m + 3), ‖P.poly.vertex i‖ ≤ M := fun i =>
    Finset.single_le_sum (f := fun j : ZMod (P.m + 3) => ‖P.poly.vertex j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  let t0 : ℝ := max ((|c| + 1) / f v) ((M + 1) / ‖v‖)
  have ht0_pos : 0 < t0 := lt_of_lt_of_le (div_pos (by positivity) hfv) (le_max_left _ _)
  have hp0_H : t0 • v ∈ H := by
    change c < f (t0 • v)
    rw [map_smul, smul_eq_mul]
    have h1 : |c| + 1 ≤ t0 * f v := by
      have := le_max_left ((|c| + 1) / f v) ((M + 1) / ‖v‖)
      exact (div_le_iff₀ hfv).mp this
    linarith [le_abs_self c]
  have hp0_out : t0 • v ∈ Schoenflies.outside P.poly.carrier := by
    apply mem_outside_of_norm_gt P hM_le
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0_pos)]
    have h1 : M + 1 ≤ t0 * ‖v‖ := by
      have := le_max_right ((|c| + 1) / f v) ((M + 1) / ‖v‖)
      exact (div_le_iff₀ hv_norm).mp this
    linarith
  have hH_out : H ⊆ Schoenflies.outside P.poly.carrier :=
    subset_outside_of_connected P hH_conn hH_disj hp0_H hp0_out
  have hreg : ∀ p ∈ P.polyRegion, f p ≤ c := by
    intro p hp
    by_contra hlt; push Not at hlt
    have hp_out := hH_out hlt
    have hcl_car : IsClosed P.poly.carrier :=
      isClosed_iUnion_of_finite (fun i => (isCompact_segment _ _).isClosed)
    obtain ⟨z, hz_out, hz_in⟩ := (_root_.mem_closure_iff.mp hp) _ (Schoenflies.isOpen_outside hcl_car) hp_out
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hz_in hz_out
  refine ⟨hreg, ?_⟩
  intro p hp
  have hle := hreg p (subset_closure hp)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp P.isOpen_polyInt p hp
    let p' : Plane := p + (r / (2 * ‖v‖)) • v
    have hp'_ball : p' ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [p', add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg (div_nonneg (le_of_lt hr) (by linarith only [hv_norm]))]
      have hne : ‖v‖ ≠ 0 := ne_of_gt hv_norm
      have h1 : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hne]
      linarith only [hr, h1]
    have hp'_in : p' ∈ P.polyInt := hball hp'_ball
    have hfp' : c < f p' := by
      simp only [p', map_add, map_smul, smul_eq_mul, heq]
      have : 0 < r / (2 * ‖v‖) * f v := mul_pos (div_pos hr (by linarith only [hv_norm])) hfv
      linarith only [this]
    exact not_lt.mpr (hreg p' (subset_closure hp'_in)) hfp'

/-- Helper: `x`-coordinate linear map on `Plane`. -/
def linX : Plane →ₗ[ℝ] ℝ :=
  { toFun := fun p => p 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: `y`-coordinate linear map on `Plane`. -/
def linY : Plane →ₗ[ℝ] ℝ :=
  { toFun := fun p => p 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma linX_ne_zero : linX ≠ 0 := by
  intro h; have := LinearMap.congr_fun h (c2p ⟨1, 0⟩); simp [linX, c2p] at this

private lemma linY_ne_zero : linY ≠ 0 := by
  intro h; have := LinearMap.congr_fun h (c2p ⟨0, 1⟩); simp [linY, c2p] at this

private lemma neg_linX_ne_zero : -linX ≠ 0 := neg_ne_zero.mpr linX_ne_zero
private lemma neg_linY_ne_zero : -linY ≠ 0 := neg_ne_zero.mpr linY_ne_zero

/-- Bounding-box corollary: if every vertex of `P` lies in `[x₁, x₂] × [y₁, y₂]`, then
`P.polyRegion ⊆ [x₁, x₂] × [y₁, y₂]` and `P.polyInt ⊆ (x₁, x₂) × (y₁, y₂)`. -/
lemma polyRegion_subset_box (P : SimplePolygon) {x₁ x₂ y₁ y₂ : ℝ}
    (hverts : ∀ i : ZMod (P.m + 3),
      x₁ ≤ (P.poly.vertex i) 0 ∧ (P.poly.vertex i) 0 ≤ x₂ ∧
      y₁ ≤ (P.poly.vertex i) 1 ∧ (P.poly.vertex i) 1 ≤ y₂) :
    (∀ p ∈ P.polyRegion, x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂) ∧
    (∀ p ∈ P.polyInt, x₁ < p 0 ∧ p 0 < x₂ ∧ y₁ < p 1 ∧ p 1 < y₂) := by
  have hx2 := polyRegion_le_of_verts_le P linX linX_ne_zero x₂ (fun i => (hverts i).2.1)
  have hx1 := polyRegion_le_of_verts_le P (-linX) neg_linX_ne_zero (-x₁) (fun i => by
    change -(P.poly.vertex i) 0 ≤ -x₁; linarith [(hverts i).1])
  have hy2 := polyRegion_le_of_verts_le P linY linY_ne_zero y₂ (fun i => (hverts i).2.2.2)
  have hy1 := polyRegion_le_of_verts_le P (-linY) neg_linY_ne_zero (-y₁) (fun i => by
    change -(P.poly.vertex i) 1 ≤ -y₁; linarith [(hverts i).2.2.1])
  refine ⟨fun p hp => ⟨?_, hx2.1 p hp, ?_, hy2.1 p hp⟩,
          fun p hp => ⟨?_, hx2.2 p hp, ?_, hy2.2 p hp⟩⟩
  · have := hx1.1 p hp; change -p 0 ≤ -x₁ at this; linarith
  · have := hy1.1 p hp; change -p 1 ≤ -y₁ at this; linarith
  · have := hx1.2 p hp; change -p 0 < -x₁ at this; linarith
  · have := hy1.2 p hp; change -p 1 < -y₁ at this; linarith

/-- Helper: `xy`-coordinate bounds for any point `gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)`
with `|dx| ≤ 3212`, `|dy| ≤ 2100`. -/
private lemma gPt_slab_xy_err {S : CardSpec} (hS : ValidCardSpec S) (j : ℕ) (dx dy : ℚ)
    (hdx : |(dx : ℝ)| ≤ 3212) (hdy : |(dy : ℝ)| ≤ 2100) :
    let p := c2p (gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).toComplex
    |p 0 - (dx : ℝ)| ≤ 1 / 100 ∧
    |p 1 - (4000 * (j : ℝ) + 2000 + (dy : ℝ))| ≤ 1 / 100 := by
  have ⟨hx, hy⟩ := gPt_slab_chamber_approx hS j dx dy
  constructor
  · change |((gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).re : ℝ) - (dx : ℝ)| ≤ 1 / 100
    nlinarith only [hx, hdx, hdy]
  · change |((gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).im : ℝ) - (4000 * (j : ℝ) + 2000 + (dy : ℝ))| ≤ 1 / 100
    nlinarith only [hy, hdx, hdy]

/-- Helper: `xy`-bounds for `rightProbeVertQ S.g S.rightProbeX h sub`. -/
private lemma rightProbeVert_xy_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {h : ℚ} (hh : h ∈ S.rightProbes) (sub : Fin 5) :
    let p := c2p (rightProbeVertQ S.g S.rightProbeX h sub).toComplex;
    -3003 ≤ p 0 ∧ p 0 ≤ (S.rightProbeX : ℝ) ∧ -20.05 ≤ p 1 ∧ p 1 ≤ (8000 * S.M : ℝ) + 18.05 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hM1 : (1 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast hS.M_ge
  have hh_lo : (2500 : ℝ) ≤ (h : ℝ) := by
    rcases hS.rightProbes_mem h hh with rfl | rfl | rfl <;> norm_num
  have hh_hi : (h : ℝ) ≤ 4500 := by
    rcases hS.rightProbes_mem h hh with rfl | rfl | rfl <;> norm_num
  have htx_lo : (3208 : ℝ) ≤ (S.rightProbeX : ℝ) := by
    have : (3209 : ℝ) ≤ (S.rightProbeX : ℝ) := by exact_mod_cast hS.rightProbeX_bounds.1
    linarith only [this]
  have htx_hi : (S.rightProbeX : ℝ) ≤ 3211 := by
    have : (S.rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hS.rightProbeX_bounds.2
    linarith only [this]
  have hgu := hS.g_unit
  -- `gPt g (uTip + du) (vTip + dv) = ⟨tipX, h⟩ + gPt g du dv`
  have hshift : ∀ du dv : ℚ,
      let z := gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ + du) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv)
      |(z.re : ℝ) - ((S.rightProbeX : ℝ) + (du : ℝ))| ≤ (1 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) ∧
      |(z.im : ℝ) - ((h : ℝ) + (dv : ℝ))| ≤ (1 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) := by
    intro du dv
    have hsp : gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ + du) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv) =
        ⟨S.rightProbeX, h⟩ + gPt S.g du dv := by
      calc gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ + du) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv)
          = gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩) (gCoordV S.g ⟨S.rightProbeX, h⟩) + gPt S.g du dv := by
            ext <;> simp [gPt] <;> ring
        _ = ⟨S.rightProbeX, h⟩ + gPt S.g du dv := by rw [gPt_gCoord hgu]
    dsimp only; rw [hsp]
    have h1 : ((((⟨S.rightProbeX, h⟩ : GaussianRat) + gPt S.g du dv).re : ℚ) : ℝ) - ((S.rightProbeX : ℝ) + (du : ℝ)) =
        (du : ℝ) * ((S.g.re : ℝ) - 1) - (dv : ℝ) * (S.g.im : ℝ) := by simp [gPt]; ring
    have h2 : ((((⟨S.rightProbeX, h⟩ : GaussianRat) + gPt S.g du dv).im : ℚ) : ℝ) - ((h : ℝ) + (dv : ℝ)) =
        (du : ℝ) * (S.g.im : ℝ) + (dv : ℝ) * ((S.g.re : ℝ) - 1) := by simp [gPt]; ring
    have hre_d : |(S.g.re : ℝ) - 1| ≤ 1 / 10 ^ 6 := abs_le.mpr ⟨by linarith only [hre_lo], by linarith only [hre_hi]⟩
    constructor
    · rw [h1]; exact le_trans (abs_sub _ _) (by
        have ha := mul_le_mul_of_nonneg_right hre_d (abs_nonneg (du : ℝ))
        have hb := mul_le_mul_of_nonneg_right him_le (abs_nonneg (dv : ℝ))
        rw [← abs_mul, mul_comm] at ha hb; linarith only [ha, hb])
    · rw [h2]; exact le_trans (abs_add_le _ _) (by
        have ha := mul_le_mul_of_nonneg_right him_le (abs_nonneg (du : ℝ))
        have hb := mul_le_mul_of_nonneg_right hre_d (abs_nonneg (dv : ℝ))
        rw [← abs_mul, mul_comm] at ha hb; linarith only [ha, hb])
  have hwall : ∀ dv : ℚ, |(dv : ℝ)| ≤ 2 →
      let z := gPt S.g (uR_ev S.g 0) (gCoordV S.g ⟨S.rightProbeX, h⟩ + dv);
      -3003 ≤ (z.re : ℝ) ∧ (z.re : ℝ) ≤ (S.rightProbeX : ℝ) ∧ -20.05 ≤ (z.im : ℝ) ∧ (z.im : ℝ) ≤ (8000 * S.M : ℝ) + 18.05 := by
    intro dv hdv
    have hv_diff : 400 ≤ (gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 : ℝ) ∧
        (gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 : ℝ) ≤ 2600 := by
      have h1 : (gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 : ℝ) =
          -(S.rightProbeX : ℝ) * (S.g.im : ℝ) + ((h : ℝ) - 2000) * (S.g.re : ℝ) := by
        unfold slabV slabCenterQ gCoordV VPort.qdot; push_cast; ring
      rw [h1]
      have ha : |-(S.rightProbeX : ℝ) * (S.g.im : ℝ)| ≤ 3211 * (1 / 10 ^ 6) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (abs_le.mpr ⟨by linarith only [htx_lo], by linarith only [htx_hi]⟩) him_le (abs_nonneg _) (by norm_num)
      have ha' := abs_le.mp ha
      constructor <;> nlinarith only [ha'.1, ha'.2, hh_lo, hh_hi, hre_lo, hre_hi]
    have hdy_eq : gCoordV S.g ⟨S.rightProbeX, h⟩ + dv = slabV S.g 0 + (gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 + dv) := by ring
    dsimp only; rw [uR_ev, hdy_eq]
    have ⟨hx, hy⟩ := gPt_slab_chamber_approx hS 0 (300198 / 100) (gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 + dv)
    have hdv' := abs_le.mp hdv
    have hdy_lo : (398 : ℝ) ≤ ((gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 + dv : ℚ) : ℝ) := by
      push_cast; linarith only [hv_diff.1, hdv'.1]
    have hdy_hi : ((gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 + dv : ℚ) : ℝ) ≤ 2602 := by
      push_cast; linarith only [hv_diff.2, hdv'.2]
    have hdy_b : |((gCoordV S.g ⟨S.rightProbeX, h⟩ - slabV S.g 0 + dv : ℚ) : ℝ)| ≤ 2602 :=
      abs_le.mpr ⟨by linarith only [hdy_lo], hdy_hi⟩
    have hdx_b : |((300198 / 100 : ℚ) : ℝ)| = 300198 / 100 := by norm_num
    rw [hdx_b] at hx hy
    have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdy_b]))
    have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdy_b]))
    refine ⟨by norm_num at hx'; linarith only [hx'.1],
            by norm_num at hx'; linarith only [hx'.2, htx_lo],
            by push_cast at hy' hdy_lo; linarith only [hy'.1, hdy_lo],
            by push_cast at hy' hdy_hi; linarith only [hy'.2, hdy_hi, hM1]⟩
  rcases sub with ⟨sv, hsv⟩
  interval_cases sv
  · have hw := hwall (-2) (by norm_num)
    have heq : rightProbeVertQ S.g S.rightProbeX h ⟨0, hsv⟩ =
        gPt S.g (uR_ev S.g 0) (gCoordV S.g ⟨S.rightProbeX, h⟩ + (-2)) := by
      simp [rightProbeVertQ, sub_eq_add_neg]
    dsimp only; rw [heq]; exact hw
  · have ⟨hx, hy⟩ := hshift (-1) (-2)
    have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have heq : rightProbeVertQ S.g S.rightProbeX h ⟨1, hsv⟩ =
        gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ + (-1)) (gCoordV S.g ⟨S.rightProbeX, h⟩ + (-2)) := by
      simp [rightProbeVertQ, sub_eq_add_neg]
    dsimp only; rw [heq]
    change -3003 ≤ ((gPt S.g _ _).re : ℝ) ∧ ((gPt S.g _ _).re : ℝ) ≤ (S.rightProbeX : ℝ) ∧
      -20.05 ≤ ((gPt S.g _ _).im : ℝ) ∧ ((gPt S.g _ _).im : ℝ) ≤ (8000 * S.M : ℝ) + 18.05
    exact ⟨by norm_num at hx'; linarith only [hx'.1, htx_lo], by norm_num at hx'; linarith only [hx'.2],
           by norm_num at hy'; linarith only [hy'.1, hh_lo], by norm_num at hy'; linarith only [hy'.2, hh_hi, hM1]⟩
  · change -3003 ≤ (S.rightProbeX : ℝ) ∧ (S.rightProbeX : ℝ) ≤ (S.rightProbeX : ℝ) ∧
      -20.05 ≤ (h : ℝ) ∧ (h : ℝ) ≤ (8000 * S.M : ℝ) + 18.05
    exact ⟨by linarith only [htx_lo], le_rfl, by linarith only [hh_lo], by linarith only [hh_hi, hM1]⟩
  · have ⟨hx, hy⟩ := hshift (-1) 2
    have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have heq : rightProbeVertQ S.g S.rightProbeX h ⟨3, hsv⟩ =
        gPt S.g (gCoordU S.g ⟨S.rightProbeX, h⟩ + (-1)) (gCoordV S.g ⟨S.rightProbeX, h⟩ + 2) := by
      simp [rightProbeVertQ, sub_eq_add_neg]
    dsimp only; rw [heq]
    change -3003 ≤ ((gPt S.g _ _).re : ℝ) ∧ ((gPt S.g _ _).re : ℝ) ≤ (S.rightProbeX : ℝ) ∧
      -20.05 ≤ ((gPt S.g _ _).im : ℝ) ∧ ((gPt S.g _ _).im : ℝ) ≤ (8000 * S.M : ℝ) + 18.05
    exact ⟨by norm_num at hx'; linarith only [hx'.1, htx_lo], by norm_num at hx'; linarith only [hx'.2],
           by norm_num at hy'; linarith only [hy'.1, hh_lo], by norm_num at hy'; linarith only [hy'.2, hh_hi, hM1]⟩
  · exact hwall 2 (by norm_num)

/-- Helper: `xy`-bounds for `leftProbeVertQ S.g h sub`. -/
private lemma leftProbeVert_xy_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {h : ℚ} (hh : h ∈ S.leftProbes) (sub : Fin 5) :
    let p := c2p (leftProbeVertQ S.g h sub).toComplex;
    -3211 ≤ p 0 ∧ p 0 ≤ 3003 ∧ -20.05 ≤ p 1 ∧ p 1 ≤ (8000 * S.M : ℝ) + 18.05 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hM1 : (1 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast hS.M_ge
  have hh_lo : (2500 : ℝ) ≤ (h : ℝ) := by
    rcases hS.leftProbes_mem h hh with rfl | rfl <;> norm_num
  have hh_hi : (h : ℝ) ≤ 4500 := by
    rcases hS.leftProbes_mem h hh with rfl | rfl <;> norm_num
  have hgu := hS.g_unit
  have hshift : ∀ du dv : ℚ,
      let z := gPt S.g (gCoordU S.g ⟨-3211, h⟩ + du) (gCoordV S.g ⟨-3211, h⟩ + dv)
      |(z.re : ℝ) - (-3211 + (du : ℝ))| ≤ (1 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) ∧
      |(z.im : ℝ) - ((h : ℝ) + (dv : ℝ))| ≤ (1 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) := by
    intro du dv
    have hsp : gPt S.g (gCoordU S.g ⟨-3211, h⟩ + du) (gCoordV S.g ⟨-3211, h⟩ + dv) =
        ⟨-3211, h⟩ + gPt S.g du dv := by
      calc gPt S.g (gCoordU S.g ⟨-3211, h⟩ + du) (gCoordV S.g ⟨-3211, h⟩ + dv)
          = gPt S.g (gCoordU S.g ⟨-3211, h⟩) (gCoordV S.g ⟨-3211, h⟩) + gPt S.g du dv := by
            ext <;> simp [gPt] <;> ring
        _ = ⟨-3211, h⟩ + gPt S.g du dv := by rw [gPt_gCoord hgu]
    dsimp only; rw [hsp]
    have h1 : ((((⟨-3211, h⟩ : GaussianRat) + gPt S.g du dv).re : ℚ) : ℝ) - (-3211 + (du : ℝ)) =
        (du : ℝ) * ((S.g.re : ℝ) - 1) - (dv : ℝ) * (S.g.im : ℝ) := by simp [gPt]; ring
    have h2 : ((((⟨-3211, h⟩ : GaussianRat) + gPt S.g du dv).im : ℚ) : ℝ) - ((h : ℝ) + (dv : ℝ)) =
        (du : ℝ) * (S.g.im : ℝ) + (dv : ℝ) * ((S.g.re : ℝ) - 1) := by simp [gPt]; ring
    have hre_d : |(S.g.re : ℝ) - 1| ≤ 1 / 10 ^ 6 := abs_le.mpr ⟨by linarith only [hre_lo], by linarith only [hre_hi]⟩
    constructor
    · rw [h1]; exact le_trans (abs_sub _ _) (by
        have ha := mul_le_mul_of_nonneg_right hre_d (abs_nonneg (du : ℝ))
        have hb := mul_le_mul_of_nonneg_right him_le (abs_nonneg (dv : ℝ))
        rw [← abs_mul, mul_comm] at ha hb; linarith only [ha, hb])
    · rw [h2]; exact le_trans (abs_add_le _ _) (by
        have ha := mul_le_mul_of_nonneg_right him_le (abs_nonneg (du : ℝ))
        have hb := mul_le_mul_of_nonneg_right hre_d (abs_nonneg (dv : ℝ))
        rw [← abs_mul, mul_comm] at ha hb; linarith only [ha, hb])
  have hwall : ∀ dv : ℚ, |(dv : ℝ)| ≤ 2 →
      let z := gPt S.g (uL_ev S.g 0) (gCoordV S.g ⟨-3211, h⟩ + dv);
      -3211 ≤ (z.re : ℝ) ∧ (z.re : ℝ) ≤ 3003 ∧ -20.05 ≤ (z.im : ℝ) ∧ (z.im : ℝ) ≤ (8000 * S.M : ℝ) + 18.05 := by
    intro dv hdv
    have hv_diff : 400 ≤ (gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 : ℝ) ∧
        (gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 : ℝ) ≤ 2600 := by
      have h1 : (gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 : ℝ) =
          3211 * (S.g.im : ℝ) + ((h : ℝ) - 2000) * (S.g.re : ℝ) := by
        unfold slabV slabCenterQ gCoordV VPort.qdot; push_cast; ring
      rw [h1]
      have ha : |(3211 : ℝ) * (S.g.im : ℝ)| ≤ 3211 * (1 / 10 ^ 6) := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; exact mul_le_mul_of_nonneg_left him_le (by norm_num)
      have ha' := abs_le.mp ha
      constructor <;> nlinarith only [ha'.1, ha'.2, hh_lo, hh_hi, hre_lo, hre_hi]
    have hdy_eq : gCoordV S.g ⟨-3211, h⟩ + dv = slabV S.g 0 + (gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 + dv) := by ring
    have hu_eq : uL_ev S.g 0 = slabU S.g 0 + (-300198 / 100) := by unfold uL_ev; ring
    dsimp only; rw [hu_eq, hdy_eq]
    have ⟨hx, hy⟩ := gPt_slab_chamber_approx hS 0 (-300198 / 100) (gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 + dv)
    have hdv' := abs_le.mp hdv
    have hdy_lo : (398 : ℝ) ≤ ((gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 + dv : ℚ) : ℝ) := by
      push_cast; linarith only [hv_diff.1, hdv'.1]
    have hdy_hi : ((gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 + dv : ℚ) : ℝ) ≤ 2602 := by
      push_cast; linarith only [hv_diff.2, hdv'.2]
    have hdy_b : |((gCoordV S.g ⟨-3211, h⟩ - slabV S.g 0 + dv : ℚ) : ℝ)| ≤ 2602 :=
      abs_le.mpr ⟨by linarith only [hdy_lo], hdy_hi⟩
    have hdx_b : |((-300198 / 100 : ℚ) : ℝ)| = 300198 / 100 := by norm_num
    rw [hdx_b] at hx hy
    have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdy_b]))
    have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdy_b]))
    refine ⟨by norm_num at hx'; linarith only [hx'.1],
            by norm_num at hx'; linarith only [hx'.2],
            by push_cast at hy' hdy_lo; linarith only [hy'.1, hdy_lo],
            by push_cast at hy' hdy_hi; linarith only [hy'.2, hdy_hi, hM1]⟩
  rcases sub with ⟨sv, hsv⟩
  interval_cases sv
  · exact hwall 2 (by norm_num)
  · have ⟨hx, hy⟩ := hshift 1 2
    have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have heq : leftProbeVertQ S.g h ⟨1, hsv⟩ =
        gPt S.g (gCoordU S.g ⟨-3211, h⟩ + 1) (gCoordV S.g ⟨-3211, h⟩ + 2) := by
      simp [leftProbeVertQ]
    dsimp only; rw [heq]
    change -3211 ≤ ((gPt S.g _ _).re : ℝ) ∧ ((gPt S.g _ _).re : ℝ) ≤ 3003 ∧
      -20.05 ≤ ((gPt S.g _ _).im : ℝ) ∧ ((gPt S.g _ _).im : ℝ) ≤ (8000 * S.M : ℝ) + 18.05
    exact ⟨by norm_num at hx'; linarith only [hx'.1], by norm_num at hx'; linarith only [hx'.2],
           by norm_num at hy'; linarith only [hy'.1, hh_lo], by norm_num at hy'; linarith only [hy'.2, hh_hi, hM1]⟩
  · have heq : leftProbeVertQ S.g h ⟨2, hsv⟩ = ⟨-3211, h⟩ := by simp [leftProbeVertQ]
    dsimp only; rw [heq]
    change (-3211 : ℝ) ≤ ((-3211 : ℚ) : ℝ) ∧ ((-3211 : ℚ) : ℝ) ≤ 3003 ∧
      -20.05 ≤ (h : ℝ) ∧ (h : ℝ) ≤ (8000 * S.M : ℝ) + 18.05
    exact ⟨by norm_num, by norm_num, by linarith only [hh_lo], by linarith only [hh_hi, hM1]⟩
  · have ⟨hx, hy⟩ := hshift 1 (-2)
    have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by norm_num))
    have heq : leftProbeVertQ S.g h ⟨3, hsv⟩ =
        gPt S.g (gCoordU S.g ⟨-3211, h⟩ + 1) (gCoordV S.g ⟨-3211, h⟩ + (-2)) := by
      simp [leftProbeVertQ, sub_eq_add_neg]
    dsimp only; rw [heq]
    change -3211 ≤ ((gPt S.g _ _).re : ℝ) ∧ ((gPt S.g _ _).re : ℝ) ≤ 3003 ∧
      -20.05 ≤ ((gPt S.g _ _).im : ℝ) ∧ ((gPt S.g _ _).im : ℝ) ≤ (8000 * S.M : ℝ) + 18.05
    exact ⟨by norm_num at hx'; linarith only [hx'.1], by norm_num at hx'; linarith only [hx'.2],
           by norm_num at hy'; linarith only [hy'.1, hh_lo], by norm_num at hy'; linarith only [hy'.2, hh_hi, hM1]⟩
  · have hw := hwall (-2) (by norm_num)
    have heq : leftProbeVertQ S.g h ⟨4, hsv⟩ =
        gPt S.g (uL_ev S.g 0) (gCoordV S.g ⟨-3211, h⟩ + (-2)) := by
      simp [leftProbeVertQ, sub_eq_add_neg]
    dsimp only; rw [heq]; exact hw

/-- Helper: relating world `(x, y)` to `(gCoordULin g, gCoordVLin g)` relative to any anchor `q : GaussianRat`. -/
lemma xy_approx_of_gCoord_diff {S : CardSpec} (hS : ValidCardSpec S) (q : GaussianRat) (p : Plane) :
    let du := gCoordULin S.g p - (gCoordU S.g q : ℝ)
    let dv := gCoordVLin S.g p - (gCoordV S.g q : ℝ)
    |p 0 - ((q.re : ℝ) + du)| ≤ (1 / 10 ^ 6) * (|du| + |dv|) ∧
    |p 1 - ((q.im : ℝ) + dv)| ≤ (1 / 10 ^ 6) * (|du| + |dv|) := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hgu : (S.g.re : ℝ) ^ 2 + (S.g.im : ℝ) ^ 2 = 1 := by
    have := hS.g_unit; unfold GaussianRat.normSq at this; exact_mod_cast this
  set du := gCoordULin S.g p - (gCoordU S.g q : ℝ)
  set dv := gCoordVLin S.g p - (gCoordV S.g q : ℝ)
  have hdu_eq : du = (S.g.re : ℝ) * (p 0 - (q.re : ℝ)) + (S.g.im : ℝ) * (p 1 - (q.im : ℝ)) := by
    dsimp [du, gCoordULin, gCoordU, VPort.qdot]; push_cast; ring
  have hdv_eq : dv = -(S.g.im : ℝ) * (p 0 - (q.re : ℝ)) + (S.g.re : ℝ) * (p 1 - (q.im : ℝ)) := by
    dsimp [dv, gCoordVLin, gCoordV, VPort.qdot]; push_cast; ring
  have hdx : p 0 - (q.re : ℝ) = (S.g.re : ℝ) * du - (S.g.im : ℝ) * dv := by
    rw [hdu_eq, hdv_eq]; linear_combination -(p 0 - (q.re : ℝ)) * hgu
  have hdy : p 1 - (q.im : ℝ) = (S.g.im : ℝ) * du + (S.g.re : ℝ) * dv := by
    rw [hdu_eq, hdv_eq]; linear_combination -(p 1 - (q.im : ℝ)) * hgu
  have hre_d : |(S.g.re : ℝ) - 1| ≤ 1 / 10 ^ 6 := abs_le.mpr ⟨by linarith only [hre_lo], by linarith only [hre_hi]⟩
  constructor
  · have h1 : p 0 - ((q.re : ℝ) + du) = ((S.g.re : ℝ) - 1) * du - (S.g.im : ℝ) * dv := by linarith only [hdx]
    rw [h1]
    have ha := mul_le_mul_of_nonneg_right hre_d (abs_nonneg du)
    have hb := mul_le_mul_of_nonneg_right him_le (abs_nonneg dv)
    rw [← abs_mul] at ha hb
    linarith only [abs_sub (((S.g.re : ℝ) - 1) * du) ((S.g.im : ℝ) * dv), ha, hb]
  · have h2 : p 1 - ((q.im : ℝ) + dv) = (S.g.im : ℝ) * du + ((S.g.re : ℝ) - 1) * dv := by linarith only [hdy]
    rw [h2]
    have ha := mul_le_mul_of_nonneg_right him_le (abs_nonneg du)
    have hb := mul_le_mul_of_nonneg_right hre_d (abs_nonneg dv)
    rw [← abs_mul] at ha hb
    linarith only [abs_add_le ((S.g.im : ℝ) * du) (((S.g.re : ℝ) - 1) * dv), ha, hb]

lemma outPortEdgeBoxZ_v_range :
    ∀ a : Fin 15, -22100 ≤ (outPortEdgeBoxZ a).2.2.1 ∧ (outPortEdgeBoxZ a).2.2.2 ≤ 18000 := by decide

lemma inPortEdgeBoxZ_v_range :
    ∀ a : Fin 15, -20000 ≤ (inPortEdgeBoxZ a).2.2.1 ∧ (inPortEdgeBoxZ a).2.2.2 ≤ 70100 := by decide

/-- Helper: `xy`-bounds for `outPortVertQ S.g (vTopLast S) pt sub`. -/
private lemma outPortVert_xy_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.outPorts) (sub : Fin 16) :
    let p := c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex;
    -3003 ≤ p 0 ∧ p 0 ≤ 3003 ∧ -20.05 ≤ p 1 ∧ p 1 ≤ (8000 * S.M : ℝ) + 18.05 := by
  have hM1 : (1 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast hS.M_ge
  have ⟨hre_b, him_b, hadm⟩ := hS.outPorts_props pt hpt
  have hvTop := validCardSpec_outPort_hvTop hS hpt
  have hmod := (outPort_module_simple hadm hvTop).1
  set a : Fin 15 := if h : sub.1 < 15 then ⟨sub.1, h⟩ else ⟨14, by omega⟩
  have hmem : c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex ∈
      segment ℝ (c2p (outPortVertQ S.g (vTopLast S) pt ⟨a.1, by omega⟩).toComplex)
                (c2p (outPortVertQ S.g (vTopLast S) pt ⟨a.1 + 1, by omega⟩).toComplex) := by
    by_cases h : sub.1 < 15
    · have ha : (⟨a.1, by omega⟩ : Fin 16) = sub := Fin.ext (by simp [a, h])
      rw [ha]; exact left_mem_segment ℝ _ _
    · have ha : (⟨a.1 + 1, by omega⟩ : Fin 16) = sub := Fin.ext (by simp [a, h]; omega)
      rw [ha]; exact right_mem_segment ℝ _ _
  have hb := hmod a _ hmem
  have hu_r := outPortEdgeBoxZ_u_range a
  have hv_r := outPortEdgeBoxZ_v_range a
  have hdu_lo : (-29980 : ℝ) ≤ 1000 * (gCoordULin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) - (gCoordU S.g pt.apex : ℝ)) := by
    have : (-29980 : ℝ) ≤ ((outPortEdgeBoxZ a).1 : ℝ) := by exact_mod_cast hu_r.1
    linarith only [this, hb.1]
  have hdu_hi : 1000 * (gCoordULin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) - (gCoordU S.g pt.apex : ℝ)) ≤ -2180 := by
    have : ((outPortEdgeBoxZ a).2.1 : ℝ) ≤ -2180 := by exact_mod_cast hu_r.2
    linarith only [this, hb.2.1]
  have hdv_lo : (-22100 : ℝ) ≤ 1000 * (gCoordVLin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) - (gCoordV S.g pt.apex : ℝ)) := by
    have : (-22100 : ℝ) ≤ ((outPortEdgeBoxZ a).2.2.1 : ℝ) := by exact_mod_cast hv_r.1
    linarith only [this, hb.2.2.1]
  have hdv_hi : 1000 * (gCoordVLin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) - (gCoordV S.g pt.apex : ℝ)) ≤ 18000 := by
    have : ((outPortEdgeBoxZ a).2.2.2 : ℝ) ≤ 18000 := by exact_mod_cast hv_r.2
    linarith only [this, hb.2.2.2]
  have ⟨hx, hy⟩ := xy_approx_of_gCoord_diff hS pt.apex (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex)
  have hdu_abs : |gCoordULin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) - (gCoordU S.g pt.apex : ℝ)| ≤ 30 :=
    abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hdu_hi]⟩
  have hdv_abs : |gCoordVLin S.g (c2p (outPortVertQ S.g (vTopLast S) pt sub).toComplex) - (gCoordV S.g pt.apex : ℝ)| ≤ 23 :=
    abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hdv_hi]⟩
  have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
  have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
  have hre1 : (-2201 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hre_b.1
  have hre2 : (pt.apex.re : ℝ) ≤ -1799 := by exact_mod_cast hre_b.2
  have him' := abs_le.mp him_b
  exact ⟨by linarith only [hx'.1, hre1, hdu_lo], by linarith only [hx'.2, hre2, hdu_hi],
         by linarith only [hy'.1, him'.1, hdv_lo, hM1], by linarith only [hy'.2, him'.2, hdv_hi]⟩

/-- Helper: `xy`-bounds for `inPortVertQ S.g (vBot0 S.g) pt sub`. -/
private lemma inPortVert_xy_bounds {S : CardSpec} (hS : ValidCardSpec S)
    {pt : CardPortSpec} (hpt : pt ∈ S.inPorts) (sub : Fin 16) :
    let p := c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex;
    -3003 ≤ p 0 ∧ p 0 ≤ 3003 ∧ -20.05 ≤ p 1 ∧ p 1 ≤ (8000 * S.M : ℝ) + 18.05 := by
  have hM1 : (1 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast hS.M_ge
  have ⟨hre_b, him_eq, hadm⟩ := hS.inPorts_props pt hpt
  have hvBot := validCardSpec_inPort_hvBot hS hpt
  have hmod := (inPort_module_simple hadm hvBot).1
  set a : Fin 15 := if h : sub.1 < 15 then ⟨sub.1, h⟩ else ⟨14, by omega⟩
  have hmem : c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex ∈
      segment ℝ (c2p (inPortVertQ S.g (vBot0 S.g) pt ⟨a.1, by omega⟩).toComplex)
                (c2p (inPortVertQ S.g (vBot0 S.g) pt ⟨a.1 + 1, by omega⟩).toComplex) := by
    by_cases h : sub.1 < 15
    · have ha : (⟨a.1, by omega⟩ : Fin 16) = sub := Fin.ext (by simp [a, h])
      rw [ha]; exact left_mem_segment ℝ _ _
    · have ha : (⟨a.1 + 1, by omega⟩ : Fin 16) = sub := Fin.ext (by simp [a, h]; omega)
      rw [ha]; exact right_mem_segment ℝ _ _
  have hb := hmod a _ hmem
  have hu_r := inPortEdgeBoxZ_u_range a
  have hv_r := inPortEdgeBoxZ_v_range a
  have hdu_lo : (-8820 : ℝ) ≤ 1000 * (gCoordULin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) - (gCoordU S.g pt.apex : ℝ)) := by
    have : (-8820 : ℝ) ≤ ((inPortEdgeBoxZ a).1 : ℝ) := by exact_mod_cast hu_r.1
    linarith only [this, hb.1]
  have hdu_hi : 1000 * (gCoordULin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) - (gCoordU S.g pt.apex : ℝ)) ≤ 29980 := by
    have : ((inPortEdgeBoxZ a).2.1 : ℝ) ≤ 29980 := by exact_mod_cast hu_r.2
    linarith only [this, hb.2.1]
  have hdv_lo : (-20000 : ℝ) ≤ 1000 * (gCoordVLin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) - (gCoordV S.g pt.apex : ℝ)) := by
    have : (-20000 : ℝ) ≤ ((inPortEdgeBoxZ a).2.2.1 : ℝ) := by exact_mod_cast hv_r.1
    linarith only [this, hb.2.2.1]
  have hdv_hi : 1000 * (gCoordVLin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) - (gCoordV S.g pt.apex : ℝ)) ≤ 70100 := by
    have : ((inPortEdgeBoxZ a).2.2.2 : ℝ) ≤ 70100 := by exact_mod_cast hv_r.2
    linarith only [this, hb.2.2.2]
  have ⟨hx, hy⟩ := xy_approx_of_gCoord_diff hS pt.apex (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex)
  have hdu_abs : |gCoordULin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) - (gCoordU S.g pt.apex : ℝ)| ≤ 30 :=
    abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hdu_hi]⟩
  have hdv_abs : |gCoordVLin S.g (c2p (inPortVertQ S.g (vBot0 S.g) pt sub).toComplex) - (gCoordV S.g pt.apex : ℝ)| ≤ 71 :=
    abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hdv_hi]⟩
  have hx' := abs_le.mp (le_trans hx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
  have hy' := abs_le.mp (le_trans hy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
  have hre1 : (-2200 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hre_b.1
  have hre2 : (pt.apex.re : ℝ) ≤ -1800 := by exact_mod_cast hre_b.2
  have him0 : (pt.apex.im : ℝ) = 0 := by exact_mod_cast him_eq
  exact ⟨by linarith only [hx'.1, hre1, hdu_lo], by linarith only [hx'.2, hre2, hdu_hi],
         by linarith only [hy'.1, him0, hdv_lo], by linarith only [hy'.2, him0, hdv_hi, hM1]⟩

/-- World `xy`-bounds for every vertex of `cardPoly S hS`. -/
lemma cardVert_xy_bounds {S : CardSpec} (hS : ValidCardSpec S) (i : ZMod (cardPolyM S + 3)) :
    let p := c2p (cardVertQ S i).toComplex
    (if S.leftProbes.isEmpty then -3003 else -3211 : ℝ) ≤ p 0 ∧
    p 0 ≤ (if S.rightProbes.isEmpty then 3003 else (S.rightProbeX : ℝ)) ∧
    -20.05 ≤ p 1 ∧
    p 1 ≤ (8000 * S.M : ℝ) + 18.05 := by
  set xLo : ℝ := if S.leftProbes.isEmpty then -3003 else -3211
  set xHi : ℝ := if S.rightProbes.isEmpty then 3003 else (S.rightProbeX : ℝ)
  have hM1 : (1 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast hS.M_ge
  have htx_ge : (3209 : ℝ) ≤ (S.rightProbeX : ℝ) := by exact_mod_cast hS.rightProbeX_bounds.1
  have hxlim_lo : xLo ≤ -3003 := by dsimp [xLo]; split_ifs <;> norm_num
  have hxlim_hi : (3003 : ℝ) ≤ xHi := by dsimp [xHi]; split_ifs <;> linarith only [htx_ge]
  -- Helper for slab vertices `gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)` with `j ≤ 2*S.M - 1`:
  have hslab : ∀ j : ℕ, j ≤ 2 * S.M - 1 → ∀ dx dy : ℚ,
      |(dx : ℝ)| ≤ 3002 → -2000 ≤ (dy : ℝ) → (dy : ℝ) ≤ 2050 →
      (j = 2 * S.M - 1 → (dy : ℝ) ≤ 2018) →
      let p := c2p (gPt S.g (slabU S.g j + dx) (slabV S.g j + dy)).toComplex;
      -3003 ≤ p 0 ∧ p 0 ≤ 3003 ∧ -20.05 ≤ p 1 ∧ p 1 ≤ (8000 * S.M : ℝ) + 18.05 := by
    intro j hj dx dy hdx hdy1 hdy2 hdy_top
    have ⟨hx, hy⟩ := gPt_slab_xy_err hS j dx dy (by linarith only [hdx]) (abs_le.mpr ⟨by linarith only [hdy1], by linarith only [hdy2]⟩)
    have hx' := abs_le.mp hx; have hy' := abs_le.mp hy
    have hdx' := abs_le.mp hdx
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hy_hi : 4000 * (j : ℝ) + 2000 + (dy : ℝ) ≤ (8000 * S.M : ℝ) + 18 := by
      by_cases htop : j = 2 * S.M - 1
      · have hdy_t := hdy_top htop
        have hj_eq : (j : ℝ) = 2 * (S.M : ℝ) - 1 := by
          rw [htop, Nat.cast_sub (by have := hS.M_ge; omega)]; push_cast; ring
        rw [hj_eq]; linarith only [hdy_t]
      · have hj_lt : (j : ℝ) ≤ 2 * (S.M : ℝ) - 2 := by
          have : j + 2 ≤ 2 * S.M := by have := hS.M_ge; omega
          have h' : (j : ℝ) + 2 ≤ 2 * (S.M : ℝ) := by exact_mod_cast this
          linarith only [h']
        linarith only [hj_lt, hdy2]
    exact ⟨by linarith only [hx'.1, hdx'.1], by linarith only [hx'.2, hdx'.2],
           by linarith only [hy'.1, hj0, hdy1], by linarith only [hy'.2, hy_hi]⟩
  have hi_lt : i.val < cardVertCount S := by
    have := i.val_lt; have h := cardPolyM_add_three S; omega
  rw [← ZMod.natCast_zmod_val i]
  set k := i.val
  -- Dispatch by the 6 blocks of `cardVertQ`:
  by_cases h0 : k < cardB0 S
  · rw [cardVertQ_b0 h0]
    split_ifs with ha hb hpr hc hd
    · have h := hslab 0 (by have := hS.M_ge; omega) (300198 / 100 - 2 / 1000) (-193198 / 100)
        (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
      have heq : uR_ev S.g 0 - 2 / 1000 = slabU S.g 0 + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
      have heq2 : vBot0 S.g = slabV S.g 0 + (-193198 / 100) := by unfold vBot0; ring
      rw [heq, heq2]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
    · have h := hslab 0 (by have := hS.M_ge; omega) (300198 / 100) (-193198 / 100 + 2 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
      have heq : uR_ev S.g 0 = slabU S.g 0 + 300198 / 100 := by unfold uR_ev; ring
      have heq2 : vBot0 S.g + 2 / 1000 = slabV S.g 0 + (-193198 / 100 + 2 / 1000) := by unfold vBot0; ring
      rw [heq, heq2]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
    · have hne : S.rightProbes.isEmpty = false := by
        cases hsp : S.rightProbes with
        | nil => simp [hsp] at hpr; omega
        | cons _ _ => rfl
      have hxHi : xHi = (S.rightProbeX : ℝ) := by simp [xHi, hne]
      rw [hxHi]
      have hmem : S.rightProbes[(k - 2) / 5]'(by omega) ∈ S.rightProbes := List.getElem_mem _
      have h := rightProbeVert_xy_bounds hS hmem ⟨(k - 2) % 5, Nat.mod_lt _ (by omega)⟩
      exact ⟨le_trans hxlim_lo h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    · have h := hslab 0 (by have := hS.M_ge; omega) (300198 / 100) (2050 - 2 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (fun h01 => by have := hS.M_ge; omega)
      have heq : uR_ev S.g 0 = slabU S.g 0 + 300198 / 100 := by unfold uR_ev; ring
      have heq2 : vTopEv S.g 0 - 2 / 1000 = slabV S.g 0 + (2050 - 2 / 1000) := by unfold vTopEv; ring
      rw [heq, heq2]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
    · have h := hslab 0 (by have := hS.M_ge; omega) (300198 / 100 - 2 / 1000) 2050
        (by norm_num) (by norm_num) (by norm_num) (fun h01 => by have := hS.M_ge; omega)
      have heq : uR_ev S.g 0 - 2 / 1000 = slabU S.g 0 + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
      have heq2 : vTopEv S.g 0 = slabV S.g 0 + 2050 := by unfold vTopEv; ring
      rw [heq, heq2]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
    · -- `gPt S.g (uR_od S.g 1) (vTopEv S.g 0)`: `uR_od 1` relative to slab 0 is `3000.98 + (slabU 1 - slabU 0)`!
      have hu_step := slabU_step_abs hS 0
      have hu_eq : uR_od S.g 1 = slabU S.g 0 + ((slabU S.g 1 - slabU S.g 0) + 300098 / 100) := by unfold uR_od; ring
      have hv_eq : vTopEv S.g 0 = slabV S.g 0 + 2050 := by unfold vTopEv; ring
      have hdx_b : |(((slabU S.g 1 - slabU S.g 0) + 300098 / 100 : ℚ) : ℝ)| ≤ 3002 := by
        push_cast; have := abs_add_le ((slabU S.g 1 : ℝ) - (slabU S.g 0 : ℝ)) (300098 / 100 : ℝ)
        have hstep' : |(slabU S.g 1 : ℝ) - (slabU S.g 0 : ℝ)| ≤ 4 / 10 ^ 3 := by exact_mod_cast hu_step
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300098 / 100)] at this; linarith only [this, hstep']
      have h := hslab 0 (by have := hS.M_ge; omega) ((slabU S.g 1 - slabU S.g 0) + 300098 / 100) 2050
        hdx_b (by norm_num) (by norm_num) (fun h01 => by have := hS.M_ge; omega)
      rw [hu_eq, hv_eq]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
  · by_cases h1 : k < cardB0 S + cardB1 S
    · rw [cardVertQ_b1 (by omega) h1]; dsimp only
      set m := 1 + (k - cardB0 S) / 6
      have hm_lt : m < S.M := by unfold cardB1 at h1; omega
      have h2m_lt : 2 * m ≤ 2 * S.M - 1 := by omega
      have h2m1_lt : 2 * m - 1 ≤ 2 * S.M - 1 := by omega
      have h2m_ne : 2 * m ≠ 2 * S.M - 1 := by omega
      have h2m1_ne : 2 * m - 1 ≠ 2 * S.M - 1 := by omega
      have hstep : ∀ j : ℕ, |(slabU S.g (j + 1) : ℝ) - (slabU S.g j : ℝ)| ≤ 4 / 10 ^ 3 := fun j => by
        exact_mod_cast slabU_step_abs hS j
      rcases Nat.mod_lt (k - cardB0 S) (by omega : 0 < 6) with hmod
      generalize hr : (k - cardB0 S) % 6 = r at hmod ⊢
      interval_cases r
      · have hdx : |(((slabU S.g (2 * m - 1) - slabU S.g (2 * m)) + 300098 / 100 : ℚ) : ℝ)| ≤ 3002 := by
          push_cast; have hs := hstep (2 * m - 1)
          have h2m_eq : 2 * m - 1 + 1 = 2 * m := by omega
          rw [h2m_eq] at hs
          have h1 := abs_add_le ((slabU S.g (2 * m - 1) : ℝ) - (slabU S.g (2 * m) : ℝ)) (300098 / 100 : ℝ)
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300098 / 100)] at h1
          rw [abs_sub_comm] at hs; linarith only [h1, hs]
        have h := hslab (2 * m) h2m_lt ((slabU S.g (2 * m - 1) - slabU S.g (2 * m)) + 300098 / 100) (-2000)
          hdx (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
        have hu : uR_od S.g (2 * m - 1) = slabU S.g (2 * m) + ((slabU S.g (2 * m - 1) - slabU S.g (2 * m)) + 300098 / 100) := by unfold uR_od; ring
        have hv : vBotEv S.g (2 * m) = slabV S.g (2 * m) + (-2000) := by unfold vBotEv; ring
        rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
      · have h := hslab (2 * m) h2m_lt (300198 / 100 - 2 / 1000) (-2000)
          (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
        have hu : uR_ev S.g (2 * m) - 2 / 1000 = slabU S.g (2 * m) + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
        have hv : vBotEv S.g (2 * m) = slabV S.g (2 * m) + (-2000) := by unfold vBotEv; ring
        rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
      · have h := hslab (2 * m) h2m_lt (300198 / 100) (-2000 + 2 / 1000)
          (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
        have hu : uR_ev S.g (2 * m) = slabU S.g (2 * m) + 300198 / 100 := by unfold uR_ev; ring
        have hv : vBotEv S.g (2 * m) + 2 / 1000 = slabV S.g (2 * m) + (-2000 + 2 / 1000) := by unfold vBotEv; ring
        rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
      · have h := hslab (2 * m) h2m_lt (300198 / 100) (2050 - 2 / 1000)
          (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
        have hu : uR_ev S.g (2 * m) = slabU S.g (2 * m) + 300198 / 100 := by unfold uR_ev; ring
        have hv : vTopEv S.g (2 * m) - 2 / 1000 = slabV S.g (2 * m) + (2050 - 2 / 1000) := by unfold vTopEv; ring
        rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
      · have h := hslab (2 * m) h2m_lt (300198 / 100 - 2 / 1000) 2050
          (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
        have hu : uR_ev S.g (2 * m) - 2 / 1000 = slabU S.g (2 * m) + (300198 / 100 - 2 / 1000) := by unfold uR_ev; ring
        have hv : vTopEv S.g (2 * m) = slabV S.g (2 * m) + 2050 := by unfold vTopEv; ring
        rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
      · have hdx : |(((slabU S.g (2 * m + 1) - slabU S.g (2 * m)) + 300098 / 100 : ℚ) : ℝ)| ≤ 3002 := by
          push_cast; have hs := hstep (2 * m)
          have h1 := abs_add_le ((slabU S.g (2 * m + 1) : ℝ) - (slabU S.g (2 * m) : ℝ)) (300098 / 100 : ℝ)
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300098 / 100)] at h1; linarith only [h1, hs]
        have h := hslab (2 * m) h2m_lt ((slabU S.g (2 * m + 1) - slabU S.g (2 * m)) + 300098 / 100) 2050
          hdx (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
        have hu : uR_od S.g (2 * m + 1) = slabU S.g (2 * m) + ((slabU S.g (2 * m + 1) - slabU S.g (2 * m)) + 300098 / 100) := by unfold uR_od; ring
        have hv : vTopEv S.g (2 * m) = slabV S.g (2 * m) + 2050 := by unfold vTopEv; ring
        rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
    · by_cases h2 : k < cardB0 S + cardB1 S + cardB2 S
      · rw [cardVertQ_b2 (by omega) h2]; dsimp only
        have htop_dy : (if S.isTerminal then (201798 / 100 : ℚ) else 197798 / 100) ≤ 2018 := by
          split_ifs <;> norm_num
        have htop_dy_r : (0 : ℝ) ≤ ((if S.isTerminal then (201798 / 100 : ℚ) else 197798 / 100 : ℚ) : ℝ) ∧
            ((if S.isTerminal then (201798 / 100 : ℚ) else 197798 / 100 : ℚ) : ℝ) ≤ 2018 := by
          split_ifs <;> norm_num
        split_ifs with ha hb hpo hc
        · have h := hslab (2 * S.M - 1) le_rfl (300098 / 100) ((if S.isTerminal then 201798 / 100 else 197798 / 100) - 2 / 1000)
            (by norm_num) (by push_cast; linarith only [htop_dy_r.1]) (by push_cast; linarith only [htop_dy_r.2]) (fun _ => by push_cast; linarith only [htop_dy_r.2])
          have hu : uR_od S.g (2 * S.M - 1) = slabU S.g (2 * S.M - 1) + 300098 / 100 := by unfold uR_od; ring
          have hv : vTopLast S - 2 / 1000 = slabV S.g (2 * S.M - 1) + ((if S.isTerminal then 201798 / 100 else 197798 / 100) - 2 / 1000) := by unfold vTopLast; ring
          rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
        · have h := hslab (2 * S.M - 1) le_rfl (300098 / 100 - 2 / 1000) (if S.isTerminal then 201798 / 100 else 197798 / 100)
            (by norm_num) (by linarith only [htop_dy_r.1]) (by linarith only [htop_dy_r.2]) (fun _ => htop_dy_r.2)
          have hu : uR_od S.g (2 * S.M - 1) - 2 / 1000 = slabU S.g (2 * S.M - 1) + (300098 / 100 - 2 / 1000) := by unfold uR_od; ring
          have hv : vTopLast S = slabV S.g (2 * S.M - 1) + (if S.isTerminal then 201798 / 100 else 197798 / 100) := by unfold vTopLast; ring
          rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
        · have hmem : S.outPorts[(k - (cardB0 S + cardB1 S) - 2) / 16]'(by unfold cardB2 at h2; omega) ∈ S.outPorts := List.getElem_mem _
          have h := outPortVert_xy_bounds hS hmem ⟨(k - (cardB0 S + cardB1 S) - 2) % 16, Nat.mod_lt _ (by omega)⟩
          exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
        · have h := hslab (2 * S.M - 1) le_rfl (-300098 / 100 + 2 / 1000) (if S.isTerminal then 201798 / 100 else 197798 / 100)
            (by norm_num) (by linarith only [htop_dy_r.1]) (by linarith only [htop_dy_r.2]) (fun _ => htop_dy_r.2)
          have hu : uL_od S.g (2 * S.M - 1) + 2 / 1000 = slabU S.g (2 * S.M - 1) + (-300098 / 100 + 2 / 1000) := by unfold uL_od; ring
          have hv : vTopLast S = slabV S.g (2 * S.M - 1) + (if S.isTerminal then 201798 / 100 else 197798 / 100) := by unfold vTopLast; ring
          rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
        · have h := hslab (2 * S.M - 1) le_rfl (-300098 / 100) ((if S.isTerminal then 201798 / 100 else 197798 / 100) - 2 / 1000)
            (by norm_num) (by push_cast; linarith only [htop_dy_r.1]) (by push_cast; linarith only [htop_dy_r.2]) (fun _ => by push_cast; linarith only [htop_dy_r.2])
          have hu : uL_od S.g (2 * S.M - 1) = slabU S.g (2 * S.M - 1) + (-300098 / 100) := by unfold uL_od; ring
          have hv : vTopLast S - 2 / 1000 = slabV S.g (2 * S.M - 1) + ((if S.isTerminal then 201798 / 100 else 197798 / 100) - 2 / 1000) := by unfold vTopLast; ring
          rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
      · by_cases h3 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S
        · rw [cardVertQ_b3 (by omega) h3]; dsimp only
          set p_idx := (k - (cardB0 S + cardB1 S + cardB2 S)) / 6
          set m := S.M - 1 - p_idx
          have hp_lt : p_idx < S.M - 1 := by unfold cardB3 at h3; omega
          have hm_ge : 1 ≤ m := by omega
          have hm_lt : m < S.M := by omega
          have h2m_lt : 2 * m ≤ 2 * S.M - 1 := by omega
          have h2m_ne : 2 * m ≠ 2 * S.M - 1 := by omega
          have hstep : ∀ j : ℕ, |(slabU S.g (j + 1) : ℝ) - (slabU S.g j : ℝ)| ≤ 4 / 10 ^ 3 := fun j => by
            exact_mod_cast slabU_step_abs hS j
          rcases Nat.mod_lt (k - (cardB0 S + cardB1 S + cardB2 S)) (by omega : 0 < 6) with hmod
          generalize hr : (k - (cardB0 S + cardB1 S + cardB2 S)) % 6 = r at hmod ⊢
          interval_cases r
          · have hdx : |(((slabU S.g (2 * m + 1) - slabU S.g (2 * m)) - 300098 / 100 : ℚ) : ℝ)| ≤ 3002 := by
              push_cast; have hs := hstep (2 * m)
              have h1 := abs_sub ((slabU S.g (2 * m + 1) : ℝ) - (slabU S.g (2 * m) : ℝ)) (300098 / 100 : ℝ)
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300098 / 100)] at h1; linarith only [h1, hs]
            have h := hslab (2 * m) h2m_lt ((slabU S.g (2 * m + 1) - slabU S.g (2 * m)) - 300098 / 100) 2050
              hdx (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
            have hu : uL_od S.g (2 * m + 1) = slabU S.g (2 * m) + ((slabU S.g (2 * m + 1) - slabU S.g (2 * m)) - 300098 / 100) := by unfold uL_od; ring
            have hv : vTopEv S.g (2 * m) = slabV S.g (2 * m) + 2050 := by unfold vTopEv; ring
            rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
          · have h := hslab (2 * m) h2m_lt (-300198 / 100 + 2 / 1000) 2050
              (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
            have hu : uL_ev S.g (2 * m) + 2 / 1000 = slabU S.g (2 * m) + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
            have hv : vTopEv S.g (2 * m) = slabV S.g (2 * m) + 2050 := by unfold vTopEv; ring
            rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
          · have h := hslab (2 * m) h2m_lt (-300198 / 100) (2050 - 2 / 1000)
              (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
            have hu : uL_ev S.g (2 * m) = slabU S.g (2 * m) + (-300198 / 100) := by unfold uL_ev; ring
            have hv : vTopEv S.g (2 * m) - 2 / 1000 = slabV S.g (2 * m) + (2050 - 2 / 1000) := by unfold vTopEv; ring
            rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
          · have h := hslab (2 * m) h2m_lt (-300198 / 100) (-2000 + 2 / 1000)
              (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
            have hu : uL_ev S.g (2 * m) = slabU S.g (2 * m) + (-300198 / 100) := by unfold uL_ev; ring
            have hv : vBotEv S.g (2 * m) + 2 / 1000 = slabV S.g (2 * m) + (-2000 + 2 / 1000) := by unfold vBotEv; ring
            rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
          · have h := hslab (2 * m) h2m_lt (-300198 / 100 + 2 / 1000) (-2000)
              (by norm_num) (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
            have hu : uL_ev S.g (2 * m) + 2 / 1000 = slabU S.g (2 * m) + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
            have hv : vBotEv S.g (2 * m) = slabV S.g (2 * m) + (-2000) := by unfold vBotEv; ring
            rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
          · have hdx : |(((slabU S.g (2 * m - 1) - slabU S.g (2 * m)) - 300098 / 100 : ℚ) : ℝ)| ≤ 3002 := by
              push_cast; have hs := hstep (2 * m - 1)
              have h2m_eq : 2 * m - 1 + 1 = 2 * m := by omega
              rw [h2m_eq] at hs; rw [abs_sub_comm] at hs
              have h1 := abs_sub ((slabU S.g (2 * m - 1) : ℝ) - (slabU S.g (2 * m) : ℝ)) (300098 / 100 : ℝ)
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300098 / 100)] at h1; linarith only [h1, hs]
            have h := hslab (2 * m) h2m_lt ((slabU S.g (2 * m - 1) - slabU S.g (2 * m)) - 300098 / 100) (-2000)
              hdx (by norm_num) (by norm_num) (fun hc => absurd hc h2m_ne)
            have hu : uL_od S.g (2 * m - 1) = slabU S.g (2 * m) + ((slabU S.g (2 * m - 1) - slabU S.g (2 * m)) - 300098 / 100) := by unfold uL_od; ring
            have hv : vBotEv S.g (2 * m) = slabV S.g (2 * m) + (-2000) := by unfold vBotEv; ring
            rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
        · by_cases h4 : k < cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S
          · rw [cardVertQ_b4 (by omega) h4]; dsimp only
            split_ifs with ha hb hc hpr hd
            · have hu_step := slabU_step_abs hS 0
              have hu_eq : uL_od S.g 1 = slabU S.g 0 + ((slabU S.g 1 - slabU S.g 0) - 300098 / 100) := by unfold uL_od; ring
              have hv_eq : vTopEv S.g 0 = slabV S.g 0 + 2050 := by unfold vTopEv; ring
              have hdx_b : |(((slabU S.g 1 - slabU S.g 0) - 300098 / 100 : ℚ) : ℝ)| ≤ 3002 := by
                push_cast; have h1 := abs_sub ((slabU S.g 1 : ℝ) - (slabU S.g 0 : ℝ)) (300098 / 100 : ℝ)
                have hstep' : |(slabU S.g 1 : ℝ) - (slabU S.g 0 : ℝ)| ≤ 4 / 10 ^ 3 := by exact_mod_cast hu_step
                rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300098 / 100)] at h1; linarith only [h1, hstep']
              have h := hslab 0 (by have := hS.M_ge; omega) ((slabU S.g 1 - slabU S.g 0) - 300098 / 100) 2050
                hdx_b (by norm_num) (by norm_num) (fun h01 => by have := hS.M_ge; omega)
              rw [hu_eq, hv_eq]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
            · have h := hslab 0 (by have := hS.M_ge; omega) (-300198 / 100 + 2 / 1000) 2050
                (by norm_num) (by norm_num) (by norm_num) (fun h01 => by have := hS.M_ge; omega)
              have hu : uL_ev S.g 0 + 2 / 1000 = slabU S.g 0 + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
              have hv : vTopEv S.g 0 = slabV S.g 0 + 2050 := by unfold vTopEv; ring
              rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
            · have h := hslab 0 (by have := hS.M_ge; omega) (-300198 / 100) (2050 - 2 / 1000)
                (by norm_num) (by norm_num) (by norm_num) (fun h01 => by have := hS.M_ge; omega)
              have hu : uL_ev S.g 0 = slabU S.g 0 + (-300198 / 100) := by unfold uL_ev; ring
              have hv : vTopEv S.g 0 - 2 / 1000 = slabV S.g 0 + (2050 - 2 / 1000) := by unfold vTopEv; ring
              rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
            · have hne : S.leftProbes.isEmpty = false := by
                cases hsp : S.leftProbes with
                | nil => simp [hsp] at hpr; omega
                | cons _ _ => rfl
              have hxLo : xLo = -3211 := by simp [xLo, hne]
              rw [hxLo]
              have hmem : S.leftProbes[(k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) - 3) / 5]'(by unfold cardB4 at h4; omega) ∈ S.leftProbes := List.getElem_mem _
              have h := leftProbeVert_xy_bounds hS hmem ⟨(k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S) - 3) % 5, Nat.mod_lt _ (by omega)⟩
              exact ⟨h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
            · have h := hslab 0 (by have := hS.M_ge; omega) (-300198 / 100) (-193198 / 100 + 2 / 1000)
                (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
              have hu : uL_ev S.g 0 = slabU S.g 0 + (-300198 / 100) := by unfold uL_ev; ring
              have hv : vBot0 S.g + 2 / 1000 = slabV S.g 0 + (-193198 / 100 + 2 / 1000) := by unfold vBot0; ring
              rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
            · have h := hslab 0 (by have := hS.M_ge; omega) (-300198 / 100 + 2 / 1000) (-193198 / 100)
                (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
              have hu : uL_ev S.g 0 + 2 / 1000 = slabU S.g 0 + (-300198 / 100 + 2 / 1000) := by unfold uL_ev; ring
              have hv : vBot0 S.g = slabV S.g 0 + (-193198 / 100) := by unfold vBot0; ring
              rw [hu, hv]; exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩
          · rw [cardVertQ_b5 (by omega) hi_lt]; dsimp only
            have hmem : S.inPorts[(k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) / 16]'(by
              unfold cardVertCount cardB5 at hi_lt; omega) ∈ S.inPorts := List.getElem_mem _
            have h := inPortVert_xy_bounds hS hmem ⟨(k - (cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S)) % 16, Nat.mod_lt _ (by omega)⟩
            exact ⟨le_trans hxlim_lo h.1, le_trans h.2.1 hxlim_hi, h.2.2.1, h.2.2.2⟩

/-- Simple polygon of a valid card specification. -/
noncomputable def cardPolySimple (S : CardSpec) (hS : ValidCardSpec S) : SimplePolygon :=
  ⟨cardPolyM S, cardPoly_closed S hS⟩

/-- **Card Bounding-Box Contract**: Both `polyRegion` (closed) and `polyInt` (open) of
`cardPolySimple S hS` lie inside the exact world bounding box. -/
lemma cardPoly_xy_bounds {S : CardSpec} (hS : ValidCardSpec S) :
    let xMin : ℝ := if S.leftProbes.isEmpty then -3003 else -3211
    let xMax : ℝ := if S.rightProbes.isEmpty then 3003 else (S.rightProbeX : ℝ)
    (∀ p ∈ (cardPolySimple S hS).polyRegion,
      xMin ≤ p 0 ∧ p 0 ≤ xMax ∧ -20.05 ≤ p 1 ∧ p 1 ≤ (8000 * S.M : ℝ) + 18.05) ∧
    (∀ p ∈ (cardPolySimple S hS).polyInt,
      xMin < p 0 ∧ p 0 < xMax ∧ -20.05 < p 1 ∧ p 1 < (8000 * S.M : ℝ) + 18.05) :=
  polyRegion_subset_box (cardPolySimple S hS) (cardVert_xy_bounds hS)

/-! ### Section 5f Part 2B: V-Port Shared Segment & Separating Cone Contracts -/

/-- Helper: `c2p` maps convex combinations in `ℂ` to convex combinations in `Plane`. -/
private lemma c2p_mem_segment_iff {a b x : ℂ} :
    c2p x ∈ segment ℝ (c2p a) (c2p b) ↔ x ∈ segment ℝ a b := by
  simp only [segment_eq_image, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    apply Complex.ext
    · simpa [c2p] using h0
    · simpa [c2p] using h1
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    ext i; fin_cases i <;> simp [c2p]

/-- Helper: `unitFrameVert P a g k = (1 / 10 : ℝ) • unitFrameVertUnscaled P a g k`. -/
lemma unitFrameVert_eq_tenth (P : VPort.Prototype7) (a g : GaussianRat) (k : Fin 7) :
    VPort.unitFrameVert P a g k = (1 / 10 : ℝ) • VPort.unitFrameVertUnscaled P a g k := by
  unfold VPort.unitFrameVert VPort.unitFrameVertUnscaled VPort.tunedVert
  have h1 : (⟨(VPort.tunedVertUnscaled P a g k).re / 10, (VPort.tunedVertUnscaled P a g k).im / 10⟩ :
      GaussianRat).toComplex = (1 / 10 : ℝ) • (VPort.tunedVertUnscaled P a g k).toComplex := by
    apply Complex.ext <;> simp [GaussianRat.toComplex] <;> ring
  rw [h1, mul_smul_comm]

/-- Helper: `⟨-h, -h⟩` lies on the lower designated facet segment of `protoOutLower` for `h ∈ [3.5, 7]`. -/
private lemma mem_segment_outLower_desig {a g : GaussianRat} (hp : VPort.AdmissibleParams a g)
    {h : ℝ} (hh1 : 35 / 10 ≤ h) (hh2 : h ≤ 7) :
    (⟨-h, -h⟩ : ℂ) ∈ segment ℝ (VPort.unitFrameVert VPort.protoOutLower a g ⟨4, by omega⟩)
                                (VPort.unitFrameVert VPort.protoOutLower a g ⟨5, by omega⟩) := by
  have hdesig_out : VPort.protoOutLower.desigIdx = ⟨4, by omega⟩ := by decide
  have hsup_out : (VPort.protoOutLower.supports ⟨4, by omega⟩).n = (1, -1) := by decide
  have hn_out : VPort.unitFrameNormal VPort.protoOutLower a g ⟨4, by omega⟩ = ⟨1, -1⟩ := by
    unfold VPort.unitFrameNormal; rw [if_pos hdesig_out.symm, hsup_out]
    simp [VPort.intPairToComplex]
  have hr_out : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
    unfold VPort.tunedRhs; rw [if_pos hdesig_out.symm]; norm_num
  have h4_eq : (VPort.unitFrameVert VPort.protoOutLower a g ⟨4, by omega⟩).re =
      (VPort.unitFrameVert VPort.protoOutLower a g ⟨4, by omega⟩).im := by
    have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoOutLower hp ⟨4, by omega⟩
    rw [hn_out, hr_out] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have h5_eq : (VPort.unitFrameVert VPort.protoOutLower a g ⟨5, by omega⟩).re =
      (VPort.unitFrameVert VPort.protoOutLower a g ⟨5, by omega⟩).im := by
    have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoOutLower hp ⟨5, by omega⟩
    have hprev : VPort.prev7 ⟨5, by omega⟩ = ⟨4, by omega⟩ := by decide
    rw [hprev, hn_out, hr_out] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have h4_re : (VPort.unitFrameVert VPort.protoOutLower a g ⟨4, by omega⟩).re ≤ -79 / 10 := by
    have hp4 := VPort.tuned_vertex_perturbation VPort.protoOutLower hp ⟨4, by omega⟩
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp4)
    have hv4 : VPort.protoOutLower.verts ⟨4, by omega⟩ = (-80, -80) := by decide
    rw [hv4] at hre; simp [VPort.intPairToComplex] at hre
    rw [unitFrameVert_eq_tenth, Complex.smul_re, smul_eq_mul]
    have hle : (VPort.unitFrameVertUnscaled VPort.protoOutLower a g ⟨4, by omega⟩).re + 80 ≤ 10⁻¹ := (abs_le.mp hre).2
    linarith only [hle]
  have h5_re : -23 / 10 ≤ (VPort.unitFrameVert VPort.protoOutLower a g ⟨5, by omega⟩).re := by
    have hp5 := VPort.tuned_vertex_perturbation VPort.protoOutLower hp ⟨5, by omega⟩
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp5)
    have hv5 : VPort.protoOutLower.verts ⟨5, by omega⟩ = (-22, -22) := by decide
    rw [hv5] at hre; simp [VPort.intPairToComplex] at hre
    rw [unitFrameVert_eq_tenth, Complex.smul_re, smul_eq_mul]
    have hge : -10⁻¹ ≤ (VPort.unitFrameVertUnscaled VPort.protoOutLower a g ⟨5, by omega⟩).re + 22 := (abs_le.mp hre).1
    linarith only [hge]
  set v4 := VPort.unitFrameVert VPort.protoOutLower a g ⟨4, by omega⟩
  set v5 := VPort.unitFrameVert VPort.protoOutLower a g ⟨5, by omega⟩
  rw [segment_eq_image]
  let s : ℝ := (-h - v4.re) / (v5.re - v4.re)
  have hden : 0 < v5.re - v4.re := by linarith only [h4_re, h5_re]
  refine ⟨s, ⟨div_nonneg (by linarith only [h4_re, hh2]) (le_of_lt hden),
              (div_le_one hden).mpr (by linarith only [h5_re, hh1])⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, s]; field_simp [ne_of_gt hden]; ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, ← h4_eq, ← h5_eq, s]; field_simp [ne_of_gt hden]; ring

/-- Helper: `⟨-h, -h⟩` lies on the lower designated facet segment of `protoInLower` (`0 → 1`) for `h ∈ [3.5, 8.5]`. -/
private lemma mem_segment_inLower_desig {a g : GaussianRat} (hp : VPort.AdmissibleParams a g)
    {h : ℝ} (hh1 : 35 / 10 ≤ h) (hh2 : h ≤ 85 / 10) :
    (⟨-h, -h⟩ : ℂ) ∈ segment ℝ (VPort.unitFrameVert VPort.protoInLower a g ⟨0, by omega⟩)
                                (VPort.unitFrameVert VPort.protoInLower a g ⟨1, by omega⟩) := by
  have hdesig_in : VPort.protoInLower.desigIdx = ⟨0, by omega⟩ := by decide
  have hsup_in : (VPort.protoInLower.supports ⟨0, by omega⟩).n = (-1, 1) := by decide
  have hn_in : VPort.unitFrameNormal VPort.protoInLower a g ⟨0, by omega⟩ = ⟨-1, 1⟩ := by
    unfold VPort.unitFrameNormal; rw [if_pos hdesig_in.symm, hsup_in]
    simp [VPort.intPairToComplex]
  have hr_in : (VPort.tunedRhs VPort.protoInLower ⟨0, by omega⟩ : ℝ) = 0 := by
    unfold VPort.tunedRhs; rw [if_pos hdesig_in.symm]; norm_num
  have h0_eq : (VPort.unitFrameVert VPort.protoInLower a g ⟨0, by omega⟩).re =
      (VPort.unitFrameVert VPort.protoInLower a g ⟨0, by omega⟩).im := by
    have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoInLower hp ⟨0, by omega⟩
    rw [hn_in, hr_in] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have h1_eq : (VPort.unitFrameVert VPort.protoInLower a g ⟨1, by omega⟩).re =
      (VPort.unitFrameVert VPort.protoInLower a g ⟨1, by omega⟩).im := by
    have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoInLower hp ⟨1, by omega⟩
    have hprev : VPort.prev7 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by decide
    rw [hprev, hn_in, hr_in] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have h0_re : -31 / 10 ≤ (VPort.unitFrameVert VPort.protoInLower a g ⟨0, by omega⟩).re := by
    have hp0 := VPort.tuned_vertex_perturbation VPort.protoInLower hp ⟨0, by omega⟩
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp0)
    have hv0 : VPort.protoInLower.verts ⟨0, by omega⟩ = (-30, -30) := by decide
    rw [hv0] at hre; simp [VPort.intPairToComplex] at hre
    rw [unitFrameVert_eq_tenth, Complex.smul_re, smul_eq_mul]
    have hge : -10⁻¹ ≤ (VPort.unitFrameVertUnscaled VPort.protoInLower a g ⟨0, by omega⟩).re + 30 := (abs_le.mp hre).1
    linarith only [hge]
  have h1_re : (VPort.unitFrameVert VPort.protoInLower a g ⟨1, by omega⟩).re ≤ -87 / 10 := by
    have hp1 := VPort.tuned_vertex_perturbation VPort.protoInLower hp ⟨1, by omega⟩
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp1)
    have hv1 : VPort.protoInLower.verts ⟨1, by omega⟩ = (-88, -88) := by decide
    rw [hv1] at hre; simp [VPort.intPairToComplex] at hre
    rw [unitFrameVert_eq_tenth, Complex.smul_re, smul_eq_mul]
    have hle : (VPort.unitFrameVertUnscaled VPort.protoInLower a g ⟨1, by omega⟩).re + 88 ≤ 10⁻¹ := (abs_le.mp hre).2
    linarith only [hle]
  set v0 := VPort.unitFrameVert VPort.protoInLower a g ⟨0, by omega⟩
  set v1 := VPort.unitFrameVert VPort.protoInLower a g ⟨1, by omega⟩
  rw [segment_eq_image]
  let s : ℝ := (v0.re - (-h)) / (v0.re - v1.re)
  have hden : 0 < v0.re - v1.re := by linarith only [h0_re, h1_re]
  refine ⟨s, ⟨div_nonneg (by linarith only [h0_re, hh1]) (le_of_lt hden),
              (div_le_one hden).mpr (by linarith only [h1_re, hh2])⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, s]; field_simp [ne_of_gt hden]; ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, ← h0_eq, ← h1_eq, s]; field_simp [ne_of_gt hden]; ring

/-- **Universal Lower-Flank Shared Segment Lemma**:
If `P_out` contains the lower designated facet edge of output port `(apex_out, a_out, g_out)`
and `P_in` contains the lower designated facet edge of input port `(apex_in, a_in, g_in)`,
and rigid motions `m_out, m_in` align their port directions (`m_out.r * unitFrame a_out = m_in.r * unitFrame a_in`)
with apex displacement `m_in.apply apex_in - m_out.apply apex_out = u_world * ⟨t, t⟩` for `0 ≤ t ≤ 1.01`,
then the placed polygons share a positive-length segment (`ShareSegment`). -/
lemma vport_lower_desigFacet_shareSegment
    {P_out P_in : SimplePolygon}
    {m_out m_in : Forcing.RigidMotion}
    {apex_out apex_in a_out g_out a_in g_in : GaussianRat}
    (hout_adm : VPort.AdmissibleParams a_out g_out)
    (hin_adm : VPort.AdmissibleParams a_in g_in)
    (hout_edge : segment ℝ
      (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex)
      (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex) ⊆ P_out.carrier)
    (hin_edge : segment ℝ
      (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex)
      (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex) ⊆ P_in.carrier)
    (hrot_align : m_out.r * VPort.unitFrame a_out = m_in.r * VPort.unitFrame a_in)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 101 / 100)
    (hapx : m_in.apply apex_in.toComplex - m_out.apply apex_out.toComplex =
      (m_out.r * VPort.unitFrame a_out) * ⟨t, t⟩) :
    ShareSegment (m_out.toPlaneRigid.mapSimplePolygon P_out)
                 (m_in.toPlaneRigid.mapSimplePolygon P_in) := by
  let u : ℂ := m_out.r * VPort.unitFrame a_out
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_mul, m_out.norm_r, one_mul]
    have ha_pos := GaussianRat.norm_toComplex_pos hout_adm.a_ne_zero
    unfold VPort.unitFrame
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (ne_of_gt ha_pos)]
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  let A : ℂ := m_out.apply apex_out.toComplex
  let p1 : Plane := c2p (A + u * ⟨-7 / 2, -7 / 2⟩)
  let p2 : Plane := c2p (A + u * ⟨-11 / 2, -11 / 2⟩)
  have hp12 : p1 ≠ p2 := by
    intro heq
    have h1 : A + u * ⟨-7 / 2, -7 / 2⟩ = A + u * ⟨-11 / 2, -11 / 2⟩ := by
      have h0 := congrArg p2c heq; simpa [p1, p2] using h0
    have h2 : u * (⟨-7 / 2, -7 / 2⟩ - ⟨-11 / 2, -11 / 2⟩) = 0 := by
      rw [mul_sub]; exact sub_eq_zero.mpr (add_left_cancel h1)
    rcases mul_eq_zero.mp h2 with hu0 | hd0
    · exact hu_ne hu0
    · have := congrArg Complex.re hd0; norm_num at this
  have huf_mul : ∀ (a : GaussianRat) (ha : a ≠ 0) (z : ℂ),
      VPort.unitFrame a * (starRingEnd ℂ (VPort.unitFrame a) * z) = z := by
    intro a ha z
    have hpos := GaussianRat.norm_toComplex_pos ha
    have hnorm : ‖VPort.unitFrame a‖ = 1 := by
      unfold VPort.unitFrame
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (ne_of_gt hpos)]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have hmem_out : ∀ h : ℝ, 35 / 10 ≤ h → h ≤ 7 →
      c2p (A + u * ⟨-h, -h⟩) ∈ (m_out.toPlaneRigid.mapSimplePolygon P_out).carrier := by
    intro h hh1 hh2
    have hfac := mem_segment_outLower_desig hout_adm hh1 hh2
    have hseg_loc : c2p (apex_out.toComplex + VPort.unitFrame a_out * ⟨-h, -h⟩) ∈
        segment ℝ (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex)
                  (c2p (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex) := by
      rw [c2p_mem_segment_iff]
      rw [segment_eq_image] at hfac ⊢
      rcases hfac with ⟨s, hs, hval⟩
      refine ⟨s, hs, ?_⟩
      have hv4 : (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩).toComplex =
          apex_out.toComplex + VPort.unitFrame a_out * VPort.unitFrameVert VPort.protoOutLower a_out g_out ⟨4, by omega⟩ := by
        rw [GaussianRat.toComplex_add, VPort.unitFrameVert, huf_mul _ hout_adm.a_ne_zero]
      have hv5 : (apex_out + VPort.tunedVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩).toComplex =
          apex_out.toComplex + VPort.unitFrame a_out * VPort.unitFrameVert VPort.protoOutLower a_out g_out ⟨5, by omega⟩ := by
        rw [GaussianRat.toComplex_add, VPort.unitFrameVert, huf_mul _ hout_adm.a_ne_zero]
      dsimp only; rw [hv4, hv5, ← hval]
      simp only [Complex.real_smul]; push_cast; ring
    have hcar : c2p (apex_out.toComplex + VPort.unitFrame a_out * ⟨-h, -h⟩) ∈ P_out.poly.carrier := hout_edge hseg_loc
    rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
    refine ⟨c2p (apex_out.toComplex + VPort.unitFrame a_out * ⟨-h, -h⟩), hcar, ?_⟩
    rw [Forcing.RigidMotion.toPlaneRigid_apply]
    congr 1; simp only [A, u, Forcing.RigidMotion.apply]; ring
  have hmem_in : ∀ h : ℝ, 35 / 10 ≤ h → h ≤ 7 →
      c2p (A + u * ⟨-h, -h⟩) ∈ (m_in.toPlaneRigid.mapSimplePolygon P_in).carrier := by
    intro h hh1 hh2
    have hfac := mem_segment_inLower_desig hin_adm (h := h + t) (by linarith only [hh1, ht0]) (by linarith only [hh2, ht1])
    have hseg_loc : c2p (apex_in.toComplex + VPort.unitFrame a_in * ⟨-(h + t), -(h + t)⟩) ∈
        segment ℝ (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex)
                  (c2p (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex) := by
      rw [c2p_mem_segment_iff]
      rw [segment_eq_image] at hfac ⊢
      rcases hfac with ⟨s, hs, hval⟩
      refine ⟨s, hs, ?_⟩
      have hv0 : (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨0, by omega⟩).toComplex =
          apex_in.toComplex + VPort.unitFrame a_in * VPort.unitFrameVert VPort.protoInLower a_in g_in ⟨0, by omega⟩ := by
        rw [GaussianRat.toComplex_add, VPort.unitFrameVert, huf_mul _ hin_adm.a_ne_zero]
      have hv1 : (apex_in + VPort.tunedVert VPort.protoInLower a_in g_in ⟨1, by omega⟩).toComplex =
          apex_in.toComplex + VPort.unitFrame a_in * VPort.unitFrameVert VPort.protoInLower a_in g_in ⟨1, by omega⟩ := by
        rw [GaussianRat.toComplex_add, VPort.unitFrameVert, huf_mul _ hin_adm.a_ne_zero]
      dsimp only; rw [hv0, hv1, ← hval]
      simp only [Complex.real_smul]; push_cast; ring
    have hcar : c2p (apex_in.toComplex + VPort.unitFrame a_in * ⟨-(h + t), -(h + t)⟩) ∈ P_in.poly.carrier := hin_edge hseg_loc
    rw [SimplePolygon.carrier, PlaneRigidMotion.mapSimplePolygon, PlaneRigidMotion.carrier_mapClosedPolygon]
    refine ⟨c2p (apex_in.toComplex + VPort.unitFrame a_in * ⟨-(h + t), -(h + t)⟩), hcar, ?_⟩
    rw [Forcing.RigidMotion.toPlaneRigid_apply]
    congr 1
    have hsub : (⟨-(h + t), -(h + t)⟩ : ℂ) + ⟨t, t⟩ = ⟨-h, -h⟩ := by apply Complex.ext <;> simp
    have h1 : m_in.apply (apex_in.toComplex + VPort.unitFrame a_in * ⟨-(h + t), -(h + t)⟩) =
        m_in.apply apex_in.toComplex + u * ⟨-(h + t), -(h + t)⟩ := by
      simp only [Forcing.RigidMotion.apply, u, hrot_align]; ring
    rw [h1]
    have h2 : m_in.apply apex_in.toComplex = A + u * ⟨t, t⟩ := eq_add_of_sub_eq' hapx
    rw [h2, add_assoc, ← mul_add, add_comm (⟨t, t⟩ : ℂ), hsub]
  refine ⟨p1, p2, hp12, ?_⟩
  intro x hx
  rw [segment_eq_image] at hx; rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  dsimp only
  let h : ℝ := 7 / 2 + 2 * s
  have hx_eq : (1 - s) • p1 + s • p2 = c2p (A + u * ⟨-h, -h⟩) := by
    have h1 : (1 - s) • (A + u * ⟨-7 / 2, -7 / 2⟩) + s • (A + u * ⟨-11 / 2, -11 / 2⟩) =
        A + u * ⟨-h, -h⟩ := by
      have hc : ((1 - s : ℝ) : ℂ) * ⟨-7 / 2, -7 / 2⟩ + (s : ℂ) * ⟨-11 / 2, -11 / 2⟩ = ⟨-h, -h⟩ := by
        apply Complex.ext <;> simp [h] <;> ring
      simp only [Complex.real_smul]
      calc (↑(1 - s) : ℂ) * (A + u * ⟨-7 / 2, -7 / 2⟩) + ↑s * (A + u * ⟨-11 / 2, -11 / 2⟩)
          = (↑(1 - s) + ↑s) * A + u * (↑(1 - s) * ⟨-7 / 2, -7 / 2⟩ + ↑s * ⟨-11 / 2, -11 / 2⟩) := by ring
        _ = A + u * ⟨-h, -h⟩ := by rw [hc]; push_cast; ring
    rw [← h1]; ext j; fin_cases j <;> simp [p1, p2, c2p]
  rw [hx_eq]
  exact ⟨hmem_out h (by dsimp [h]; linarith only [hs0]) (by dsimp [h]; linarith only [hs1]),
         hmem_in h (by dsimp [h]; linarith only [hs0]) (by dsimp [h]; linarith only [hs1])⟩

/-- Helper: `framePoly W hW` contains the lower designated facet edge of its root output port `A_0`. -/
lemma framePoly_rootOutLower_edge (W : PairedReturnWord) (hW : PairedDataSetting W) :
    segment ℝ
      (c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨4, by omega⟩).toComplex)
      (c2p (rootApexQ + VPort.tunedVert VPort.protoOutLower (tagRotQ W 1) 1 ⟨5, by omega⟩).toComplex) ⊆
      (framePoly W hW).toSimplePolygon.carrier := by
  intro x hx
  rw [SimplePolygon.carrier, RatSimplePolygon.toSimplePolygon, framePoly_poly,
    Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion]
  change ∃ i : ZMod (framePolyM W + 3),
    x ∈ segment ℝ (c2p (frameVertQ W i).toComplex) (c2p (frameVertQ W (i + 1)).toComplex)
  let K := gearQuarterCount (gearRadiusNat W)
  have hK_eq : K = gearQuarterCount (gearRadiusNat W) := rfl
  have hM_eq : framePolyM W = 4 * K + 20 := rfl
  let idx : ZMod (framePolyM W + 3) := ((4 * K + 7 : ℕ) : ZMod (framePolyM W + 3))
  refine ⟨idx, ?_⟩
  have hval : idx.val = 4 * K + 7 := ZMod.val_natCast_of_lt (by omega)
  have hval1 : (idx + 1).val = 4 * K + 8 := by rw [framePolyM_val_add1, if_pos (by omega), hval]
  have hv1 : frameVertQ W idx = frameChamberVertsQ W ⟨6, by omega⟩ :=
    (frameVert_chamber_eq W idx (by omega)).trans (congrArg (frameChamberVertsQ W) (Fin.ext (by dsimp; omega)))
  have hv2 : frameVertQ W (idx + 1) = frameChamberVertsQ W ⟨7, by omega⟩ :=
    (frameVert_chamber_eq W (idx + 1) (by omega)).trans (congrArg (frameChamberVertsQ W) (Fin.ext (by dsimp; omega)))
  rw [hv1, hv2]; exact hx

/-- Helper: `cardPolySimple S hS` contains the lower designated facet edge of any output port `j < S.outPorts.length`. -/
lemma cardPoly_outPort_lower_edge {S : CardSpec} (hS : ValidCardSpec S)
    {j : ℕ} (hj : j < S.outPorts.length) :
    let pt := S.outPorts[j]'hj
    segment ℝ
      (c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩).toComplex)
      (c2p (pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩).toComplex) ⊆
      (cardPolySimple S hS).carrier := by
  intro pt x hx
  rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion]
  change ∃ i : ZMod (cardPolyM S + 3),
    x ∈ segment ℝ (c2p (cardVertQ S i).toComplex) (c2p (cardVertQ S (i + 1)).toComplex)
  let k : ℕ := cardB0 S + cardB1 S + 2 + 16 * j + 2
  have hk_lt : k < cardVertCount S := by unfold cardVertCount cardB2; dsimp [k]; omega
  have hk1_lt : k + 1 < cardVertCount S := by unfold cardVertCount cardB2; dsimp [k]; omega
  let idx : ZMod (cardPolyM S + 3) := (k : ZMod (cardPolyM S + 3))
  refine ⟨idx, ?_⟩
  have hv1 : cardVertQ S idx = pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨4, by omega⟩ := by
    dsimp [idx]
    rw [cardVertQ_b2 (by dsimp [k]; omega) (by unfold cardB2; dsimp [k]; omega)]
    rw [dif_neg (by dsimp [k]; omega), dif_neg (by dsimp [k]; omega), dif_pos (by dsimp [k]; omega)]
    have hdiv : (k - (cardB0 S + cardB1 S) - 2) / 16 = j := by dsimp [k]; omega
    have hmod : (k - (cardB0 S + cardB1 S) - 2) % 16 = 2 := by dsimp [k]; omega
    simp only [hdiv, hmod, outPortVertQ, pt]; rfl
  have hv2 : cardVertQ S (idx + 1) = pt.apex + VPort.tunedVert VPort.protoOutLower pt.a S.g ⟨5, by omega⟩ := by
    have hidx1 : idx + 1 = ((k + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by simp [idx]
    rw [hidx1, cardVertQ_b2 (by dsimp [k]; omega) (by unfold cardB2; dsimp [k]; omega)]
    rw [dif_neg (by dsimp [k]; omega), dif_neg (by dsimp [k]; omega), dif_pos (by dsimp [k]; omega)]
    have hdiv : (k + 1 - (cardB0 S + cardB1 S) - 2) / 16 = j := by dsimp [k]; omega
    have hmod : (k + 1 - (cardB0 S + cardB1 S) - 2) % 16 = 3 := by dsimp [k]; omega
    simp only [hdiv, hmod, outPortVertQ, pt]
  rw [hv1, hv2]; exact hx

/-- Helper: `cardPolySimple S hS` contains the lower designated facet edge of any input port `j < S.inPorts.length`. -/
lemma cardPoly_inPort_lower_edge {S : CardSpec} (hS : ValidCardSpec S)
    {j : ℕ} (hj : j < S.inPorts.length) :
    let pt := S.inPorts[j]'hj
    segment ℝ
      (c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩).toComplex)
      (c2p (pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩).toComplex) ⊆
      (cardPolySimple S hS).carrier := by
  intro pt x hx
  rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion]
  change ∃ i : ZMod (cardPolyM S + 3),
    x ∈ segment ℝ (c2p (cardVertQ S i).toComplex) (c2p (cardVertQ S (i + 1)).toComplex)
  let base := cardB0 S + cardB1 S + cardB2 S + cardB3 S + cardB4 S
  let k : ℕ := base + 16 * j + 7
  have hk_lt : k < cardVertCount S := by unfold cardVertCount cardB5; dsimp [k, base]; omega
  have hk1_lt : k + 1 < cardVertCount S := by unfold cardVertCount cardB5; dsimp [k, base]; omega
  let idx : ZMod (cardPolyM S + 3) := (k : ZMod (cardPolyM S + 3))
  refine ⟨idx, ?_⟩
  have hv1 : cardVertQ S idx = pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨0, by omega⟩ := by
    dsimp [idx]
    rw [cardVertQ_b5 (by dsimp [k, base]; omega) hk_lt]
    have hdiv : (k - base) / 16 = j := by dsimp [k]; omega
    have hmod : (k - base) % 16 = 7 := by dsimp [k]; omega
    simp only [base, hdiv, hmod, inPortVertQ, pt]; rfl
  have hv2 : cardVertQ S (idx + 1) = pt.apex + VPort.tunedVert VPort.protoInLower pt.a S.g ⟨1, by omega⟩ := by
    have hidx1 : idx + 1 = ((k + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by simp [idx]
    rw [hidx1, cardVertQ_b5 (by dsimp [k, base]; omega) hk1_lt]
    have hdiv : (k + 1 - base) / 16 = j := by dsimp [k]; omega
    have hmod : (k + 1 - base) % 16 = 8 := by dsimp [k]; omega
    simp only [base, hdiv, hmod, inPortVertQ, pt]
  rw [hv1, hv2]; exact hx

/-! ### Section 5f Part 2C: V-Port Open Separating Cones (`vportOpenSep` & `inPortOpenSep`) -/

/-- Unit-frame coordinate `w(p) = conj(u) * (p2c p - apex)` for a V-port with apex `apex` and unit direction `u`. -/
noncomputable def vportCoord (apex u : ℂ) (p : Plane) : ℂ :=
  starRingEnd ℂ u * (p2c p - apex)

lemma vportCoord_c2p_add {apex u w : ℂ} (hu : ‖u‖ = 1) :
    vportCoord apex u (c2p (apex + u * w)) = w := by
  unfold vportCoord
  rw [p2c_c2p, add_sub_cancel_left, ← mul_assoc, mul_comm (starRingEnd ℂ u) u,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  simp

noncomputable def vportReLin (u : ℂ) : Plane →ₗ[ℝ] ℝ where
  toFun p := (starRingEnd ℂ u * p2c p).re
  map_add' p q := by simp [p2c, mul_add]; ring
  map_smul' c p := by
    have h : p2c (c • p) = (c : ℂ) * p2c p := by apply Complex.ext <;> simp [p2c]
    rw [h, ← mul_assoc, mul_comm (starRingEnd ℂ u) (c : ℂ), mul_assoc]; simp

noncomputable def vportImLin (u : ℂ) : Plane →ₗ[ℝ] ℝ where
  toFun p := (starRingEnd ℂ u * p2c p).im
  map_add' p q := by simp [p2c, mul_add]; ring
  map_smul' c p := by
    have h : p2c (c • p) = (c : ℂ) * p2c p := by apply Complex.ext <;> simp [p2c]
    rw [h, ← mul_assoc, mul_comm (starRingEnd ℂ u) (c : ℂ), mul_assoc]; simp

lemma vportCoord_re (apex u : ℂ) (p : Plane) :
    (vportCoord apex u p).re = vportReLin u p - (starRingEnd ℂ u * apex).re := by
  unfold vportCoord vportReLin; simp [mul_sub]

lemma vportCoord_im (apex u : ℂ) (p : Plane) :
    (vportCoord apex u p).im = vportImLin u p - (starRingEnd ℂ u * apex).im := by
  unfold vportCoord vportImLin; simp [mul_sub]

/-- Open connected separating set on the input side of an output V-port `(apex, u)`. -/
def vportOpenSep (apex u : ℂ) : Set Plane :=
  {p | 18.1 < (vportCoord apex u p).im} ∪
  {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧ 11 < (vportCoord apex u p).im} ∪
  {p | 0 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧ -21.5 < (vportCoord apex u p).im} ∪
  {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧
       0 < (vportCoord apex u p).im ∧ 0 < (vportCoord apex u p).re + (vportCoord apex u p).im} ∪
  {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧
       -21.5 < (vportCoord apex u p).im ∧ (vportCoord apex u p).im < 0 ∧
       0 < (vportCoord apex u p).re - (vportCoord apex u p).im} ∪
  {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧
       -21.5 < (vportCoord apex u p).im ∧ (vportCoord apex u p).im < -11}

private lemma vportOpenSep_isConnected {apex u : ℂ} (hu : ‖u‖ = 1) :
    IsConnected (vportOpenSep apex u) := by
  let a0 := (starRingEnd ℂ u * apex).re
  let b0 := (starRingEnd ℂ u * apex).im
  have hgt_re : ∀ c : ℝ, Convex ℝ {p | c < (vportCoord apex u p).re} := fun c => by
    convert convex_lin_gt (vportReLin u) (c + a0) using 1
    ext p; simp only [Set.mem_setOf_eq, vportCoord_re, a0]; constructor <;> intro h <;> linarith only [h]
  have hlt_re : ∀ c : ℝ, Convex ℝ {p | (vportCoord apex u p).re < c} := fun c => by
    convert convex_lin_lt (vportReLin u) (c + a0) using 1
    ext p; simp only [Set.mem_setOf_eq, vportCoord_re, a0]; constructor <;> intro h <;> linarith only [h]
  have hgt_im : ∀ c : ℝ, Convex ℝ {p | c < (vportCoord apex u p).im} := fun c => by
    convert convex_lin_gt (vportImLin u) (c + b0) using 1
    ext p; simp only [Set.mem_setOf_eq, vportCoord_im, b0]; constructor <;> intro h <;> linarith only [h]
  have hlt_im : ∀ c : ℝ, Convex ℝ {p | (vportCoord apex u p).im < c} := fun c => by
    convert convex_lin_lt (vportImLin u) (c + b0) using 1
    ext p; simp only [Set.mem_setOf_eq, vportCoord_im, b0]; constructor <;> intro h <;> linarith only [h]
  have hgt_sum : Convex ℝ {p | 0 < (vportCoord apex u p).re + (vportCoord apex u p).im} := by
    convert convex_lin_gt (vportReLin u + vportImLin u) (a0 + b0) using 1
    ext p; simp only [Set.mem_setOf_eq, LinearMap.add_apply, vportCoord_re, vportCoord_im, a0, b0]
    constructor <;> intro h <;> linarith only [h]
  have hgt_diff : Convex ℝ {p | 0 < (vportCoord apex u p).re - (vportCoord apex u p).im} := by
    convert convex_lin_gt (vportReLin u - vportImLin u) (a0 - b0) using 1
    ext p; simp only [Set.mem_setOf_eq, LinearMap.sub_apply, vportCoord_re, vportCoord_im, a0, b0]
    constructor <;> intro h <;> linarith only [h]
  let pt : ℝ → ℝ → Plane := fun x y => c2p (apex + u * ⟨x, y⟩)
  have hpt : ∀ x y, (vportCoord apex u (pt x y)).re = x ∧ (vportCoord apex u (pt x y)).im = y := fun x y => by
    dsimp [pt]; rw [vportCoord_c2p_add hu]; exact ⟨rfl, rfl⟩
  have hT : IsConnected {p | 18.1 < (vportCoord apex u p).im} :=
    (hgt_im 18.1).isConnected ⟨pt 0 20, by simp only [Set.mem_setOf_eq, (hpt 0 20).2]; norm_num⟩
  have hS0 : IsConnected {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧ 11 < (vportCoord apex u p).im} :=
    ((hgt_re (-11)).inter ((hlt_re 100).inter (hgt_im 11))).isConnected
      ⟨pt 0 20, by simp only [Set.mem_inter_iff, Set.mem_setOf_eq, (hpt 0 20).1, (hpt 0 20).2]; norm_num⟩
  have hS1 : IsConnected {p | 0 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧ -21.5 < (vportCoord apex u p).im} :=
    ((hgt_re 0).inter ((hlt_re 100).inter (hgt_im (-21.5)))).isConnected
      ⟨pt 1 20, by simp only [Set.mem_inter_iff, Set.mem_setOf_eq, (hpt 1 20).1, (hpt 1 20).2]; norm_num⟩
  have hS2 : IsConnected {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧
      0 < (vportCoord apex u p).im ∧ 0 < (vportCoord apex u p).re + (vportCoord apex u p).im} :=
    ((hgt_re (-11)).inter ((hlt_re 100).inter ((hgt_im 0).inter hgt_sum))).isConnected
      ⟨pt 1 1, by simp only [Set.mem_inter_iff, Set.mem_setOf_eq, (hpt 1 1).1, (hpt 1 1).2]; norm_num⟩
  have hS3 : IsConnected {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧
      -21.5 < (vportCoord apex u p).im ∧ (vportCoord apex u p).im < 0 ∧
      0 < (vportCoord apex u p).re - (vportCoord apex u p).im} :=
    ((hgt_re (-11)).inter ((hlt_re 100).inter ((hgt_im (-21.5)).inter ((hlt_im 0).inter hgt_diff)))).isConnected
      ⟨pt 1 (-1), by simp only [Set.mem_inter_iff, Set.mem_setOf_eq, (hpt 1 (-1)).1, (hpt 1 (-1)).2]; norm_num⟩
  have hS4 : IsConnected {p | -11 < (vportCoord apex u p).re ∧ (vportCoord apex u p).re < 100 ∧
      -21.5 < (vportCoord apex u p).im ∧ (vportCoord apex u p).im < -11} :=
    ((hgt_re (-11)).inter ((hlt_re 100).inter ((hgt_im (-21.5)).inter (hlt_im (-11))))).isConnected
      ⟨pt 1 (-15), by simp only [Set.mem_inter_iff, Set.mem_setOf_eq, (hpt 1 (-15)).1, (hpt 1 (-15)).2]; norm_num⟩
  have h01 := isConnected_union hT hS0 ⟨pt 0 20,
    by simp only [Set.mem_setOf_eq, (hpt 0 20).2]; norm_num,
    by simp only [Set.mem_setOf_eq, (hpt 0 20).1, (hpt 0 20).2]; norm_num⟩
  have h02 := isConnected_union h01 hS1 ⟨pt 1 20,
    Or.inr (by simp only [Set.mem_setOf_eq, (hpt 1 20).1, (hpt 1 20).2]; norm_num),
    by simp only [Set.mem_setOf_eq, (hpt 1 20).1, (hpt 1 20).2]; norm_num⟩
  have h03 := isConnected_union h02 hS2 ⟨pt 1 1,
    Or.inr (by simp only [Set.mem_setOf_eq, (hpt 1 1).1, (hpt 1 1).2]; norm_num),
    by simp only [Set.mem_setOf_eq, (hpt 1 1).1, (hpt 1 1).2]; norm_num⟩
  have h04 := isConnected_union h03 hS3 ⟨pt 1 (-1),
    Or.inl (Or.inr (by simp only [Set.mem_setOf_eq, (hpt 1 (-1)).1, (hpt 1 (-1)).2]; norm_num)),
    by simp only [Set.mem_setOf_eq, (hpt 1 (-1)).1, (hpt 1 (-1)).2]; norm_num⟩
  exact isConnected_union h04 hS4 ⟨pt 1 (-15),
    Or.inl (Or.inl (Or.inr (by simp only [Set.mem_setOf_eq, (hpt 1 (-15)).1, (hpt 1 (-15)).2]; norm_num))),
    by simp only [Set.mem_setOf_eq, (hpt 1 (-15)).1, (hpt 1 (-15)).2]; norm_num⟩

private lemma vportOpenSep_mem_of_sep {apex u : ℂ} {p : Plane}
    (hre1 : -11 < (vportCoord apex u p).re) (hre2 : (vportCoord apex u p).re < 100)
    (him1 : -21.5 < (vportCoord apex u p).im)
    (hsep : 0 < (vportCoord apex u p).re + min |(vportCoord apex u p).im| 11) :
    p ∈ vportOpenSep apex u := by
  by_cases h1 : 11 < (vportCoord apex u p).im
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hre1, hre2, h1⟩))))
  · by_cases h2 : 0 < (vportCoord apex u p).im
    · apply Or.inl; apply Or.inl; apply Or.inr
      refine ⟨hre1, hre2, h2, ?_⟩
      have hm : min |(vportCoord apex u p).im| 11 ≤ (vportCoord apex u p).im := by
        rw [abs_of_pos h2]; exact min_le_left _ _
      linarith only [hsep, hm]
    · by_cases h3 : (vportCoord apex u p).im = 0
      · apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inr
        have hm : min |(vportCoord apex u p).im| 11 = 0 := by rw [h3, abs_zero]; norm_num
        exact ⟨by linarith only [hsep, hm], hre2, him1⟩
      · have hneg : (vportCoord apex u p).im < 0 := lt_of_le_of_ne (not_lt.mp h2) h3
        by_cases h4 : (vportCoord apex u p).im < -11
        · exact Or.inr ⟨hre1, hre2, him1, h4⟩
        · apply Or.inl; apply Or.inr
          refine ⟨hre1, hre2, him1, hneg, ?_⟩
          have hm : min |(vportCoord apex u p).im| 11 ≤ -(vportCoord apex u p).im := by
            rw [abs_of_neg hneg]; exact min_le_left _ _
          linarith only [hsep, hm]

/-- Helper: every point `p` with `w.re ≤ -11` and `w.im ≤ 18.1` is NOT in `vportOpenSep`. -/
lemma not_mem_vportOpenSep_of_left {apex u : ℂ} {p : Plane}
    (hre : (vportCoord apex u p).re ≤ -11) (him : (vportCoord apex u p).im ≤ 18.1) :
    p ∉ vportOpenSep apex u := by
  rintro (((((h | h) | h) | h) | h) | h)
  · simp only [Set.mem_setOf_eq] at h; linarith only [him, h]
  · linarith only [hre, h.1]
  · linarith only [hre, h.1]
  · linarith only [hre, h.1]
  · linarith only [hre, h.1]
  · linarith only [hre, h.1]

/-- Helper: every point `p` with `w.re - w.im ≤ 0` and `-11 ≤ w.im ≤ 0` is NOT in `vportOpenSep`. -/
lemma not_mem_vportOpenSep_of_lower {apex u : ℂ} {p : Plane}
    (hdiff : (vportCoord apex u p).re - (vportCoord apex u p).im ≤ 0)
    (him1 : -11 ≤ (vportCoord apex u p).im) (him2 : (vportCoord apex u p).im ≤ 0) :
    p ∉ vportOpenSep apex u := by
  rintro (((((h | h) | h) | h) | h) | h)
  · simp only [Set.mem_setOf_eq] at h; linarith only [him2, h]
  · linarith only [him2, h.2.2]
  · linarith only [hdiff, him2, h.1]
  · linarith only [him2, h.2.2.1]
  · linarith only [hdiff, h.2.2.2.2]
  · linarith only [him1, h.2.2.2]

/-- Helper: every point `p` with `w.re + w.im ≤ 0` and `0 ≤ w.im ≤ 11` is NOT in `vportOpenSep`. -/
lemma not_mem_vportOpenSep_of_upper {apex u : ℂ} {p : Plane}
    (hsum : (vportCoord apex u p).re + (vportCoord apex u p).im ≤ 0)
    (him1 : 0 ≤ (vportCoord apex u p).im) (him2 : (vportCoord apex u p).im ≤ 11) :
    p ∉ vportOpenSep apex u := by
  rintro (((((h | h) | h) | h) | h) | h)
  · simp only [Set.mem_setOf_eq] at h; linarith only [him2, h]
  · linarith only [him2, h.2.2]
  · linarith only [hsum, him1, h.1]
  · linarith only [hsum, h.2.2.2]
  · linarith only [him1, h.2.2.2.1]
  · linarith only [him1, h.2.2.2]

/-- Helper: every point `p` with `w.im ≤ -21.5` is NOT in `vportOpenSep`. -/
lemma not_mem_vportOpenSep_of_below {apex u : ℂ} {p : Plane}
    (him : (vportCoord apex u p).im ≤ -21.5) :
    p ∉ vportOpenSep apex u := by
  rintro (((((h | h) | h) | h) | h) | h)
  · simp only [Set.mem_setOf_eq] at h; linarith only [him, h]
  · linarith only [him, h.2.2]
  · linarith only [him, h.2.2]
  · linarith only [him, h.2.2.1]
  · linarith only [him, h.2.2.1]
  · linarith only [him, h.2.2.1]

/-- Helper: every point `p` with `100 ≤ w.re` and `w.im ≤ 18.1` is NOT in `vportOpenSep`. -/
lemma not_mem_vportOpenSep_of_right {apex u : ℂ} {p : Plane}
    (hre : 100 ≤ (vportCoord apex u p).re) (him : (vportCoord apex u p).im ≤ 18.1) :
    p ∉ vportOpenSep apex u := by
  rintro (((((h | h) | h) | h) | h) | h)
  · simp only [Set.mem_setOf_eq] at h; linarith only [him, h]
  · linarith only [hre, h.2.1]
  · linarith only [hre, h.2.1]
  · linarith only [hre, h.2.1]
  · linarith only [hre, h.2.1]
  · linarith only [hre, h.2.1]

/-- Helper: `vportCoord` of a convex combination is the convex combination of `vportCoord`s. -/
lemma vportCoord_mem_segment {apex u : ℂ} {a b x : Plane} (hx : x ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (vportCoord apex u x).re = (1 - t) * (vportCoord apex u a).re + t * (vportCoord apex u b).re ∧
      (vportCoord apex u x).im = (1 - t) * (vportCoord apex u a).im + t * (vportCoord apex u b).im := by
  rw [segment_eq_image] at hx; rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · simp only [vportCoord_re, map_add, map_smul, smul_eq_mul]; ring
  · simp only [vportCoord_im, map_add, map_smul, smul_eq_mul]; ring

/-- Helper: `‖VPort.unitFrame a‖ = 1` for `a ≠ 0`. -/
lemma norm_unitFrame_eq_one {a : GaussianRat} (ha : a ≠ 0) :
    ‖VPort.unitFrame a‖ = 1 := by
  have hpos := GaussianRat.norm_toComplex_pos ha
  unfold VPort.unitFrame
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (ne_of_gt hpos)]

/-- Helper: for admissible `(a, g)`, `conj(unitFrame a) * g.toComplex` is within `3 / 10^6` of `1`. -/
lemma norm_relRot_sub_one_le {a g : GaussianRat} (hp : VPort.AdmissibleParams a g) :
    ‖starRingEnd ℂ (VPort.unitFrame a) * g.toComplex - 1‖ ≤ 3 / 10 ^ 6 := by
  have hnorm_a : ‖VPort.unitFrame a‖ = 1 := norm_unitFrame_eq_one hp.a_ne_zero
  have hnorm_g : ‖g.toComplex‖ = 1 := by
    have hns : g.toComplex.re ^ 2 + g.toComplex.im ^ 2 = 1 := by
      have := hp.g_unit; unfold GaussianRat.normSq at this; simp only [GaussianRat.toComplex]; exact_mod_cast this
    rw [Complex.norm_eq_sqrt_sq_add_sq, hns, Real.sqrt_one]
  have hexp_sub : ∀ θ : ℝ, ‖Complex.exp (↑θ * Complex.I) - 1‖ ≤ |θ| := fun θ => by
    have hsq : ‖Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.one_re, Complex.one_im, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos := Forcing.one_sub_cos_le_half_sq θ
      nlinarith only [hsc, hcos]
    have hnn := norm_nonneg (Complex.exp (↑θ * Complex.I) - 1)
    rw [← sq_abs θ] at hsq
    nlinarith only [hsq, hnn, abs_nonneg θ]
  have ha_sub : ‖VPort.unitFrame a - 1‖ ≤ 1 / 10 ^ 6 := by
    have ha_ne : a.toComplex ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (GaussianRat.norm_toComplex_pos hp.a_ne_zero))
    have huf : VPort.unitFrame a = Complex.exp (↑(Complex.arg a.toComplex) * Complex.I) := by
      unfold VPort.unitFrame; exact unit_eq_exp_arg ha_ne
    rw [huf]; exact le_trans (hexp_sub _) hp.arg_a_le
  have hg_sub : ‖g.toComplex - 1‖ ≤ 1 / 10 ^ 6 := by
    have hg_ne : g.toComplex ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_g; norm_num at hnorm_g
    have hge : g.toComplex = Complex.exp (↑(Complex.arg g.toComplex) * Complex.I) := by
      have := unit_eq_exp_arg hg_ne; rw [hnorm_g, Complex.ofReal_one, div_one] at this; exact this
    rw [hge]; exact le_trans (hexp_sub _) hp.arg_g_le
  have hsplit : starRingEnd ℂ (VPort.unitFrame a) * g.toComplex - 1 =
      starRingEnd ℂ (VPort.unitFrame a) * (g.toComplex - 1) + starRingEnd ℂ (VPort.unitFrame a - 1) := by
    rw [map_sub, map_one]; ring
  rw [hsplit]
  calc ‖starRingEnd ℂ (VPort.unitFrame a) * (g.toComplex - 1) + starRingEnd ℂ (VPort.unitFrame a - 1)‖
      ≤ ‖starRingEnd ℂ (VPort.unitFrame a) * (g.toComplex - 1)‖ + ‖starRingEnd ℂ (VPort.unitFrame a - 1)‖ := norm_add_le _ _
    _ = ‖g.toComplex - 1‖ + ‖VPort.unitFrame a - 1‖ := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_conj, hnorm_a, one_mul]
    _ ≤ 3 / 10 ^ 6 := by linarith only [hg_sub, ha_sub]

/-- Helper: `vportCoord` of a `gPt` vertex relative to `pt.apex` is within `3 * 10⁻⁶ * (|du| + |dv|)` of `(du, dv)`. -/
lemma vportCoord_gPt_approx {a g : GaussianRat} (hp : VPort.AdmissibleParams a g)
    (apex : GaussianRat) (du dv : ℚ) :
    let w := vportCoord apex.toComplex (VPort.unitFrame a)
      (c2p (gPt g (gCoordU g apex + du) (gCoordV g apex + dv)).toComplex)
    |w.re - (du : ℝ)| ≤ (3 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) ∧
    |w.im - (dv : ℝ)| ≤ (3 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) := by
  have hsp : gPt g (gCoordU g apex + du) (gCoordV g apex + dv) = apex + gPt g du dv := by
    calc gPt g (gCoordU g apex + du) (gCoordV g apex + dv)
        = gPt g (gCoordU g apex) (gCoordV g apex) + gPt g du dv := by ext <;> simp [gPt] <;> ring
      _ = apex + gPt g du dv := by rw [gPt_gCoord hp.g_unit]
  have hg_mul : (gPt g du dv).toComplex = g.toComplex * ⟨(du : ℝ), (dv : ℝ)⟩ := by
    apply Complex.ext <;> simp [gPt, GaussianRat.toComplex] <;> ring
  have hw_eq : vportCoord apex.toComplex (VPort.unitFrame a)
      (c2p (gPt g (gCoordU g apex + du) (gCoordV g apex + dv)).toComplex) - ⟨(du : ℝ), (dv : ℝ)⟩ =
      (starRingEnd ℂ (VPort.unitFrame a) * g.toComplex - 1) * ⟨(du : ℝ), (dv : ℝ)⟩ := by
    unfold vportCoord; rw [p2c_c2p, hsp, GaussianRat.toComplex_add, add_sub_cancel_left, hg_mul]; ring
  have hnorm : ‖vportCoord apex.toComplex (VPort.unitFrame a)
      (c2p (gPt g (gCoordU g apex + du) (gCoordV g apex + dv)).toComplex) - ⟨(du : ℝ), (dv : ℝ)⟩‖ ≤
      (3 / 10 ^ 6) * (|(du : ℝ)| + |(dv : ℝ)|) := by
    rw [hw_eq, norm_mul]
    have h1 := norm_relRot_sub_one_le hp
    have h2 : ‖(⟨(du : ℝ), (dv : ℝ)⟩ : ℂ)‖ ≤ |(du : ℝ)| + |(dv : ℝ)| := by
      have hsq : ‖(⟨(du : ℝ), (dv : ℝ)⟩ : ℂ)‖ ^ 2 ≤ (|(du : ℝ)| + |(dv : ℝ)|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith only [sq_abs (du : ℝ), sq_abs (dv : ℝ), abs_nonneg (du : ℝ), abs_nonneg (dv : ℝ)]
      nlinarith only [hsq, norm_nonneg (⟨(du : ℝ), (dv : ℝ)⟩ : ℂ), abs_nonneg (du : ℝ), abs_nonneg (dv : ℝ)]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  exact ⟨by simpa only [Complex.sub_re] using le_trans (Complex.abs_re_le_norm _) hnorm,
         by simpa only [Complex.sub_im] using le_trans (Complex.abs_im_le_norm _) hnorm⟩

/-- Helper: `vportCoord` of a tuned cap vertex equals `VPort.unitFrameVert` exactly. -/
lemma vportCoord_tunedVert (P : VPort.Prototype7) (apex a g : GaussianRat) (k : Fin 7) :
    vportCoord apex.toComplex (VPort.unitFrame a) (c2p (apex + VPort.tunedVert P a g k).toComplex) =
      VPort.unitFrameVert P a g k := by
  unfold vportCoord VPort.unitFrameVert
  rw [p2c_c2p, GaussianRat.toComplex_add, add_sub_cancel_left]

set_option linter.unusedSimpArgs false in
/-- Every edge of an output V-port module `outPortVertQ` is disjoint from `vportOpenSep`. -/
lemma outPort_edge_disjoint_vportOpenSep {g : GaussianRat} {vTop : ℚ} {pt : CardPortSpec}
    (hp : VPort.AdmissibleParams pt.a g)
    (hvTop : (-22100 : ℝ) ≤ 1000 * ((vTop : ℝ) - (gCoordV g pt.apex : ℝ)) ∧
             1000 * ((vTop : ℝ) - (gCoordV g pt.apex : ℝ)) ≤ -21900)
    (a : Fin 15) {x : Plane}
    (hx : x ∈ segment ℝ (c2p (outPortVertQ g vTop pt ⟨a.1, by omega⟩).toComplex)
                        (c2p (outPortVertQ g vTop pt ⟨a.1 + 1, by omega⟩).toComplex)) :
    x ∉ vportOpenSep pt.apex.toComplex (VPort.unitFrame pt.a) := by
  let apex := pt.apex.toComplex
  let u := VPort.unitFrame pt.a
  -- Convenience helper for `gPt` stem vertices:
  have hstem : ∀ du dv : ℚ, |(du : ℝ)| ≤ 31 → |(dv : ℝ)| ≤ 23 →
      let w := vportCoord apex u (c2p (gPt g (gCoordU g pt.apex + du) (gCoordV g pt.apex + dv)).toComplex)
      |w.re - (du : ℝ)| ≤ 1 / 100 ∧ |w.im - (dv : ℝ)| ≤ 1 / 100 := by
    intro du dv hdu hdv
    have ⟨hr, hi⟩ := vportCoord_gPt_approx hp pt.apex du dv
    exact ⟨le_trans hr (by linarith only [hdu, hdv]), le_trans hi (by linarith only [hdu, hdv])⟩
  -- Exact properties of the 6 cap vertices:
  have hcap_pert : ∀ (P : VPort.Prototype7) (k : Fin 7),
      |(VPort.unitFrameVert P pt.a g k).re - ((P.verts k).1 : ℝ) / 10| ≤ 1 / 100 ∧
      |(VPort.unitFrameVert P pt.a g k).im - ((P.verts k).2 : ℝ) / 10| ≤ 1 / 100 := by
    intro P k
    have hp_k := VPort.tuned_vertex_perturbation P hp k
    have hre := le_trans (Complex.abs_re_le_norm _) (le_of_lt hp_k)
    have him := le_trans (Complex.abs_im_le_norm _) (le_of_lt hp_k)
    rw [unitFrameVert_eq_tenth, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    simp only [Complex.sub_re, Complex.sub_im, VPort.intPairToComplex] at hre him
    have hr' := abs_le.mp hre; have hi' := abs_le.mp him
    exact ⟨abs_le.mpr ⟨by linarith only [hr'.1], by linarith only [hr'.2]⟩,
           abs_le.mpr ⟨by linarith only [hi'.1], by linarith only [hi'.2]⟩⟩
  have hdn_desig : VPort.protoOutLower.desigIdx = ⟨4, by omega⟩ := by decide
  have hdn_sup : (VPort.protoOutLower.supports ⟨4, by omega⟩).n = (1, -1) := by decide
  have hdn_n : VPort.unitFrameNormal VPort.protoOutLower pt.a g ⟨4, by omega⟩ = ⟨1, -1⟩ := by
    unfold VPort.unitFrameNormal; rw [if_pos hdn_desig.symm, hdn_sup]; simp [VPort.intPairToComplex]
  have hdn_r : (VPort.tunedRhs VPort.protoOutLower ⟨4, by omega⟩ : ℝ) = 0 := by
    unfold VPort.tunedRhs; rw [if_pos hdn_desig.symm]; norm_num
  have hdn4_eq : (VPort.unitFrameVert VPort.protoOutLower pt.a g ⟨4, by omega⟩).re -
      (VPort.unitFrameVert VPort.protoOutLower pt.a g ⟨4, by omega⟩).im = 0 := by
    have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoOutLower hp ⟨4, by omega⟩
    rw [hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have hdn5_eq : (VPort.unitFrameVert VPort.protoOutLower pt.a g ⟨5, by omega⟩).re -
      (VPort.unitFrameVert VPort.protoOutLower pt.a g ⟨5, by omega⟩).im = 0 := by
    have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoOutLower hp ⟨5, by omega⟩
    have hprev : VPort.prev7 ⟨5, by omega⟩ = ⟨4, by omega⟩ := by decide
    rw [hprev, hdn_n, hdn_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have hup_desig : VPort.protoOutUpper.desigIdx = ⟨2, by omega⟩ := by decide
  have hup_sup : (VPort.protoOutUpper.supports ⟨2, by omega⟩).n = (1, 1) := by decide
  have hup_n : VPort.unitFrameNormal VPort.protoOutUpper pt.a g ⟨2, by omega⟩ = ⟨1, 1⟩ := by
    unfold VPort.unitFrameNormal; rw [if_pos hup_desig.symm, hup_sup]; simp [VPort.intPairToComplex]
  have hup_r : (VPort.tunedRhs VPort.protoOutUpper ⟨2, by omega⟩ : ℝ) = 0 := by
    unfold VPort.tunedRhs; rw [if_pos hup_desig.symm]; norm_num
  have hup2_eq : (VPort.unitFrameVert VPort.protoOutUpper pt.a g ⟨2, by omega⟩).re +
      (VPort.unitFrameVert VPort.protoOutUpper pt.a g ⟨2, by omega⟩).im = 0 := by
    have hd := VPort.dot_unitFrameVertUnscaled_curr VPort.protoOutUpper hp ⟨2, by omega⟩
    rw [hup_n, hup_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  have hup3_eq : (VPort.unitFrameVert VPort.protoOutUpper pt.a g ⟨3, by omega⟩).re +
      (VPort.unitFrameVert VPort.protoOutUpper pt.a g ⟨3, by omega⟩).im = 0 := by
    have hd := VPort.dot_unitFrameVertUnscaled_prev VPort.protoOutUpper hp ⟨3, by omega⟩
    have hprev : VPort.prev7 ⟨3, by omega⟩ = ⟨2, by omega⟩ := by decide
    rw [hprev, hup_n, hup_r] at hd; rw [unitFrameVert_eq_tenth]; unfold VPort.dot at hd; simp at hd ⊢; linarith only [hd]
  -- Helper: check linear separation on the two endpoints of `segment ℝ p1 p2`:
  have hleft_seg : ∀ p1 p2 : Plane, x ∈ segment ℝ p1 p2 →
      (vportCoord apex u p1).re ≤ -11 → (vportCoord apex u p1).im ≤ 18.1 →
      (vportCoord apex u p2).re ≤ -11 → (vportCoord apex u p2).im ≤ 18.1 →
      x ∉ vportOpenSep apex u := by
    intro p1 p2 hseg ha1 ha2 hb1 hb2
    obtain ⟨t, ht0, ht1, hre, him⟩ := vportCoord_mem_segment (apex := apex) (u := u) hseg
    exact not_mem_vportOpenSep_of_left (by nlinarith only [ht0, ht1, hre, ha1, hb1])
      (by nlinarith only [ht0, ht1, him, ha2, hb2])
  have hlow_seg : ∀ p1 p2 : Plane, x ∈ segment ℝ p1 p2 →
      (vportCoord apex u p1).re - (vportCoord apex u p1).im ≤ 0 →
      -11 ≤ (vportCoord apex u p1).im → (vportCoord apex u p1).im ≤ 0 →
      (vportCoord apex u p2).re - (vportCoord apex u p2).im ≤ 0 →
      -11 ≤ (vportCoord apex u p2).im → (vportCoord apex u p2).im ≤ 0 →
      x ∉ vportOpenSep apex u := by
    intro p1 p2 hseg ha1 ha2 ha3 hb1 hb2 hb3
    obtain ⟨t, ht0, ht1, hre, him⟩ := vportCoord_mem_segment (apex := apex) (u := u) hseg
    exact not_mem_vportOpenSep_of_lower (by nlinarith only [ht0, ht1, hre, him, ha1, hb1])
      (by nlinarith only [ht0, ht1, him, ha2, hb2]) (by nlinarith only [ht0, ht1, him, ha3, hb3])
  have hup_seg : ∀ p1 p2 : Plane, x ∈ segment ℝ p1 p2 →
      (vportCoord apex u p1).re + (vportCoord apex u p1).im ≤ 0 →
      0 ≤ (vportCoord apex u p1).im → (vportCoord apex u p1).im ≤ 11 →
      (vportCoord apex u p2).re + (vportCoord apex u p2).im ≤ 0 →
      0 ≤ (vportCoord apex u p2).im → (vportCoord apex u p2).im ≤ 11 →
      x ∉ vportOpenSep apex u := by
    intro p1 p2 hseg ha1 ha2 ha3 hb1 hb2 hb3
    obtain ⟨t, ht0, ht1, hre, him⟩ := vportCoord_mem_segment (apex := apex) (u := u) hseg
    exact not_mem_vportOpenSep_of_upper (by nlinarith only [ht0, ht1, hre, him, ha1, hb1])
      (by nlinarith only [ht0, ht1, him, ha2, hb2]) (by nlinarith only [ht0, ht1, him, ha3, hb3])
  -- Precompute stem vertex bounds (`dvTop = vTop - gCoordV g pt.apex`):
  let dvTop : ℚ := vTop - gCoordV g pt.apex
  have hdvTop_lo : (-221 / 10 : ℝ) ≤ (dvTop : ℝ) := by dsimp [dvTop]; push_cast; linarith only [hvTop.1]
  have hdvTop_hi : (dvTop : ℝ) ≤ -219 / 10 := by dsimp [dvTop]; push_cast; linarith only [hvTop.2]
  have hdvTop_abs : |(dvTop : ℝ)| ≤ 23 := abs_le.mpr ⟨by linarith only [hdvTop_lo], by linarith only [hdvTop_hi]⟩
  have hsub_uR : gCoordU g pt.apex - 1202 / 100 = gCoordU g pt.apex + (-1202 / 100) := by ring
  have hsub_uL : gCoordU g pt.apex - 2998 / 100 = gCoordU g pt.apex + (-2998 / 100) := by ring
  have hsub_uR2 : gCoordU g pt.apex - 1202 / 100 - 2 / 1000 = gCoordU g pt.apex + (-12022 / 1000) := by ring
  have hsub_uL2 : gCoordU g pt.apex - 2998 / 100 + 2 / 1000 = gCoordU g pt.apex + (-29978 / 1000) := by ring
  have hvTop_eq : vTop = gCoordV g pt.apex + dvTop := by dsimp [dvTop]; ring
  have hv_m8 : gCoordV g pt.apex - 7998 / 1000 = gCoordV g pt.apex + (-7998 / 1000) := by ring
  have hv_m2 : gCoordV g pt.apex - 2002 / 1000 = gCoordV g pt.apex + (-2002 / 1000) := by ring
  -- Dispatch on the 15 edges of `outPortVertQ`:
  rcases a with ⟨av, hav⟩
  interval_cases av
  · -- 0: `(uR, vTop) → (uR, vp - 7.998)`
    simp only [outPortVertQ] at hx; rw [hsub_uR, hvTop_eq, hv_m8] at hx
    have ⟨ha1, ha2⟩ := hstem (-1202 / 100) dvTop (by norm_num) hdvTop_abs
    have ⟨hb1, hb2⟩ := hstem (-1202 / 100) (-7998 / 1000) (by norm_num) (by norm_num)
    exact hleft_seg _ _ hx (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; linarith only [this, hdvTop_hi])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; norm_num at this; linarith only [this])
  · -- 1: `(uR, vp - 7.998) → protoOutLower 4`
    simp only [outPortVertQ] at hx; rw [hsub_uR, hv_m8] at hx
    have ⟨ha1, ha2⟩ := hstem (-1202 / 100) (-7998 / 1000) (by norm_num) (by norm_num)
    have ⟨_, hb2⟩ := hcap_pert VPort.protoOutLower ⟨4, by omega⟩
    have hv4 : VPort.protoOutLower.verts ⟨4, by omega⟩ = (-80, -80) := by decide
    rw [hv4] at hb2; dsimp only at hb2
    have hvc := vportCoord_tunedVert VPort.protoOutLower pt.apex pt.a g ⟨4, by omega⟩
    exact hlow_seg _ _ hx
      (by have h1 := (abs_le.mp ha1).2; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc]; linarith only [hdn4_eq])
      (by rw [hvc]; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc]; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 2: `protoOutLower 4 → protoOutLower 5`
    simp only [outPortVertQ] at hx
    have ⟨_, ha2⟩ := hcap_pert VPort.protoOutLower ⟨4, by omega⟩
    have ⟨_, hb2⟩ := hcap_pert VPort.protoOutLower ⟨5, by omega⟩
    have hv4 : VPort.protoOutLower.verts ⟨4, by omega⟩ = (-80, -80) := by decide
    have hv5 : VPort.protoOutLower.verts ⟨5, by omega⟩ = (-22, -22) := by decide
    rw [hv4] at ha2; rw [hv5] at hb2; dsimp only at ha2 hb2
    have hvc4 := vportCoord_tunedVert VPort.protoOutLower pt.apex pt.a g ⟨4, by omega⟩
    have hvc5 := vportCoord_tunedVert VPort.protoOutLower pt.apex pt.a g ⟨5, by omega⟩
    exact hlow_seg _ _ hx
      (by rw [hvc4]; linarith only [hdn4_eq])
      (by rw [hvc4]; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc4]; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc5]; linarith only [hdn5_eq])
      (by rw [hvc5]; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc5]; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 3: `protoOutLower 5 → protoOutLower 6`
    simp only [outPortVertQ] at hx
    have ⟨_, ha2⟩ := hcap_pert VPort.protoOutLower ⟨5, by omega⟩
    have ⟨hb1, hb2⟩ := hcap_pert VPort.protoOutLower ⟨6, by omega⟩
    have hv5 : VPort.protoOutLower.verts ⟨5, by omega⟩ = (-22, -22) := by decide
    have hv6 : VPort.protoOutLower.verts ⟨6, by omega⟩ = (-23, -20) := by decide
    rw [hv5] at ha2; rw [hv6] at hb1 hb2; dsimp only at ha2 hb1 hb2
    have hvc5 := vportCoord_tunedVert VPort.protoOutLower pt.apex pt.a g ⟨5, by omega⟩
    have hvc6 := vportCoord_tunedVert VPort.protoOutLower pt.apex pt.a g ⟨6, by omega⟩
    exact hlow_seg _ _ hx
      (by rw [hvc5]; linarith only [hdn5_eq])
      (by rw [hvc5]; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc5]; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc6]; have h1 := (abs_le.mp hb1).2; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by rw [hvc6]; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc6]; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 4: `protoOutLower 6 → (uR, vp - 2.002)`
    simp only [outPortVertQ] at hx; rw [hsub_uR, hv_m2] at hx
    have ⟨ha1, ha2⟩ := hcap_pert VPort.protoOutLower ⟨6, by omega⟩
    have ⟨hb1, hb2⟩ := hstem (-1202 / 100) (-2002 / 1000) (by norm_num) (by norm_num)
    have hv6 : VPort.protoOutLower.verts ⟨6, by omega⟩ = (-23, -20) := by decide
    rw [hv6] at ha1 ha2; dsimp only at ha1 ha2
    have hvc6 := vportCoord_tunedVert VPort.protoOutLower pt.apex pt.a g ⟨6, by omega⟩
    exact hlow_seg _ _ hx
      (by rw [hvc6]; have h1 := (abs_le.mp ha1).2; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by rw [hvc6]; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc6]; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by have h1 := (abs_le.mp hb1).2; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 5: `(uR, vp - 2.002) → (uR, vp + 2.002)`
    simp only [outPortVertQ] at hx; rw [hsub_uR, hv_m2] at hx
    have ⟨ha1, ha2⟩ := hstem (-1202 / 100) (-2002 / 1000) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hstem (-1202 / 100) (2002 / 1000) (by norm_num) (by norm_num)
    exact hleft_seg _ _ hx
      (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; norm_num at this; linarith only [this])
  · -- 6: `(uR, vp + 2.002) → protoOutUpper 1`
    simp only [outPortVertQ] at hx; rw [hsub_uR] at hx
    have ⟨ha1, ha2⟩ := hstem (-1202 / 100) (2002 / 1000) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hcap_pert VPort.protoOutUpper ⟨1, by omega⟩
    have hv1 : VPort.protoOutUpper.verts ⟨1, by omega⟩ = (-23, 20) := by decide
    rw [hv1] at hb1 hb2; dsimp only at hb1 hb2
    have hvc1 := vportCoord_tunedVert VPort.protoOutUpper pt.apex pt.a g ⟨1, by omega⟩
    exact hup_seg _ _ hx
      (by have h1 := (abs_le.mp ha1).2; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc1]; have h1 := (abs_le.mp hb1).2; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by rw [hvc1]; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc1]; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 7: `protoOutUpper 1 → protoOutUpper 2`
    simp only [outPortVertQ] at hx
    have ⟨ha1, ha2⟩ := hcap_pert VPort.protoOutUpper ⟨1, by omega⟩
    have ⟨_, hb2⟩ := hcap_pert VPort.protoOutUpper ⟨2, by omega⟩
    have hv1 : VPort.protoOutUpper.verts ⟨1, by omega⟩ = (-23, 20) := by decide
    have hv2 : VPort.protoOutUpper.verts ⟨2, by omega⟩ = (-22, 22) := by decide
    rw [hv1] at ha1 ha2; rw [hv2] at hb2; dsimp only at ha1 ha2 hb2
    have hvc1 := vportCoord_tunedVert VPort.protoOutUpper pt.apex pt.a g ⟨1, by omega⟩
    have hvc2 := vportCoord_tunedVert VPort.protoOutUpper pt.apex pt.a g ⟨2, by omega⟩
    exact hup_seg _ _ hx
      (by rw [hvc1]; have h1 := (abs_le.mp ha1).2; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by rw [hvc1]; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc1]; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc2]; linarith only [hup2_eq])
      (by rw [hvc2]; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc2]; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 8: `protoOutUpper 2 → protoOutUpper 3`
    simp only [outPortVertQ] at hx
    have ⟨_, ha2⟩ := hcap_pert VPort.protoOutUpper ⟨2, by omega⟩
    have ⟨_, hb2⟩ := hcap_pert VPort.protoOutUpper ⟨3, by omega⟩
    have hv2 : VPort.protoOutUpper.verts ⟨2, by omega⟩ = (-22, 22) := by decide
    have hv3 : VPort.protoOutUpper.verts ⟨3, by omega⟩ = (-80, 80) := by decide
    rw [hv2] at ha2; rw [hv3] at hb2; dsimp only at ha2 hb2
    have hvc2 := vportCoord_tunedVert VPort.protoOutUpper pt.apex pt.a g ⟨2, by omega⟩
    have hvc3 := vportCoord_tunedVert VPort.protoOutUpper pt.apex pt.a g ⟨3, by omega⟩
    exact hup_seg _ _ hx
      (by rw [hvc2]; linarith only [hup2_eq])
      (by rw [hvc2]; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc2]; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc3]; linarith only [hup3_eq])
      (by rw [hvc3]; have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc3]; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 9: `protoOutUpper 3 → (uR, vp + 7.998)`
    simp only [outPortVertQ] at hx; rw [hsub_uR] at hx
    have ⟨_, ha2⟩ := hcap_pert VPort.protoOutUpper ⟨3, by omega⟩
    have ⟨hb1, hb2⟩ := hstem (-1202 / 100) (7998 / 1000) (by norm_num) (by norm_num)
    have hv3 : VPort.protoOutUpper.verts ⟨3, by omega⟩ = (-80, 80) := by decide
    rw [hv3] at ha2; dsimp only at ha2
    have hvc3 := vportCoord_tunedVert VPort.protoOutUpper pt.apex pt.a g ⟨3, by omega⟩
    exact hup_seg _ _ hx
      (by rw [hvc3]; linarith only [hup3_eq])
      (by rw [hvc3]; have h2 := (abs_le.mp ha2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by rw [hvc3]; have h2 := (abs_le.mp ha2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by have h1 := (abs_le.mp hb1).2; have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h1 h2; linarith only [h1, h2])
      (by have h2 := (abs_le.mp hb2).1; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
      (by have h2 := (abs_le.mp hb2).2; simp only [Int.cast_neg, Int.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] at h2; linarith only [h2])
  · -- 10: `(uR, vp + 7.998) → (uR, vp + 17.978)`
    simp only [outPortVertQ] at hx; rw [hsub_uR] at hx
    have ⟨ha1, ha2⟩ := hstem (-1202 / 100) (7998 / 1000) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hstem (-1202 / 100) (17978 / 1000) (by norm_num) (by norm_num)
    exact hleft_seg _ _ hx
      (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; norm_num at this; linarith only [this])
  · -- 11: `(uR, vp + 17.978) → (uR - 0.002, vp + 17.98)`
    simp only [outPortVertQ] at hx; rw [hsub_uR2, hsub_uR] at hx
    have ⟨ha1, ha2⟩ := hstem (-1202 / 100) (17978 / 1000) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hstem (-12022 / 1000) (1798 / 100) (by norm_num) (by norm_num)
    exact hleft_seg _ _ hx
      (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; norm_num at this; linarith only [this])
  · -- 12: `(uR - 0.002, vp + 17.98) → (uL + 0.002, vp + 17.98)`
    simp only [outPortVertQ] at hx; rw [hsub_uR2, hsub_uL2] at hx
    have ⟨ha1, ha2⟩ := hstem (-12022 / 1000) (1798 / 100) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hstem (-29978 / 1000) (1798 / 100) (by norm_num) (by norm_num)
    exact hleft_seg _ _ hx
      (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; norm_num at this; linarith only [this])
  · -- 13: `(uL + 0.002, vp + 17.98) → (uL, vp + 17.978)`
    simp only [outPortVertQ] at hx; rw [hsub_uL2, hsub_uL] at hx
    have ⟨ha1, ha2⟩ := hstem (-29978 / 1000) (1798 / 100) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hstem (-2998 / 100) (17978 / 1000) (by norm_num) (by norm_num)
    exact hleft_seg _ _ hx
      (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; norm_num at this; linarith only [this])
  · -- 14: `(uL, vp + 17.978) → (uL, vTop)`
    simp only [outPortVertQ] at hx; rw [hsub_uL, hvTop_eq] at hx
    have ⟨ha1, ha2⟩ := hstem (-2998 / 100) (17978 / 1000) (by norm_num) (by norm_num)
    have ⟨hb1, hb2⟩ := hstem (-2998 / 100) dvTop (by norm_num) hdvTop_abs
    exact hleft_seg _ _ hx
      (by have := (abs_le.mp ha1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp ha2).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb1).2; norm_num at this; linarith only [this])
      (by have := (abs_le.mp hb2).2; linarith only [this, hdvTop_hi])

/-- Helper: for any `a ≠ 0` with `|arg a| ≤ 10⁻⁶` and any `apex : ℂ`, `p : Plane`,
`vportCoord apex (unitFrame a) p` is within `10⁻⁶ * (|p 0 - apex.re| + |p 1 - apex.im|)` of
`⟨p 0 - apex.re, p 1 - apex.im⟩`. -/
lemma vportCoord_xy_approx {a : GaussianRat} (ha : a ≠ 0) (harg : |Complex.arg a.toComplex| ≤ 1 / 10 ^ 6)
    (apex : ℂ) (p : Plane) :
    let dx := p 0 - apex.re
    let dy := p 1 - apex.im
    |(vportCoord apex (VPort.unitFrame a) p).re - dx| ≤ (1 / 10 ^ 6) * (|dx| + |dy|) ∧
    |(vportCoord apex (VPort.unitFrame a) p).im - dy| ≤ (1 / 10 ^ 6) * (|dx| + |dy|) := by
  have ha_sub : ‖VPort.unitFrame a - 1‖ ≤ 1 / 10 ^ 6 := by
    have ha_ne : a.toComplex ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (GaussianRat.norm_toComplex_pos ha))
    have huf : VPort.unitFrame a = Complex.exp (↑(Complex.arg a.toComplex) * Complex.I) := by
      unfold VPort.unitFrame; exact unit_eq_exp_arg ha_ne
    rw [huf]
    have hsq : ‖Complex.exp (↑(Complex.arg a.toComplex) * Complex.I) - 1‖ ^ 2 ≤ (Complex.arg a.toComplex) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.one_re, Complex.one_im, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq (Complex.arg a.toComplex)
      have hcos := Forcing.one_sub_cos_le_half_sq (Complex.arg a.toComplex)
      nlinarith only [hsc, hcos]
    have hnn := norm_nonneg (Complex.exp (↑(Complex.arg a.toComplex) * Complex.I) - 1)
    rw [← sq_abs (Complex.arg a.toComplex)] at hsq
    have habs : ‖Complex.exp (↑(Complex.arg a.toComplex) * Complex.I) - 1‖ ≤ |Complex.arg a.toComplex| := by
      nlinarith only [hsq, hnn, abs_nonneg (Complex.arg a.toComplex)]
    linarith only [habs, harg]
  have hdiff : vportCoord apex (VPort.unitFrame a) p - (p2c p - apex) =
      starRingEnd ℂ (VPort.unitFrame a - 1) * (p2c p - apex) := by
    unfold vportCoord; rw [map_sub, map_one]; ring
  have hnorm : ‖vportCoord apex (VPort.unitFrame a) p - (p2c p - apex)‖ ≤
      (1 / 10 ^ 6) * (|p 0 - apex.re| + |p 1 - apex.im|) := by
    rw [hdiff, norm_mul, Complex.norm_conj]
    have h2 : ‖p2c p - apex‖ ≤ |p 0 - apex.re| + |p 1 - apex.im| := by
      have hsq : ‖p2c p - apex‖ ^ 2 ≤ (|p 0 - apex.re| + |p 1 - apex.im|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, p2c]
        nlinarith only [sq_abs (p 0 - apex.re), sq_abs (p 1 - apex.im),
          abs_nonneg (p 0 - apex.re), abs_nonneg (p 1 - apex.im)]
      nlinarith only [hsq, norm_nonneg (p2c p - apex), abs_nonneg (p 0 - apex.re), abs_nonneg (p 1 - apex.im)]
    exact mul_le_mul ha_sub h2 (norm_nonneg _) (by norm_num)
  exact ⟨by simpa only [Complex.sub_re, p2c] using le_trans (Complex.abs_re_le_norm _) hnorm,
         by simpa only [Complex.sub_im, p2c] using le_trans (Complex.abs_im_le_norm _) hnorm⟩

/-- Helper: if `S.isTerminal = false` and `p` has `|p 0| ≤ 3212` and `gCoordVLin S.g p ≤ vTopLast S`,
then `p 1 ≤ 8000 * S.M - 21.95`. -/
lemma y_le_of_gCoordV_le_vTopLast {S : CardSpec} (hS : ValidCardSpec S)
    (hterm : S.isTerminal = false) {p : Plane}
    (hx : |p 0| ≤ 3212) (hv : gCoordVLin S.g p ≤ (vTopLast S : ℝ)) :
    p 1 ≤ (8000 * S.M : ℝ) - 21.95 := by
  have ⟨hre_lo, hre_hi, him_le⟩ := validCardSpec_g_bounds hS
  have hM1 : 1 ≤ S.M := hS.M_ge
  have hv_top : (vTopLast S : ℝ) = (S.g.re : ℝ) * ((8000 * S.M : ℝ) - 2000) + 197798 / 100 := by
    unfold vTopLast slabV slabCenterQ gCoordV VPort.qdot
    rw [hterm]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : ((2 * S.M - 1 : ℕ) : ℝ) = 2 * (S.M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hsub]; ring
  have hgv : gCoordVLin S.g p = -(S.g.im : ℝ) * p 0 + (S.g.re : ℝ) * p 1 := by
    dsimp [gCoordVLin]
  have him_p0 : |(S.g.im : ℝ) * p 0| ≤ (1 / 10 ^ 6) * 3212 := by
    rw [abs_mul]; exact mul_le_mul him_le hx (abs_nonneg _) (by norm_num)
  have him' := (abs_le.mp him_p0).2
  have h1 : (S.g.re : ℝ) * (p 1 - (8000 * S.M : ℝ)) ≤ -22.01 := by
    nlinarith only [hv, hv_top, hgv, him', hre_lo, hre_hi]
  have hneg : p 1 - (8000 * S.M : ℝ) ≤ 0 := by nlinarith only [h1, hre_lo]
  nlinarith only [h1, hre_lo, hre_hi, hneg]

/-- **Card Output-Port Separation Contract**: For any non-terminal valid card `S` and any output port
`j < S.outPorts.length`, the open separating region `vportOpenSep` of port `j` lies in the Jordan
exterior of `cardPolySimple S hS`. -/
lemma cardPoly_outPort_vportOpenSep_subset_outside {S : CardSpec} (hS : ValidCardSpec S)
    (hterm : S.isTerminal = false) {j : ℕ} (hj : j < S.outPorts.length) :
    let pt := S.outPorts[j]'hj
    vportOpenSep pt.apex.toComplex (VPort.unitFrame pt.a) ⊆
      Schoenflies.outside (cardPolySimple S hS).poly.carrier := by
  intro pt
  have hpt_mem : pt ∈ S.outPorts := List.getElem_mem hj
  have ⟨hre_pt, him_pt, hadm_pt⟩ := hS.outPorts_props pt hpt_mem
  have hu_norm : ‖VPort.unitFrame pt.a‖ = 1 := norm_unitFrame_eq_one hadm_pt.a_ne_zero
  have hconn : IsConnected (vportOpenSep pt.apex.toComplex (VPort.unitFrame pt.a)) :=
    vportOpenSep_isConnected hu_norm
  have hM1 : (1 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast hS.M_ge
  have hpt_re1 : (-2201 : ℝ) ≤ (pt.apex.re : ℝ) := by exact_mod_cast hre_pt.1
  have hpt_re2 : (pt.apex.re : ℝ) ≤ -1799 := by exact_mod_cast hre_pt.2
  have hpt_im' := abs_le.mp him_pt
  have hpt_re_c : pt.apex.toComplex.re = (pt.apex.re : ℝ) := rfl
  have hpt_im_c : pt.apex.toComplex.im = (pt.apex.im : ℝ) := rfl
  -- Helper: any point `p` with `|p 0| ≤ 3212` and `p 1 ≤ 8000 * S.M - 21.95` has `w.im ≤ -21.5`:
  have hbelow_im : ∀ p : Plane, |p 0| ≤ 3212 → p 1 ≤ (8000 * S.M : ℝ) - 21.95 →
      -20.1 ≤ p 1 → (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) p).im ≤ -21.5 := by
    intro p hx hy1 hy0
    have ⟨_, him⟩ := vportCoord_xy_approx hadm_pt.a_ne_zero hadm_pt.arg_a_le pt.apex.toComplex p
    rw [hpt_re_c, hpt_im_c] at him
    have hdx : |p 0 - (pt.apex.re : ℝ)| ≤ 5500 := by
      have hx' := abs_le.mp hx
      exact abs_le.mpr ⟨by linarith only [hx'.1, hpt_re2], by linarith only [hx'.2, hpt_re1]⟩
    have hneg : p 1 - (pt.apex.im : ℝ) ≤ -21.9 := by linarith only [hy1, hpt_im'.1]
    have habs_dy : |p 1 - (pt.apex.im : ℝ)| = -(p 1 - (pt.apex.im : ℝ)) := abs_of_nonpos (by linarith only [hneg])
    rw [habs_dy] at him
    have him2 := (abs_le.mp him).2
    nlinarith only [him2, hdx, hneg]
  -- Disjointness of `vportOpenSep` from every edge of `cardPolySimple S hS`:
  have hdisj : Disjoint (vportOpenSep pt.apex.toComplex (VPort.unitFrame pt.a)) (cardPolySimple S hS).carrier := by
    rw [Set.disjoint_left]; intro x hxV hxC
    rw [SimplePolygon.carrier, Schoenflies.ClosedPolygon.carrier, Set.mem_iUnion] at hxC
    change ∃ i : ZMod (cardPolyM S + 3),
      x ∈ segment ℝ (c2p (cardVertQ S i).toComplex) (c2p (cardVertQ S (i + 1)).toComplex) at hxC
    rcases hxC with ⟨i, hi⟩
    have hi_lt : i.val < cardVertCount S := by have := i.val_lt; have := cardPolyM_add_three S; omega
    have hi1_lt : (i + 1).val < cardVertCount S := by have := (i + 1).val_lt; have := cardPolyM_add_three S; omega
    -- Check if edge `i` is inside some `outPort j'` (indices `cardB0 S + cardB1 S + 2 + 16 * j' + sub`, `sub < 15`):
    let b01 := cardB0 S + cardB1 S
    by_cases hin_out : b01 + 2 ≤ i.val ∧ i.val < b01 + 2 + 16 * S.outPorts.length ∧
        (i.val - (b01 + 2)) % 16 < 15
    · rcases hin_out with ⟨hlo, hhi, hsub⟩
      let j' := (i.val - (b01 + 2)) / 16
      let sub := (i.val - (b01 + 2)) % 16
      have hj' : j' < S.outPorts.length := by dsimp [j']; omega
      have hi1_val : (i + 1).val = i.val + 1 := by
        have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
        have hlt : i.val + 1 < cardPolyM S + 3 := by unfold cardVertCount cardB2 at *; omega
        have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hlt]
      have hv1 : cardVertQ S i = outPortVertQ S.g (vTopLast S) (S.outPorts[j']'hj') ⟨sub, by omega⟩ := by
        have hcast : cardVertQ S i = cardVertQ S (i.val : ZMod (cardPolyM S + 3)) :=
          congrArg (cardVertQ S) (ZMod.natCast_zmod_val i).symm
        rw [hcast, cardVertQ_b2 (by dsimp [b01] at hlo; omega) (by unfold cardB2; dsimp [b01] at hhi; omega)]
        rw [dif_neg (by dsimp [b01] at hlo; omega), dif_neg (by dsimp [b01] at hlo; omega),
            dif_pos (by dsimp [b01] at hhi; omega)]
        rfl
      have hv2 : cardVertQ S (i + 1) = outPortVertQ S.g (vTopLast S) (S.outPorts[j']'hj') ⟨sub + 1, by omega⟩ := by
        have hcast : cardVertQ S (i + 1) = cardVertQ S ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
          rw [← hi1_val]; exact congrArg (cardVertQ S) (ZMod.natCast_zmod_val (i + 1)).symm
        rw [hcast, cardVertQ_b2 (by dsimp [b01] at hlo; omega) (by unfold cardB2; dsimp [b01] at hhi; omega)]
        rw [dif_neg (by dsimp [b01] at hlo; omega), dif_neg (by dsimp [b01] at hlo; omega),
            dif_pos (by dsimp [b01] at hhi; omega)]
        have hdiv : (i.val + 1 - (cardB0 S + cardB1 S) - 2) / 16 = j' := by dsimp [j', b01, sub] at *; omega
        have hmod : (i.val + 1 - (cardB0 S + cardB1 S) - 2) % 16 = sub + 1 := by dsimp [sub, b01] at *; omega
        simp only [hdiv, hmod]
      rw [hv1, hv2] at hi
      by_cases hjj : j' = j
      · subst hjj
        exact outPort_edge_disjoint_vportOpenSep hadm_pt (validCardSpec_outPort_hvTop hS hpt_mem) ⟨sub, hsub⟩ hi hxV
      · -- Different output port `j' ≠ j`: separated by `≥ 199` in `x`!
        let pt' := S.outPorts[j']'hj'
        have hpt'_mem : pt' ∈ S.outPorts := List.getElem_mem hj'
        have ⟨hre_pt', him_pt', hadm_pt'⟩ := hS.outPorts_props pt' hpt'_mem
        have hsep_x : (pt'.apex.re : ℝ) + 199 ≤ (pt.apex.re : ℝ) ∨ (pt.apex.re : ℝ) + 199 ≤ (pt'.apex.re : ℝ) := by
          have hp := List.pairwise_iff_getElem.mp hS.outPorts_sorted
          rcases lt_or_gt_of_ne hjj with hlt | hgt
          · right; exact_mod_cast hp j' j hj' hj hlt
          · left; exact_mod_cast hp j j' hj hj' hgt
        -- Bound `x 0` and `x 1` via `outPort_module_simple`:
        have hvTop' := validCardSpec_outPort_hvTop hS hpt'_mem
        have hb := (outPort_module_simple hadm_pt' hvTop').1 ⟨sub, hsub⟩ x hi
        have hu_r := outPortEdgeBoxZ_u_range ⟨sub, hsub⟩
        have hv_r := outPortEdgeBoxZ_v_range ⟨sub, hsub⟩
        have hdu_lo : (-29980 : ℝ) ≤ 1000 * (gCoordULin S.g x - (gCoordU S.g pt'.apex : ℝ)) := by
          have : (-29980 : ℝ) ≤ ((outPortEdgeBoxZ ⟨sub, hsub⟩).1 : ℝ) := by exact_mod_cast hu_r.1
          linarith only [this, hb.1]
        have hdu_hi : 1000 * (gCoordULin S.g x - (gCoordU S.g pt'.apex : ℝ)) ≤ -2180 := by
          have : ((outPortEdgeBoxZ ⟨sub, hsub⟩).2.1 : ℝ) ≤ -2180 := by exact_mod_cast hu_r.2
          linarith only [this, hb.2.1]
        have hdv_lo : (-22100 : ℝ) ≤ 1000 * (gCoordVLin S.g x - (gCoordV S.g pt'.apex : ℝ)) := by
          have : (-22100 : ℝ) ≤ ((outPortEdgeBoxZ ⟨sub, hsub⟩).2.2.1 : ℝ) := by exact_mod_cast hv_r.1
          linarith only [this, hb.2.2.1]
        have hdv_hi : 1000 * (gCoordVLin S.g x - (gCoordV S.g pt'.apex : ℝ)) ≤ 18000 := by
          have : ((outPortEdgeBoxZ ⟨sub, hsub⟩).2.2.2 : ℝ) ≤ 18000 := by exact_mod_cast hv_r.2
          linarith only [this, hb.2.2.2]
        have ⟨hx_a, hy_a⟩ := xy_approx_of_gCoord_diff hS pt'.apex x
        have hdu_abs : |gCoordULin S.g x - (gCoordU S.g pt'.apex : ℝ)| ≤ 30 :=
          abs_le.mpr ⟨by linarith only [hdu_lo], by linarith only [hdu_hi]⟩
        have hdv_abs : |gCoordVLin S.g x - (gCoordV S.g pt'.apex : ℝ)| ≤ 23 :=
          abs_le.mpr ⟨by linarith only [hdv_lo], by linarith only [hdv_hi]⟩
        have hx' := abs_le.mp (le_trans hx_a (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
        have hy' := abs_le.mp (le_trans hy_a (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdu_abs, hdv_abs]))
        have hpt'_re1 : (-2201 : ℝ) ≤ (pt'.apex.re : ℝ) := by exact_mod_cast hre_pt'.1
        have hpt'_re2 : (pt'.apex.re : ℝ) ≤ -1799 := by exact_mod_cast hre_pt'.2
        have hpt'_im' := abs_le.mp him_pt'
        have ⟨hwx, hwy⟩ := vportCoord_xy_approx hadm_pt.a_ne_zero hadm_pt.arg_a_le pt.apex.toComplex x
        rw [hpt_re_c, hpt_im_c] at hwx hwy
        have hdx_abs : |x 0 - (pt.apex.re : ℝ)| ≤ 500 := abs_le.mpr
          ⟨by linarith only [hx'.1, hdu_lo, hpt'_re1, hpt_re2], by linarith only [hx'.2, hdu_hi, hpt'_re2, hpt_re1]⟩
        have hdy_abs : |x 1 - (pt.apex.im : ℝ)| ≤ 30 := abs_le.mpr
          ⟨by linarith only [hy'.1, hdv_lo, hpt'_im'.1, hpt_im'.2], by linarith only [hy'.2, hdv_hi, hpt'_im'.2, hpt_im'.1]⟩
        have hwx' := abs_le.mp (le_trans hwx (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx_abs, hdy_abs]))
        have hwy' := abs_le.mp (le_trans hwy (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 / 100 by linarith only [hdx_abs, hdy_abs]))
        have hw_im_le : (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) x).im ≤ 18.1 := by
          linarith only [hwy'.2, hy'.2, hdv_hi, hpt'_im'.2, hpt_im'.1]
        rcases hsep_x with hlt | hgt
        · exact not_mem_vportOpenSep_of_left (by linarith only [hwx'.2, hx'.2, hdu_hi, hlt]) hw_im_le hxV
        · exact not_mem_vportOpenSep_of_right (by linarith only [hwx'.1, hx'.1, hdu_lo, hgt]) hw_im_le hxV
    · -- Non-outPort edge: both endpoints have `gCoordVLin ≤ vTopLast S`!
      have hv_non : ∀ m : ZMod (cardPolyM S + 3),
          ¬(b01 + 2 ≤ m.val ∧ m.val < b01 + 2 + 16 * S.outPorts.length ∧
            1 ≤ (m.val - (b01 + 2)) % 16 ∧ (m.val - (b01 + 2)) % 16 ≤ 14) →
          gCoordVLin S.g (c2p (cardVertQ S m).toComplex) ≤ (vTopLast S : ℝ) := by
        intro m hm
        have hm_lt : m.val < cardVertCount S := by have := m.val_lt; have := cardPolyM_add_three S; omega
        have hcardP : c2p (cardVertQ S m).toComplex = cardVertP S m.val := by
          unfold cardVertP; exact congrArg (fun z : ZMod (cardPolyM S + 3) => c2p (cardVertQ S z).toComplex)
            (ZMod.natCast_zmod_val m).symm
        by_cases hrc : m.val ≤ b01
        · rw [hcardP]; linarith only [(cardVert_rightChain_bounds hS hrc).2.2.1]
        · by_cases htop : m.val < b01 + cardB2 S
          · rw [← ZMod.natCast_zmod_val m, cardVertQ_b2 (by dsimp [b01] at hrc; omega) (by dsimp [b01] at htop; omega)]
            dsimp only
            split_ifs with ha hb hpo hc
            · rw [gCoordVLin_gPt hS.g_unit]; push_cast; linarith only []
            · rw [gCoordVLin_gPt hS.g_unit]
            · have hsub_eq : (m.val - (b01 + 2)) % 16 = 0 ∨ (m.val - (b01 + 2)) % 16 = 15 := by
                have hlt16 := Nat.mod_lt (m.val - (b01 + 2)) (by omega : 0 < 16)
                have h1 : m.val - (cardB0 S + cardB1 S) - 2 = m.val - (b01 + 2) := by dsimp [b01]; omega
                by_contra hnot; push Not at hnot
                exact hm ⟨by dsimp [b01] at *; omega, by dsimp [b01] at *; omega, by omega, by omega⟩
              have h1 : m.val - (cardB0 S + cardB1 S) - 2 = m.val - (b01 + 2) := by dsimp [b01]; omega
              rcases hsub_eq with h0 | h15
              · simp only [outPortVertQ, h1, h0, gCoordVLin_gPt hS.g_unit]; exact le_rfl
              · simp only [outPortVertQ, h1, h15, gCoordVLin_gPt hS.g_unit]; exact le_rfl
            · rw [gCoordVLin_gPt hS.g_unit]
            · rw [gCoordVLin_gPt hS.g_unit]; push_cast; linarith only []
          · by_cases hlc : m.val ≤ b01 + cardB2 S + cardB3 S + cardB4 S - 1
            · rw [hcardP]
              have hb2 : 4 ≤ cardB2 S := by unfold cardB2; omega
              have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
              linarith only [(cardVert_leftChain_bounds (k := m.val) hS (by dsimp [b01] at htop; omega) (by dsimp [b01] at hlc; omega)).2.2.1]
            · rw [hcardP]
              have hb4 : 5 ≤ cardB4 S := by unfold cardB4; omega
              have hbot := (cardVert_botChain_bounds hS (Or.inr ⟨by dsimp [b01] at hlc; omega, hm_lt⟩)).1
              have hvb : (vBot0 S.g : ℝ) ≤ (vTopLast S : ℝ) := by
                have h1 := vBot0_bounds hS; have h2 := vTopEv0_bounds hS; have h3 := @vTopLast_sub_vTopEv_ge S hS 0 (by have := hS.M_ge; omega)
                simp only [mul_zero] at h3
                linarith only [h1.2, h2.1, h3]
              linarith only [hbot, hvb]
      have hm1 : ¬(b01 + 2 ≤ i.val ∧ i.val < b01 + 2 + 16 * S.outPorts.length ∧
          1 ≤ (i.val - (b01 + 2)) % 16 ∧ (i.val - (b01 + 2)) % 16 ≤ 14) := by
        intro h; exact hin_out ⟨h.1, h.2.1, by omega⟩
      have hm2 : ¬(b01 + 2 ≤ (i + 1).val ∧ (i + 1).val < b01 + 2 + 16 * S.outPorts.length ∧
          1 ≤ ((i + 1).val - (b01 + 2)) % 16 ∧ ((i + 1).val - (b01 + 2)) % 16 ≤ 14) := by
        intro h
        have hi_ne_last : i.val + 1 < cardVertCount S := by
          by_contra hge
          have hlast : i.val + 1 = cardVertCount S := by omega
          have h0 : (i + 1).val = 0 := by
            have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
            have h1 : i + 1 = ((cardPolyM S + 3 : ℕ) : ZMod (cardPolyM S + 3)) := by
              rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hlast, ← hm3]
            rw [h1, ZMod.natCast_self, ZMod.val_zero]
          omega
        have hi1_val : (i + 1).val = i.val + 1 := by
          have hm3 : cardPolyM S + 3 = cardVertCount S := cardPolyM_add_three S
          have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (cardPolyM S + 3)) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        rw [hi1_val] at h
        exact hin_out ⟨by omega, by omega, by omega⟩
      have hgv1 := hv_non i hm1
      have hgv2 := hv_non (i + 1) hm2
      have hgv_x : gCoordVLin S.g x ≤ (vTopLast S : ℝ) :=
        le_trans (seg_lin_bounds (gCoordVLin S.g) hi).2 (max_le hgv1 hgv2)
      -- Bound `|x 0| ≤ 3212` and `-20.1 ≤ x 1` directly from `cardVert_xy_bounds`:
      have hbi := cardVert_xy_bounds hS i
      have hbi1 := cardVert_xy_bounds hS (i + 1)
      have htx_hi : (S.rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hS.rightProbeX_bounds.2
      have hx_lo_i : (-3211 : ℝ) ≤ (c2p (cardVertQ S i).toComplex) 0 := by
        have : (-3211 : ℝ) ≤ (if S.leftProbes.isEmpty then -3003 else -3211 : ℝ) := by split_ifs <;> norm_num
        linarith only [this, hbi.1]
      have hx_hi_i : (c2p (cardVertQ S i).toComplex) 0 ≤ 3210 := by
        have : (if S.rightProbes.isEmpty then 3003 else (S.rightProbeX : ℝ)) ≤ 3210 := by split_ifs <;> linarith only [htx_hi]
        linarith only [this, hbi.2.1]
      have hx_lo_i1 : (-3211 : ℝ) ≤ (c2p (cardVertQ S (i + 1)).toComplex) 0 := by
        have : (-3211 : ℝ) ≤ (if S.leftProbes.isEmpty then -3003 else -3211 : ℝ) := by split_ifs <;> norm_num
        linarith only [this, hbi1.1]
      have hx_hi_i1 : (c2p (cardVertQ S (i + 1)).toComplex) 0 ≤ 3210 := by
        have : (if S.rightProbes.isEmpty then 3003 else (S.rightProbeX : ℝ)) ≤ 3210 := by split_ifs <;> linarith only [htx_hi]
        linarith only [this, hbi1.2.1]
      have hx_abs : |x 0| ≤ 3212 := by
        have h1 := (seg_lin_bounds linX hi).1; have h2 := (seg_lin_bounds linX hi).2
        dsimp only [linX, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
        exact abs_le.mpr ⟨by linarith only [h1, le_min hx_lo_i hx_lo_i1], by linarith only [h2, max_le hx_hi_i hx_hi_i1]⟩
      have hy_lo : -20.1 ≤ x 1 := by
        have h1 := (seg_lin_bounds linY hi).1
        dsimp only [linY, LinearMap.coe_mk, AddHom.coe_mk] at h1
        linarith only [h1, le_min hbi.2.2.1 hbi1.2.2.1]
      have hy_hi := y_le_of_gCoordV_le_vTopLast hS hterm hx_abs hgv_x
      exact not_mem_vportOpenSep_of_below (hbelow_im x hx_abs hy_hi hy_lo) hxV
  -- Witness point `p0 = c2p ⟨0, 8000 * S.M + 5000⟩ ∈ vportOpenSep ∩ outside`:
  let p0 : Plane := c2p ⟨0, (8000 * S.M : ℝ) + 5000⟩
  have hp0_mem : p0 ∈ vportOpenSep pt.apex.toComplex (VPort.unitFrame pt.a) := by
    apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inl
    change 18.1 < (vportCoord pt.apex.toComplex (VPort.unitFrame pt.a) p0).im
    have ⟨_, him⟩ := vportCoord_xy_approx hadm_pt.a_ne_zero hadm_pt.arg_a_le pt.apex.toComplex p0
    rw [hpt_re_c, hpt_im_c] at him
    have h0 : p0 0 = 0 := rfl; have h1 : p0 1 = (8000 * S.M : ℝ) + 5000 := rfl
    rw [h0, h1] at him
    have hdx : |0 - (pt.apex.re : ℝ)| ≤ 2202 := abs_le.mpr ⟨by linarith only [hpt_re2], by linarith only [hpt_re1]⟩
    have hdy : |(8000 * S.M : ℝ) + 5000 - (pt.apex.im : ℝ)| ≤ 5001 :=
      abs_le.mpr ⟨by linarith only [hpt_im'.2], by linarith only [hpt_im'.1]⟩
    have him' := (abs_le.mp (le_trans him (show (1 / 10 ^ 6 : ℝ) * _ ≤ 1 by linarith only [hdx, hdy]))).1
    linarith only [him', hpt_im'.2]
  have hp0_out : p0 ∈ Schoenflies.outside (cardPolySimple S hS).poly.carrier := by
    have hv_norm : ∀ m : ZMod ((cardPolySimple S hS).m + 3),
        ‖(cardPolySimple S hS).poly.vertex m‖ ≤ (8000 * S.M : ℝ) + 4000 := by
      intro m
      have hvm : (cardPolySimple S hS).poly.vertex m = c2p (cardVertQ S m).toComplex := rfl
      rw [hvm]
      have hb := cardVert_xy_bounds hS m
      have htx_hi : (S.rightProbeX : ℝ) ≤ 3210 := by exact_mod_cast hS.rightProbeX_bounds.2
      have hx_lo : (-3211 : ℝ) ≤ (c2p (cardVertQ S m).toComplex) 0 := by
        have : (-3211 : ℝ) ≤ (if S.leftProbes.isEmpty then -3003 else -3211 : ℝ) := by split_ifs <;> norm_num
        linarith only [this, hb.1]
      have hx_hi : (c2p (cardVertQ S m).toComplex) 0 ≤ 3210 := by
        have : (if S.rightProbes.isEmpty then 3003 else (S.rightProbeX : ℝ)) ≤ 3210 := by split_ifs <;> linarith only [htx_hi]
        linarith only [this, hb.2.1]
      have hx_abs : |(c2p (cardVertQ S m).toComplex) 0| ≤ 3211 :=
        abs_le.mpr ⟨hx_lo, by linarith only [hx_hi]⟩
      have hy_abs : |(c2p (cardVertQ S m).toComplex) 1| ≤ (8000 * S.M : ℝ) + 21 :=
        abs_le.mpr ⟨by linarith only [hb.2.2.1, hM1], by linarith only [hb.2.2.2]⟩
      have hsq : ‖c2p (cardVertQ S m).toComplex‖ ^ 2 ≤ ((8000 * S.M : ℝ) + 4000) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs]
        have h1 : |(c2p (cardVertQ S m).toComplex) 0| ^ 2 ≤ 3211 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
        have h2 : |(c2p (cardVertQ S m).toComplex) 1| ^ 2 ≤ ((8000 * S.M : ℝ) + 21) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
        nlinarith only [h1, h2, hM1]
      nlinarith only [hsq, norm_nonneg (c2p (cardVertQ S m).toComplex), hM1]
    apply mem_outside_of_norm_gt (cardPolySimple S hS) hv_norm
    rw [norm_c2p, Complex.norm_eq_sqrt_sq_add_sq]
    have hpos : 0 ≤ (8000 * S.M : ℝ) + 5000 := by linarith only [hM1]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hpos]
    linarith only []
  exact subset_outside_of_connected (cardPolySimple S hS) hconn hdisj hp0_mem hp0_out

end ConnLean
