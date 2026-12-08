/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Congruence of finite labeled placements

Equal labeled distances determine a placement up to an ambient orthogonal map and
a translation, including when the placements have coincident sites.
-/

open scoped BigOperators RealInnerProductSpace

namespace HilbertTensorPrices

variable {ι E : Type*} [Finite ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_linearIsometryEquiv_of_gram (x y : ι → E)
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ i, Q (x i) = y i := by
  classical
  let := Fintype.ofFinite ι
  let f := Fintype.linearCombination ℝ x
  let g := Fintype.linearCombination ℝ y
  have hnorm (c : ι → ℝ) : ‖f c‖ = ‖g c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [f, g, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply norm_eq_zero.mp
    rw [← hnorm, hc, norm_zero]
  let L := ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have apply_image (c : ι → ℝ) :
      L (f.quotKerEquivRange (Submodule.Quotient.mk c)) = g c := by
    simp [L]
  have hL (z : LinearMap.range f) : ‖L z‖ = ‖z‖ := by
    obtain ⟨c, rfl⟩ := f.quotKerEquivRange.surjective z
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [apply_image, ← hnorm]
    rfl
  let j : LinearMap.range f →ₗᵢ[ℝ] E := ⟨L, hL⟩
  let Q := LinearIsometryEquiv.ofSurjective j.extend
    (LinearMap.surjective_of_injective j.extend.injective)
  refine ⟨Q, fun i => ?_⟩
  let c : ι → ℝ := Pi.single i 1
  have hf : f c = x i := by simp [f, c]
  have hg : g c = y i := by simp [g, c]
  have hj := j.extend_apply (f.quotKerEquivRange (Submodule.Quotient.mk c))
  change Q (f c) = L (f.quotKerEquivRange (Submodule.Quotient.mk c)) at hj
  simpa only [hf, apply_image, hg] using hj

/-- Two finite labeled placements in the same finite-dimensional real inner product space
with equal corresponding distances differ by an orthogonal map and a common translation. -/
theorem exists_linearIsometryEquiv_add_of_dist_eq (x y : ι → E)
    (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∃ v : E, ∀ i, Q (x i) + v = y i := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    exact ⟨LinearIsometryEquiv.refl ℝ E, 0, fun i => (hι.false i).elim⟩
  | inr hι =>
    obtain ⟨a⟩ := hι
    have gram (i j : ι) : ⟪x i - x a, x j - x a⟫ = ⟪y i - y a, y j - y a⟫ := by
      have hi : ‖x i - x a‖ = ‖y i - y a‖ := by simpa only [dist_eq_norm] using h i a
      have hj : ‖x j - x a‖ = ‖y j - y a‖ := by simpa only [dist_eq_norm] using h j a
      have hij : ‖x i - x j‖ = ‖y i - y j‖ := by simpa only [dist_eq_norm] using h i j
      have hx := norm_sub_sq_real (x i - x a) (x j - x a)
      have hy := norm_sub_sq_real (y i - y a) (y j - y a)
      rw [sub_sub_sub_cancel_right, hij, hi, hj] at hx
      rw [sub_sub_sub_cancel_right] at hy
      linarith only [hx, hy]
    obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_of_gram _ _ gram
    refine ⟨Q, y a - Q (x a), fun i => ?_⟩
    have hi : Q (x i) - Q (x a) = y i - y a := by
      simpa only [map_sub] using hQ i
    calc
      Q (x i) + (y a - Q (x a)) = Q (x i) - Q (x a) + y a := by abel
      _ = y i := by rw [hi, sub_add_cancel]

end HilbertTensorPrices

/-! # Simultaneous comparison along an orbit of exact isometric embeddings -/

open MeasureTheory

namespace HilbertTensorPrices

variable {G E F : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Congruent placements have equal orbital means if every source orthogonal transformation
acts as a right translation on the family of isometric embeddings. -/
theorem integral_orbit_price_eq (μ : Measure G) [μ.IsMulRightInvariant]
    (J : G → E →ₗᵢ[ℝ] F)
    (hlift : ∀ Q : E ≃ₗᵢ[ℝ] E, ∃ s : G, ∀ g z, J (g * s) z = J g (Q z))
    {I : Type*} [Finite I] (price : (I → F) → ℝ)
    (htrans : ∀ p v, price (fun i => p i + v) = price p)
    (x y : I → E) (hc : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    (∫ g, price (J g ∘ x) ∂μ) = ∫ g, price (J g ∘ y) ∂μ := by
  obtain ⟨Q, v, hQ⟩ := exists_linearIsometryEquiv_add_of_dist_eq x y hc
  obtain ⟨s, hs⟩ := hlift Q
  let a (g : G) := price (J g ∘ x)
  have h (g : G) : price (J g ∘ y) = a (g * s) := by
    have hz : J g ∘ y = fun i => J (g * s) (x i) + J g v := by
      funext i
      simp only [Function.comp_apply, ← hQ i, map_add, hs]
    exact (congrArg price hz).trans (htrans (J (g * s) ∘ x) (J g v))
  simp_rw [h]
  exact (integral_mul_right_eq_self (μ := μ) a s).symm

/-- A common exact isometry simultaneously compares all labeled placements as soon as the
two mean-centered tails for each price difference fit the finite probability budget.
The inputs match the upper and lower tails for Haar measure on the special orthogonal group. -/
theorem exists_common_isometry_of_orbit_tails (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (J : G → E →ₗᵢ[ℝ] F)
    (hlift : ∀ Q : E ≃ₗᵢ[ℝ] E, ∃ s : G, ∀ g z, J (g * s) z = J g (Q z))
    {C : Type*} [Fintype C] (I : C → Type*) [∀ k, Finite (I k)]
    (price : ∀ k, (I k → F) → ℝ) (htrans : ∀ k p v, price k (fun i => p i + v) = price k p)
    (x y : ∀ k, I k → E) (hc : ∀ k i j, dist (x k i) (x k j) = dist (y k i) (y k j))
    (hx : ∀ k, Integrable (fun g => price k (J g ∘ x k)) μ)
    (hy : ∀ k, Integrable (fun g => price k (J g ∘ y k)) μ)
    (d : C → G → ℝ) (hd : ∀ k g, d k g = price k (J g ∘ x k) - price k (J g ∘ y k))
    (ε : ℝ) (b : C → ℝ)
    (hupper : ∀ k, μ.real {g | ε ≤ d k g - ∫ u, d k u ∂μ} ≤ b k)
    (hlower : ∀ k, μ.real {g | ε ≤ (∫ u, d k u ∂μ) - d k g} ≤ b k)
    (hbudget : ∑ k, (b k + b k) < 1) :
    ∃ U : E →ₗᵢ[ℝ] F, ∀ k, |price k (U ∘ x k) - price k (U ∘ y k)| < ε := by
  have hzero (k : C) : (∫ u, d k u ∂μ) = 0 := by
    simp_rw [hd]
    rw [integral_sub (hx k) (hy k),
      integral_orbit_price_eq μ J hlift (price k) (htrans k) (x k) (y k) (hc k), sub_self]
  let pos (k : C) := {g | ε ≤ d k g}
  let neg (k : C) := {g | ε ≤ -(d k g)}
  have hu (k : C) : μ.real (pos k) ≤ b k := by simpa only [pos, hzero, sub_zero] using hupper k
  have hl (k : C) : μ.real (neg k) ≤ b k := by simpa only [neg, hzero, zero_sub] using hlower k
  have he : (⋃ k, pos k ∪ neg k) ≠ Set.univ := by
    intro eq
    have bound : μ.real (⋃ k, pos k ∪ neg k) < 1 := by
      refine lt_of_le_of_lt ((measureReal_iUnion_fintype_le _).trans ?_) hbudget
      exact Finset.sum_le_sum fun k _ => (measureReal_union_le _ _).trans (add_le_add (hu k) (hl k))
    simp [eq] at bound
  obtain ⟨g, hg⟩ := (Set.ne_univ_iff_exists_notMem _).mp he
  refine ⟨J g, fun k => ?_⟩
  rw [← hd]
  apply abs_lt.mpr
  constructor
  · exact neg_lt.mp <| lt_of_not_ge fun h => hg (Set.mem_iUnion.mpr ⟨k, Or.inr h⟩)
  · exact lt_of_not_ge fun h => hg (Set.mem_iUnion.mpr ⟨k, Or.inl h⟩)

end HilbertTensorPrices

/-! # Extending a source orthogonal transformation to a proper rotation -/

open Matrix

namespace HilbertTensorPrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rotate two copies of the source by the same orthogonal matrix. Their determinants
multiply to one, including when the source transformation is a reflection. -/
noncomputable def doubleRotation (Q : Matrix.orthogonalGroup n ℝ) :
    Matrix.specialOrthogonalGroup (n ⊕ n) ℝ := by
  let A : Matrix n n ℝ := Q
  have hA : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp Q.property
  have hdet : A.det * A.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hA
  refine ⟨Matrix.fromBlocks A 0 0 A, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hA, Matrix.fromBlocks_one]
  · simpa only [Matrix.det_fromBlocks_zero₂₁] using hdet

/-- On the first copy of the source, the proper rotation acts exactly as the original
orthogonal matrix, with the second copy still zero. -/
theorem doubleRotation_mulVec_inl (Q : Matrix.orthogonalGroup n ℝ) (x : n → ℝ) :
    ((doubleRotation Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ Sum.elim x 0) =
      Sum.elim ((Q : Matrix n n ℝ) *ᵥ x) 0 := by
  change Matrix.fromBlocks (Q : Matrix n n ℝ) 0 0 Q.val *ᵥ Sum.elim x 0 = _
  rw [Matrix.fromBlocks_mulVec]
  have hl : (Sum.elim x (0 : n → ℝ)) ∘ Sum.inl = x := rfl
  have hr : (Sum.elim x (0 : n → ℝ)) ∘ Sum.inr = 0 := rfl
  simp [hl, hr]

/-- A proper rotation stays proper after adding any number of fixed coordinates. -/
noncomputable def padRotation (p : Type*) [Fintype p] [DecidableEq p]
    (S : Matrix.specialOrthogonalGroup n ℝ) : Matrix.specialOrthogonalGroup (n ⊕ p) ℝ := by
  let A : Matrix n n ℝ := S
  have ha := (Matrix.mem_specialOrthogonalGroup_iff.mp S.property).1
  have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp S.property).2
  have hA : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp ha
  refine ⟨Matrix.fromBlocks A 0 0 (1 : Matrix p p ℝ),
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      zero_add, add_zero, hA, Matrix.fromBlocks_one]
  · simp only [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hd

/-- Padding by fixed coordinates intertwines the original rotation on its source. -/
theorem padRotation_mulVec_inl (p : Type*) [Fintype p] [DecidableEq p]
    (S : Matrix.specialOrthogonalGroup n ℝ) (x : n → ℝ) :
    ((padRotation p S : Matrix (n ⊕ p) (n ⊕ p) ℝ) *ᵥ Sum.elim x 0) =
      Sum.elim ((S : Matrix n n ℝ) *ᵥ x) 0 := by
  change Matrix.fromBlocks (S : Matrix n n ℝ) 0 0 (1 : Matrix p p ℝ) *ᵥ Sum.elim x 0 = _
  rw [Matrix.fromBlocks_mulVec]
  have hl : (Sum.elim x (0 : p → ℝ)) ∘ Sum.inl = x := rfl
  have hr : (Sum.elim x (0 : p → ℝ)) ∘ Sum.inr = 0 := rfl
  simp [hl, hr]

end HilbertTensorPrices

/-! # The exact isometric embeddings sampled by the rotation group -/

open Matrix
open scoped RealInnerProductSpace

namespace HilbertTensorPrices

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem inner_eq_dot (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact RCLike.inner_apply' _ _

/-- A proper orthogonal matrix acts on Euclidean space by a linear isometry. -/
noncomputable def rotationAction (S : Matrix.specialOrthogonalGroup n ℝ) :
    EuclideanSpace ℝ n →ₗᵢ[ℝ] EuclideanSpace ℝ n := by
  let A : Matrix n n ℝ := S
  have hA : Aᵀ * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp S.property).1
  apply A.toEuclideanLin.isometryOfInner
  intro x y
  rw [inner_eq_dot, inner_eq_dot]
  change (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ y.ofLp) = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hA, Matrix.vecMul_one]

/-- Include Euclidean space as the first coordinate block. -/
noncomputable def firstBlock (p : Type*) [Fintype p] :
    EuclideanSpace ℝ n →ₗᵢ[ℝ] EuclideanSpace ℝ (n ⊕ p) where
  toFun x := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  map_add' x y := by ext (i | j) <;> simp
  map_smul' a x := by ext (i | j) <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp

/-- Restrict each ambient proper rotation to one fixed copy of the source. -/
noncomputable def orbitEmbedding (p : Type*) [Fintype p] [DecidableEq p]
    (U : Matrix.specialOrthogonalGroup ((n ⊕ n) ⊕ p) ℝ) :
    EuclideanSpace ℝ n →ₗᵢ[ℝ] EuclideanSpace ℝ ((n ⊕ n) ⊕ p) :=
  (rotationAction U).comp ((firstBlock p).comp (firstBlock n))

/-- The orbit of embeddings intertwines *every* source orthogonal change of coordinates
with right multiplication by a proper ambient rotation, including source reflections. -/
theorem orbitEmbedding_lift (p : Type*) [Fintype p] [DecidableEq p]
    (Q : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    ∃ S : Matrix.specialOrthogonalGroup ((n ⊕ n) ⊕ p) ℝ,
      ∀ U z, orbitEmbedding p (U * S) z = orbitEmbedding p U (Q z) := by
  let b := EuclideanSpace.basisFun n ℝ
  let A : Matrix.orthogonalGroup n ℝ :=
    ⟨Q.toMatrix b.toBasis b.toBasis, Q.toMatrix_mem_unitaryGroup b b⟩
  have hA : A.val.toEuclideanLin = Q.toLinearEquiv.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  let S := padRotation p (doubleRotation A)
  refine ⟨S, fun U z => ?_⟩
  apply WithLp.ofLp_injective 2
  change (U.val * S.val) *ᵥ Sum.elim (Sum.elim z.ofLp 0) 0 =
    U.val *ᵥ Sum.elim (Sum.elim (Q z).ofLp 0) 0
  rw [← Matrix.mulVec_mulVec, padRotation_mulVec_inl, doubleRotation_mulVec_inl]
  have hz := congrArg (fun L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n => (L z).ofLp) hA
  change A.val *ᵥ z.ofLp = (Q z).ofLp at hz
  rw [hz]

end HilbertTensorPrices

/-! # Transporting the rotation orbit to a prescribed finite coordinate type -/

open Matrix

namespace HilbertTensorPrices

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]

/-- Reindexing both matrix coordinates preserves orthogonality and determinant. -/
noncomputable def reindexRotation (e : n ≃ m) (S : Matrix.specialOrthogonalGroup n ℝ) :
    Matrix.specialOrthogonalGroup m ℝ := by
  refine ⟨Matrix.reindex e e S.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply (Matrix.mem_orthogonalGroup_iff m ℝ).mpr
    have hA := (Matrix.mem_orthogonalGroup_iff n ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp S.property).1
    simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      hA, Matrix.submatrix_one_equiv]
  · exact (Matrix.det_reindex_self e S.val).trans (Matrix.mem_specialOrthogonalGroup_iff.mp
      S.property).2

private theorem reindexRotation_mul (e : n ≃ m) (U V : Matrix.specialOrthogonalGroup n ℝ) :
    reindexRotation e (U * V) = reindexRotation e U * reindexRotation e V := by
  apply Subtype.ext
  exact (Matrix.submatrix_mul_equiv U.val V.val e.symm e.symm e.symm).symm

private theorem reindexRotation_inverse (e : n ≃ m) (S : Matrix.specialOrthogonalGroup n ℝ) :
    reindexRotation e.symm (reindexRotation e S) = S := by
  apply Subtype.ext
  ext i j
  change S.val (e.symm (e i)) (e.symm (e j)) = S.val i j
  simp

/-- The rotation orbit on any reindexing of two source blocks with padding.  Taking the
target index to be `Fin N` gives the exact group used by the Haar concentration theorem. -/
noncomputable def indexedOrbitEmbedding (e : (n ⊕ n) ⊕ p ≃ m)
    (U : Matrix.specialOrthogonalGroup m ℝ) : EuclideanSpace ℝ n →ₗᵢ[ℝ] EuclideanSpace ℝ m :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toLinearIsometry.comp
    (orbitEmbedding p (reindexRotation e.symm U))

/-- Right translations cover every source rigid rotation on the reindexed orbit. -/
theorem indexedOrbitEmbedding_lift (e : (n ⊕ n) ⊕ p ≃ m)
    (Q : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    ∃ S : Matrix.specialOrthogonalGroup m ℝ, ∀ U z,
      indexedOrbitEmbedding e (U * S) z = indexedOrbitEmbedding e U (Q z) := by
  obtain ⟨S, hS⟩ := orbitEmbedding_lift p Q
  refine ⟨reindexRotation e S, fun U z => ?_⟩
  simp only [indexedOrbitEmbedding, reindexRotation_mul, reindexRotation_inverse]
  exact congrArg (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) (hS (reindexRotation e.symm U) z)

/-- Reindexing the matrix action commutes with reindexing Euclidean coordinates. -/
theorem reindexRotation_action (e : n ≃ m) (S : Matrix.specialOrthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    rotationAction (reindexRotation e S) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (rotationAction S x) := by
  apply WithLp.ofLp_injective 2
  change S.val.submatrix e.symm e.symm *ᵥ (x.ofLp ∘ e.symm) = (S.val *ᵥ x.ofLp) ∘ e.symm
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

/-- The source inclusion underlying the reindexed orbit. -/
noncomputable def indexedInclusion (e : (n ⊕ n) ⊕ p ≃ m) :
    EuclideanSpace ℝ n →ₗᵢ[ℝ] EuclideanSpace ℝ m :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toLinearIsometry.comp
    ((firstBlock p).comp (firstBlock n))

/-- The reindexed orbit acts on its source by ordinary matrix-vector multiplication in
the target coordinates. -/
theorem indexedOrbitEmbedding_apply (e : (n ⊕ n) ⊕ p ≃ m)
    (U : Matrix.specialOrthogonalGroup m ℝ) (z : EuclideanSpace ℝ n) :
    indexedOrbitEmbedding e U z = rotationAction U (indexedInclusion e z) := by
  have h := (reindexRotation_action e (reindexRotation e.symm U)
    (firstBlock p (firstBlock n z))).symm
  have he : reindexRotation e (reindexRotation e.symm U) = U := by
    simpa only [Equiv.symm_symm] using reindexRotation_inverse e.symm U
  rw [he] at h
  exact h

end HilbertTensorPrices

/-! A reflection on one real coordinate extends to a proper rotation in every dimension
obtained by adjoining fixed coordinates to the doubled space. -/

open Matrix

namespace HilbertTensorPrices

private noncomputable def reflectOne : Matrix.orthogonalGroup (Fin 1) ℝ :=
  ⟨-1, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp)⟩

example : (reflectOne : Matrix (Fin 1) (Fin 1) ℝ).det = -1 := by
  change (-1 : Matrix (Fin 1) (Fin 1) ℝ).det = -1
  simp

example (p : Type*) [Fintype p] [DecidableEq p] (x : Fin 1 → ℝ) :
    (padRotation p (doubleRotation reflectOne)).val *ᵥ Sum.elim (Sum.elim x 0) 0 =
      Sum.elim (Sum.elim (-x) 0) 0 := by
  rw [padRotation_mulVec_inl, doubleRotation_mulVec_inl]
  change Sum.elim (Sum.elim ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) 0) 0 = _
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]

end HilbertTensorPrices

/-! # Choosing the dimension for simultaneous concentration -/

open Filter
open scoped Topology

namespace HilbertTensorPrices

/-- The sum of the two mean-centered Haar tail estimates for finitely many positive
Frobenius Lipschitz constants is strictly below one in all sufficiently large dimensions. -/
theorem eventually_haar_tail_budget {C : Type*} [Fintype C] (L : C → ℝ)
    (hL : ∀ k, 0 < L k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ k, (Real.exp (-((N : ℝ) - 2) * ε ^ 2 / (8 * L k ^ 2)) +
      Real.exp (-((N : ℝ) - 2) * ε ^ 2 / (8 * L k ^ 2)))) < 1 := by
  let b (k : C) (N : ℕ) := Real.exp (-((N : ℝ) - 2) * ε ^ 2 / (8 * L k ^ 2))
  have hh : Tendsto (fun N : ℕ => (N : ℝ) - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_natCast_atTop_atTop
  have hb (k : C) : Tendsto (b k) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((hh.atTop_mul_const (sq_pos_of_pos hε)).atTop_div_const
        (mul_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos (hL k))))
    change Tendsto (fun N : ℕ => Real.exp (-(((N : ℝ) - 2) * ε ^ 2 / (8 * L k ^ 2))))
      atTop (𝓝 0) at h
    simpa only [b, neg_div, neg_mul] using h
  have sumlim : Tendsto (fun N => ∑ k, (b k N + b k N)) atTop (𝓝 (∑ _ : C, (0 + 0 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => (hb k).add (hb k)
  have hzero : (∑ _ : C, (0 + 0 : ℝ)) = 0 := by simp
  rw [hzero] at sumlim
  exact sumlim.eventually (gt_mem_nhds zero_lt_one)

end HilbertTensorPrices

/-! # Rectangular Euclidean arrays as linear maps -/

open scoped BigOperators RealInnerProductSpace

namespace HilbertTensorPrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private noncomputable def rowCurry : EuclideanSpace ℝ (ι × κ) ≃ₗᵢ[ℝ]
    PiLp 2 (fun _ : ι => EuclideanSpace ℝ κ) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd ι κ).symm).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : ι) (_ : κ) => ℝ))

/-- A rectangular real array acting on a vector by taking its inner product with each row. -/
noncomputable def rowOperator (G : EuclideanSpace ℝ (ι × κ)) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => innerSL ℝ (rowCurry G i))

private theorem rowOperator_apply (G : EuclideanSpace ℝ (ι × κ))
    (x : EuclideanSpace ℝ κ) (i : ι) :
    rowOperator G x i = ⟪rowCurry G i, x⟫ := rfl

/-- In ordinary coordinates the array acts by matrix-vector multiplication. -/
theorem rowOperator_apply_eq_sum (G : EuclideanSpace ℝ (ι × κ))
    (x : EuclideanSpace ℝ κ) (i : ι) :
    rowOperator G x i = ∑ j, G (i, j) * x j := by
  rw [rowOperator_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪G (i, j), x j⟫ = _
  exact RCLike.inner_apply' _ _

/-- Applying an array to a fixed vector depends continuously on the entries of the array. -/
theorem continuous_rowOperator_apply (x : EuclideanSpace ℝ κ) :
    Continuous (fun G : EuclideanSpace ℝ (ι × κ) => rowOperator G x) := by
  change Continuous ((WithLp.toLp 2) ∘ fun G : EuclideanSpace ℝ (ι × κ) =>
    fun i : ι => ⟪rowCurry G i, x⟫)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => EuclideanSpace ℝ κ) i).continuous).comp
    rowCurry.continuous).inner continuous_const

/-- At fixed input, Euclidean array evaluation is Lipschitz in its entries with
constant equal to the norm of that input. -/
theorem lipschitzWith_rowOperator_apply (x : EuclideanSpace ℝ κ) :
    LipschitzWith ‖x‖₊ (fun G : EuclideanSpace ℝ (ι × κ) => rowOperator G x) := by
  apply LipschitzWith.of_dist_le_mul
  intro G H
  rw [dist_eq_norm, dist_eq_norm, coe_nnnorm]
  have sub : rowOperator G x - rowOperator H x = rowOperator (G - H) x := by
    ext i
    simp only [rowOperator_apply, map_sub, PiLp.sub_apply, inner_sub_left]
  rw [sub, mul_comm ‖x‖]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, ← rowCurry.norm_map (G - H),
    PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow, rowOperator_apply, Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (abs_real_inner_le_norm _ _)

end HilbertTensorPrices

/-! # Dimension-independent Lipschitz estimates for array placements -/

open scoped RealInnerProductSpace

namespace HilbertTensorPrices

variable {I ι κ : Type*} [Fintype I] [Fintype ι] [Fintype κ]

/-- A placement with price transport weights has a dimension-independent
Lipschitz constant after the array is rescaled by any real factor. -/
theorem lipschitzWith_array_price (price : (I → EuclideanSpace ℝ ι) → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ p q, dist (price p) (price q) ≤ ∑ i, dist (p i) (q i) * w i)
    (r : ℝ) (x : I → EuclideanSpace ℝ κ) :
    LipschitzWith (Real.toNNReal (∑ i, |r| * ‖x i‖ * w i))
      (fun G : EuclideanSpace ℝ (ι × κ) => price (fun i => r • rowOperator G (x i))) := by
  apply LipschitzWith.of_dist_le'
  intro G H
  apply (ht _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [dist_smul₀, Real.norm_eq_abs]
  calc
    _ ≤ |r| * (‖x i‖ * dist G H) * w i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((lipschitzWith_rowOperator_apply (x i)).dist_le_mul G H) (abs_nonneg _)) (hw i)
    _ = _ := by ac_rfl

end HilbertTensorPrices

/-! # Frobenius Lipschitz estimates for the prices of exact isometries -/

open Matrix

namespace HilbertTensorPrices

variable {n I E : Type*} [Fintype n] [DecidableEq n] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flatten the entries of a real square array, placing the Frobenius norm on its entries. -/
def matrixEntries (A : Matrix n n ℝ) : EuclideanSpace ℝ (n × n) :=
  WithLp.toLp 2 (fun ij => A ij.1 ij.2)

omit [DecidableEq n] in
/-- The Frobenius distance in the convention of the mean-centered Haar tail theorem. -/
theorem dist_matrixEntries (A B : Matrix n n ℝ) :
    dist (matrixEntries A) (matrixEntries B) =
      Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [matrixEntries, Real.norm_eq_abs, sq_abs]

/-- The Euclidean action of a rotation is row evaluation on its matrix entries. -/
theorem rowOperator_matrixEntries_rotation (S : Matrix.specialOrthogonalGroup n ℝ)
    (z : EuclideanSpace ℝ n) : rowOperator (matrixEntries S.val) z = rotationAction S z := by
  ext i
  rw [rowOperator_apply_eq_sum]
  rfl

/-- For a fixed inclusion of the source, the difference of two prices is Frobenius-Lipschitz
on the proper rotation group with a constant independent of the ambient dimension. -/
theorem abs_orbit_gap_sub_le (j : E →ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (price : (I → EuclideanSpace ℝ n) → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ a b, dist (price a) (price b) ≤ ∑ i, dist (a i) (b i) * w i)
    (x y : I → E) (U V : Matrix.specialOrthogonalGroup n ℝ) :
    |(price ((rotationAction U).comp j ∘ x) - price ((rotationAction U).comp j ∘ y)) -
      (price ((rotationAction V).comp j ∘ x) - price ((rotationAction V).comp j ∘ y))| ≤
    ((∑ i, ‖x i‖ * w i) + ∑ i, ‖y i‖ * w i) *
      Real.sqrt (∑ i, ∑ k, (U.val i k - V.val i k) ^ 2) := by
  let a (z : I → E) (G : EuclideanSpace ℝ (n × n)) := price (fun i => rowOperator G (j (z i)))
  have h (z : I → E) : LipschitzWith (Real.toNNReal (∑ i, ‖z i‖ * w i)) (a z) := by
    simpa only [a, Function.comp_apply, abs_one, one_mul, LinearIsometry.norm_map, one_smul] using
      lipschitzWith_array_price price w hw ht 1 (j ∘ z)
  have hh := ((h x).sub (h y)).dist_le_mul (matrixEntries U.val) (matrixEntries V.val)
  have hk (z : I → E) : 0 ≤ ∑ i, ‖z i‖ * w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hw i)
  change |(price (fun i => rotationAction U (j (x i))) -
      price (fun i => rotationAction U (j (y i)))) -
    (price (fun i => rotationAction V (j (x i))) - price (fun i => rotationAction V (j (y i))))| ≤ _
  simpa only [a, Real.dist_eq, Pi.sub_apply, rowOperator_matrixEntries_rotation, NNReal.coe_add,
    Real.coe_toNNReal _ (hk x), Real.coe_toNNReal _ (hk y), dist_matrixEntries] using hh

end HilbertTensorPrices
