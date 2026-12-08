/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.HilbertPriceLaws
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Applying a bounded linear operator to all legs of one tensor -/

noncomputable section

namespace HilbertTensorPrices

open OAI.LinearAlgebra.SpectralBooks SiteTensor Set
open scoped RealInnerProductSpace

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def scaleCoordinates {n : ℕ} (c : Fin n → ℝ) : Coordinates n →ₗ[ℝ] Coordinates n where
  toFun x := WithLp.toLp 2 fun i ↦ c i * x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' r x := by ext i; exact mul_left_comm _ _ _

variable {K Y : Type*} [Field K] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {Q : SpectralPlacementPrices K Y} (hQ : HilbertPriceLaws Q)
variable {I : Type} [Fintype I] (T : Raw.{0} I K)

include hQ in
private theorem price_coordinate_box {n : ℕ} (j : Coordinates n →ₗᵢ[ℝ] Y)
    (x : I → Coordinates n) {r : ℝ} (hr : 0 ≤ r) (c : Fin n → ℝ)
    (hc : ∀ i, |c i| ≤ r) :
    Q.price T (fun k ↦ j (scaleCoordinates c (x k))) ≤ r * Q.price T (j ∘ x) := by
  let place : (Fin n → ℝ) →ₗ[ℝ] (I → Y) :=
    { toFun := fun w k ↦ j (scaleCoordinates w (x k))
      map_add' := fun u v ↦ by
        funext k
        change j _ = j _ + j _
        rw [← map_add]
        congr 1
        ext i
        exact add_mul _ _ _
      map_smul' := fun a u ↦ by
        funext k
        change j _ = a • j _
        rw [← map_smul]
        congr 1
        ext i
        exact mul_assoc _ _ _ }
  let vertices := (univ : Set (Fin n)).pi (fun _ ↦ ({-r, r} : Set ℝ))
  have hmem : c ∈ convexHull ℝ vertices := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair, segment_eq_Icc (by linarith : -r ≤ r)]
    exact abs_le.mp (hc i)
  let P := (Q.price T) ∘ place
  have hp : ConvexOn ℝ univ P := (hQ.convex T).comp_linearMap place
  have hb : convexHull ℝ vertices ⊆ {w ∈ univ | P w ≤ r * Q.price T (j ∘ x)} := by
    apply convexHull_min _ (hp.convex_le _)
    intro w hw
    refine ⟨mem_univ _, ?_⟩
    have hsign (i) : |w i| = r := by
      rcases hw i (mem_univ i) with hi | hi
      · rw [hi, abs_neg, abs_of_nonneg hr]
      · rw [mem_singleton_iff.mp hi, abs_of_nonneg hr]
    have hdist (k l : I) :
        dist (place w k) (place w l) = dist ((r • (j ∘ x)) k) ((r • (j ∘ x)) l) := by
      change dist (j _) (j _) = dist (r • j (x k)) (r • j (x l))
      rw [← j.map_smul, ← j.map_smul, j.isometry.dist_eq, j.isometry.dist_eq]
      simp only [EuclideanSpace.dist_eq, Real.dist_eq, PiLp.smul_apply, smul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change |w i * x k i - w i * x l i| ^ 2 = |r * x k i - r * x l i| ^ 2
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul r, hsign, abs_of_nonneg hr]
    exact ((hQ.congruent T _ _ hdist).trans (hQ.dilate T _ r hr)).le
  exact (hb hmem).2

private theorem exists_singular_coordinates {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] W) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V, ∀ v : V,
      ‖A v‖ = ‖scaleCoordinates (fun i ↦ ‖A (b i)‖) (b.repr v)‖ := by
  let M := A.adjoint ∘ₗ A
  have hM : M.IsSymmetric := A.isPositive_adjoint_comp_self.isSymmetric
  let b := hM.eigenvectorBasis rfl
  have eigen (i) : ‖A (b i)‖ ^ 2 = hM.eigenvalues rfl i := by
    calc
      ‖A (b i)‖ ^ 2 = ⟪M (b i), b i⟫ := by
        rw [show M (b i) = A.adjoint (A (b i)) from rfl, A.adjoint_inner_left,
          real_inner_self_eq_norm_sq]
      _ = hM.eigenvalues rfl i := by
        rw [show M (b i) = hM.eigenvalues rfl i • b i from hM.apply_eigenvectorBasis rfl i,
          real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one]
        ring
  refine ⟨b, fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  calc
    ‖A v‖ ^ 2 = ⟪M v, v⟫ := by
      rw [show M v = A.adjoint (A v) from rfl, A.adjoint_inner_left, real_inner_self_eq_norm_sq]
    _ = ⟪b.repr (M v), b.repr v⟫ := (b.repr.inner_map_map _ _).symm
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, Real.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      change b.repr (M v) i * b.repr v i = (‖A (b i)‖ * b.repr v i) * _
      rw [show b.repr (M v) i = hM.eigenvalues rfl i * b.repr v i from
        hM.eigenvectorBasis_apply_self_apply rfl v i, ← eigen]
      change _ = (‖A (b i)‖ * b.repr v i) * (‖A (b i)‖ * b.repr v i)
      ring

include hQ in
/-- Applying a bounded linear operator to every leg multiplies the price by at most its norm. -/
theorem HilbertPriceLaws.operator_bound (L : Y →L[ℝ] Y) (x : I → Y) :
    Q.price T (L ∘ x) ≤ ‖L‖ * Q.price T x := by
  classical
  let V := Submodule.span ℝ (range x)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range x)
  let B := L.toLinearMap.comp V.subtype
  let A := B.rangeRestrict
  let v (i : I) : V := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨b, hb⟩ := exists_singular_coordinates A
  let j := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let c (i) := ‖A (b i)‖
  have hc (i) : |c i| ≤ ‖L‖ := by
    rw [abs_of_nonneg (norm_nonneg _)]
    change ‖L (b i : Y)‖ ≤ ‖L‖
    calc
      ‖L (b i : Y)‖ ≤ ‖L‖ * ‖b i‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [b.norm_eq_one, mul_one]
  have hx : j ∘ (b.repr ∘ v) = x := by
    funext i
    change ((b.repr.symm (b.repr (v i)) : V) : Y) = x i
    rw [b.repr.symm_apply_apply]
  let y (i : I) := j (scaleCoordinates c (b.repr (v i)))
  have hd (i k : I) : dist ((L ∘ x) i) ((L ∘ x) k) = dist (y i) (y k) := by
    change dist (A (v i)) (A (v k)) = dist (j _) (j _)
    rw [j.isometry.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← map_sub]
    exact hb _
  rw [hQ.congruent T _ y hd, ← hx]
  exact price_coordinate_box hQ T j (b.repr ∘ v) (norm_nonneg _) c hc

end HilbertTensorPrices
