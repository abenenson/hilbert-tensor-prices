/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.IntrinsicWidth
import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw

/-! # The diagonal of a convex Hilbert price system on a finite support -/

noncomputable section

namespace HilbertTensorPrices

open OAI OAI.LinearAlgebra.SpectralBooks SiteTensor HyperbolicObstruction

variable {K Y : Type*} [Field K] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (Q : SpectralPlacementPrices K Y)

private theorem jointlyConvex_pullback {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : E →ₗᵢ[ℝ] Y) (a : Y)
    (hconv : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (Q.price T)) :
    (Q.pullback (fun z ↦ j z + a) ((isometry_add_right a).comp j.isometry)).JointlyConvexDiagonal
      (innerProductSpace_catZero E) := by
  intro I _ _ x y t ht
  let hE := innerProductSpace_catZero E
  let f (z : E) := j z + a
  have hseg (i : I) :
      CATZero.segment hE (x i) (y i) t = (1 - t) • x i + t • y i := by
    rw [← AffineMap.lineMap_apply_module]
    symm
    apply CATZero.eq_segment_of_dist hE ht
    · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
    · rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have heq : f ∘ (fun i ↦ CATZero.segment hE (x i) (y i) t) =
      (1 - t) • (f ∘ x) + t • (f ∘ y) := by
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, hseg, f, map_add, map_smul,
      smul_add, add_add_add_comm (_ • j (x i)) (_ • a), ← add_smul, sub_add_cancel, one_smul]
  change Q.price _ (f ∘ _) ≤ _
  rw [heq]
  exact (hconv (Raw.diagonal I K (Fin 2))).2 (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- The binary diagonal equals the Gaussian width in the span of the centered finite support. -/
theorem diagonal_eq_intrinsicMeanWidth
    (hconv : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (Q.price T))
    (S : Finset Y) (hS : S.Nonempty) :
    Q.diagonal S = intrinsicMeanWidth S hS := by
  classical
  let a := hS.choose
  let V := centeredSpan S a
  let coord := (stdOrthonormalBasis ℝ V).repr
  let j := V.subtypeₗᵢ.comp coord.symm.toLinearIsometry
  let f (z) := j z + a
  let hf : Isometry f := (isometry_add_right a).comp j.isometry
  let R := Q.pullback f hf
  let s := S.attach.image (siteCoordinates S a)
  have hs : s.Nonempty := hS.attach.image _
  have hj : R.JointlyConvexDiagonal (innerProductSpace_catZero _) :=
    jointlyConvex_pullback Q j a hconv
  have width : R.diagonal s = meanWidth s hs := by
    simpa using R.flatDiagonalLaw_isometry (innerProductSpace_catZero _) hj isometry_id s hs
  have hsite (z : S) : f (siteCoordinates S a z) = z.val := by
    change ((coord.symm (coord (⟨z.val - a, _⟩ : V)) : V) : Y) + a = z.val
    rw [coord.symm_apply_apply, sub_add_cancel]
  have him : s.image f = S := by
    change (S.attach.image (siteCoordinates S a)).image f = S
    rw [Finset.image_image, show f ∘ siteCoordinates S a = Subtype.val from funext hsite,
      Finset.attach_image_val]
  rw [Q.diagonal_pullback f hf, him] at width
  exact width

end HilbertTensorPrices
