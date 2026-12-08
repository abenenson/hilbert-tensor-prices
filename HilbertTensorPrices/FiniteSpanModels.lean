/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.CommonPriceLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Localizing arbitrary Hilbert-space comparisons to their finite span -/

noncomputable section

namespace HilbertTensorPrices.Spectral.SpectralPlacementPrices

open OAI OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

open SiteTensor Finset

variable {K Y : Type*} [Field K] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A simultaneous exact linear embedding for each finite family in Euclidean
space supplies common finite models in an arbitrary real inner product space.
Projection is only onto a finite-dimensional subspace; completeness of the
ambient space is unnecessary. -/
theorem finite_models_of_euclidean_comparisons
    (P : ∀ n, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin n)))
    (chooseEmbedding : ∀ (m : ℕ) (C : Finset (CongruenceRequest K Y))
      (x y : ∀ R : C, R.val.labels → EuclideanSpace ℝ (Fin m)),
      (∀ (R : C) i j, dist (x R i) (x R j) = dist (y R i) (y R j)) →
      ∀ ε : ℝ, 0 < ε → ∃ n, ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ R : C, |(P n).price R.val.tensor (J ∘ x R) - (P n).price R.val.tensor (J ∘ y R)| < ε) :
    HasFiniteCongruenceModels (Y := Y) P := by
  classical
  intro S C ε hε
  let sites (R : CongruenceRequest K Y) := univ.image R.left ∪ univ.image R.right
  let D := S ∪ C.biUnion sites
  let V := Submodule.span ℝ (D : Set Y)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ D.finite_toSet
  let coord := (stdOrthonormalBasis ℝ V).repr
  let A := coord.toLinearMap.comp V.orthogonalProjectionOnto.toLinearMap
  have hD {p q : Y} (hp : p ∈ D) (hq : q ∈ D) : dist (A p) (A q) = dist p q := by
    have hpV : p ∈ V := Submodule.subset_span hp
    have hqV : q ∈ V := Submodule.subset_span hq
    change dist (coord (V.orthogonalProjectionOnto ((⟨p, hpV⟩ : V) : Y)))
      (coord (V.orthogonalProjectionOnto ((⟨q, hqV⟩ : V) : Y))) = dist p q
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,
      V.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact coord.isometry.dist_eq _ _
  have hl (R : C) (i : R.val.labels) : R.val.left i ∈ D :=
    mem_union_right _ (mem_biUnion.mpr
      ⟨R.val, R.property, mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩)
  have hr (R : C) (i : R.val.labels) : R.val.right i ∈ D :=
    mem_union_right _ (mem_biUnion.mpr
      ⟨R.val, R.property, mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩)
  obtain ⟨n, J, hJ⟩ := chooseEmbedding (Module.finrank ℝ V) C
    (fun R ↦ A ∘ R.val.left) (fun R ↦ A ∘ R.val.right)
    (fun R i j ↦ (hD (hl R i) (hl R j)).trans
      ((R.val.sameDistances i j).trans (hD (hr R i) (hr R j)).symm)) ε hε
  refine ⟨n, J.toLinearMap.comp A, ?_, ?_⟩
  · intro x hx y hy
    exact (J.isometry.dist_eq _ _).trans (hD (mem_union_left _ hx) (mem_union_left _ hy))
  · intro R hR
    exact hJ ⟨R,hR⟩

end HilbertTensorPrices.Spectral.SpectralPlacementPrices
