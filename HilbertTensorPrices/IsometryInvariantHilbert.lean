/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.FlatHilbertTransfer
import HilbertTensorPrices.RotationMeanTails
import OAI.Hierarchy.Homogenization

/-! # Congruence-invariant compatible spectral prices on Hilbert space -/

noncomputable section

namespace HilbertTensorPrices.Hilbert

open OAI OAI.Hierarchy HilbertTensorPrices.Spectral

open LinearAlgebra.SpectralBooks LinearAlgebra.SpectralBooks.SiteTensor

/-- If spectral flats exist in all positive finite dimensions over a field,
every real inner product space carries one compatible spectral system. For
each finite tensor its price depends only on the labeled distances, is convex
in the leg placements, and is homogeneous at every nonnegative scalar. -/
theorem exists_isometry_invariant_hilbert_prices {K Y : Type*} [Field K]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (flats : ∀ n : ℕ, 0 < n → HasSpectralFlat K n) :
    ∃ Q : SpectralPlacementPrices K Y, ∀ {I : Type} [Fintype I] (T : Raw.{0} I K),
      (∀ x y : I → Y, (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → Q.price T x = Q.price T y) ∧
      (∀ (p : I → Y) (v : Y), Q.price T (fun i ↦ p i + v) = Q.price T p) ∧
      ConvexOn ℝ Set.univ (Q.price T) ∧
      (∀ (p : I → Y) (t : ℝ), 0 ≤ t → Q.price T (t • p) = t * Q.price T p) := by
  apply invariant_prices_of_finite_flat_selection flats (fun h ↦ homogeneousFlat_of_flat h)
  intro P htrans
  apply SpectralPlacementPrices.finite_models_of_euclidean_comparisons
  intro m C x y hc ε hε
  exact SpectralPlacementPrices.exists_common_isometry_of_translation_invariance P
    (fun R : C ↦ R.val.labels) (fun R ↦ R.val.tensor) x y hc
    (fun n R ↦ htrans n R.val.tensor) hε

end HilbertTensorPrices.Hilbert
