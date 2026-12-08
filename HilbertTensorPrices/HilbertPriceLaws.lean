/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.IntrinsicWidth
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace

/-! # Euclidean price laws for one compatible spectral placement system -/

namespace HilbertTensorPrices

open OAI.LinearAlgebra.SpectralBooks SiteTensor

/-- The clauses of the Euclidean prices theorem, including joint convexity and the
real-valued convention at a zero tensor. A finite support is enumerated by an embedding.
Wire length, grouping and the zero convention come from the price structure. Enlargement,
normalization by width and translation follow from that structure and the other laws. Recording
these consequences gives the conclusions in the form used in the paper. -/
structure HilbertPriceLaws {K Y : Type*} [Field K] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (Q : SpectralPlacementPrices K Y) : Prop where
  /-- A binary wire costs its Hilbert length. -/
  wire (x : Fin 2 → Y) :
    Q.price (Raw.diagonal (Fin 2) K (Fin 2)) x = dist (x 0) (x 1)
  /-- The shared label may be any finite nonempty type, with any coincidences among sites. -/
  sharedLabel {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [Nonempty A] (x : I → Y) :
    Q.price (Raw.diagonal I K A) x = placementWidth x * Real.logb 2 (Fintype.card A)
  /-- A single normalized spectral point evaluates every nonzero tensor on the support. -/
  spectrum {J : Type} [Fintype J] [Nontrivial J] (y : J ↪ Y) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop),
      0 < placementWidth y ∧ ∀ {I : Type} [Fintype I] (σ : I → J) (T : Raw.{0} I K),
        T.coeff ≠ 0 → Q.price T (y ∘ σ) =
          placementWidth y * Real.logb 2 (φ.val (ofRaw (T.group σ)) : ℝ)
  /-- Grouping the indices preserves the price, including empty fibers at unused sites. -/
  grouping {I J : Type} [Fintype I] [Fintype J] (T : Raw.{0} I K) (σ : I → J) (y : J → Y) :
    Q.price T (y ∘ σ) = Q.price (T.group σ) y
  /-- Enlarging a finite support preserves the price of every grouped tensor. -/
  enlargement {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (T : Raw.{0} I K)
      (σ : I → J) (e : J → L) (z : L → Y) :
    Q.price (T.group σ) (z ∘ e) = Q.price (T.group (e ∘ σ)) z
  /-- Labeled distances determine the price. -/
  congruent {I : Type} [Fintype I] (T : Raw.{0} I K) (x y : I → Y) :
    (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → Q.price T x = Q.price T y
  /-- Common translations preserve the price. -/
  translate {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → Y) (v : Y) :
    Q.price T (fun i ↦ x i + v) = Q.price T x
  /-- Each tensor price is jointly convex in its leg positions. -/
  convex {I : Type} [Fintype I] (T : Raw.{0} I K) : ConvexOn ℝ Set.univ (Q.price T)
  /-- A nonnegative dilation scales each tensor price by the same factor. -/
  dilate {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → Y) (t : ℝ) :
    0 ≤ t → Q.price T (t • x) = t * Q.price T x
  /-- The real-valued extension assigns price zero to the zero tensor. -/
  zeroTensor {I : Type} [Fintype I] (T : Raw.{0} I K) (h : T.coeff = 0) (x : I → Y) :
    Q.price T x = 0

end HilbertTensorPrices
