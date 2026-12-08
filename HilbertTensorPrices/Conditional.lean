/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.FlatWidth
import HilbertTensorPrices.HilbertPriceLaws
import HilbertTensorPrices.IsometryInvariantHilbert
import HilbertTensorPrices.SharedLabel

/-! # Euclidean tensor prices from finite-dimensional spectral flats -/

namespace HilbertTensorPrices

open OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks SiteTensor

/-- The Euclidean prices theorem, assuming spectral flats in every positive finite dimension.
One system gives the wire, shared-label, spectral, compatibility and geometric laws. -/
theorem exists_hilbert_prices_of_flats {K Y : Type*} [Field K]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (flats : ∀ n : ℕ, 0 < n → HasSpectralFlat K n) :
    ∃ Q : SpectralPlacementPrices K Y, HilbertPriceLaws Q := by
  classical
  obtain ⟨Q, hQ⟩ := Hilbert.exists_isometry_invariant_hilbert_prices (Y := Y) flats
  have binary {I : Type} [Fintype I] [Nonempty I] (x : I → Y) :
      Q.price (Raw.diagonal I K (Fin 2)) x = placementWidth x :=
    (Q.price_binaryDiagonal_eq x).trans (diagonal_eq_intrinsicMeanWidth Q
      (fun T ↦ (hQ T).2.2.1) _ (Finset.univ_nonempty.image _))
  refine ⟨Q, ⟨Q.wire, ?_, ?_, Q.group, ?_, fun T ↦ (hQ T).1, fun T ↦ (hQ T).2.1,
    fun T ↦ (hQ T).2.2.1, fun T ↦ (hQ T).2.2.2, Q.zero_tensor⟩⟩
  · intro I A _ _ _ _ x
    rw [price_sharedLabel_eq_binary Q, binary]
  · intro J _ _ y
    simpa only [binary] using Q.normalized_group y
  · intro I J L _ _ _ T σ e z
    exact (Q.group T σ (z ∘ e)).symm.trans (Q.group T (e ∘ σ) z)

end HilbertTensorPrices
