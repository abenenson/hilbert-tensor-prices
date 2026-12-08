/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.Examples.Tensors
import HilbertTensorPrices.IsometryInvariantHilbert
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Congruence prices for two tensor formats on the square-summable sequences -/

namespace HilbertTensorPrices.Examples

open OAI.Hierarchy HilbertTensorPrices.Hilbert OAI.LinearAlgebra.SpectralBooks

open scoped lp

/-- One spectral system on real square-summable sequences handles both off-diagonal
tensor formats and assigns every two-site wire its actual Hilbert distance. -/
theorem exists_l2_price_for_two_tensors (flats : ∀ n : ℕ, 0 < n → HasSpectralFlat ℝ n) :
    ∃ Q : SpectralPlacementPrices ℝ ℓ²(ℕ, ℝ),
      (∀ x y : Fin 2 → ℓ²(ℕ, ℝ), (∀ i j, dist (x i) (x j) = dist (y i) (y j)) →
        Q.price pairTensor x = Q.price pairTensor y) ∧
      (∀ x y : Fin 4 → ℓ²(ℕ, ℝ), (∀ i j, dist (x i) (x j) = dist (y i) (y j)) →
        Q.price fourTensor x = Q.price fourTensor y) ∧
      ∀ x : Fin 2 → ℓ²(ℕ, ℝ), Q.price (SiteTensor.Raw.diagonal (Fin 2) ℝ (Fin 2)) x =
        dist (x 0) (x 1) := by
  obtain ⟨Q, hQ⟩ := exists_isometry_invariant_hilbert_prices (Y := ℓ²(ℕ, ℝ)) flats
  exact ⟨Q, (hQ pairTensor).1, (hQ fourTensor).1, Q.wire⟩

end HilbertTensorPrices.Examples
