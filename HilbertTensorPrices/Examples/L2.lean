/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.AllFields
import HilbertTensorPrices.Examples.L2Configuration

/-! # An unconditional price system on real square-summable sequences -/

namespace HilbertTensorPrices.Examples

open OAI.LinearAlgebra.SpectralBooks
open scoped lp

/-- One system on real ℓ² satisfies all Euclidean price laws and all the example evaluations. -/
theorem exists_l2_showcase :
    ∃ Q : SpectralPlacementPrices ℝ ℓ²(ℕ, ℝ), HilbertPriceLaws Q ∧ L2Showcase Q := by
  obtain ⟨Q, hQ⟩ := exists_hilbert_prices (K := ℝ) (Y := ℓ²(ℕ, ℝ))
  exact ⟨Q, hQ, l2Showcase_of_laws hQ⟩

end HilbertTensorPrices.Examples
