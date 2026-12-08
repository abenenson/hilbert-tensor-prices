/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices
import OAI.Hierarchy.PaperBounds
import OAI.Hierarchy.PrimeFlats

/-! # The Euclidean prices theorem over every field -/

namespace HilbertTensorPrices

open OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks

/-- Theorem 1.1 of *Euclidean geometry in the asymptotic spectrum of tensors*.
One system prices tensors of all finite arities and placements in the real inner product space. -/
theorem exists_hilbert_prices {K Y : Type*} [Field K]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    ∃ Q : SpectralPlacementPrices K Y, HilbertPriceLaws Q := by
  exact exists_hilbert_prices_of_flats (fun n _ ↦ prime_flats.all_dimensions K n)

end HilbertTensorPrices
