import HilbertTensorPrices.Examples.L2

/-! # Using one unconditional witness for a ternary label and two nondiagonal arrays -/

open HilbertTensorPrices HilbertTensorPrices.Examples OAI.LinearAlgebra.SpectralBooks
open scoped lp

example : ∃ Q : SpectralPlacementPrices ℝ ℓ²(ℕ, ℝ), HilbertPriceLaws Q ∧ L2Showcase Q :=
  exists_l2_showcase
