/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.Examples.Tensors
import HilbertTensorPrices.IsometryInvariantHilbert
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # All Hilbert price laws on one system for square-summable sequences -/

namespace HilbertTensorPrices.Examples

open OAI.Hierarchy HilbertTensorPrices.Hilbert OAI.LinearAlgebra.SpectralBooks
open scoped lp

/-- A common price system for the four-leg off-diagonal tensor on real square-summable
sequences. The midpoint bound, translation, doubling and congruence laws use one price.
The binary wire in that same system recovers every Hilbert distance. -/
theorem exists_l2_prices_all_laws (flats : ∀ n : ℕ, 0 < n → HasSpectralFlat ℝ n) :
    ∃ Q : SpectralPlacementPrices ℝ ℓ²(ℕ, ℝ),
      ∀ (x y : Fin 4 → ℓ²(ℕ, ℝ)) (v : ℓ²(ℕ, ℝ)) (wire : Fin 2 → ℓ²(ℕ, ℝ)),
        ((∀ i j, dist (x i) (x j) = dist (y i) (y j)) → Q.price fourTensor x =
          Q.price fourTensor y) ∧
        Q.price fourTensor (fun i => x i + v) = Q.price fourTensor x ∧
        Q.price fourTensor ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
          (1 / 2 : ℝ) * Q.price fourTensor x + (1 / 2 : ℝ) * Q.price fourTensor y ∧
        Q.price fourTensor ((2 : ℝ) • x) = 2 * Q.price fourTensor x ∧
        Q.price (SiteTensor.Raw.diagonal (Fin 2) ℝ (Fin 2)) wire = dist (wire 0) (wire 1) := by
  obtain ⟨Q, hQ⟩ := exists_isometry_invariant_hilbert_prices (Y := ℓ²(ℕ, ℝ)) flats
  obtain ⟨congruent, translate, convex, dilate⟩ := hQ fourTensor
  refine ⟨Q, fun x y v wire => ⟨congruent x y, translate x v, ?_, dilate x 2 (by norm_num),
    Q.wire wire⟩⟩
  exact convex.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)

end HilbertTensorPrices.Examples
