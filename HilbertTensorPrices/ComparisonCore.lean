/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.EuclideanComparisons
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace

/-! # Lipschitz continuity of spectral tensor prices -/

namespace HilbertTensorPrices.Spectral.SpectralPlacementPrices

open OAI OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

open SiteTensor

/-- The weighted transport bound makes every tensor price globally Lipschitz
on the space of labeled placements with its supremum metric. -/
theorem lipschitzWith_price_transport {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) {I : Type} [Fintype I] (T : Raw.{0} I K) :
    LipschitzWith (Real.toNNReal (∑ i, |Real.logb 2 (Fintype.card (T.Leg i))|)) (P.price T) := by
  apply LipschitzWith.of_dist_le'
  intro x y
  apply (P.transport T x y).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ dist (x i) (y i) * |Real.logb 2 (Fintype.card (T.Leg i))| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) dist_nonneg
    _ ≤ dist x y * |Real.logb 2 (Fintype.card (T.Leg i))| :=
      mul_le_mul_of_nonneg_right (dist_le_pi_dist _ _ _) (abs_nonneg _)
    _ = _ := mul_comm _ _

end HilbertTensorPrices.Spectral.SpectralPlacementPrices
