/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace

/-! # Binary arrays of two different arities -/

namespace HilbertTensorPrices.Examples

open OAI.LinearAlgebra.SpectralBooks

/-- The two-site binary array supported on unequal indices. -/
def pairTensor : SiteTensor.Raw (Fin 2) ℝ where
  Leg _ := Bool
  finiteLeg _ := inferInstance
  coeff x := if x 0 = x 1 then 0 else 1

/-- A four-leg binary array vanishing when both consecutive pairs agree. -/
def fourTensor : SiteTensor.Raw (Fin 4) ℝ where
  Leg _ := Bool
  finiteLeg _ := inferInstance
  coeff x := if x 0 = x 1 ∧ x 2 = x 3 then 0 else 1

example : pairTensor.coeff ![false, true] = 1 ∧
    fourTensor.coeff ![false, true, true, false] = 1 := by
  constructor <;> rfl

end HilbertTensorPrices.Examples
