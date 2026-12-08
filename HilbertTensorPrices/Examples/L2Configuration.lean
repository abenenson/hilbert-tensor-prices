/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.Examples.Tensors
import HilbertTensorPrices.OperatorContraction
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Three coordinate vectors in the space of real square-summable sequences -/

namespace HilbertTensorPrices.Examples

open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped lp

/-- Three distinct coordinate unit vectors. -/
noncomputable def unitSites : Fin 3 ↪ ℓ²(ℕ, ℝ) where
  toFun i := lp.single 2 (i : ℕ) 1
  inj' := by
    intro i j h
    by_contra hij
    have hne : (i : ℕ) ≠ j := fun e ↦ hij (Fin.ext e)
    have eq := congrArg (fun v : ℓ²(ℕ, ℝ) ↦ v (i : ℕ)) h
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) 1 i =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 (j : ℕ) 1 i at eq
    rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hne] at eq
    exact one_ne_zero eq

/-- Four legs alternate between two occupied sites. -/
def repeatedLegs : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Including these sites in a triple leaves its last site unused. -/
def firstTwo : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

/-- The placement of the four tensor legs at the coordinate vectors. -/
noncomputable def repeatedPlacement : Fin 4 → ℓ²(ℕ, ℝ) := unitSites ∘ firstTwo ∘ repeatedLegs

/-- Evaluations and geometric laws on one concrete configuration, with one spectral point
for the two tensor arities on the enlarged support. -/
structure L2Showcase (Q : SpectralPlacementPrices ℝ ℓ²(ℕ, ℝ)) : Prop where
  /-- The wire measures the distance of the first two vectors. -/
  wire : Q.price (Raw.diagonal (Fin 2) ℝ (Fin 2)) (unitSites ∘ firstTwo) =
    dist (unitSites (firstTwo 0)) (unitSites (firstTwo 1))
  /-- A ternary common label on the repeated placement costs width times log₂ 3. -/
  ternary : Q.price (Raw.diagonal (Fin 4) ℝ (Fin 3)) repeatedPlacement =
    placementWidth repeatedPlacement * Real.logb 2 3
  /-- One spectral point evaluates both nonzero arrays, including the unused third site. -/
  spectral : ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) ℝ → _ → Prop),
    0 < placementWidth unitSites ∧
    Q.price fourTensor repeatedPlacement = placementWidth unitSites *
      Real.logb 2 (φ.val (ofRaw (fourTensor.group (firstTwo ∘ repeatedLegs))) : ℝ) ∧
    Q.price pairTensor (unitSites ∘ firstTwo) = placementWidth unitSites *
      Real.logb 2 (φ.val (ofRaw (pairTensor.group firstTwo)) : ℝ)
  /-- Coincident legs can be grouped into the two occupied slots. -/
  group : Q.price fourTensor repeatedPlacement = Q.price (fourTensor.group repeatedLegs)
    (unitSites ∘ firstTwo)
  /-- Adding the third slot leaves the grouped evaluation unchanged. -/
  enlarge : Q.price (fourTensor.group repeatedLegs) (unitSites ∘ firstTwo) =
    Q.price (fourTensor.group (firstTwo ∘ repeatedLegs)) unitSites
  /-- Every placement with the same labeled distances has the same price. -/
  congruent (z : Fin 4 → ℓ²(ℕ, ℝ)) :
    (∀ i j, dist (repeatedPlacement i) (repeatedPlacement j) = dist (z i) (z j)) →
      Q.price fourTensor repeatedPlacement = Q.price fourTensor z
  /-- Common translations preserve the price. -/
  translate (v : ℓ²(ℕ, ℝ)) :
    Q.price fourTensor (fun i ↦ repeatedPlacement i + v) = Q.price fourTensor repeatedPlacement
  /-- The midpoint price is bounded by the average of the endpoint prices. -/
  midpoint (z : Fin 4 → ℓ²(ℕ, ℝ)) :
    Q.price fourTensor ((1 / 2 : ℝ) • repeatedPlacement + (1 / 2 : ℝ) • z) ≤
      (1 / 2 : ℝ) * Q.price fourTensor repeatedPlacement + (1 / 2 : ℝ) * Q.price fourTensor z
  /-- Dilating the configuration scales its price. -/
  dilate (r : ℝ) (hr : 0 ≤ r) :
    Q.price fourTensor (r • repeatedPlacement) = r * Q.price fourTensor repeatedPlacement
  /-- The zero array at the same repeated placement has price zero. -/
  zeroTensor : Q.price (Raw.zero (Fin 4) ℝ) repeatedPlacement = 0
  /-- Bounded linear maps act on all four leg positions with their operator-norm bound. -/
  operator (L : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)) :
    Q.price fourTensor (L ∘ repeatedPlacement) ≤ ‖L‖ * Q.price fourTensor repeatedPlacement

/-- Evaluate all examples using the laws of a single Hilbert price system. -/
theorem l2Showcase_of_laws {Q : SpectralPlacementPrices ℝ ℓ²(ℕ, ℝ)} (h : HilbertPriceLaws Q) :
    L2Showcase Q := by
  obtain ⟨φ, positive, evaluate⟩ := h.spectrum unitSites
  have hf : fourTensor.coeff ≠ 0 := fun hz ↦
    one_ne_zero (α := ℝ) (congrFun hz ![false, true, true, false])
  have hp : pairTensor.coeff ≠ 0 := fun hz ↦
    one_ne_zero (α := ℝ) (congrFun hz ![false, true])
  refine ⟨h.wire _, ?_, ⟨φ, positive, evaluate _ _ hf, evaluate _ _ hp⟩,
    h.grouping fourTensor repeatedLegs (unitSites ∘ firstTwo),
    h.enlargement fourTensor repeatedLegs firstTwo unitSites, h.congruent _ _, h.translate _ _, ?_,
    h.dilate _ _, h.zeroTensor _ rfl _, fun L ↦ h.operator_bound fourTensor L repeatedPlacement⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      h.sharedLabel (A := Fin 3) repeatedPlacement
  · intro z
    exact (h.convex fourTensor).2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num)
      (by norm_num) (by norm_num)

end HilbertTensorPrices.Examples
