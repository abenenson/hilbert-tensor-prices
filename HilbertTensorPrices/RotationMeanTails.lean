/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.HaarFiniteFamily
import HilbertTensorPrices.HaarProbability
import OAI.Probability.InvariantIsing.Haar.HaarGroupTopology
import OAI.Probability.InvariantIsing.Haar.HaarTwoSidedTail

/-! # The mean-centered tail input supplied by the published Haar concentration proof -/

open MeasureTheory OAI.InvariantIsing

namespace HilbertTensorPrices.Spectral.SpectralPlacementPrices

open OAI OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

/-- The upper and lower concentration bounds from the public rotation-group development
supply the single analytic hypothesis used by the finite comparison theorem. -/
theorem published_rotation_mean_tails (N : ℕ) (hN : 3 ≤ N)
    (μ : Measure (Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hμ : IsProbabilityMeasure μ) (hinv : μ.IsMulLeftInvariant) : HasRotationMeanTails N μ := by
  let : IsProbabilityMeasure μ := hμ
  let : μ.IsMulLeftInvariant := hinv
  intro f L hL hf r hr
  exact ⟨haar_lipschitz_upper_tail hN μ f L hL hf hr,
    haar_lipschitz_lower_tail hN μ f L hL hf hr⟩

open SiteTensor

/-- The complete finite conclusion assuming the published mean-centered Haar tail statement
for every invariant probability. The normalization and right invariance of the chosen
probability follow from compact-group Haar theory. -/
theorem exists_common_isometry_of_published_tails {K : Type*} [Field K] {m : ℕ}
    (P : ∀ N, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin N)))
    (tails : ∀ N, 3 ≤ N → ∀ μ : Measure (Matrix.specialOrthogonalGroup (Fin N) ℝ),
      IsProbabilityMeasure μ → μ.IsMulLeftInvariant → HasRotationMeanTails N μ)
    {C : Type*} [Finite C] (I : C → Type) [∀ k, Fintype (I k)]
    (T : ∀ k, Raw.{0} (I k) K) (x y : ∀ k, I k → EuclideanSpace ℝ (Fin m))
    (hc : ∀ k i j, dist (x k i) (x k j) = dist (y k i) (y k j))
    (htrans : ∀ N k z v, (P N).price (T k) (fun i => z i + v) = (P N).price (T k) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      ∀ k, |(P N).price (T k) (J ∘ x k) - (P N).price (T k) (J ∘ y k)| < ε := by
  refine exists_common_isometry_of_haar_mean_tails P (fun N hN => ?_) I T x y hc htrans hε
  obtain ⟨μ, hμ, hl, hr⟩ := exists_biinvariant_probability (Matrix.specialOrthogonalGroup (Fin N) ℝ)
  exact ⟨μ, hμ, hr, tails N hN μ hμ hl⟩

/-- For every finite family of congruent tensor placements, one exact embedding gives
price agreement to the prescribed tolerance for all its members. -/
theorem exists_common_isometry_of_translation_invariance {K : Type*} [Field K] {m : ℕ}
    (P : ∀ N, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin N)))
    {C : Type*} [Finite C] (I : C → Type) [∀ k, Fintype (I k)]
    (T : ∀ k, Raw.{0} (I k) K) (x y : ∀ k, I k → EuclideanSpace ℝ (Fin m))
    (hc : ∀ k i j, dist (x k i) (x k j) = dist (y k i) (y k j))
    (htrans : ∀ N k z v, (P N).price (T k) (fun i => z i + v) = (P N).price (T k) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      ∀ k, |(P N).price (T k) (J ∘ x k) - (P N).price (T k) (J ∘ y k)| < ε :=
  exists_common_isometry_of_published_tails P published_rotation_mean_tails I T x y hc htrans hε

end HilbertTensorPrices.Spectral.SpectralPlacementPrices
