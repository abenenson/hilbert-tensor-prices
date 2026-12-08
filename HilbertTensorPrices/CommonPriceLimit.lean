/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function

/-! # Simultaneous spectral price limits for finite congruence comparisons -/

noncomputable section

namespace HilbertTensorPrices.Spectral

open OAI OAI.LinearAlgebra.SpectralBooks

open Filter Set SiteTensor Topology

/-- A request compares the same tensor in two labeled configurations.
Different requests may have unrelated finite label types. -/
structure CongruenceRequest (K Y : Type*) [PseudoMetricSpace Y] where
  /-- The finite set of tensor indices. -/
  labels : Type
  /-- A finite enumeration of the indices. -/
  finiteLabels : Fintype labels
  /-- The tensor evaluated in both placements. -/
  tensor : Raw.{0} labels K
  /-- The first placement. -/
  left : labels → Y
  /-- The second placement. -/
  right : labels → Y
  /-- Every labeled pair has the same distance in both placements. -/
  sameDistances : ∀ i j, dist (left i) (left j) = dist (right i) (right j)

attribute [instance] CongruenceRequest.finiteLabels

namespace SpectralPlacementPrices

open OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

variable {K Y : Type*} [Field K] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Each finite set of sites is placed isometrically by the same linear map
that solves finitely many price comparisons to the specified accuracy. -/
def HasFiniteCongruenceModels (P : ∀ n, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  ∀ (S : Finset Y) (C : Finset (CongruenceRequest K Y)) (ε : ℝ), 0 < ε →
    ∃ n, ∃ B : Y →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x ∈ S, ∀ y ∈ S, dist (B x) (B y) = dist x y) ∧
      ∀ R ∈ C, |(P n).price R.tensor (B ∘ R.left) - (P n).price R.tensor (B ∘ R.right)| < ε

/-- A single compatible spectral price system respects all labeled
congruences. For each tensor its price inherits convexity and positive
homogeneity whenever all the finite-dimensional input prices satisfy them. -/
theorem exists_common_price_limit (P : ∀ n, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin n)))
    (hloc : HasFiniteCongruenceModels (Y := Y) P) :
    ∃ Q : SpectralPlacementPrices K Y, ∀ {I : Type} [Fintype I] (T : Raw.{0} I K),
      (∀ x y : I → Y, (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → Q.price T x = Q.price T y) ∧
      ((∀ n, ConvexOn ℝ Set.univ ((P n).price T)) → ConvexOn ℝ Set.univ (Q.price T)) ∧
      ((∀ n (p : I → EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        (P n).price T (t • p) = t * (P n).price T p) →
        ∀ (p : I → Y) (t : ℝ), 0 ≤ t → Q.price T (t • p) = t * Q.price T p) := by
  classical
  let L := Finset Y × Finset (CongruenceRequest K Y) × ℕ
  let ε (l : L) : ℝ := 1 / ((l.2.2 : ℝ) + 1)
  choose n B hdist herr using fun l : L ↦ hloc l.1 l.2.1 (ε l) (by dsimp [ε]; positivity)
  let U := Ultrafilter.of (atTop : Filter L)
  have tail (l : L) : ∀ᶠ j in (U : Filter L), l ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop l)
  have hmetric (x y : Y) : Tendsto (fun j ↦ dist (B j x) (B j y) / 1) (U : Filter L)
      (𝓝 (dist x y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tail (({x,y} : Finset Y), ∅, 0)] with j hj
    rw [div_one, hdist j x (hj.1 (by simp)) y (hj.1 (by simp))]
  let Q := blowupFamily (fun j ↦ P (n j)) U (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun j ↦ (B j : Y → _)) 0 hmetric
  have lim {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Y) :
      Tendsto (fun j ↦ (P (n j)).price T (B j ∘ p)) (U : Filter L) (𝓝 (Q.price T p)) := by
    simpa only [div_one] using tendsto_blowupFamily_price (fun j ↦ P (n j)) U (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun j ↦ (B j : Y → _)) 0 hmetric T p
  refine ⟨Q, ?_⟩
  intro I _ T
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    let R : CongruenceRequest K Y := ⟨I, inferInstance, T, x, y, hxy⟩
    have ht : Tendsto (fun j ↦ (P (n j)).price T (B j ∘ x) - (P (n j)).price T (B j ∘ y))
        (U : Filter L) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      filter_upwards [tail ((∅ : Finset Y), {R}, k)] with j hj
      rw [Real.dist_eq, sub_zero]
      apply (herr j R (hj.2.1 (by simp))).trans_le
      apply le_trans _ hk.le
      dsimp [ε]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hj.2.2 1)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((lim T x).sub (lim T y)) ht)
  · intro hcv
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    apply le_of_tendsto_of_tendsto' (lim T (a • x + b • y))
      (((lim T x).const_mul a).add ((lim T y).const_mul b))
    intro j
    have hm : (B j) ∘ (a • x + b • y) = a • (B j ∘ x) + b • (B j ∘ y) := by
      ext i
      simp [Function.comp_apply]
    rw [hm]
    exact (hcv (n j)).2 (mem_univ _) (mem_univ _) ha hb hab
  · intro hh p t ht
    apply tendsto_nhds_unique (lim T (t • p))
    apply ((lim T p).const_mul t).congr
    intro j
    have hm : (B j) ∘ (t • p) = t • (B j ∘ p) := by
      ext i
      simp [Function.comp_apply]
    rw [hm, hh _ _ _ ht]

end SpectralPlacementPrices
end HilbertTensorPrices.Spectral
