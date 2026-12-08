/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.ComparisonCore
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable


/-! # A common exact isometric embedding from the mean-centered Haar concentration estimate -/

open MeasureTheory HilbertTensorPrices
open Filter
open scoped Topology

namespace HilbertTensorPrices.Spectral.SpectralPlacementPrices

open OAI OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

open SiteTensor

/-- The two published one-sided Haar tail estimates, expressed in matrix coordinates. -/
def HasRotationMeanTails (N : ℕ) (μ : Measure (Matrix.specialOrthogonalGroup (Fin N) ℝ)) : Prop :=
  ∀ (f : Matrix.specialOrthogonalGroup (Fin N) ℝ → ℝ) (L : ℝ), 0 < L →
    (∀ U V, |f U - f V| ≤ L * Real.sqrt (∑ i, ∑ j, (U.val i j - V.val i j) ^ 2)) →
    ∀ r : ℝ, 0 < r →
      μ.real {U | r ≤ f U - ∫ V, f V ∂μ} ≤ Real.exp (-((N : ℝ) - 2) * r ^ 2 / (8 * L ^ 2)) ∧
      μ.real {U | r ≤ (∫ V, f V ∂μ) - f U} ≤ Real.exp (-((N : ℝ) - 2) * r ^ 2 / (8 * L ^ 2))

private noncomputable def weight {K I : Type*} (T : Raw I K) (i : I) : ℝ :=
  |Real.logb 2 (Fintype.card (T.Leg i))|

private noncomputable def modulus {K I E : Type*} [Fintype I] [Norm E]
    (T : Raw I K) (x y : I → E) : ℝ :=
  1 + ((∑ i, ‖x i‖ * weight T i) + ∑ i, ‖y i‖ * weight T i)

private theorem modulus_pos {K I E : Type*} [Fintype I] [SeminormedAddCommGroup E]
    (T : Raw I K) (x y : I → E) : 0 < modulus T x y := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))

private theorem integrable_rotated_price {N : ℕ} {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompactSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.specialOrthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin N)))
    (j : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) {I : Type} [Fintype I]
    (T : Raw.{0} I K) (x : I → E) :
    Integrable (fun U => P.price T (fun i => rotationAction U (j (x i)))) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply (lipschitzWith_price_transport P T).continuous.comp
  apply continuous_pi
  intro i
  simp_rw [← rowOperator_matrixEntries_rotation]
  apply (continuous_rowOperator_apply _).comp
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun ij => (continuous_apply ij.2).comp
    ((continuous_apply ij.1).comp continuous_subtype_val)

/-- From finite-dimensional prices invariant under translation and the two mean-centered Haar
tail bounds in every sufficiently large dimension, one exact linear isometry simultaneously
compares all members of a finite family. Individual tensors may have different label types. -/
theorem exists_common_isometry_of_haar_mean_tails {K : Type*} [Field K] {m : ℕ}
    [∀ N, CompactSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ)]
    [∀ N, MeasurableMul (Matrix.specialOrthogonalGroup (Fin N) ℝ)]
    (P : ∀ N, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin N)))
    (haar : ∀ N, 3 ≤ N → ∃ μ : Measure (Matrix.specialOrthogonalGroup (Fin N) ℝ),
      IsProbabilityMeasure μ ∧ μ.IsMulRightInvariant ∧ HasRotationMeanTails N μ)
    {C : Type*} [Finite C] (I : C → Type) [∀ k, Fintype (I k)]
    (T : ∀ k, Raw.{0} (I k) K) (x y : ∀ k, I k → EuclideanSpace ℝ (Fin m))
    (hc : ∀ k i j, dist (x k i) (x k j) = dist (y k i) (y k j))
    (htrans : ∀ N k z v, (P N).price (T k) (fun i => z i + v) = (P N).price (T k) z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      ∀ k, |(P N).price (T k) (J ∘ x k) - (P N).price (T k) (J ∘ y k)| < ε := by
  let := Fintype.ofFinite C
  let L k := modulus (T k) (x k) (y k)
  have hL k : 0 < L k := modulus_pos _ _ _
  obtain ⟨N, hN, hlarge, hb⟩ := ((eventually_ge_atTop (2 * m)).and
    ((eventually_ge_atTop 3).and (eventually_haar_tail_budget L hL hε))).exists
  obtain ⟨μ, hμ, hinv, tails⟩ := haar N hlarge
  let : IsProbabilityMeasure μ := hμ
  let : μ.IsMulRightInvariant := hinv
  let p := Fin (N - 2 * m)
  have hcard : Fintype.card ((Fin m ⊕ Fin m) ⊕ p) = N := by
    simp only [p, Fintype.card_sum, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq hcard
  let J := indexedOrbitEmbedding e
  let j := indexedInclusion e
  let d (k : C) (U : Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    (P N).price (T k) (J U ∘ x k) - (P N).price (T k) (J U ∘ y k)
  have hj (U : Matrix.specialOrthogonalGroup (Fin N) ℝ) {A : Type} (z : A → _) :
      J U ∘ z = fun i => rotationAction U (j (z i)) :=
    funext fun _ => indexedOrbitEmbedding_apply e _ _
  have hint (k : C) (z : I k → _) : Integrable (fun U => (P N).price (T k) (J U ∘ z)) μ := by
    simp_rw [hj]
    exact integrable_rotated_price μ (P N) j (T k) z
  have lip (k : C) (U V : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
      |d k U - d k V| ≤ L k * Real.sqrt (∑ i, ∑ t, (U.val i t - V.val i t)^2) := by
    have ht (a b : I k → EuclideanSpace ℝ (Fin N)) :
        dist ((P N).price (T k) a) ((P N).price (T k) b) ≤
          ∑ i, dist (a i) (b i) * weight (T k) i :=
      ((P N).transport (T k) a b).trans (Finset.sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_left (le_abs_self _) dist_nonneg)
    have h := abs_orbit_gap_sub_le j _ _ (fun i => abs_nonneg _) ht (x k) (y k) U V
    simp only [d, hj]
    apply h.trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
  refine ⟨N, exists_common_isometry_of_orbit_tails μ J (indexedOrbitEmbedding_lift e)
    I (fun k => (P N).price (T k)) (htrans N) x y hc (fun k => hint k (x k))
    (fun k => hint k (y k)) d (fun _ _ => rfl) ε _ ?_ ?_ hb⟩
  · exact fun k => (tails _ _ (hL k) (lip k) ε hε).1
  · exact fun k => (tails _ _ (hL k) (lip k) ε hε).2

end HilbertTensorPrices.Spectral.SpectralPlacementPrices
