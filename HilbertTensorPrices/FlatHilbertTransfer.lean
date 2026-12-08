/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import HilbertTensorPrices.FiniteSpanModels
import OAI.Hierarchy.FlatPrices

/-! # Transfer from finite Euclidean flat selection to an invariant price system -/

noncomputable section

namespace HilbertTensorPrices.Hilbert

open OAI OAI.Hierarchy HilbertTensorPrices.Spectral

open LinearAlgebra.SpectralBooks LinearAlgebra.SpectralBooks.SiteTensor

/-- Transfer the finite flat homogenization and simultaneous selection properties to one
compatible price system on an arbitrary real inner product space. -/
theorem invariant_prices_of_finite_flat_selection {K Y : Type*} [Field K]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (flats : ∀ n : ℕ, 0 < n → HasSpectralFlat K n)
    (homogenize : ∀ {n}, HasSpectralFlat K n → Nonempty (HomogeneousFlat K n))
    (models : ∀ (P : ∀ n, SpectralPlacementPrices K (EuclideanSpace ℝ (Fin n))),
      (∀ n {I : Type} [Fintype I] (T : Raw.{0} I K) p v,
        (P n).price T (fun i ↦ p i + v) = (P n).price T p) →
      SpectralPlacementPrices.HasFiniteCongruenceModels (Y := Y) P) :
    ∃ Q : SpectralPlacementPrices K Y, ∀ {I : Type} [Fintype I] (T : Raw.{0} I K),
      (∀ x y : I → Y, (∀ i j, dist (x i) (x j) = dist (y i) (y j)) → Q.price T x = Q.price T y) ∧
      (∀ (p : I → Y) (v : Y), Q.price T (fun i ↦ p i + v) = Q.price T p) ∧
      ConvexOn ℝ Set.univ (Q.price T) ∧
      (∀ (p : I → Y) (t : ℝ), 0 ≤ t → Q.price T (t • p) = t * Q.price T p) := by
  classical
  have H (n : ℕ) : Nonempty (HomogeneousFlat K n) := by
    cases n with
    | zero =>
      obtain ⟨P⟩ := flats 1 zero_lt_one
      apply homogenize
      refine ⟨P.pullback (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0) ?_⟩
      intro x y
      rw [Subsingleton.elim x y]
      simp
    | succ n => exact homogenize (flats _ (Nat.succ_pos _))
  let A (n : ℕ) := Classical.choice (H n)
  let P (n : ℕ) := (A n).prices
  have hlocal : SpectralPlacementPrices.HasFiniteCongruenceModels (Y := Y) P := by
    apply models
    intro n I _ T p v
    exact (A n).translate T p v
  obtain ⟨Q, hQ⟩ := SpectralPlacementPrices.exists_common_price_limit P hlocal
  refine ⟨Q, ?_⟩
  intro I _ T
  have htrans (p : I → Y) (v : Y) : Q.price T (fun i ↦ p i + v) = Q.price T p := by
    apply (hQ T).1
    intro i j
    simp only [dist_eq_norm, add_sub_add_right_eq_sub]
  refine ⟨(hQ T).1, htrans, (hQ T).2.1 (fun n ↦ (A n).convex T), (hQ T).2.2 ?_⟩
  intro n p t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_mul]
    convert (P n).collapsed T (0 : EuclideanSpace ℝ (Fin n)) using 2
  · exact (A n).dilate T p t ht

end HilbertTensorPrices.Hilbert
