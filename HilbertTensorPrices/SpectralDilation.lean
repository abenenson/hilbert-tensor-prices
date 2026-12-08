/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import HilbertTensorPrices.PlacementDilation

/-! # Dilation limits of spectral placement prices -/

namespace HilbertTensorPrices.Spectral.Dilation

open OAI.LinearAlgebra.SpectralBooks SpectralPlacementPrices Filter Topology SiteTensor

/-- A convex compatible spectral price system on a real normed space has a
compatible, translation-invariant and positively homogeneous dilation limit. -/
theorem exists_homogenized_prices_of_convex {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : SpectralPlacementPrices K E)
    (hconv : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K),
      ConvexOn ℝ Set.univ (P.price T)) :
    ∃ Q : SpectralPlacementPrices K E,
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K),
        (∀ p, Tendsto (fun r : ℝ => P.price T (r • p) / r) atTop (𝓝 (Q.price T p))) ∧
        (∀ p (v : E), Q.price T (fun i => p i + v) = Q.price T p) ∧
        (∀ p (r : ℝ), 0 ≤ r → Q.price T (r • p) = r * Q.price T p) := by
  let u := Ultrafilter.of (atTop : Filter ℝ)
  let scale (r : ℝ) := max 1 r
  let point (r : ℝ) (x : E) := scale r • x
  have hs (r : ℝ) : 0 < scale r := zero_lt_one.trans_le (le_max_left _ _)
  have hdist (x y : E) : Tendsto (fun r => dist (point r x) (point r y) / scale r)
      (u : Filter ℝ) (𝓝 (dist x y)) := by
    apply tendsto_const_nhds.congr
    intro r
    simp only [point, dist_smul₀, Real.norm_of_nonneg (hs r).le,
      mul_div_cancel_left₀ _ (hs r).ne']
  let Q := P.blowup u scale hs point 0 hdist
  refine ⟨Q, ?_⟩
  intro I _ T
  obtain ⟨D, hD, htrans, hhom⟩ := PlacementDilation.exists_placement_dilation_limit (P.price T)
    (fun i => Real.logb 2 (Fintype.card (T.Leg i))) (hconv T) (P.collapsed T) (P.transport T)
  have hprice (p : I → E) : Q.price T p = D p := by
    apply tendsto_nhds_unique (tendsto_blowupFamily_price (fun _ => P) u scale hs point 0 hdist T p)
    apply Tendsto.mono_left _ (Ultrafilter.of_le (atTop : Filter ℝ))
    apply (hD p).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hpoint : point r ∘ p = r • p := by
      funext i
      change max 1 r • p i = r • p i
      rw [max_eq_right hr]
    simp only [hpoint, scale, max_eq_right hr]
  exact ⟨fun p => by rw [hprice]; exact hD p, fun p v => by simpa only [hprice] using htrans p v,
    fun p r hr => by simpa only [hprice] using hhom p r hr⟩

/-- Ordinary dilation limits preserve joint convexity of each tensor price. -/
theorem convexOn_of_dilation_limit {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P Q : SpectralPlacementPrices K E)
    {I : Type} [Fintype I] (T : Raw.{0} I K)
    (hlim : ∀ p, Tendsto (fun r : ℝ => P.price T (r • p) / r) atTop (𝓝 (Q.price T p)))
    (hconv : ConvexOn ℝ Set.univ (P.price T)) : ConvexOn ℝ Set.univ (Q.price T) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  apply le_of_tendsto_of_tendsto (hlim (a • p + b • q))
    (((hlim p).const_mul a).add ((hlim q).const_mul b))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpq := hconv.2 (Set.mem_univ (r • p)) (Set.mem_univ (r • q)) ha hb hab
  rw [smul_add, smul_comm r a, smul_comm r b]
  simpa only [smul_eq_mul, add_div, ← mul_div_assoc] using
    div_le_div_of_nonneg_right hpq hr.le

/-- Pointwise dilation also preserves labeled-distance invariance. -/
theorem labeled_congruence_of_dilation_limit {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P Q : SpectralPlacementPrices K E)
    {I : Type} [Fintype I] (T : Raw.{0} I K)
    (hlim : ∀ p, Tendsto (fun r : ℝ => P.price T (r • p) / r) atTop (𝓝 (Q.price T p)))
    (hinv : ∀ p q : I → E, (∀ i j, dist (p i) (p j) = dist (q i) (q j)) →
      P.price T p = P.price T q)
    (p q : I → E) (hpq : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    Q.price T p = Q.price T q := by
  apply tendsto_nhds_unique (hlim p)
  apply (hlim q).congr
  intro r
  congr 1
  apply hinv
  intro i j
  simp only [Pi.smul_apply, dist_smul₀, hpq i j]

end HilbertTensorPrices.Spectral.Dilation
