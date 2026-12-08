/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dilation limits of convex placement prices

A collapse law and a uniform weighted transport bound control convex prices on finite
placements in a real normed space. The resulting limits at large positive scales are
translation invariant and positively homogeneous.

## Main result

* `PlacementDilation.exists_placement_dilation_limit` gives a recession price
  for every finite placement and proves both invariance laws.
-/

namespace HilbertTensorPrices.PlacementDilation

open Filter
open scoped Topology

private def dilationScale (r : ℝ) := max 1 r

private theorem dilationScale_pos (r : ℝ) : 0 < dilationScale r :=
  zero_lt_one.trans_le (le_max_left _ _)

private theorem eventually_dilationScale_eq : dilationScale =ᶠ[atTop] id :=
  (eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ max_eq_right hr

/-- A convex dilation profile vanishing at zero has a finite slope at infinity
when its positive secants are uniformly bounded above. -/
private theorem exists_dilationSlope {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    {B : ℝ} (hB : ∀ r > 0, f r / r ≤ B) :
    ∃ d : ℝ, Tendsto (fun r : ℝ ↦ f r / r) atTop (𝓝 d) := by
  have hmono : Monotone (fun r : ℝ ↦ f (dilationScale r) / dilationScale r) := by
    intro a b hab
    have h := hconv.monotoneOn_slope_gt (Set.mem_univ 0)
      (show dilationScale a ∈ {r ∈ Set.univ | 0 < r} from
        ⟨Set.mem_univ _, dilationScale_pos _⟩)
      (show dilationScale b ∈ {r ∈ Set.univ | 0 < r} from
        ⟨Set.mem_univ _, dilationScale_pos _⟩)
      (max_le_max le_rfl hab)
    simpa only [slope_def_field, hzero, sub_zero] using h
  have hbounded : BddAbove (Set.range fun r : ℝ ↦ f (dilationScale r) / dilationScale r) := by
    exact ⟨B, fun _ ⟨r, hr⟩ ↦ hr ▸ hB (dilationScale r) (dilationScale_pos r)⟩
  refine ⟨_, (tendsto_atTop_ciSup hmono hbounded).congr' ?_⟩
  filter_upwards [eventually_dilationScale_eq] with r hr
  rw [hr, id_eq]

/-- The slope at infinity scales with the dilation direction. -/
private theorem dilationSlope_rescale {f : ℝ → ℝ} {d t : ℝ}
    (hf : Tendsto (fun r : ℝ ↦ f r / r) atTop (𝓝 d)) (ht : 0 < t) :
    Tendsto (fun r : ℝ ↦ f (r * t) / r) atTop (𝓝 (t * d)) := by
  apply ((hf.comp (tendsto_id.atTop_mul_const ht)).const_mul t).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  dsimp
  field_simp

/-- A convex function bounded above along a line is constant there. The bound may depend on
the line. -/
private theorem eq_add_of_convexOn_bounded_lines {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) (v : E)
    (hB : ∀ x : E, ∃ B, ∀ r : ℝ, f (x + r • v) ≤ B) (x : E) :
    f (x + v) = f x := by
  have le_on_line (x w : E) (B : ℝ) (hline : ∀ r : ℝ, f (x + r • w) ≤ B) :
      f (x + w) ≤ f x := by
    let g : ℝ → ℝ := fun r ↦ f (x + r • w)
    have hg : ConvexOn ℝ Set.univ g := by
      simpa [g, Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using
        hconv.comp_affineMap (AffineMap.lineMap x (x + w))
    have hle : g 1 ≤ g 0 := by
      by_contra! h
      let d := g 1 - g 0
      have hd : 0 < d := sub_pos.mpr h
      let r := max 1 ((B - g 0 + 1) / d)
      have hr : 1 ≤ r := le_max_left _ _
      have hr' : 0 < r := zero_lt_one.trans_le hr
      have hsec : d ≤ (g r - g 0) / r := by
        simpa only [d, slope_def_field, sub_zero, div_one] using
          hg.monotoneOn_slope_gt (Set.mem_univ 0) ⟨Set.mem_univ _, zero_lt_one⟩
            ⟨Set.mem_univ _, hr'⟩ hr
      have hlarge : B - g 0 + 1 ≤ r * d :=
        (div_le_iff₀ hd).mp (le_max_right _ _)
      have hsmall : d * r ≤ g r - g 0 := (le_div_iff₀ hr').mp hsec
      have hbound : g r ≤ B := hline r
      linarith [show r * d = d * r from mul_comm r d]
    simpa [g] using hle
  obtain ⟨B, hbound⟩ := hB x
  obtain ⟨B', hbound'⟩ := hB (x + v)
  apply le_antisymm (le_on_line x v B hbound)
  have hneg := le_on_line (x + v) (-v) B' (fun r ↦ by
    simpa [neg_smul, smul_neg] using hbound' (-r))
  simpa using hneg

section Placement

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex finite-placement prices with collapse and weighted transport laws have
a translation-invariant, positively homogeneous recession price. -/
theorem exists_placement_dilation_limit (price : (I → E) → ℝ) (w : I → ℝ)
    (hconv : ConvexOn ℝ Set.univ price)
    (hcollapsed : ∀ v : E, price (fun _ ↦ v) = 0)
    (htransport : ∀ p q : I → E, dist (price p) (price q) ≤
      ∑ i, dist (p i) (q i) * w i) :
    ∃ D : (I → E) → ℝ,
      (∀ p, Tendsto (fun r : ℝ ↦ price (r • p) / r) atTop (𝓝 (D p))) ∧
      (∀ p (v : E), D (fun i ↦ p i + v) = D p) ∧
      (∀ p (r : ℝ), 0 ≤ r → D (r • p) = r * D p) := by
  classical
  have hzero : price (0 : I → E) = 0 := hcollapsed 0
  have htranslate (p : I → E) (v : E) :
      price (fun i ↦ p i + v) = price p := by
    apply eq_add_of_convexOn_bounded_lines hconv (fun _ ↦ v) _ p
    intro q
    refine ⟨∑ i, ‖q i‖ * w i, fun r ↦ (le_abs_self _).trans ?_⟩
    have hd (i : I) : dist ((q + r • (fun _ : I ↦ v) : I → E) i) (r • v) = ‖q i‖ := by
      change dist (q i + r • v) (r • v) = ‖q i‖
      simpa only [zero_add, dist_zero_right] using (dist_add_right (q i) (0 : E) (r • v))
    calc
      |price (q + r • (fun _ ↦ v))| ≤
          ∑ i, dist ((q + r • (fun _ : I ↦ v) : I → E) i) (r • v) * w i := by
        simpa only [Real.dist_eq, hcollapsed, sub_zero, Real.norm_eq_abs] using
          (htransport (q + r • (fun _ ↦ v)) (fun _ ↦ r • v))
      _ = _ := Finset.sum_congr rfl fun i _ ↦ congrArg (· * w i) (hd i)
  have hexists (p : I → E) :
      ∃ d : ℝ, Tendsto (fun r : ℝ ↦ price (r • p) / r) atTop (𝓝 d) := by
    have hline : ConvexOn ℝ Set.univ (fun r : ℝ ↦ price (r • p)) := by
      simpa [Function.comp_def] using
        hconv.comp_linearMap ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight p)
    refine exists_dilationSlope hline (by simp only [zero_smul, hzero])
      (B := ∑ i, ‖p i‖ * w i) ?_
    intro r hr
    have hcost (q : I → E) : price q ≤ ∑ i, ‖q i‖ * w i :=
      (le_abs_self _).trans (by simpa only [Real.dist_eq, hcollapsed, sub_zero,
        dist_zero_right, Real.norm_eq_abs] using htransport q (fun _ ↦ 0))
    have hmul : (∑ i, ‖(r • p) i‖ * w i) = (∑ i, ‖p i‖ * w i) * r := by
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, mul_assoc, ← Finset.mul_sum]
      rw [mul_comm]
    exact (div_le_iff₀ hr).mpr ((hcost (r • p)).trans_eq hmul)
  choose D hD using hexists
  refine ⟨D, hD, ?_, ?_⟩
  · intro p v
    apply tendsto_nhds_unique (hD (fun i ↦ p i + v))
    apply (hD p).congr
    intro r
    have hp : r • (fun i ↦ p i + v) = (fun i ↦ (r • p) i + r • v) := by
      funext i
      exact smul_add r (p i) v
    rw [hp, htranslate]
  · intro p r hr
    obtain hr | rfl := hr.lt_or_eq
    · apply tendsto_nhds_unique (hD (r • p))
      simpa only [mul_smul] using dilationSlope_rescale (hD p) hr
    · simp only [zero_smul, zero_mul]
      apply tendsto_nhds_unique (hD 0)
      simpa only [smul_zero, hzero, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))

end Placement

end HilbertTensorPrices.PlacementDilation
