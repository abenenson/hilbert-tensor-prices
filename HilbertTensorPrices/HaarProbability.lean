/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Bi-invariant probability on a compact group -/

open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace HilbertTensorPrices

/-- A compact topological group admits a probability invariant under multiplication
from either side. The normalization takes the whole compact group as its reference set. -/
theorem exists_biinvariant_probability (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant := by
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts G)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simpa only [PositiveCompacts.coe_top] using (Measure.haarMeasure_self
      (K₀ := (⊤ : PositiveCompacts G)))⟩
  refine ⟨μ, hμ, inferInstanceAs
    (Measure.haarMeasure (⊤ : PositiveCompacts G)).IsMulLeftInvariant, ⟨fun g => ?_⟩⟩
  let : IsHaarMeasure μ :=
    inferInstanceAs (IsHaarMeasure (Measure.haarMeasure (⊤ : PositiveCompacts G)))
  let : IsProbabilityMeasure μ := hμ
  let : IsProbabilityMeasure (μ.map (· * g)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr hμ
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end HilbertTensorPrices
