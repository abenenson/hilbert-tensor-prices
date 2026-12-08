/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import OAI.LinearAlgebra.SpectralBooks.AngularWidth
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Intrinsic Gaussian mean width of a finite Hilbert configuration -/

noncomputable section

namespace HilbertTensorPrices

open OAI.LinearAlgebra.SpectralBooks

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Span of the displacements from the anchor. -/
def centeredSpan (S : Finset Y) (a : Y) : Submodule ℝ Y :=
  Submodule.span ℝ ((fun y ↦ y - a) '' (S : Set Y))

/-- A finite support spans a finite-dimensional space of displacements. -/
instance (S : Finset Y) (a : Y) : FiniteDimensional ℝ (centeredSpan S a) :=
  FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image _)

/-- Euclidean coordinates of the centered sites in their own finite span. -/
def siteCoordinates (S : Finset Y) (a : Y) (s : S) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (centeredSpan S a))) :=
  (stdOrthonormalBasis ℝ (centeredSpan S a)).repr
    ⟨s.val - a, Submodule.subset_span ⟨s.val, s.property, rfl⟩⟩

open Classical in
/-- Gaussian mean width, normalized by the length of a segment. The Gaussian lives
in the span of the displacements from a site, even in an infinite-dimensional space. -/
def intrinsicMeanWidth (S : Finset Y) (hS : S.Nonempty) : ℝ :=
  meanWidth (S.attach.image (siteCoordinates S hS.choose)) (hS.attach.image _)

open Classical in
/-- Intrinsic width of the distinct sites occupied by a nonempty labeled placement.
See `intrinsicMeanWidth_image_affineIsometry` for its agreement with Gaussian mean width. -/
def placementWidth {I : Type*} [Fintype I] [Nonempty I] (x : I → Y) : ℝ :=
  intrinsicMeanWidth (Finset.univ.image x) (Finset.univ_nonempty.image _)

/-- An affine isometric placement of a finite-dimensional configuration has precisely
its upstream Gaussian mean width. The target can have arbitrary dimension. -/
theorem intrinsicMeanWidth_image_affineIsometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [DecidableEq Y] (i : E →ᵃⁱ[ℝ] Y) (T : Finset E) (hT : T.Nonempty) :
    intrinsicMeanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  classical
  let S := T.image i
  let hS : S.Nonempty := hT.image _
  let a := hS.choose
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (show a ∈ S from hS.choose_spec)
  let V := centeredSpan S a
  let W := i.linearIsometry.toLinearMap.range
  have hVW : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, hs, rfl⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨t - u, (i.map_vsub t u).trans (by rw [hu]; rfl)⟩
  let incl : V →ₗᵢ[ℝ] W := ⟨Submodule.inclusion hVW, fun _ ↦ rfl⟩
  let b := (stdOrthonormalBasis ℝ V).repr
  let j := i.linearIsometry.equivRange.symm.toLinearIsometry.comp
    (incl.comp b.symm.toLinearIsometry)
  have hj (s : S) : i.linearIsometry (j (siteCoordinates S a s)) = s.val - a := by
    let v : V := ⟨s.val - a, Submodule.subset_span ⟨s.val, s.property, rfl⟩⟩
    change ((i.linearIsometry.equivRange
      (i.linearIsometry.equivRange.symm (incl (b.symm (b v))))) : Y) = s.val - a
    rw [b.symm_apply_apply, i.linearIsometry.equivRange.apply_symm_apply]
    rfl
  let U := S.attach.image (siteCoordinates S a)
  have heq : U.image j = T.image (· + -u) := by
    ext z
    constructor
    · rintro hz
      obtain ⟨_, hz', rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp s.property
      refine Finset.mem_image.mpr ⟨t, ht, i.linearIsometry.injective ?_⟩
      simpa only [← sub_eq_add_neg, hj, ← hu, ← hts] using
        (show i.linearIsometry (t - u) = i t - i u from i.map_vsub t u)
    · rintro hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      let s : S := ⟨i t, Finset.mem_image_of_mem _ ht⟩
      refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ s),
        i.linearIsometry.injective ?_⟩
      rw [hj, ← hu, ← sub_eq_add_neg]
      exact (i.map_vsub t u).symm
  calc
    intrinsicMeanWidth S hS = meanWidth (U.image j) ((hS.attach.image _).image _) :=
      (meanWidth_linearIsometry j U (hS.attach.image _)).symm
    _ = meanWidth (T.image (· + -u)) (hT.image _) := by congr 1
    _ = meanWidth T hT := meanWidth_translate T hT _

/-- A two-site placement has intrinsic mean width equal to its length, including a repeated site. -/
theorem placementWidth_pair (u v : Y) : placementWidth ![u, v] = dist u v := by
  classical
  let S : Finset Y := {u, v}
  let V := Submodule.span ℝ (S : Set Y)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let p : V := ⟨u, Submodule.subset_span (by simp [S])⟩
  let q : V := ⟨v, Submodule.subset_span (by simp [S])⟩
  have h := intrinsicMeanWidth_image_affineIsometry V.subtypeₗᵢ.toAffineIsometry
    {p, q} (Finset.insert_nonempty _ _)
  rw [meanWidth_pair] at h
  change intrinsicMeanWidth _ _ = dist u v at h
  simpa [placementWidth, Finset.univ_fin2, p, q] using h

end HilbertTensorPrices
