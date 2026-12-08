/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping

/-! # Scaling the common-label price on a placement with repeated sites -/

namespace HilbertTensorPrices

open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {K Y : Type*} [Field K] [MetricSpace Y] (Q : SpectralPlacementPrices K Y)
variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]

omit [Fintype I] in
private theorem diagonal_ne_zero [Finite I] : (Raw.diagonal I K A).coeff ≠ 0 := by
  classical
  let := Fintype.ofFinite I
  let a : A := Classical.arbitrary A
  intro hz
  have h := congrFun hz (fun _ ↦ a)
  change (Raw.diagonal I K A).coeff (fun _ ↦ a) = (0 : K) at h
  simp [Raw.diagonal_coeff_at (Classical.arbitrary I)] at h

/-- Increasing the common-label dimension multiplies the binary price by its base-two
logarithm. The placement can have repeated sites or consist of a single point. -/
theorem price_sharedLabel_eq_binary (x : I → Y) :
    Q.price (Raw.diagonal I K A) x =
      Q.price (Raw.diagonal I K (Fin 2)) x * Real.logb 2 (Fintype.card A) := by
  classical
  let S := Finset.univ.image x
  let y : Fin S.card ↪ Y := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let σ (i : I) := S.equivFin ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hx : x = y ∘ σ := funext fun i ↦ by simp [y, σ]
  cases subsingleton_or_nontrivial (Fin S.card) with
  | inl hs =>
    have hconst : x = fun _ ↦ x (Classical.arbitrary I) := by
      funext i
      exact (congrFun hx i).trans ((congrArg y (Subsingleton.elim _ _)).trans
        (congrFun hx (Classical.arbitrary I)).symm)
    rw [hconst, Q.collapsed, Q.collapsed, zero_mul]
  | inr hn =>
    obtain ⟨φ, _, hφ⟩ := Q.normalized_group y
    rw [hx, hφ σ _ diagonal_ne_zero, hφ σ _ diagonal_ne_zero]
    exact rawLogPrice_group_diagonal φ σ _

end HilbertTensorPrices
