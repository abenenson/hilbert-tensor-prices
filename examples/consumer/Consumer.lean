import HilbertTensorPrices

/-! # One spectral point on a support for all tensors placed there -/

open HilbertTensorPrices OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks SiteTensor

example {K Y : Type*} [Field K] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (flats : ∀ n : ℕ, 0 < n → HasSpectralFlat K n) :
    ∃ Q : SpectralPlacementPrices K Y, ∀ {J : Type} [Fintype J] [Nontrivial J] (y : J ↪ Y),
      ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop),
        ∀ {I : Type} [Fintype I] (σ : I → J) (T : Raw.{0} I K), T.coeff ≠ 0 →
          Q.price T (y ∘ σ) = placementWidth y * Real.logb 2 (φ.val (ofRaw (T.group σ)) : ℝ) := by
  obtain ⟨Q, laws⟩ := exists_hilbert_prices_of_flats (Y := Y) flats
  refine ⟨Q, fun y ↦ ?_⟩
  obtain ⟨φ, _, evaluate⟩ := laws.spectrum y
  exact ⟨φ, evaluate⟩
