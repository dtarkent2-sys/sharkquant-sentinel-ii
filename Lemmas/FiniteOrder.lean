module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

theorem Sentinel.finite_of_finset_bound {α : Type*} (S : Set α) (k : ℕ) (h : ∀ T : Finset α, (↑T : Set α) ⊆ S → T.card ≤ k) : S.Finite ∧ S.ncard ≤ k := by
  rcases Set.infinite_or_finite S with hi | hf
  · obtain ⟨T, hT, hcard⟩ := hi.exists_subset_card_eq (k+1)
    have := h T hT
    omega
  · refine ⟨hf, ?_⟩
    have hh := h hf.toFinset (by simp)
    have eq : (↑hf.toFinset : Set α) = S := hf.coe_toFinset
    rw [← eq, Set.ncard_coe_finset]
    exact hh
