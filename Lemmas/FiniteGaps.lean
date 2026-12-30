module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

/-- Each distinct image value occupies a distinct rank among the cuts in `H`. -/
theorem Sentinel.ordered_image_bound {α β : Type*} [LinearOrder α] (X H : Set α) (f : α → β) (k : ℕ) (hH : H.Finite) (hk : H.ncard ≤ k) (hgap : ∀ x ∈ X, ∀ y ∈ X, x < y → f x ≠ f y → (Set.Ioo x y ∩ H).Nonempty) : (f '' X).Finite ∧ (f '' X).ncard ≤ k + 1 := by
  classical
  let cuts (x : α) : Set α := {z ∈ H | z < x}
  have hcuts (x : α) : cuts x ⊆ H := fun _ hz => hz.1
  have hlt {x y : α} (hx : x ∈ X) (hy : y ∈ X) (hxy : x < y)
      (hne : f x ≠ f y) : (cuts x).ncard < (cuts y).ncard := by
    obtain ⟨z, hz, hzH⟩ := hgap x hx y hy hxy hne
    have hsub : cuts x ⊆ cuts y := fun _ hi => ⟨hi.1, hi.2.trans hxy⟩
    apply Set.ncard_lt_ncard _ (hH.subset (hcuts y))
    exact (Set.ssubset_iff_of_subset hsub).2 ⟨z, ⟨hzH, hz.2⟩, fun hi => (not_lt_of_ge hz.1.le) hi.2⟩
  have hrep (b : f '' X) : ∃ x ∈ X, f x = b.val := b.property
  choose rep hrepX hrepF using hrep
  let rank : (f '' X) → Fin (k+1) := fun b =>
    ⟨(cuts (rep b)).ncard, Nat.lt_succ_of_le ((Set.ncard_le_ncard (hcuts (rep b)) hH).trans hk)⟩
  have hinj : Function.Injective rank := by
    intro a b hab
    by_contra hne
    have hf : f (rep a) ≠ f (rep b) := by
      intro heq
      apply hne
      exact Subtype.ext ((hrepF a).symm.trans (heq.trans (hrepF b)))
    have he : (cuts (rep a)).ncard = (cuts (rep b)).ncard := congrArg Fin.val hab
    rcases lt_trichotomy (rep a) (rep b) with hl | heq | hr
    · exact (hlt (hrepX a) (hrepX b) hl hf).ne he
    · exact hf (congrArg f heq)
    · exact (hlt (hrepX b) (hrepX a) hr hf.symm).ne he.symm
  let _ : Finite (f '' X) := Finite.of_injective rank hinj
  exact ⟨Set.toFinite _, by simpa only [Nat.card_coe_set_eq, Nat.card_fin] using
    Nat.card_le_card_of_injective rank hinj⟩
