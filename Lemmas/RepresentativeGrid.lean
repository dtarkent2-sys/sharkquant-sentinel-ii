module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section
open Set

theorem Sentinel.representative_grid {β : Type*} (E : Set ℝ) (k : ℝ → β) (lo hi : ℝ) (hE : E.Finite) (hk : ∀ u ∈ Set.Icc lo hi, ∀ v ∈ Set.Icc lo hi, Disjoint (Set.uIcc u v) E → k u = k v) : ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Icc lo hi ∧ S.card ≤ 2 * (E ∩ Set.Icc lo hi).ncard + 1 ∧ (∀ w ∈ Set.Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (Set.uIcc w s) E) ∧ k w = k s) ∧ (k '' Set.Icc lo hi) = (k '' (↑S : Set ℝ)) := by
  classical
  let I := Icc lo hi
  let D := I \ E
  let T := (hE.inter_of_left I).toFinset
  have hT (x : ℝ) : x ∈ T ↔ x ∈ E ∩ I := Set.Finite.mem_toFinset _
  let pred (x : ℝ) := T.filter fun z => z < x
  let rank (x : D) : Fin (T.card+1) := ⟨(pred x.val).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  let A : Finset (Fin (T.card+1)) := Finset.univ.filter fun j => ∃ x : D, rank x = j
  have hreal (j : {j // j ∈ A}) : ∃ x : D, rank x = j.val := (Finset.mem_filter.mp j.property).2
  choose rep hrep using hreal
  let F : Finset ℝ := A.attach.image (fun j => (rep j).val)
  have hsubF (x : ℝ) (hx : x ∈ F) : x ∈ I := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (rep j).property.1
  have hdir (x y : D) (hxy : x.val ≤ y.val) (hxy' : rank x = rank y) : Disjoint (Icc x.val y.val) E := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzE
    have hzI : z ∈ I := ⟨x.property.1.1.trans hz.1, hz.2.trans y.property.1.2⟩
    have hzT := (hT z).2 ⟨hzE, hzI⟩
    have hzlt : z < y.val := lt_of_le_of_ne hz.2 (fun he => y.property.2 (he ▸ hzE))
    have hsub : pred x.val ⊆ pred y.val := by
      intro q hq
      obtain ⟨hqT, hql⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqT, hql.trans_le hxy⟩
    have hpeq : pred x.val = pred y.val := Finset.eq_of_subset_of_card_le hsub (congrArg Fin.val hxy').symm.le
    have hzy : z ∈ pred y.val := Finset.mem_filter.mpr ⟨hzT, hzlt⟩
    rw [← hpeq] at hzy
    exact (not_lt_of_ge hz.1) (Finset.mem_filter.mp hzy).2
  have hseg (x y : D) (h : rank x = rank y) : Disjoint (uIcc x.val y.val) E := by
    rcases le_total x.val y.val with hl | hr
    · rw [uIcc_of_le hl]
      exact hdir x y hl h
    · rw [uIcc_comm, uIcc_of_le hr]
      exact hdir y x hr h.symm
  let S := T ∪ F
  have hS : (↑S : Set ℝ) ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ((hT x).1 hx).2
    · exact hsubF x hx
  have hF : F.card ≤ T.card + 1 := by
    calc
      F.card ≤ A.attach.card := Finset.card_image_le
      _ = A.card := Finset.card_attach
      _ ≤ T.card + 1 := by simpa using Finset.card_le_univ A
  have hTc : T.card = (E ∩ I).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    exact (hE.inter_of_left I).coe_toFinset
  have hrepr : ∀ w ∈ I, ∃ s ∈ S, (s = w ∨ Disjoint (uIcc w s) E) ∧ k w = k s := by
    intro w hw
    by_cases he : w ∈ E
    · exact ⟨w, Finset.mem_union_left _ ((hT w).2 ⟨he, hw⟩), Or.inl rfl, rfl⟩
    let x : D := ⟨w, hw, he⟩
    have hj : rank x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
    let j : {j // j ∈ A} := ⟨rank x, hj⟩
    have hs : (rep j).val ∈ F := Finset.mem_image.mpr ⟨j, Finset.mem_attach A j, rfl⟩
    have hd := hseg x (rep j) (hrep j).symm
    exact ⟨(rep j).val, Finset.mem_union_right _ hs, Or.inr hd, hk w hw _ (hsubF _ hs) hd⟩
  refine ⟨S, hS, ?_, hrepr, ?_⟩
  · have h := Finset.card_union_le T F
    change (T ∪ F).card ≤ 2 * (E ∩ I).ncard + 1
    omega
  · refine Set.Subset.antisymm ?_ (Set.image_mono hS)
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨s, hs, _, hs'⟩ := hrepr w hw
    exact ⟨s, hs, hs'.symm⟩
