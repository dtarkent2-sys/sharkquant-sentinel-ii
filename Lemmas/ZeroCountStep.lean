module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ZeroCountAux
public import Lemmas.GaussSplitTerms
public import Lemmas.DensityBranch

@[expose] public section

open scoped BigOperators
namespace Sentinel

theorem gauss_zero_bound_step {m d : ℕ}
    (P : Fin m → Polynomial ℝ) (μ t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    (hdeg : ∀ i, (P i).natDegree ≤ d)
    (hne : ∃ x : ℝ, (∑ i : Fin m, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) ≠ 0)
    (IH : ∀ (p : ℕ), p < m → ∀ (Q : Fin p → Polynomial ℝ) (ν s : Fin p → ℝ),
      (∀ i, 0 < s i) → (∀ i, (Q i).natDegree ≤ d) →
      (∃ x : ℝ, (∑ i : Fin p, (Q i).eval x * Real.exp (-((x - ν i) ^ 2) / (2 * s i))) ≠ 0) →
      Sentinel.boundedZeros (fun x : ℝ => ∑ i : Fin p, (Q i).eval x * Real.exp (-((x - ν i) ^ 2) / (2 * s i)))
        (Sentinel.r d * (p - 1) + d)) :
    Sentinel.boundedZeros (fun x : ℝ => ∑ i : Fin m, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      (Sentinel.r d * (m - 1) + d) := by
  classical
  have hm : 0 < m := by
    cases m with
    | zero =>
      exfalso
      obtain ⟨x, hx⟩ := hne
      exact hx (by simp)
    | succ n => omega
  have hne_image : (Finset.univ.image t).Nonempty := by
    refine ⟨t ⟨0, hm⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
  let v : ℝ := Finset.min' (Finset.univ.image t) hne_image
  have hv_mem : v ∈ Finset.univ.image t := Finset.min'_mem _ _
  have hmin : ∀ i, v ≤ t i := by
    intro i
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
  have hv_atom : ∃ i, t i = v := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv_mem
    exact ⟨i, hi⟩
  have hvpos : 0 < v := by
    obtain ⟨i, hi⟩ := hv_atom
    rw [← hi]
    exact ht i
  obtain ⟨Rbr, hRdeg, hRdiv⟩ :=
    Sentinel.gauss_split_terms (d := d) P μ t v hvpos hmin hdeg
  by_cases hH : ∃ y : ℝ, (∑ i : {i : Fin m // t i ≠ v},
      (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) ≠ 0
  · let Br := {i : Fin m // t i ≠ v}
    have hBrpos : 1 ≤ Fintype.card Br := by
      by_contra h
      have hz : Fintype.card Br = 0 := by omega
      have huniv : (Finset.univ : Finset Br) = ∅ := by
        apply Finset.card_eq_zero.mp
        simpa using hz
      obtain ⟨y, hy⟩ := hH
      exact hy (by simp [huniv])
    have hcard_lt : Fintype.card Br < m := by
      obtain ⟨i0, hi0⟩ := hv_atom
      have hinj : Function.Injective (fun i : Br => i.1) := fun a b hab => Subtype.ext hab
      have hnotmem : i0 ∉ Finset.univ.image (fun i : Br => i.1) := by
        intro hmem
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
        exact j.2 (by rw [hj, hi0])
      have hssub : Finset.univ.image (fun i : Br => i.1) ⊂ (Finset.univ : Finset (Fin m)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx; exact Finset.mem_univ x
        · intro heq
          apply hnotmem
          rw [heq]
          exact Finset.mem_univ i0
      have hlt := Finset.card_lt_card hssub
      simpa [Finset.card_image_of_injective _ hinj] using hlt
    let p : ℕ := Fintype.card Br
    let e : Br ≃ Fin p := Fintype.equivFin Br
    let Q : Fin p → Polynomial ℝ := fun j => Rbr (e.symm j)
    let ν : Fin p → ℝ := fun j => μ (e.symm j).1
    let s : Fin p → ℝ := fun j => t (e.symm j).1 - v
    have hs : ∀ j : Fin p, 0 < s j := by
      intro j
      have hne_j : t (e.symm j).1 ≠ v := (e.symm j).2
      have hle : v ≤ t (e.symm j).1 := hmin (e.symm j).1
      have hlt : v < t (e.symm j).1 := lt_of_le_of_ne hle (Ne.symm hne_j)
      dsimp [s]
      exact sub_pos.mpr hlt
    have hQdeg : ∀ j : Fin p, (Q j).natDegree ≤ d := fun j => hRdeg (e.symm j)
    have hne' : ∃ x : ℝ, (∑ j : Fin p, (Q j).eval x * Real.exp (-((x - ν j) ^ 2) / (2 * s j))) ≠ 0 := by
      obtain ⟨y, hy⟩ := hH
      refine ⟨y, ?_⟩
      have hsum_eq : (∑ i : Br, (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v))))
          = (∑ j : Fin p, (Q j).eval y * Real.exp (-((y - ν j) ^ 2) / (2 * s j))) := by
        apply Fintype.sum_equiv e
        intro i
        simp [Q, ν, s]
      rw [← hsum_eq]
      exact hy
    have hb := IH p hcard_lt Q ν s hs hQdeg hne'
    have hfun : (fun x : ℝ => ∑ j : Fin p, (Q j).eval x * Real.exp (-((x - ν j) ^ 2) / (2 * s j)))
        = (fun y : ℝ => ∑ i : Br, (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
      funext y
      symm
      apply Fintype.sum_equiv e
      intro i
      simp [Q, ν, s]
    rw [hfun] at hb
    have hbound : Sentinel.boundedZeros
        (fun y : ℝ => ∑ i : Br, (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v))))
        (Sentinel.r d * (Fintype.card Br - 1) + d) := by
      simpa [p] using hb
    have hres := Sentinel.density_zero_step P μ t v hvpos hmin hdeg Rbr hRdeg hRdiv hBrpos hH hbound hne
    simpa using hres
  · have hH0 : ∀ y : ℝ, (∑ i : {i : Fin m // t i ≠ v},
        (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) = 0 := by
      intro y
      by_contra hy
      exact hH ⟨y, hy⟩
    have hb := gauss_zero_bound_density_zero (d := d) P μ t v hvpos hmin hdeg Rbr hRdiv hH0 hne
    simpa using hb

end Sentinel
