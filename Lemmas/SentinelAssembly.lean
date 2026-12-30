module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.BackgroundExp
public import Lemmas.InteriorSplit
public import Lemmas.EventBound
public import Lemmas.FlipFinite
public import Lemmas.EventFreeConstancy
public import Lemmas.RepresentativeGrid

@[expose] public section

open Set

theorem Sentinel.sentinel_assembly {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (hn : 1 ≤ n)
    (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) :
    let B := Sentinel.background c μ t;
    let E := Sentinel.events B a L R;
    Sentinel.interiorEvents B a L R = Sentinel.centeredEvents B a L R ∪ Sentinel.offCenterEvents B a L R ∧
    E.Finite ∧ E.ncard ≤ 4 * n ^ 2 + 8 * n + 2 ∧
    (∀ w : ℝ, 0 < w → (Sentinel.flips L R (Sentinel.exposure B a w)).Finite) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → Disjoint (Set.uIcc u v) E →
      Sentinel.flipCount B a L R u = Sentinel.flipCount B a L R v) ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Icc lo hi ∧
        S.card ≤ 2 * (E ∩ Set.Icc lo hi).ncard + 1 ∧
        S.card ≤ 8 * n ^ 2 + 16 * n + 5 ∧
        (∀ w ∈ Set.Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (Set.uIcc w s) E) ∧
          Sentinel.flipCount B a L R w = Sentinel.flipCount B a L R s) ∧
        (Sentinel.flipCount B a L R '' Set.Icc lo hi) =
          (Sentinel.flipCount B a L R '' (↑S : Set ℝ))) := by
  dsimp only
  have hB : Differentiable ℝ (Sentinel.background c μ t) :=
    (Sentinel.background_expansions c μ t ht).1.differentiable (by simp)
  have hev := Sentinel.event_bound c μ t a L R hn ht ha
  refine ⟨Sentinel.interior_split _ a L R ha hB, hev.1, hev.2,
    fun w hw => Sentinel.flip_finite c μ t a L R w ht hw,
    fun u v hu hv hdis => Sentinel.event_free_flip_count c μ t a L R ht hLR u v hu hv hdis, ?_⟩
  intro lo hi hlo hle
  obtain ⟨S, hSsub, hSgrid, hSrep, hSimg⟩ := Sentinel.representative_grid (Sentinel.events (Sentinel.background c μ t) a L R) (Sentinel.flipCount (Sentinel.background c μ t) a L R) lo hi hev.1 (by
    intro u hu v hv huv
    exact Sentinel.event_free_flip_count c μ t a L R ht hLR u v (hlo.trans_le hu.1) (hlo.trans_le hv.1) huv)
  refine ⟨S, hSsub, hSgrid, ?_, hSrep, hSimg⟩
  have hinter : (Sentinel.events (Sentinel.background c μ t) a L R ∩ Set.Icc lo hi).ncard ≤
      (Sentinel.events (Sentinel.background c μ t) a L R).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hev.1
  have hmid : 2 * (Sentinel.events (Sentinel.background c μ t) a L R ∩ Set.Icc lo hi).ncard + 1 ≤
      2 * (4 * n ^ 2 + 8 * n + 2) + 1 := by
    omega
  have hnum : 2 * (4 * n ^ 2 + 8 * n + 2) + 1 = 8 * n ^ 2 + 16 * n + 5 := by ring
  exact hSgrid.trans (hmid.trans (le_of_eq hnum))
