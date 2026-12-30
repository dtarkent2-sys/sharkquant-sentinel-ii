module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.BackgroundExp
public import Lemmas.InteriorSplit
public import Lemmas.FixedSpot
public import Lemmas.OffCenterBound

@[expose] public section

open Set

theorem Sentinel.event_bound {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (hn : 1 ≤ n) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) :
    (Sentinel.events (Sentinel.background c μ t) a L R).Finite ∧
    (Sentinel.events (Sentinel.background c μ t) a L R).ncard ≤ 4 * n ^ 2 + 8 * n + 2 := by
  dsimp only [Sentinel.events]
  have hB : Differentiable ℝ (Sentinel.background c μ t) :=
    (Sentinel.background_expansions c μ t ht).1.differentiable (by simp)
  rw [Sentinel.interior_split (Sentinel.background c μ t) a L R ha hB]
  obtain ⟨⟨hb,hb'⟩,⟨hc,hc'⟩⟩ := Sentinel.fixed_event_bounds (Sentinel.background c μ t) a L R ha
  obtain ⟨ho,ho'⟩ := Sentinel.offcenter_bound c μ t a L R hn ht
  refine ⟨(hc.union ho).union hb, ?_⟩
  have hge : 3 ≤ 4 * n ^ 2 + 8 * n := by
    have hsq : 1 ≤ n ^ 2 := one_le_pow₀ hn
    omega
  have h1 := Set.ncard_union_le (Sentinel.centeredEvents (Sentinel.background c μ t) a L R ∪ Sentinel.offCenterEvents (Sentinel.background c μ t) a L R) (Sentinel.boundaryEvents (Sentinel.background c μ t) a L R)
  have h2 := Set.ncard_union_le (Sentinel.centeredEvents (Sentinel.background c μ t) a L R) (Sentinel.offCenterEvents (Sentinel.background c μ t) a L R)
  omega
