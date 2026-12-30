module

public import Lemmas.SentinelDefs
public import Lemmas.ZeroCount
public import Lemmas.EventBound
public import Lemmas.SentinelAssembly

@[expose] public section

set_option autoImplicit false
open Set
open scoped BigOperators
noncomputable section

namespace Sentinel

attribute [-instance] CompletePartialOrder.toPartialOrder CompletePartialOrder.toOrderBot

theorem zero_count {m d : ℕ} (P : Fin m → Polynomial ℝ) ( μ t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (hne : ∃ x, ∑ i : Fin m, (P i).eval x * Real.exp (-((x - μ i)^2) / (2 * t i)) ≠ 0) :
    boundedZeros (fun x => ∑ i : Fin m,
      (P i).eval x * Real.exp (-((x - μ i)^2) / (2 * t i))) (r d * (m - 1) + d) := by
  exact gauss_zero_bound P μ t ht hdeg hne

theorem quadratic_event_bound {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ)
    (hn : 1 ≤ n) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) :
    let B := background c μ t
    let E := events B a L R
    E.Finite ∧ E.ncard ≤ 4 * n^2 + 8 * n + 2 := by
  exact event_bound c μ t a L R hn ht ha

theorem sentinelBifurcationV2 {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ)
    (hn : 1 ≤ n) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) :
    let B := background c μ t
    let E := events B a L R
    interiorEvents B a L R = centeredEvents B a L R ∪ offCenterEvents B a L R ∧
    E.Finite ∧ E.ncard ≤ 4 * n^2 + 8 * n + 2 ∧
    (∀ w : ℝ, 0 < w → (flips L R (exposure B a w)).Finite) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → Disjoint (uIcc u v) E →
      flipCount B a L R u = flipCount B a L R v) ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc lo hi ∧
        S.card ≤ 2 * (E ∩ Icc lo hi).ncard + 1 ∧
        S.card ≤ 8 * n^2 + 16 * n + 5 ∧
        (∀ w ∈ Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (uIcc w s) E) ∧
          flipCount B a L R w = flipCount B a L R s) ∧
        (flipCount B a L R '' Icc lo hi) = (flipCount B a L R '' (↑S : Set ℝ))) := sentinel_assembly c μ t a L R hn ht ha hLR

end Sentinel
