module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ExpJet

@[expose] public section

open scoped BigOperators

theorem Sentinel.expJet_exact {p : ℕ} (lam : Fin p → ℝ) (hlam : Function.Injective lam)
    (c : Fin p → ℝ) (hc : ∃ i, c i ≠ 0) (s : Finset ℝ) (b : ℝ → ℕ)
    (hbpos : ∀ z ∈ s, 0 < b z) (hsum : ∑ z ∈ s, b z = p - 1)
    (hjet : ∀ z ∈ s, ∀ k : ℕ, k < b z →
      iteratedDeriv k (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0) :
    (∀ z ∈ s, iteratedDeriv (b z) (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z ≠ 0) ∧
    (∀ y : ℝ, (∑ i, c i * Real.exp (lam i * y)) = 0 → y ∈ s) := by
  classical
  rcases hc with ⟨i0, hi0⟩
  have hp : 0 < p := i0.pos
  constructor
  · intro z0 hz0 hzero
    let b' : ℝ → ℕ := fun z => if z = z0 then b z + 1 else b z
    have hjet' : ∀ z ∈ s, ∀ k : ℕ, k < b' z →
        iteratedDeriv k (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0 := by
      intro z hz k hk
      by_cases hzz : z = z0
      · subst z
        have hb' : b' z0 = b z0 + 1 := by simp [b']
        rw [hb'] at hk
        by_cases hlt : k < b z0
        · exact hjet z0 hz k hlt
        · have hkeq : k = b z0 := by omega
          subst hkeq
          exact hzero
      · have hb' : b' z = b z := by simp [b', hzz]
        rw [hb'] at hk
        exact hjet z hz k hk
    have hsum' : ∑ z ∈ s, b' z = p := by
      have herase : ∑ z ∈ s.erase z0, b' z = ∑ z ∈ s.erase z0, b z := by
        apply Finset.sum_congr rfl
        intro z hz
        have hzne : z ≠ z0 := (Finset.mem_erase.mp hz).1
        simp [b', hzne]
      have hb'z0 : b' z0 = b z0 + 1 := by simp [b']
      calc ∑ z ∈ s, b' z = ∑ z ∈ s.erase z0, b' z + b' z0 := by
            rw [Finset.sum_erase_add s b' hz0]
        _ = ∑ z ∈ s.erase z0, b z + (b z0 + 1) := by rw [herase, hb'z0]
        _ = (∑ z ∈ s.erase z0, b z + b z0) + 1 := by omega
        _ = ∑ z ∈ s, b z + 1 := by rw [Finset.sum_erase_add s b hz0]
        _ = p := by rw [hsum]; omega
    have hall : ∀ i, c i = 0 :=
      Sentinel.expJet_rolle lam hlam c s b' hjet' (le_of_eq hsum'.symm)
    exact hi0 (hall i0)
  · intro y0 hygy
    by_contra hy0mem
    let b' : ℝ → ℕ := fun z => if z = y0 then 1 else b z
    let s' : Finset ℝ := insert y0 s
    have hjet' : ∀ z ∈ s', ∀ k : ℕ, k < b' z →
        iteratedDeriv k (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0 := by
      intro z hz k hk
      rcases Finset.mem_insert.mp hz with hzy | hzs
      · subst z
        have hb'y : b' y0 = 1 := by simp [b']
        rw [hb'y] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [iteratedDeriv_zero]
        exact hygy
      · have hzy : z ≠ y0 := by
          intro h
          subst z
          exact hy0mem hzs
        have hb'z : b' z = b z := by simp [b', hzy]
        rw [hb'z] at hk
        exact hjet z hzs k hk
    have hsum' : ∑ z ∈ s', b' z = p := by
      have hs' : ∑ z ∈ s, b' z = ∑ z ∈ s, b z := by
        apply Finset.sum_congr rfl
        intro z hz
        have hzy : z ≠ y0 := by
          intro h
          subst z
          exact hy0mem hz
        simp [b', hzy]
      have hb'y : b' y0 = 1 := by simp [b']
      calc ∑ z ∈ s', b' z = b' y0 + ∑ z ∈ s, b' z := by
            dsimp [s']
            rw [Finset.sum_insert hy0mem]
        _ = 1 + ∑ z ∈ s, b z := by rw [hb'y, hs']
        _ = p := by rw [hsum]; omega
    have hall : ∀ i, c i = 0 :=
      Sentinel.expJet_rolle lam hlam c s' b' hjet' (le_of_eq hsum'.symm)
    exact hi0 (hall i0)
