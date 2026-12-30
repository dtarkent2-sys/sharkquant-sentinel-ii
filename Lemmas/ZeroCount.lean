module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ZeroCountStep

@[expose] public section

open scoped BigOperators

theorem Sentinel.gauss_zero_bound {m d : ℕ} (P : Fin m → Polynomial ℝ) (μ t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (hdeg : ∀ i, (P i).natDegree ≤ d) (hne : ∃ x, ∑ i : Fin m, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)) ≠ 0) : Sentinel.boundedZeros (fun x : ℝ => ∑ i : Fin m, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) (Sentinel.r d * (m - 1) + d) := by
  classical
  have key : ∀ (n : ℕ) (Q : Fin n → Polynomial ℝ) (ν s : Fin n → ℝ), (∀ i, 0 < s i) → (∀ i, (Q i).natDegree ≤ d) → (∃ x : ℝ, (∑ i : Fin n, (Q i).eval x * Real.exp (-((x - ν i) ^ 2) / (2 * s i))) ≠ 0) → Sentinel.boundedZeros (fun x : ℝ => ∑ i : Fin n, (Q i).eval x * Real.exp (-((x - ν i) ^ 2) / (2 * s i))) (Sentinel.r d * (n - 1) + d) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro Q ν s hs hd hn
      exact Sentinel.gauss_zero_bound_step Q ν s hs hd hn ih
  exact key m P μ t ht hdeg hne
