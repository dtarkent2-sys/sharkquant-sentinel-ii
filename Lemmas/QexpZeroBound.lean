module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ZeroCount

@[expose] public section

open scoped BigOperators

namespace Sentinel

theorem qexp_zero_bound {m d : ℕ} (α β : Fin m → ℝ) (P : Fin m → Polynomial ℝ)
    (hα : ∀ i, α i < 0) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (hne : (fun x : ℝ => ∑ i : Fin m, Sentinel.qexp (α i) (β i) (P i) x) ≠ 0) :
    Sentinel.boundedZeros (fun x : ℝ => ∑ i : Fin m, Sentinel.qexp (α i) (β i) (P i) x)
      (Sentinel.r d * (m - 1) + d) := by
  classical
  let t : Fin m → ℝ := fun i => -1 / (2 * α i)
  let μ : Fin m → ℝ := fun i => t i * β i
  have ht : ∀ i, 0 < t i := by
    intro i
    have h := hα i
    have h2 : 0 < -(2 * α i) := by linarith
    have heq : t i = 1 / (-(2 * α i)) := by
      simp only [t]
      field_simp
    rw [heq]
    exact div_pos one_pos h2
  let Q : Fin m → Polynomial ℝ :=
      fun i => Polynomial.C (Real.exp (μ i ^ 2 / (2 * t i))) * P i
  have hdegQ : ∀ i, (Q i).natDegree ≤ d := by
    intro i
    have h1 : (Q i).natDegree ≤ (P i).natDegree := by
      simp only [Q]
      exact Polynomial.natDegree_C_mul_le _ _
    exact le_trans h1 (hdeg i)
  have hterm : ∀ (i : Fin m) (x : ℝ),
      (Q i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))
        = Sentinel.qexp (α i) (β i) (P i) x := by
    intro i x
    have hαi : α i ≠ 0 := ne_of_lt (hα i)
    have hti : t i ≠ 0 := ne_of_gt (ht i)
    have hexp : μ i ^ 2 / (2 * t i) + -((x - μ i) ^ 2) / (2 * t i)
        = α i * x ^ 2 + β i * x := by
      simp only [μ, t]
      field_simp
      ring
    rw [Sentinel.qexp_apply]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_comm (Real.exp (μ i ^ 2 / (2 * t i))) (Polynomial.eval x (P i)),
      mul_assoc, ← Real.exp_add, hexp]
  have hfun : (fun x : ℝ => ∑ i : Fin m, (Q i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      = (fun x : ℝ => ∑ i : Fin m, Sentinel.qexp (α i) (β i) (P i) x) := by
    funext x
    exact Finset.sum_congr rfl (fun i _ => hterm i x)
  have hne' : ∃ x : ℝ,
      (∑ i : Fin m, (Q i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) ≠ 0 := by
    by_contra h
    apply hne
    funext x
    rw [← congrFun hfun x]
    by_contra hx
    exact h ⟨x, hx⟩
  have hb := Sentinel.gauss_zero_bound Q μ t ht hdegQ hne'
  rwa [hfun] at hb

end Sentinel
