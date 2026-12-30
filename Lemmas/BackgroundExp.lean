module

public import Mathlib
public import Lemmas.GaussianJets

@[expose] public section

open Polynomial
namespace Sentinel

theorem background_expansions {n : ℕ} (c μ t : Fin n → ℝ) (ht : ∀ i, 0 < t i) : ContDiff ℝ ⊤ (background c μ t) ∧ (∃ (α β : Fin n → ℝ) (p : Fin n → Polynomial ℝ), (∀ i, α i < 0 ∧ (p i).natDegree ≤ 0) ∧ (∀ x, background c μ t x = ∑ i, qexp (α i) (β i) (p i) x)) ∧ (∃ (α β : Fin n → ℝ) (p : Fin n → Polynomial ℝ), (∀ i, α i < 0 ∧ (p i).natDegree ≤ 1) ∧ (∀ x, deriv (background c μ t) x = ∑ i, qexp (α i) (β i) (p i) x)) := by
  classical
  let α : Fin n → ℝ := fun i => -1 / (2*t i)
  let β : Fin n → ℝ := fun i => 2*μ i / (2*t i)
  let p : Fin n → Polynomial ℝ := fun i => C (c i * Real.exp (-(μ i)^2/(2*t i)))
  let f : Fin n → ℝ → ℝ := fun i => qexp (α i) (β i) (p i)
  have hneg (i : Fin n) : α i < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by have := ht i; positivity)
  have hb : background c μ t = fun x => ∑ i, f i x := by
    funext x
    unfold background
    apply Finset.sum_congr rfl
    intro i _
    have he : -((x-μ i)^2)/(2*t i) = α i*x^2 + β i*x + (-(μ i)^2/(2*t i)) := by
      dsimp [α, β]
      ring
    simp only [f, qexp, p, eval_C, he, Real.exp_add]
    ring
  have hd (i : Fin n) : ContDiff ℝ ⊤ (f i) := qexp_contDiff _ _ _
  have hsum (s : Finset (Fin n)) : ContDiff ℝ ⊤ (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ => (0 : ℝ)))
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hd i).add ih
  have hj (i : Fin n) : ∃ P : Polynomial ℝ, P.natDegree ≤ 1 ∧ deriv (f i) = qexp (α i) (β i) P := by
    obtain ⟨P, hp, he⟩ := qexp_jet (α i) (β i) (p i) 1
    exact ⟨P, by simpa only [p, natDegree_C, Nat.zero_add] using hp, by simpa [f, iteratedDeriv_succ] using he⟩
  choose P hP heP using hj
  refine ⟨hb ▸ hsum Finset.univ, ⟨α, β, p, fun i => ⟨hneg i, by simp only [p, natDegree_C, le_refl]⟩, congrFun hb⟩, α, β, P, fun i => ⟨hneg i, hP i⟩, ?_⟩
  · intro x
    rw [hb]
    have hder : HasDerivAt (fun y => ∑ i, f i y) (∑ i, deriv (f i) x) x :=
      HasDerivAt.fun_sum (fun i _ => ((hd i).differentiable (by simp) x).hasDerivAt)
    rw [hder.deriv]
    exact Finset.sum_congr rfl (fun i _ => congrFun (heP i) x)
end Sentinel
