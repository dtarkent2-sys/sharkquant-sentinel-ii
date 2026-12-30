module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.BackgroundExp
public import Lemmas.QexpZeroBound

@[expose] public section

open Set

private theorem slice_zeros {n : ℕ} (c μ t : Fin n → ℝ) (a w : ℝ) (ht : ∀ i, 0 < t i) (hw : 0 < w)
    (hn : Sentinel.exposure (Sentinel.background c μ t) a w ≠ 0) :
    (Sentinel.zeros (Sentinel.exposure (Sentinel.background c μ t) a w)).Finite := by
  let C : Fin (n+1) → ℝ := Fin.cons (a / Real.sqrt w * Real.exp (-(w/8))) c
  let M : Fin (n+1) → ℝ := Fin.cons (0:ℝ) μ
  let T : Fin (n+1) → ℝ := Fin.cons w t
  have ht' : ∀ i, 0 < T i := by intro i; cases i using Fin.cases <;> simp [T,ht,hw]
  have he : Sentinel.exposure (Sentinel.background c μ t) a w = Sentinel.background C M T := by
    funext x
    simp only [Sentinel.exposure,Sentinel.background,Fin.sum_univ_succ,C,M,T,Fin.cons_zero,Fin.cons_succ,sub_zero]
    rw [sub_eq_add_neg (-(x^2)/(2*w)),Real.exp_add]
    ring
  obtain ⟨α,β,p,hp,h⟩ := (Sentinel.background_expansions C M T ht').2.1
  have hne : (fun x : ℝ => ∑ i : Fin (n+1), Sentinel.qexp (α i) (β i) (p i) x) ≠ 0 := by
    intro e
    apply hn
    rw [he]
    funext x
    rw [h x]
    exact congrFun e x
  have hz := Sentinel.qexp_zero_bound α β p (fun i => (hp i).1) (fun i => (hp i).2) hne
  have hfun : (fun x : ℝ => ∑ i : Fin (n+1), Sentinel.qexp (α i) (β i) (p i) x) =
      Sentinel.exposure (Sentinel.background c μ t) a w := by
    funext x
    rw [he, h x]
  rw [← hfun]
  exact hz.1

theorem Sentinel.flip_finite {n : ℕ} (c μ t : Fin n → ℝ) (a L R w : ℝ) (ht : ∀ i, 0 < t i) (hw : 0 < w) : (Sentinel.flips L R (Sentinel.exposure (Sentinel.background c μ t) a w)).Finite := by
  by_cases h : Sentinel.exposure (Sentinel.background c μ t) a w = 0
  · rw [h]
    apply (finite_empty : (∅ : Set ℝ).Finite).subset
    rintro x ⟨_,_,ε,hε,hs⟩
    have := hs (x-ε/2) (x+ε/2) (by linarith) (by linarith) (by linarith) (by linarith)
    simp at this
  exact (slice_zeros c μ t a w ht hw h).subset fun x hx => hx.2.1
