module

public import Mathlib
public import Lemmas.BackgroundExp
public import Mathlib.Data.Finset.Sym

@[expose] public section

open Polynomial
namespace Sentinel
variable {n : ℕ}

private theorem pairCard (n : ℕ) : Fintype.card (Sym2 (Fin n)) = n*(n+1)/2 := by
  have h := Finset.card_sym2 (Finset.univ : Finset (Fin n))
  rw [Finset.sym2_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm] at h
  exact h

-- Differentiate without changing the exponent keys.
private theorem pairDeriv (B : ℝ → ℝ) (a b : Fin n → ℝ) (p : Fin n → ℝ[X]) {d : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ d)
    (h : ∀ x, B x = ∑ i, qexp (a i) (b i) (p i) x) :
    ∃ q : Fin n → ℝ[X], (∀ i, (q i).natDegree ≤ d+1) ∧
      ∀ x, deriv B x = ∑ i, qexp (a i) (b i) (q i) x := by
  have hj (i : Fin n) : ∃ P : ℝ[X], P.natDegree ≤ d+1 ∧
      deriv (qexp (a i) (b i) (p i)) = qexp (a i) (b i) P := by
    obtain ⟨P, hP, e⟩ := qexp_jet (a i) (b i) (p i) 1
    exact ⟨P, hP.trans (Nat.add_le_add_right (hp i) 1), by simpa [iteratedDeriv_succ] using e⟩
  choose q hq eq using hj
  refine ⟨q, hq, fun x => ?_⟩
  have hd : HasDerivAt (fun y => ∑ i, qexp (a i) (b i) (p i) y)
      (∑ i, deriv (qexp (a i) (b i) (p i)) x) x :=
    HasDerivAt.fun_sum (fun i _ => ((qexp_contDiff (a i) (b i) (p i)).differentiable (by simp) x).hasDerivAt)
  rw [show B = fun y => ∑ i, qexp (a i) (b i) (p i) y from funext h, hd.deriv]
  exact Finset.sum_congr rfl (fun i _ => congrFun (eq i) x)

private noncomputable def pairKey (a : Fin n → ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => a i + a j, fun _ _ => add_comm _ _⟩

-- Sum the possibly asymmetric coefficient over each unordered pair's fiber.
private theorem pairGroup (a b : Fin n → ℝ) (R : Fin n → Fin n → ℝ[X])
    (hr : ∀ i j, (R i j).natDegree ≤ 3) :
    ∃ S : Sym2 (Fin n) → ℝ[X], (∀ z, (S z).natDegree ≤ 3) ∧ ∀ x,
      (∑ i, ∑ j, qexp (a i+a j) (b i+b j) (R i j) x) =
        ∑ z, qexp (pairKey a z) (pairKey b z) (S z) x := by
  classical
  let g : Fin n × Fin n → Sym2 (Fin n) := fun ij => Sym2.mk ij.1 ij.2
  let u (z : Sym2 (Fin n)) := Finset.univ.filter (fun ij => g ij = z)
  let f (ij : Fin n × Fin n) := R ij.1 ij.2
  refine ⟨fun z => ∑ ij ∈ u z, f ij, fun z => natDegree_sum_le_of_forall_le _ f
    (fun ij _ => hr ij.1 ij.2), fun x => ?_⟩
  let F (ij : Fin n × Fin n) := qexp (pairKey a (g ij)) (pairKey b (g ij)) (f ij) x
  change (∑ i, ∑ j, F (i,j)) = _
  rw [← Fintype.sum_prod_type F, ← Finset.sum_fiberwise Finset.univ g F]
  apply Finset.sum_congr rfl
  intro z _
  simp only [qexp, eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  dsimp only [F, qexp]
  rw [(Finset.mem_filter.mp hij).2]

private theorem pairDeg (p q r : Fin n → ℝ[X]) (hp : ∀ i, (p i).natDegree ≤ 0)
    (hq : ∀ i, (q i).natDegree ≤ 1) (hr : ∀ i, (r i).natDegree ≤ 2) (i j : Fin n) :
    (X*(p i*r j - q i*q j) - p i*q j).natDegree ≤ 3 ∧
    (X*(p i*p j - C 4*(q i*q j)) - C 4*(p i*q j)).natDegree ≤ 3 := by
  have hx : (X : ℝ[X]).natDegree ≤ 1 := le_of_eq natDegree_X
  have hc : (C (4 : ℝ)).natDegree ≤ 0 := le_of_eq (natDegree_C _)
  have hpr := natDegree_mul_le_of_le (hp i) (hr j)
  have hpp := natDegree_mul_le_of_le (hp i) (hp j)
  have hqq := natDegree_mul_le_of_le (hq i) (hq j)
  have hpq := natDegree_mul_le_of_le (hp i) (hq j)
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le hx ((natDegree_sub_le _ _).trans (max_le hpr hqq)))
      (hpq.trans (by decide)))
  · have hmid : (p i*p j - C 4*(q i*q j)).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (hpp.trans (by decide)) (natDegree_mul_le_of_le hc hqq))
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hx hmid)
      ((natDegree_mul_le_of_le hc hpq).trans (by decide)))

private theorem pairOrdered (B : ℝ → ℝ) (a b : Fin n → ℝ) (p q r : Fin n → ℝ[X])
    (hB : ∀ x, B x = ∑ i, qexp (a i) (b i) (p i) x)
    (hD : ∀ x, deriv B x = ∑ i, qexp (a i) (b i) (q i) x)
    (hDD : ∀ x, deriv (deriv B) x = ∑ i, qexp (a i) (b i) (r i) x) :
    (∀ x, offN B x = ∑ i, ∑ j, qexp (a i+a j) (b i+b j) (X*(p i*r j - q i*q j) - p i*q j) x) ∧
    (∀ x, offM B x = ∑ i, ∑ j, qexp (a i+a j) (b i+b j) (X*(p i*p j - C 4*(q i*q j)) - C 4*(p i*q j)) x) := by
  let v (s : Fin n → ℝ[X]) (x : ℝ) (i : Fin n) := qexp (a i) (b i) (s i) x
  have he (x : ℝ) (i j : Fin n) :
      Real.exp ((a i+a j)*x^2 + (b i+b j)*x) =
        Real.exp (a i*x^2+b i*x)*Real.exp (a j*x^2+b j*x) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · intro x
    rw [offN, hB x, hD x, hDD x]
    trans ∑ i, ∑ j, (x*(v p x i*v r x j - v q x i*v q x j) - v p x i*v q x j)
    · simp only [v, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [v, qexp, eval_mul, eval_sub, eval_X, he]
    ring
  · intro x
    rw [offM, hB x, hD x]
    trans ∑ i, ∑ j, (x*(v p x i*v p x j - 4*(v q x i*v q x j)) - 4*(v p x i*v q x j))
    · simp only [v, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [v, qexp, eval_mul, eval_sub, eval_X, eval_C, he]
    ring

theorem pair_expansions {n : ℕ} (c μ t : Fin n → ℝ) (ht : ∀ i, 0 < t i) : ∃ (α β : Fin (n * (n + 1) / 2) → ℝ) (P Q : Fin (n * (n + 1) / 2) → Polynomial ℝ), (∀ i, α i < 0 ∧ (P i).natDegree ≤ 3 ∧ (Q i).natDegree ≤ 3) ∧ (∀ x, Sentinel.offN (Sentinel.background c μ t) x = ∑ i, Sentinel.qexp (α i) (β i) (P i) x) ∧ (∀ x, Sentinel.offM (Sentinel.background c μ t) x = ∑ i, Sentinel.qexp (α i) (β i) (Q i) x) := by
  obtain ⟨a, b, p, hp, hB⟩ := (background_expansions c μ t ht).2.1
  have hp0 := fun i => (hp i).2
  have ha : ∀ i, a i < 0 := fun i => (hp i).1
  obtain ⟨q, hq, hD⟩ := pairDeriv _ a b p hp0 hB
  obtain ⟨r, hr, hDD⟩ := pairDeriv _ a b q hq hD
  obtain ⟨hN, hM⟩ := pairOrdered _ a b p q r hB hD hDD
  have hd := pairDeg p q r hp0 hq hr
  obtain ⟨P, hP, eP⟩ := pairGroup a b (fun i j => X*(p i*r j - q i*q j) - p i*q j)
    (fun i j => (hd i j).1)
  obtain ⟨Q, hQ, eQ⟩ := pairGroup a b (fun i j => X*(p i*p j - C 4*(q i*q j)) - C 4*(p i*q j))
    (fun i j => (hd i j).2)
  let e := (Fintype.equivFinOfCardEq (pairCard n)).symm
  have hkey (z : Sym2 (Fin n)) : pairKey a z < 0 := by
    refine Sym2.inductionOn z (fun i j => ?_)
    show a i + a j < 0
    linarith [ha i, ha j]
  refine ⟨pairKey a ∘ e, pairKey b ∘ e, P ∘ e, Q ∘ e, fun i => ⟨hkey (e i), hP (e i), hQ (e i)⟩, ?_, ?_⟩
  · intro x
    rw [hN x, eP x]
    exact (e.sum_comp (fun z => qexp (pairKey a z) (pairKey b z) (P z) x)).symm
  · intro x
    rw [hM x, eQ x]
    exact (e.sum_comp (fun z => qexp (pairKey a z) (pairKey b z) (Q z) x)).symm

end Sentinel
