module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

theorem Sentinel.expSum_ne_zero {p : ℕ} (lam c : Fin p → ℝ) (hlam : Function.Injective lam) (hc : ∃ i, c i ≠ 0) : (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) ≠ 0 := by
  intro hzero
  rcases hc with ⟨i0, hi0⟩
  have hcont : ∀ i : Fin p, ContDiff ℝ ⊤ (fun y : ℝ => Real.exp (lam i * y)) := by
    intro i
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hg0 : ∀ k : ℕ, ∑ i : Fin p, c i * lam i ^ k = 0 := by
    intro k
    have hderiv : iteratedDeriv k (fun y : ℝ => ∑ i : Fin p, c i * Real.exp (lam i * y)) 0 = 0 := by
      rw [hzero, iteratedDeriv_const_zero]
    calc ∑ i : Fin p, c i * lam i ^ k
        = ∑ i : Fin p, iteratedDeriv k (fun y : ℝ => c i * Real.exp (lam i * y)) 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [iteratedDeriv_const_mul (c i) ((hcont i).contDiffAt.of_le le_top)]
            rw [iteratedDeriv_exp_const_mul]
            simp
        _ = iteratedDeriv k (fun y : ℝ => ∑ i : Fin p, c i * Real.exp (lam i * y)) 0 := by
            rw [show (fun y : ℝ => ∑ i : Fin p, c i * Real.exp (lam i * y))
                = (∑ i : Fin p, fun y : ℝ => c i * Real.exp (lam i * y)) by
              ext y; simp]
            rw [iteratedDeriv_sum]
            intro i hi
            exact (contDiff_const.mul (hcont i)).contDiffAt.of_le le_top
        _ = 0 := hderiv
  have hmul : (Matrix.vandermonde lam).transpose.mulVec c = 0 := by
    funext k
    have hk := hg0 (k : ℕ)
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.vandermonde]
    calc ∑ i : Fin p, lam i ^ (k : ℕ) * c i
        = ∑ i : Fin p, c i * lam i ^ (k : ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := hk
  have hc0 : c = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero _ hmul
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  exact hi0 (congrFun hc0 i0)
