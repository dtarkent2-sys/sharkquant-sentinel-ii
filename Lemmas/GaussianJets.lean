module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

noncomputable section
open Polynomial

namespace Sentinel

theorem qexp_contDiff (α β : ℝ) (p : Polynomial ℝ) : ContDiff ℝ ⊤ (qexp α β p) := by
  have hp : ContDiff ℝ ⊤ (fun x : ℝ => p.eval x) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply, Algebra.algebraMap_self] using
      (Polynomial.contDiff_aeval (𝕜 := ℝ) (n := ⊤) p)
  have hex : ContDiff ℝ ⊤ (fun x : ℝ => α * x^2 + β * x) :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)
  exact hp.mul hex.exp

theorem qexp_deriv (α β : ℝ) (p : Polynomial ℝ) :
    deriv (qexp α β p) = qexp α β (p.derivative + (C (2 * α) * X + C β) * p) := by
  funext x
  have hx := (hasDerivAt_id x).pow 2
  have hψ : HasDerivAt (fun y : ℝ => α * y^2 + β * y) (2 * α * x + β) x := by
    convert (hx.const_mul α).add ((hasDerivAt_id x).const_mul β) using 1
    · rfl
    · simp [id]; ring
  have h : HasDerivAt (qexp α β p)
      (p.derivative.eval x * Real.exp (α * x^2 + β * x) +
        p.eval x * (Real.exp (α * x^2 + β * x) * (2 * α * x + β))) x :=
    (p.hasDerivAt x).mul hψ.exp
  rw [h.deriv]
  simp [qexp, eval_add, eval_mul]
  ring

theorem qexp_jet (α β : ℝ) (p : Polynomial ℝ) (j : ℕ) : ∃ P : Polynomial ℝ, P.natDegree ≤ p.natDegree + j ∧ iteratedDeriv j (qexp α β p) = qexp α β P := by
  induction j with
  | zero => exact ⟨p, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨P, hP, hder⟩ := ih
    let Q : Polynomial ℝ := C (2 * α) * X + C β
    refine ⟨P.derivative + Q * P, ?_, ?_⟩
    · have hQ : Q.natDegree ≤ 1 := by
        apply (natDegree_add_le _ _).trans
        have hCX : (C (2 * α) * X).natDegree ≤ 1 := by
          simpa only [natDegree_C, natDegree_X, Nat.zero_add] using
            (natDegree_mul_le (p := C (2 * α)) (q := (X : Polynomial ℝ)))
        exact max_le hCX (by simp)
      apply (natDegree_add_le _ _).trans
      apply max_le
      · have := natDegree_derivative_le P
        omega
      · have := natDegree_mul_le (p := Q) (q := P)
        omega
    · rw [iteratedDeriv_succ, hder, qexp_deriv]

end Sentinel
