module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

open Real
theorem Sentinel.atom_jet_identity (v μ : ℝ) (hv : 0 < v) (P : Polynomial ℝ) (x : ℝ) : P.eval x * Real.exp (-((x - μ) ^ 2) / (2 * v)) / Sentinel.gaussKer v x = Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ ^ 2) / (2 * v)) * ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * v ^ k * iteratedDeriv k (fun y : ℝ => Real.exp ((x / v) * y)) μ := by
  have hvne : v ≠ 0 := by linarith
  have hterm : ∀ k : ℕ, iteratedDeriv k (fun y : ℝ => Real.exp ((x / v) * y)) μ = (x / v) ^ k * Real.exp ((x / v) * μ) := by
    intro k
    rw [iteratedDeriv_exp_const_mul]
  have hsum : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * v ^ k * iteratedDeriv k (fun y : ℝ => Real.exp ((x / v) * y)) μ = P.eval x * Real.exp ((x / v) * μ) := by
    simp_rw [hterm]
    have hcoef : ∀ k : ℕ, P.coeff k * v ^ k * ((x / v) ^ k * Real.exp ((x / v) * μ)) = P.coeff k * x ^ k * Real.exp ((x / v) * μ) := by
      intro k
      have hvx : v * (x / v) = x := by field_simp
      calc P.coeff k * v ^ k * ((x / v) ^ k * Real.exp ((x / v) * μ))
          = P.coeff k * (v ^ k * (x / v) ^ k) * Real.exp ((x / v) * μ) := by ring
        _ = P.coeff k * (v * (x / v)) ^ k * Real.exp ((x / v) * μ) := by rw [← mul_pow]
        _ = P.coeff k * x ^ k * Real.exp ((x / v) * μ) := by rw [hvx]
    simp_rw [hcoef]
    rw [← Finset.sum_mul, ← Polynomial.eval_eq_sum_range (p := P) x]
  have hpow : -((x - μ) ^ 2) / (2 * v) - -(x ^ 2) / (2 * v) = x * μ / v - μ ^ 2 / (2 * v) := by
    field_simp [hvne]
    ring
  have hL : P.eval x * Real.exp (-((x - μ) ^ 2) / (2 * v)) / Sentinel.gaussKer v x
      = Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ ^ 2) / (2 * v)) * (P.eval x * Real.exp ((x / v) * μ)) := by
    unfold Sentinel.gaussKer
    calc P.eval x * Real.exp (-((x - μ) ^ 2) / (2 * v)) / ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)))
        = Real.sqrt (2 * Real.pi * v) * P.eval x * (Real.exp (-((x - μ) ^ 2) / (2 * v)) / Real.exp (-(x ^ 2) / (2 * v))) := by
            field_simp
      _ = Real.sqrt (2 * Real.pi * v) * P.eval x * Real.exp (-((x - μ) ^ 2) / (2 * v) - -(x ^ 2) / (2 * v)) := by
            rw [Real.exp_sub]
      _ = Real.sqrt (2 * Real.pi * v) * P.eval x * Real.exp (x * μ / v - μ ^ 2 / (2 * v)) := by
            rw [hpow]
      _ = Real.sqrt (2 * Real.pi * v) * P.eval x * (Real.exp (x * μ / v) * Real.exp (-(μ ^ 2) / (2 * v))) := by
            rw [sub_eq_add_neg, Real.exp_add]
            congr 1
            ring
      _ = Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ ^ 2) / (2 * v)) * (P.eval x * Real.exp ((x / v) * μ)) := by
            have hxμ : x * μ / v = (x / v) * μ := by field_simp
            rw [hxμ]
            ring
  rw [hL, hsum]
