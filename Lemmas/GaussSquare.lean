module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

open Real
theorem Sentinel.gauss_square_complete {v t : ℝ} (hv : 0 < v) (hvt : v < t) (x y μ : ℝ) : Sentinel.gaussKer v (x - y) * Sentinel.gaussKer (t - v) (y - μ) = Sentinel.gaussKer t (x - μ) * Sentinel.gaussKer (v * (t - v) / t) (y - ((t - v) * x + v * μ) / t) := by
  have hv' : 0 < t - v := by linarith
  have ht : 0 < t := by linarith
  have hv0 : v ≠ 0 := by linarith
  have htv0 : t - v ≠ 0 := by linarith
  have ht0 : t ≠ 0 := by linarith
  have hu : 0 < v * (t - v) / t := by positivity
  have hu0 : v * (t - v) / t ≠ 0 := by positivity
  have hvpi : 0 ≤ 2 * Real.pi * v := by positivity
  have htvpi : 0 ≤ 2 * Real.pi * (t - v) := by positivity
  have htpi : 0 ≤ 2 * Real.pi * t := by positivity
  have hupi : 0 ≤ 2 * Real.pi * (v * (t - v) / t) := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (v * (t - v) / t)) = Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * (t - v)) := by
    rw [← Real.sqrt_mul htpi, ← Real.sqrt_mul hvpi]
    congr 1
    field_simp
  have hsqrtinv : (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * (t - v)))⁻¹ = (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * Real.pi * (v * (t - v) / t)))⁻¹ := by
    have := congrArg (fun r : ℝ => r⁻¹) hsqrt
    simp only [mul_inv_rev] at this
    rw [mul_comm (Real.sqrt (2 * Real.pi * (v * (t - v) / t)))⁻¹] at this
    rw [mul_comm (Real.sqrt (2 * Real.pi * (t - v)))⁻¹] at this
    exact this.symm
  have hexp : -(x - y) ^ 2 / (2 * v) + -(y - μ) ^ 2 / (2 * (t - v)) = -(x - μ) ^ 2 / (2 * t) + -(y - ((t - v) * x + v * μ) / t) ^ 2 / (2 * (v * (t - v) / t)) := by
    field_simp [hv0, htv0, ht0, hu0]
    ring
  unfold Sentinel.gaussKer
  set A : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹
  set B : ℝ := (Real.sqrt (2 * Real.pi * (t - v)))⁻¹
  set C : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹
  set D : ℝ := (Real.sqrt (2 * Real.pi * (v * (t - v) / t)))⁻¹
  set p : ℝ := -(x - y) ^ 2 / (2 * v)
  set q : ℝ := -(y - μ) ^ 2 / (2 * (t - v))
  set p' : ℝ := -(x - μ) ^ 2 / (2 * t)
  set q' : ℝ := -(y - ((t - v) * x + v * μ) / t) ^ 2 / (2 * (v * (t - v) / t))
  have hAB : A * B = C * D := hsqrtinv
  calc A * Real.exp p * (B * Real.exp q)
      = (A * B) * (Real.exp p * Real.exp q) := by ring
    _ = (A * B) * Real.exp (p + q) := by rw [Real.exp_add]
    _ = (A * B) * Real.exp (p' + q') := by rw [hexp]
    _ = (A * B) * (Real.exp p' * Real.exp q') := by rw [Real.exp_add]
    _ = (C * D) * (Real.exp p' * Real.exp q') := by rw [hAB]
    _ = C * Real.exp p' * (D * Real.exp q') := by ring
