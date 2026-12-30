module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.GaussTransfer

@[expose] public section

open MeasureTheory Real
open scoped BigOperators
open Sentinel

theorem Sentinel.broader_term_div {v t : ℝ} (hv : 0 < v) (hvt : v < t) (μ : ℝ) (P : Polynomial ℝ) (d : ℕ) (hdeg : P.natDegree ≤ d) : ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧ ∀ x : ℝ, P.eval x * Real.exp (-((x - μ) ^ 2) / (2 * t)) / Sentinel.gaussKer v x = ∫ y : ℝ, Real.exp ((x / v) * y) * Real.exp (-(y ^ 2) / (2 * v)) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v)))) := by
  have hs : 0 < t - v := by linarith
  obtain ⟨R, hRdeg, hRtrans⟩ := Sentinel.gauss_transfer hv hs μ P d hdeg
  refine ⟨R, hRdeg, ?_⟩
  intro x
  have hE1 : ∀ y : ℝ, Real.exp ((x / v) * y) * Real.exp (-(y ^ 2) / (2 * v))
      = Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) * gaussKer v (x - y) := by
    intro y
    unfold gaussKer
    have hS : Real.sqrt (2 * Real.pi * v) ≠ 0 := by positivity
    calc Real.exp ((x / v) * y) * Real.exp (-(y ^ 2) / (2 * v))
        = Real.exp ((x / v) * y + -(y ^ 2) / (2 * v)) := by rw [Real.exp_add]
      _ = Real.exp (x ^ 2 / (2 * v) + -((x - y) ^ 2) / (2 * v)) := by
            congr 1
            field_simp [hv.ne']
            ring
      _ = Real.exp (x ^ 2 / (2 * v)) * Real.exp (-((x - y) ^ 2) / (2 * v)) := by rw [Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) * (Real.exp (x ^ 2 / (2 * v)) * Real.exp (-((x - y) ^ 2) / (2 * v))) := by
            rw [mul_inv_cancel₀ hS, one_mul]
      _ = Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((x - y) ^ 2) / (2 * v))) := by ring
  have hRHS : ∫ y : ℝ, Real.exp ((x / v) * y) * Real.exp (-(y ^ 2) / (2 * v)) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v))))
      = Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) * ∫ y : ℝ, gaussKer v (x - y) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v)))) := by
    have hpt : ∀ y : ℝ, Real.exp ((x / v) * y) * Real.exp (-(y ^ 2) / (2 * v)) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v))))
        = Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) * (gaussKer v (x - y) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v))))) := by
      intro y
      rw [hE1 y]
      ring
    calc ∫ y : ℝ, Real.exp ((x / v) * y) * Real.exp (-(y ^ 2) / (2 * v)) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v))))
        = ∫ y : ℝ, Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) * (gaussKer v (x - y) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v))))) := by
            congr 1
            funext y
            exact hpt y
      _ = Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) * ∫ y : ℝ, gaussKer v (x - y) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * (t - v)))) := by
            rw [MeasureTheory.integral_const_mul]
  have htrans := hRtrans x
  rw [show v + (t - v) = t by ring] at htrans
  have hInvK : (gaussKer v x)⁻¹ = Real.sqrt (2 * Real.pi * v) * Real.exp (x ^ 2 / (2 * v)) := by
    unfold gaussKer
    have hE : (Real.exp (-(x ^ 2) / (2 * v)))⁻¹ = Real.exp (x ^ 2 / (2 * v)) := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [mul_inv_rev, inv_inv, hE, mul_comm]
  rw [hRHS, htrans, div_eq_mul_inv, hInvK]
  ring
