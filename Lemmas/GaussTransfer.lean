module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.GaussSquare
public import Lemmas.GaussMoments

@[expose] public section

open MeasureTheory Real
open scoped BigOperators
open Sentinel

theorem Sentinel.gauss_transfer {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (μ : ℝ) (P : Polynomial ℝ) (d : ℕ) (hdeg : P.natDegree ≤ d) : ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧ ∀ x : ℝ, P.eval x * Real.exp (-((x - μ) ^ 2) / (2 * (v + s))) = ∫ y : ℝ, Sentinel.gaussKer v (x - y) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * s))) := by
  have hvs : 0 < v + s := by positivity
  have hvlt : v < v + s := by linarith
  let u : ℝ := v * s / (v + s)
  have hu : 0 < u := by
    unfold u
    exact div_pos (mul_pos hv hs) hvs
  let q : Polynomial ℝ := Polynomial.C ((v + s) / s) * Polynomial.X + Polynomial.C (-(v / s) * μ)
  have hqdeg : q.natDegree ≤ 1 := by
    have h1 : (Polynomial.C ((v + s) / s) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    have h2 : (Polynomial.C (-(v / s) * μ)).natDegree = 0 := Polynomial.natDegree_C _
    calc q.natDegree ≤ max (Polynomial.C ((v + s) / s) * Polynomial.X).natDegree (Polynomial.C (-(v / s) * μ)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 1 := max_le h1 (by rw [h2]; norm_num)
  let Q : Polynomial ℝ := Polynomial.C (Real.sqrt ((v + s) / s)) * P.comp q
  have hQdeg : Q.natDegree ≤ d := by
    have hcomp : (P.comp q).natDegree ≤ d := by
      calc (P.comp q).natDegree ≤ P.natDegree * q.natDegree := Polynomial.natDegree_comp_le
        _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hqdeg
        _ ≤ d := by simpa using hdeg
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) hcomp
  obtain ⟨R, hRdeg, hRint⟩ := Sentinel.gauss_moment_surj hu d Q hQdeg
  refine ⟨R, hRdeg, ?_⟩
  intro x
  let eta : ℝ := (s * x + v * μ) / (v + s)
  have hexpK : ∀ y : ℝ, Real.exp (-((y - μ)^2)/(2*s)) = Real.sqrt (2*Real.pi*s) * gaussKer s (y - μ) := by
    intro y
    unfold gaussKer
    have hS : Real.sqrt (2 * Real.pi * s) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hS, one_mul]
  have hqval : q.eval eta = x := by
    simp [q, eta]
    field_simp [hs.ne', hvs.ne']
    ring
  have hQeval : Q.eval eta = Real.sqrt ((v + s) / s) * P.eval x := by
    simp [Q, Polynomial.eval_comp, hqval]
  have hRHS : ∫ y : ℝ, gaussKer v (x - y) * (R.eval y * Real.exp (-((y - μ)^2)/(2*s)))
      = Real.sqrt (2*Real.pi*s) * gaussKer (v+s) (x-μ) * ∫ y : ℝ, R.eval y * gaussKer u (y - eta) := by
    have hpt : ∀ y : ℝ, gaussKer v (x-y) * (R.eval y * Real.exp (-((y-μ)^2)/(2*s)))
        = Real.sqrt (2*Real.pi*s) * gaussKer (v+s) (x-μ) * (R.eval y * gaussKer u (y-eta)) := by
      intro y
      rw [hexpK y]
      have hsq := Sentinel.gauss_square_complete (v := v) (t := v + s) hv hvlt x y μ
      rw [show v + s - v = s by ring] at hsq
      calc gaussKer v (x-y) * (R.eval y * (Real.sqrt (2*Real.pi*s) * gaussKer s (y-μ)))
          = Real.sqrt (2*Real.pi*s) * (gaussKer v (x-y) * gaussKer s (y-μ)) * R.eval y := by ring
        _ = Real.sqrt (2*Real.pi*s) * (gaussKer (v+s) (x-μ) * gaussKer u (y-eta)) * R.eval y := by rw [hsq]
        _ = Real.sqrt (2*Real.pi*s) * gaussKer (v+s) (x-μ) * (R.eval y * gaussKer u (y-eta)) := by ring
    calc ∫ y : ℝ, gaussKer v (x-y) * (R.eval y * Real.exp (-((y-μ)^2)/(2*s)))
        = ∫ y : ℝ, Real.sqrt (2*Real.pi*s) * gaussKer (v+s) (x-μ) * (R.eval y * gaussKer u (y-eta)) := by
            congr 1
            funext y
            exact hpt y
      _ = Real.sqrt (2*Real.pi*s) * gaussKer (v+s) (x-μ) * ∫ y : ℝ, R.eval y * gaussKer u (y-eta) := by
            rw [MeasureTheory.integral_const_mul]
  have hshift : ∫ y : ℝ, R.eval y * gaussKer u (y - eta)
      = ∫ z : ℝ, R.eval (eta + z) * gaussKer u z := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := volume) (f := fun y : ℝ => R.eval y * gaussKer u (y - eta)) eta
    rw [← h]
    congr 1
    funext z
    simp only [add_sub_cancel_right]
    rw [add_comm z eta]
  have hInt : ∫ y : ℝ, R.eval y * gaussKer u (y - eta) = Q.eval eta := by
    rw [hshift]
    exact hRint eta
  have hcoef : Real.sqrt (2*Real.pi*s) * (Real.sqrt (2*Real.pi*(v+s)))⁻¹ * Real.sqrt ((v+s)/s) = 1 := by
    have hprod : Real.sqrt (2*Real.pi*s) * Real.sqrt ((v+s)/s) = Real.sqrt (2*Real.pi*(v+s)) := by
      rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*Real.pi*s)]
      congr 1
      field_simp [hs.ne']
    calc Real.sqrt (2*Real.pi*s) * (Real.sqrt (2*Real.pi*(v+s)))⁻¹ * Real.sqrt ((v+s)/s)
        = (Real.sqrt (2*Real.pi*s) * Real.sqrt ((v+s)/s)) * (Real.sqrt (2*Real.pi*(v+s)))⁻¹ := by ring
      _ = Real.sqrt (2*Real.pi*(v+s)) * (Real.sqrt (2*Real.pi*(v+s)))⁻¹ := by rw [hprod]
      _ = 1 := mul_inv_cancel₀ (by positivity)
  rw [hRHS, hInt, hQeval]
  unfold Sentinel.gaussKer
  calc P.eval x * Real.exp (-((x - μ)^2)/(2*(v+s)))
      = (Real.sqrt (2*Real.pi*s) * (Real.sqrt (2*Real.pi*(v+s)))⁻¹ * Real.sqrt ((v+s)/s))
          * (P.eval x * Real.exp (-((x - μ)^2)/(2*(v+s)))) := by rw [hcoef]; ring
    _ = Real.sqrt (2*Real.pi*s) * ((Real.sqrt (2*Real.pi*(v+s)))⁻¹ * Real.exp (-((x - μ)^2)/(2*(v+s))))
          * (Real.sqrt ((v+s)/s) * P.eval x) := by ring
