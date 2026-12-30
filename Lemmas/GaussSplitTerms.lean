module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.GaussTransfer

@[expose] public section

open MeasureTheory Real
open scoped BigOperators
open Sentinel

theorem Sentinel.gauss_split_terms {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Polynomial ℝ) (μ t : ι → ℝ) (v : ℝ) (hv : 0 < v)
    (hmin : ∀ i, v ≤ t i) (hdeg : ∀ i, (P i).natDegree ≤ d) :
    ∃ Rbr : {i : ι // t i ≠ v} → Polynomial ℝ,
      (∀ i, (Rbr i).natDegree ≤ d) ∧
      ∀ (i : {i : ι // t i ≠ v}) (x : ℝ),
        (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1)) / Sentinel.gaussKer v x
          = ∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
              ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
  classical
  have hex : ∀ i : {i : ι // t i ≠ v}, ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧
      ∀ x : ℝ, (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1))
        = ∫ y : ℝ, Sentinel.gaussKer v (x - y) *
            (R.eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
    intro i
    have hlt : v < t i.1 := lt_of_le_of_ne (hmin i.1) (Ne.symm i.2)
    have hs : 0 < t i.1 - v := sub_pos.mpr hlt
    have h := Sentinel.gauss_transfer (v := v) (s := t i.1 - v) hv hs (μ i.1) (P i.1) d (hdeg i.1)
    simpa only [show v + (t i.1 - v) = t i.1 by ring] using h
  choose R hRdeg hR using hex
  refine ⟨R, hRdeg, ?_⟩
  intro i x
  have hKpos : 0 < Sentinel.gaussKer v x := by
    unfold Sentinel.gaussKer
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hKne : Sentinel.gaussKer v x ≠ 0 := ne_of_gt hKpos
  have hK : ∀ y : ℝ, Sentinel.gaussKer v (x - y)
      = Sentinel.gaussKer v x * (Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v))) := by
    intro y
    unfold Sentinel.gaussKer
    have hexp : -(x - y) ^ 2 / (2 * v) = -(x ^ 2) / (2 * v) + (x / v * y + -(y ^ 2) / (2 * v)) := by
      have hv0 : v ≠ 0 := hv.ne'
      field_simp [hv0]
      ring
    rw [hexp]
    rw [Real.exp_add]
    have h2 : Real.exp (x / v * y + -(y ^ 2) / (2 * v))
        = Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) := Real.exp_add _ _
    rw [h2]
    ring
  have hstep : ∫ y : ℝ, Sentinel.gaussKer v (x - y) *
        ((R i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v))))
      = Sentinel.gaussKer v x * ∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
          ((R i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    rw [hK y]
    ring
  have hmain := hR i x
  rw [hstep] at hmain
  rw [div_eq_mul_inv, hmain]
  field_simp [hKne]
