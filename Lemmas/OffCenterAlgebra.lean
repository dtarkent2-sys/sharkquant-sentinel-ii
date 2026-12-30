module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

theorem Sentinel.offcenter_derivatives (B : ℝ → ℝ) (a x : ℝ) (hB : DifferentiableAt ℝ B x) (hP : DifferentiableAt ℝ (deriv B) x) (hx : x ≠ 0) (hp : deriv B x ≠ 0) (ha : B x * a < 0) (hw : 0 < Sentinel.candidateVariance B x) : HasDerivAt (Sentinel.candidateVariance B) (Sentinel.offN B x / (deriv B x) ^ 2) x ∧ HasDerivAt (fun y => Sentinel.residual B a y (Sentinel.candidateVariance B y)) ((Sentinel.offN B x / (deriv B x) ^ 2) * (Sentinel.offM B x / (8 * x * (B x) ^ 2))) x := by
  have hb : B x ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha
    exact lt_irrefl 0 ha
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact lt_irrefl 0 ha
  have hN : HasDerivAt (fun y : ℝ => -y * B y) (-(B x) - x * deriv B x) x := by
    have h := ((hasDerivAt_id x).neg.mul hB.hasDerivAt)
    convert h using 1
    · funext y; rfl
    · simp only [Pi.neg_apply, id_eq]
      ring
  have hV : HasDerivAt (Sentinel.candidateVariance B) (Sentinel.offN B x / (deriv B x)^2) x := by
    have hd := hN.div hP.hasDerivAt hp
    convert hd using 1
    · funext y
      rfl
    · unfold Sentinel.offN
      field_simp [hp]
      ring
  refine ⟨hV, ?_⟩
  let v : ℝ := Sentinel.candidateVariance B x
  have hv : v ≠ 0 := ne_of_gt hw
  have hA : HasDerivAt (fun y : ℝ => Real.log (B y / a)) (deriv B x / B x) x := by
    have hf : HasDerivAt (fun y : ℝ => B y / a) (deriv B x / a) x :=
      hB.hasDerivAt.div_const a
    have hlog := hf.log (div_ne_zero hb ha0)
    convert hlog using 1
    field_simp [hb, ha0]
  have hB1 : HasDerivAt (fun y : ℝ => Real.log (Sentinel.candidateVariance B y) / 2)
      ((Sentinel.offN B x / (deriv B x)^2) / v / 2) x := by
    have hlog := hV.log hv
    exact hlog.div_const 2
  have hC : HasDerivAt (fun y : ℝ => y^2 / (2 * Sentinel.candidateVariance B y))
      (x / v - x^2 * (Sentinel.offN B x / (deriv B x)^2) / (2 * v^2)) x := by
    have hnum : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      convert (hasDerivAt_id x).pow 2 using 1
      · funext y; simp [id]
      · simp [id]
    have hden : HasDerivAt (fun y : ℝ => 2 * Sentinel.candidateVariance B y)
        (2 * (Sentinel.offN B x / (deriv B x)^2)) x := hV.const_mul 2
    have hq := hnum.div hden (mul_ne_zero two_ne_zero hv)
    convert hq using 1
    dsimp [v] at hv ⊢
    field_simp [hv]
  have hD : HasDerivAt (fun y : ℝ => Sentinel.candidateVariance B y / 8)
      ((Sentinel.offN B x / (deriv B x)^2) / 8) x := hV.div_const 8
  have hsum := (((hA.add hB1).add hC).add hD)
  have hsum_fun : ((((fun y : ℝ => Real.log (B y / a)) + fun y : ℝ => Real.log (Sentinel.candidateVariance B y) / 2) + fun y : ℝ => y^2 / (2 * Sentinel.candidateVariance B y)) + fun y : ℝ => Sentinel.candidateVariance B y / 8)
      = fun y : ℝ => Real.log (B y / a) + Real.log (Sentinel.candidateVariance B y) / 2 + y^2 / (2 * Sentinel.candidateVariance B y) + Sentinel.candidateVariance B y / 8 := by
    funext y
    simp only [Pi.add_apply]
  rw [hsum_fun] at hsum
  have hfun : (fun y : ℝ => Sentinel.residual B a y (Sentinel.candidateVariance B y))
      = fun y : ℝ => Real.log (B y / a) + Real.log (Sentinel.candidateVariance B y) / 2 + y^2 / (2 * Sentinel.candidateVariance B y) + Sentinel.candidateVariance B y / 8 := by
    funext y
    unfold Sentinel.residual
    rw [← abs_div, Real.log_abs]
  rw [hfun.symm] at hsum
  convert hsum using 1
  have hcancel : deriv B x / B x + x / v = 0 := by
    dsimp [v, Sentinel.candidateVariance]
    field_simp [hb, hx, hp]
    ring
  have hbracket : (1 : ℝ) / (2 * v) - x^2 / (2 * v^2) + 1 / 8 =
      Sentinel.offM B x / (8 * x * (B x)^2) := by
    dsimp [v, Sentinel.candidateVariance, Sentinel.offM]
    field_simp [hb, hx, hp]
    ring
  have hcoef : deriv B x / B x + (Sentinel.offN B x / (deriv B x)^2) / v / 2 +
      (x / v - x^2 * (Sentinel.offN B x / (deriv B x)^2) / (2 * v^2)) +
      (Sentinel.offN B x / (deriv B x)^2) / 8 =
      (Sentinel.offN B x / (deriv B x)^2) * (Sentinel.offM B x / (8 * x * (B x)^2)) := by
    have hstep : deriv B x / B x + (Sentinel.offN B x / (deriv B x)^2) / v / 2 +
        (x / v - x^2 * (Sentinel.offN B x / (deriv B x)^2) / (2 * v^2)) +
        (Sentinel.offN B x / (deriv B x)^2) / 8 =
        (deriv B x / B x + x / v) +
        (Sentinel.offN B x / (deriv B x)^2) * ((1 : ℝ) / (2 * v) - x^2 / (2 * v^2) + 1 / 8) := by
      field_simp [hv]
      ring
    rw [hstep, hcancel, zero_add, hbracket]
  exact hcoef.symm
