module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section
open Set Sentinel

namespace Sentinel

private theorem offcenter_derivatives' (B : ℝ → ℝ) (a x : ℝ) (hB : DifferentiableAt ℝ B x) (hP : DifferentiableAt ℝ (deriv B) x) (hx : x ≠ 0) (hp : deriv B x ≠ 0) (ha : B x * a < 0) (hw : 0 < candidateVariance B x) : HasDerivAt (candidateVariance B) (offN B x / (deriv B x)^2) x ∧ HasDerivAt (fun y => residual B a y (candidateVariance B y)) ((offN B x / (deriv B x)^2) * (offM B x / (8*x*(B x)^2))) x := by
  have hb : B x ≠ 0 := by intro h; simp [h] at ha
  have hA : a ≠ 0 := by intro h; simp [h] at ha
  let v := candidateVariance B x
  let d := offN B x / (deriv B x)^2
  have hv : v ≠ 0 := hw.ne'
  have hI : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hV : HasDerivAt (candidateVariance B) d x := by
    convert (hI.neg.mul hB.hasDerivAt).div hP.hasDerivAt hp using 1
    · rfl
    · change d = ((-1 * B x + (-x) * deriv B x) * deriv B x - ((-x) * B x) * deriv (deriv B) x) / (deriv B x)^2
      unfold d offN
      ring
  refine ⟨hV, ?_⟩
  have hL : HasDerivAt (fun y => Real.log (|B y| / |a|)) (deriv B x / B x) x := by
    simp only [← abs_div, Real.log_abs]
    convert (hB.hasDerivAt.div_const a).log (div_ne_zero hb hA) using 1
    field_simp [hb, hA]
  have hS : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    convert hI.pow 2 using 1
    norm_num
  have hQ := hS.div (hV.const_mul 2) (mul_ne_zero (by norm_num) hv)
  have hR := ((hL.add (hV.log hv |>.div_const 2)).add hQ).add (hV.div_const 8)
  have hCancel : deriv B x / B x + x/v = 0 := by
    unfold v candidateVariance
    field_simp [hb, hp, hx]
    ring
  have hCoeff : 1/(2*v) - x^2/(2*v^2) + 1/8 = offM B x / (8*x*(B x)^2) := by
    unfold v candidateVariance offM
    field_simp [hb, hp, hx]
    ring
  change HasDerivAt (fun y => residual B a y (candidateVariance B y)) (d * (offM B x / (8*x*(B x)^2))) x
  convert hR using 1
  · rfl
  · rw [← hCoeff]
    calc
      _ = (deriv B x / B x + x/v) + d * (1/(2*v) - x^2/(2*v^2) + 1/8) := by rw [hCancel, zero_add]
      _ = _ := by field_simp [hv, hb]; ring

theorem offcenter_gap (B : ℝ → ℝ) (a : ℝ) (hB : Differentiable ℝ B) (hP : Differentiable ℝ (deriv B)) {x y : ℝ} (hxy : x < y) (hx : x ≠ 0 ∧ B x * a < 0 ∧ deriv B x ≠ 0 ∧ 0 < candidateVariance B x ∧ residual B a x (candidateVariance B x) = 0) (hy : y ≠ 0 ∧ B y * a < 0 ∧ deriv B y ≠ 0 ∧ 0 < candidateVariance B y ∧ residual B a y (candidateVariance B y) = 0) (hv : candidateVariance B x ≠ candidateVariance B y) : ∃ z ∈ Ioo x y, z = 0 ∨ B z = 0 ∨ deriv B z = 0 ∨ (offN B ≠ 0 ∧ offN B z = 0) ∨ offM B z = 0 := by
  by_contra! h
  have hn : ∀ z ∈ Icc x y, z ≠ 0 ∧ B z ≠ 0 ∧ deriv B z ≠ 0 := by
    rintro z ⟨hz,hw⟩
    rcases hz.eq_or_lt with rfl|hz
    · exact ⟨hx.1, left_ne_zero_of_mul (hx.2.1.ne),hx.2.2.1⟩
    rcases hw.eq_or_lt with rfl|hw
    · exact ⟨hy.1, left_ne_zero_of_mul (hy.2.1.ne),hy.2.2.1⟩
    have hh := h z ⟨hz,hw⟩
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hc : ContinuousOn (candidateVariance B) (Icc x y) :=
    (continuous_id.neg.mul hB.continuous).continuousOn.div hP.continuous.continuousOn (fun z hz => (hn z hz).2.2)
  have hd (z) (hz : z ∈ Icc x y) := offcenter_derivatives' B a z (hB z) (hP z) (hn z hz).1 (hn z hz).2.2
  have ha (z) (hz : z ∈ Icc x y) : B z*a < 0 := by
    by_contra! he
    obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc hz.1 (hB.continuous.mul continuous_const).continuousOn (show (0:ℝ) ∈ Icc (B x*a) (B z*a) from ⟨hx.2.1.le,he⟩)
    exact mul_ne_zero (hn u ⟨hu.1,hu.2.trans hz.2⟩).2.1 (right_ne_zero_of_mul hx.2.1.ne) hu0
  have hw (z) (hz : z ∈ Icc x y) : 0 < candidateVariance B z := by
    by_contra! he
    obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc' hz.1 (hc.mono (Icc_subset_Icc le_rfl hz.2)) (show (0:ℝ) ∈ Icc (candidateVariance B z) (candidateVariance B x) from ⟨he,hx.2.2.2.1.le⟩)
    obtain ⟨h1,h2,h3⟩ := hn u ⟨hu.1,hu.2.trans hz.2⟩
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) h3 hu0
  have dd := fun z hz => hd z hz (ha z hz) (hw z hz)
  have hc' : ContinuousOn (fun z => residual B a z (candidateVariance B z)) (Icc x y) := fun z hz => (dd z hz).2.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz0⟩ := exists_deriv_eq_zero hxy hc' (hx.2.2.2.2.trans hy.2.2.2.2.symm)
  rw [(dd z (Ioo_subset_Icc_self hz)).2.deriv] at hz0
  obtain ⟨h1,h2,h3,h4,h5⟩ := h z hz
  have hBz := (hn z (Ioo_subset_Icc_self hz)).2.1
  have hN : offN B ≠ 0 := by
    intro e
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ (fun t => offN B t / (deriv B t)^2) hxy hc (fun t ht => (dd t (Ioo_subset_Icc_self ht)).1)
    rw [e,Pi.zero_apply,zero_div] at he
    exact div_ne_zero (sub_ne_zero.mpr hv.symm) (sub_ne_zero.mpr hxy.ne') he.symm
  exact mul_ne_zero (div_ne_zero (h4 hN) (pow_ne_zero _ h3)) (div_ne_zero h5 (by exact mul_ne_zero (mul_ne_zero (by norm_num) h1) (pow_ne_zero _ hBz))) hz0
end Sentinel
