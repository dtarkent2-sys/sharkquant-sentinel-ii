module

public import Mathlib
public import Lemmas.ExposureCalculus

@[expose] public section

open Set

theorem Sentinel.interior_split (B : ℝ → ℝ) (a L R : ℝ) (ha : a ≠ 0) (hB : Differentiable ℝ B) : Sentinel.interiorEvents B a L R = Sentinel.centeredEvents B a L R ∪ Sentinel.offCenterEvents B a L R := by
  ext w
  have hD {x : ℝ} (hw : 0 < w) (hz : Sentinel.exposure B a w x = 0) :
      deriv (Sentinel.exposure B a w) x = deriv B x + x / w * B x := by
    have he : B x + Sentinel.gauss a w x = 0 := hz
    have hg : Sentinel.gauss a w x = - B x := by linarith
    rw [((Sentinel.exposure_calculus B a).1 hw (hB x)).deriv, hg]
    ring
  change (0 < w ∧ ∃ x ∈ Ioo L R, Sentinel.exposure B a w x = 0 ∧ deriv (Sentinel.exposure B a w) x = 0) ↔
    ((0 < w ∧ (0 : ℝ) ∈ Ioo L R ∧ deriv B 0 = 0 ∧ Sentinel.exposure B a w 0 = 0) ∨
      (0 < w ∧ ∃ x ∈ Ioo L R, x ≠ 0 ∧ B x * a < 0 ∧ deriv B x ≠ 0 ∧
        w = Sentinel.candidateVariance B x ∧ Sentinel.residual B a x w = 0))
  constructor
  · rintro ⟨hw, x, hx, hz, hp⟩
    rw [hD hw hz] at hp
    by_cases h0 : x = 0
    · subst x
      exact Or.inl ⟨hw, hx, by simpa using hp, hz⟩
    · have ⟨hs, hr⟩ := ((Sentinel.exposure_calculus B a).2 ha hw).1 hz
      have hb : B x ≠ 0 := by intro he; simp [he] at hs
      have hd : deriv B x ≠ 0 := by
        intro he
        rw [he, zero_add] at hp
        exact (mul_ne_zero (div_ne_zero h0 hw.ne') hb) hp
      refine Or.inr ⟨hw, x, hx, h0, hs, hd, ?_, hr⟩
      have he : deriv B x * w + x * B x = 0 := by
        have he := congrArg (fun t : ℝ => t * w) hp
        field_simp [hw.ne'] at he
        nlinarith
      unfold Sentinel.candidateVariance
      apply (eq_div_iff hd).2
      nlinarith
  · rintro (⟨hw, h0, hp, hz⟩ | ⟨hw, x, hx, _, hs, hd, he, hr⟩)
    · exact ⟨hw, 0, h0, hz, by simp [hD hw hz, hp]⟩
    · have hz := ((Sentinel.exposure_calculus B a).2 ha hw).2 ⟨hs, hr⟩
      refine ⟨hw, x, hx, hz, ?_⟩
      rw [hD hw hz]
      have hh := (eq_div_iff hd).1 he
      field_simp [hw.ne']
      nlinarith
