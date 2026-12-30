module

public import Mathlib
public import Lemmas.SentinelDefs
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
open Filter Set

theorem Sentinel.simple_root_flip {L R x d : ℝ} {f : ℝ → ℝ} (hx : x ∈ Set.Ioo L R) (hf : f x = 0) (hd : d ≠ 0) (hxf : HasDerivAt f d x) : x ∈ Sentinel.flips L R f := by
  refine ⟨hx, hf, ?_⟩
  have near {ε u : ℝ} (hl : x - ε < u) (hr : u < x + ε) (hne : u ≠ x) :
      u ∈ Metric.ball x ε ∩ ({x} : Set ℝ)ᶜ := by
    refine ⟨Metric.mem_ball.mpr ?_, Set.mem_compl_singleton_iff.mpr hne⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hnice : ∀ᶠ u in nhdsWithin x ({x} : Set ℝ)ᶜ, slope f x u < 0 :=
      hxf.tendsto_slope.eventually (gt_mem_nhds hn)
    obtain ⟨ε, he, hε⟩ := Metric.mem_nhdsWithin_iff.mp hnice
    refine ⟨ε, he, ?_⟩
    intro y z hyl hyz hzx hzr
    have hy : slope f x y < 0 := hε (near hyl (by linarith) hyz.ne)
    have hz : slope f x z < 0 := hε (near (by linarith) hzr hzx.ne')
    simp only [slope_def_field, hf, sub_zero] at hy hz
    have hy' := (div_neg_iff.mp hy).resolve_right (fun h => (not_lt_of_ge (sub_nonpos.mpr hyz.le)) h.2)
    have hz' := (div_neg_iff.mp hz).resolve_left (fun h => (not_lt_of_ge (sub_nonneg.mpr hzx.le)) h.2)
    exact mul_neg_of_pos_of_neg hy'.1 hz'.1
  · have hnice : ∀ᶠ u in nhdsWithin x ({x} : Set ℝ)ᶜ, 0 < slope f x u :=
      hxf.tendsto_slope.eventually (lt_mem_nhds hp)
    obtain ⟨ε, he, hε⟩ := Metric.mem_nhdsWithin_iff.mp hnice
    refine ⟨ε, he, ?_⟩
    intro y z hyl hyz hzx hzr
    have hy : 0 < slope f x y := hε (near hyl (by linarith) hyz.ne)
    have hz : 0 < slope f x z := hε (near (by linarith) hzr hzx.ne')
    simp only [slope_def_field, hf, sub_zero] at hy hz
    have hy' := (div_pos_iff.mp hy).resolve_left (fun h => (not_lt_of_ge (sub_nonpos.mpr hyz.le)) h.2)
    have hz' := (div_pos_iff.mp hz).resolve_right (fun h => (not_lt_of_ge (sub_nonneg.mpr hzx.le)) h.2)
    exact mul_neg_of_neg_of_pos hy'.1 hz'.1
