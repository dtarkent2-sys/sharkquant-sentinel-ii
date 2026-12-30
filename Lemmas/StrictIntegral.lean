module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace Sentinel

theorem integral_pos_of_nonneg_cont {f W : ℝ → ℝ}
    (hf : Continuous f) (hW : Continuous W) (hWpos : ∀ x, 0 < W x)
    (hint : Integrable (fun x : ℝ => f x * W x))
    (hnn : ∀ x : ℝ, 0 ≤ f x) (hpos : ∃ x : ℝ, 0 < f x) :
    0 < ∫ x : ℝ, f x * W x := by
  obtain ⟨x0, hx0⟩ := hpos
  have hW0 : 0 < W x0 := hWpos x0
  rcases Metric.continuousAt_iff.1 (hf.continuousAt) (f x0 / 2) (by linarith) with
    ⟨ε, hε, hε'⟩
  rcases Metric.continuousAt_iff.1 (hW.continuousAt) (W x0 / 2) (by linarith) with
    ⟨δ, hδ, hδ'⟩
  have hmin : 0 < min ε δ := lt_min hε hδ
  have hsub : Ioo (x0 - min ε δ) (x0 + min ε δ) ⊆ Function.support (fun x => f x * W x) := by
    intro x hx
    have h1 : dist x x0 < min ε δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfx : f x0 / 2 < f x := by
      have := hε' (lt_of_lt_of_le h1 (min_le_left ε δ))
      linarith [abs_lt.mp this]
    have hWx : W x0 / 2 < W x := by
      have := hδ' (lt_of_lt_of_le h1 (min_le_right ε δ))
      linarith [abs_lt.mp this]
    have hfx0 : 0 < f x := by linarith
    have hWx0 : 0 < W x := by linarith
    exact ne_of_gt (mul_pos hfx0 hWx0)
  have hvol : 0 < volume (Ioo (x0 - min ε δ) (x0 + min ε δ)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hsupp : 0 < volume (Function.support (fun x => f x * W x)) :=
    lt_of_lt_of_le hvol (measure_mono hsub)
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hnn x) (le_of_lt (hWpos x))) hint]
  exact hsupp

end Sentinel
