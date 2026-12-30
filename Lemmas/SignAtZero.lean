module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

theorem Sentinel.sign_at_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {z : ℝ} {k : ℕ} (hk : 0 < k) (hlow : ∀ j : ℕ, j < k → iteratedDeriv j f z = 0) (hhi : iteratedDeriv k f z ≠ 0) : ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ → 0 < t ^ k * f (z + t) * iteratedDeriv k f z := by
  have hcontk : Continuous (iteratedDeriv k f) := hf.continuous_iteratedDeriv k le_top
  have hcontAt : ContinuousAt (iteratedDeriv k f) z := hcontk.continuousAt
  have heps : 0 < |iteratedDeriv k f z| / 2 := by
    have := abs_pos.mpr hhi
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt _ heps
  refine ⟨δ, hδpos, ?_⟩
  intro t htpos htabs
  have ht0 : t ≠ 0 := abs_pos.mp htpos
  have htz : z ∈ Set.uIcc z (z + t) := Set.left_mem_uIcc
  have hs : UniqueDiffOn ℝ (Set.uIcc z (z + t)) := by
    apply uniqueDiffOn_uIcc
    intro h
    apply ht0
    linarith
  have hcd : ContDiffOn ℝ (↑(k - 1) + 1) f (Set.uIcc z (z + t)) := by
    apply ContDiffOn.of_le (hf.contDiffOn)
    exact le_top
  have hxne : z ≠ z + t := by
    intro h
    apply ht0
    linarith
  obtain ⟨x', hx'mem, hx'eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (x := z + t) (x₀ := z) (n := k - 1) hxne hcd
  have hk1 : k - 1 + 1 = k := by omega
  have hT : ∀ n : ℕ, n < k → taylorWithinEval f n (Set.uIcc z (z + t)) z (z + t) = 0 := by
    intro n hn
    induction n with
    | zero =>
      simp [taylorWithinEval, taylorWithin, taylorCoeffWithin]
      simpa using hlow 0 hk
    | succ n ih =>
      rw [taylorWithinEval_succ]
      rw [ih (by omega)]
      rw [iteratedDerivWithin_eq_iteratedDeriv hs ((hf.contDiffAt).of_le le_top) htz]
      rw [hlow (n + 1) (by omega)]
      simp
  have hf_eq : f (z + t) = iteratedDeriv k f x' * t ^ k / (k.factorial : ℝ) := by
    have h := hx'eq
    rw [hk1] at h
    have hsub : z + t - z = t := by ring
    rw [hsub] at h
    rw [hT (k - 1) (by omega)] at h
    simpa using h
  have hx'dist : |x' - z| < |t| := by
    have hmem := hx'mem
    rcases lt_or_gt_of_ne ht0 with htneg | htpos'
    · have hmin : min z (z + t) = z + t := min_eq_right (by linarith)
      have hmax : max z (z + t) = z := max_eq_left (by linarith)
      rw [Set.uIoo, hmin, hmax] at hmem
      obtain ⟨h1, h2⟩ := hmem
      rw [abs_of_neg htneg, abs_lt]
      constructor <;> linarith
    · have hmin : min z (z + t) = z := min_eq_left (by linarith)
      have hmax : max z (z + t) = z + t := max_eq_right (by linarith)
      rw [Set.uIoo, hmin, hmax] at hmem
      obtain ⟨h1, h2⟩ := hmem
      rw [abs_of_pos htpos', abs_lt]
      constructor <;> linarith
  have hdist : dist x' z < δ := by
    rw [Real.dist_eq]
    exact lt_trans hx'dist htabs
  have hb := hδ hdist
  have hx'pos : 0 < iteratedDeriv k f x' * iteratedDeriv k f z := by
    rw [Real.dist_eq] at hb
    have ha := abs_pos.mpr hhi
    have h1 : -(|iteratedDeriv k f z| / 2) < iteratedDeriv k f x' - iteratedDeriv k f z :=
      (abs_lt.mp hb).1
    have h2 : iteratedDeriv k f x' - iteratedDeriv k f z < |iteratedDeriv k f z| / 2 :=
      (abs_lt.mp hb).2
    rcases lt_or_gt_of_ne hhi with hneg | hpos2
    · have hnegabs : |iteratedDeriv k f z| = -iteratedDeriv k f z := abs_of_neg hneg
      rw [hnegabs] at h1 h2
      nlinarith
    · have hposabs : |iteratedDeriv k f z| = iteratedDeriv k f z := abs_of_pos hpos2
      rw [hposabs] at h1 h2
      nlinarith
  rw [hf_eq]
  have htk2 : 0 < t ^ k * t ^ k := by
    have htkne : t ^ k ≠ 0 := pow_ne_zero k ht0
    have : 0 < (t ^ k) ^ 2 := sq_pos_of_ne_zero htkne
    have heq : t ^ k * t ^ k = (t ^ k) ^ 2 := by ring
    rw [heq]
    exact this
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  have hfinal : t ^ k * (iteratedDeriv k f x' * t ^ k / (k.factorial : ℝ)) *
      iteratedDeriv k f z =
      (t ^ k * t ^ k) * (iteratedDeriv k f x' * iteratedDeriv k f z) /
        (k.factorial : ℝ) := by ring
  rw [hfinal]
  exact div_pos (mul_pos htk2 hx'pos) hfac
