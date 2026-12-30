module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ExposureCalculus

@[expose] public section

open Set
namespace Sentinel

private theorem fixedResidual_deriv (B : ℝ → ℝ) (a x w : ℝ) (hw : 0 < w) :
    HasDerivAt (residual B a x) ((w^2 + 4*w - 4*x^2)/(8*w^2)) w := by
  have hI : HasDerivAt (fun y : ℝ => y) 1 w := hasDerivAt_id w
  have hP : HasDerivAt (fun y : ℝ => 2*y) 2 w := by
    simpa using hI.const_mul (2 : ℝ)
  have hQ := (hasDerivAt_const w (x^2)).div hP (mul_ne_zero (by norm_num) hw.ne')
  have hD := (((hasDerivAt_const w (Real.log (|B x| / |a|))).add
    ((Real.hasDerivAt_log hw.ne').div_const 2)).add hQ).add (hI.div_const 8)
  convert hD using 1
  · rfl
  · change (w^2 + 4*w - 4*x^2)/(8*w^2) = (0 + w⁻¹ / 2) +
      (0 * (2*w) - x^2 * 2)/(2*w)^2 + 1/8
    field_simp [hw.ne']
    ring

private def spotRoots (B : ℝ → ℝ) (a x : ℝ) : Set ℝ :=
  {w | 0 < w ∧ exposure B a w x = 0}

private theorem spot_gap (B : ℝ → ℝ) (a x : ℝ) (ha : a ≠ 0)
    {u v : ℝ} (hu : u ∈ spotRoots B a x) (hv : v ∈ spotRoots B a x) (huv : u < v) :
    ∃ p ∈ Ioo u v, 0 < p ∧ p^2 + 4*p - 4*x^2 = 0 := by
  change 0 < u ∧ exposure B a u x = 0 at hu
  change 0 < v ∧ exposure B a v x = 0 at hv
  have hru := ((exposure_calculus B a).2 ha hu.1).1 hu.2 |>.2
  have hrv := ((exposure_calculus B a).2 ha hv.1).1 hv.2 |>.2
  have hC : ContinuousOn (residual B a x) (Icc u v) := fun y hy =>
    (fixedResidual_deriv B a x y (hu.1.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hdp⟩ := exists_deriv_eq_zero huv hC (hru.trans hrv.symm)
  have hp0 := hu.1.trans hp.1
  rw [(fixedResidual_deriv B a x p hp0).deriv] at hdp
  exact ⟨p, hp, hp0, by simpa using (div_eq_iff (by positivity : 8*p^2 ≠ 0)).1 hdp⟩

private theorem spot_no_three (B : ℝ → ℝ) (a x : ℝ) (ha : a ≠ 0) {u v z : ℝ}
    (hu : u ∈ spotRoots B a x) (hv : v ∈ spotRoots B a x) (hz : z ∈ spotRoots B a x)
    (huv : u < v) (hvz : v < z) : False := by
  obtain ⟨p, hp, hp0, he₁⟩ := spot_gap B a x ha hu hv huv
  obtain ⟨q, hq, hq0, he₂⟩ := spot_gap B a x ha hv hz hvz
  have hpos : 0 < (q - p) * (q + p + 4) := mul_pos (sub_pos.mpr (hp.2.trans hq.1)) (by linarith)
  nlinarith

private theorem spot_two (B : ℝ → ℝ) (a x : ℝ) (ha : a ≠ 0) :
    (spotRoots B a x).Finite ∧ (spotRoots B a x).ncard ≤ 2 := by
  let S := spotRoots B a x
  change S.Finite ∧ S.ncard ≤ 2
  have hpair {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) : S ⊆ {u,v} := by
    intro z hz
    rcases lt_trichotomy z u with h | rfl | h
    · exact (spot_no_three B a x ha hz hu hv h huv).elim
    · simp
    · rcases lt_trichotomy z v with h' | rfl | h'
      · exact (spot_no_three B a x ha hu hz hv h h').elim
      · simp
      · exact (spot_no_three B a x ha hu hv hz huv h').elim
  by_cases he : S.Nonempty
  · obtain ⟨u, hu⟩ := he
    by_cases hE : ∃ v ∈ S, u ≠ v
    · obtain ⟨v, hv, huv⟩ := hE
      have hs : S ⊆ {u,v} := by
        rcases lt_or_gt_of_ne huv with h | h
        · exact hpair hu hv h
        · simpa only [pair_comm v u] using hpair hv hu h
      have hf : ({u,v} : Set ℝ).Finite := (finite_singleton v).insert u
      have hn : ({u,v} : Set ℝ).ncard ≤ 2 := by
        simpa only [ncard_singleton] using ncard_insert_le u ({v} : Set ℝ)
      exact ⟨hf.subset hs, (ncard_le_ncard hs hf).trans hn⟩
    · have hs : S ⊆ {u} := by
        intro v hv
        exact mem_singleton_iff.mpr (not_ne_iff.mp (fun h => hE ⟨v, hv, h.symm⟩))
      exact ⟨(finite_singleton u).subset hs,
        (ncard_le_ncard hs (finite_singleton u)).trans (by simp)⟩
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

private theorem spot_center_one (B : ℝ → ℝ) (a : ℝ) (ha : a ≠ 0) :
    (spotRoots B a 0).Finite ∧ (spotRoots B a 0).ncard ≤ 1 := by
  let S := spotRoots B a 0
  change S.Finite ∧ S.ncard ≤ 1
  have hnot {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) : False := by
    obtain ⟨p, _, hp, he⟩ := spot_gap B a 0 ha hu hv huv
    nlinarith [sq_nonneg p]
  by_cases he : S.Nonempty
  · obtain ⟨u, hu⟩ := he
    have hs : S ⊆ {u} := by
      intro v hv
      rcases lt_trichotomy v u with h | rfl | h
      · exact (hnot hv hu h).elim
      · simp
      · exact (hnot hu hv h).elim
    exact ⟨(finite_singleton u).subset hs,
      (ncard_le_ncard hs (finite_singleton u)).trans (by simp)⟩
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

theorem fixed_event_bounds (B : ℝ → ℝ) (a L R : ℝ) (ha : a ≠ 0) : ((Sentinel.boundaryEvents B a L R).Finite ∧ (Sentinel.boundaryEvents B a L R).ncard ≤ 4) ∧ ((Sentinel.centeredEvents B a L R).Finite ∧ (Sentinel.centeredEvents B a L R).ncard ≤ 1) := by
  have hboundary : boundaryEvents B a L R = spotRoots B a L ∪ spotRoots B a R := by
    ext w
    exact and_or_left
  rw [hboundary]
  obtain ⟨hL, hLn⟩ := spot_two B a L ha
  obtain ⟨hR, hRn⟩ := spot_two B a R ha
  obtain ⟨hC, hCn⟩ := spot_center_one B a ha
  have hc : centeredEvents B a L R ⊆ spotRoots B a 0 := fun _ h => ⟨h.1, h.2.2.2⟩
  exact ⟨⟨hL.union hR, (ncard_union_le _ _).trans (by omega)⟩,
    ⟨hC.subset hc, (ncard_le_ncard hc hC).trans hCn⟩⟩
end Sentinel
