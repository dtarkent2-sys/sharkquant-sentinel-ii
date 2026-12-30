module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.BackgroundExp
public import Lemmas.QexpZeroBound
public import Lemmas.CompactContinuation
public import Lemmas.ExposureCalculus

@[expose] public section

open Set Sentinel Filter

private theorem slice_zeros {n : ℕ} (c μ t : Fin n → ℝ) (a w : ℝ) (ht : ∀ i, 0 < t i) (hw : 0 < w)
    (hn : Sentinel.exposure (Sentinel.background c μ t) a w ≠ 0) :
    (Sentinel.zeros (Sentinel.exposure (Sentinel.background c μ t) a w)).Finite := by
  let C : Fin (n+1) → ℝ := Fin.cons (a / Real.sqrt w * Real.exp (-(w/8))) c
  let M : Fin (n+1) → ℝ := Fin.cons (0:ℝ) μ
  let T : Fin (n+1) → ℝ := Fin.cons w t
  have ht' : ∀ i, 0 < T i := by intro i; cases i using Fin.cases <;> simp [T,ht,hw]
  have he : Sentinel.exposure (Sentinel.background c μ t) a w = Sentinel.background C M T := by
    funext x
    simp only [Sentinel.exposure,Sentinel.background,Fin.sum_univ_succ,C,M,T,Fin.cons_zero,Fin.cons_succ,sub_zero]
    rw [sub_eq_add_neg (-(x^2)/(2*w)),Real.exp_add]
    ring
  obtain ⟨α,β,p,hp,h⟩ := (Sentinel.background_expansions C M T ht').2.1
  have hne : (fun x : ℝ => ∑ i : Fin (n+1), Sentinel.qexp (α i) (β i) (p i) x) ≠ 0 := by
    intro e
    apply hn
    rw [he]
    funext x
    rw [h x]
    exact congrFun e x
  have hz := Sentinel.qexp_zero_bound α β p (fun i => (hp i).1) (fun i => (hp i).2) hne
  have hfun : (fun x : ℝ => ∑ i : Fin (n+1), Sentinel.qexp (α i) (β i) (p i) x) =
      Sentinel.exposure (Sentinel.background c μ t) a w := by
    funext x
    rw [he, h x]
  rw [← hfun]
  exact hz.1

theorem Sentinel.event_free_flip_count {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (ht : ∀ i, 0 < t i) (hLR : L < R) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hE : Disjoint (Set.uIcc u v) (Sentinel.events (Sentinel.background c μ t) a L R)) : Sentinel.flipCount (Sentinel.background c μ t) a L R u = Sentinel.flipCount (Sentinel.background c μ t) a L R v := by
  let B := background c μ t
  let f := exposure B a
  let g := fun w x => deriv B x - x / w * gauss a w x
  let D := {p : ℝ × ℝ | 0 < p.1}
  have hB : ContDiff ℝ ⊤ B := (background_expansions c μ t ht).1
  have hc : ContinuousOn (fun p : ℝ × ℝ => gauss a p.1 p.2) D := by
    intro p hp
    have hw : 0 < p.1 := hp
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.div continuousAt_fst.sqrt (Real.sqrt_ne_zero'.mpr hw)).mul
      ((((continuousAt_snd.pow 2).neg.div (continuousAt_const.mul continuousAt_fst) (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hw.ne')).sub (continuousAt_fst.div_const 8)).rexp)
  have hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) D := (hB.continuous.comp continuous_snd).continuousOn.add hc
  have hq : ContinuousOn (fun p : ℝ × ℝ => p.2 / p.1) D := continuous_snd.continuousOn.div₀ continuous_fst.continuousOn (fun p hp => (show 0 < p.1 from hp).ne')
  have hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) D :=
    ((hB.continuous_deriv le_top).comp continuous_snd).continuousOn.sub (hq.mul hc)
  have hd : ∀ w > 0, ∀ x, HasDerivAt (f w) (g w x) x := fun w hw x => (exposure_calculus B a).1 hw (hB.differentiable (by simp) x)
  have hk : ContinuousOn (flipCount B a L R) (uIcc u v) := by
    intro w hw
    have hw0 : 0 < w := (lt_min hu hv).trans_le hw.1
    have he := disjoint_left.mp hE hw
    have hl : f w L ≠ 0 := fun e => he (Or.inr ⟨hw0,Or.inl e⟩)
    have hr : f w R ≠ 0 := fun e => he (Or.inr ⟨hw0,Or.inr e⟩)
    have hz := slice_zeros c μ t a w ht hw0 (fun e => hl (congrFun e L))
    have hs : ∀ x ∈ Ioo L R, f w x = 0 → g w x ≠ 0 := fun x hx e h => he (Or.inl ⟨hw0,x,hx,e,(hd w hw0 x).deriv.trans h⟩)
    have hloc : flipCount B a L R =ᶠ[nhds w] fun _ => flipCount B a L R w := compact_flip_continuation f g L R w hLR hw0 hf hg hd hl hr (hz.inter_of_right _) hs
    exact hloc.continuousAt.continuousWithinAt
  exact (isPreconnected_uIcc.image _ hk).subsingleton (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
