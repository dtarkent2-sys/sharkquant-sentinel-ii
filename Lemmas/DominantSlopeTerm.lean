module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.BackgroundExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

open Set Filter Topology

private theorem mSlope (x b p : ℝ) (hx : 1 ≤ x) (h : x * (b^2 - 4*p^2) - 4*b*p = 0) : 0 ≤ 2*b*(2*b+p) := by
  by_contra! he
  have hbp : b*p < 0 := by nlinarith [sq_nonneg b]
  have hl : b^2-4*p^2 < 0 := by nlinarith [sq_nonneg (p+b)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) hl.le, sq_nonneg (p+b)]

private def keyLT (a b A B : ℝ) : Prop := a < A ∨ (a = A ∧ b < B)

private theorem lower_exp_decay (a b A B : ℝ) (hlt : keyLT a b A B)
    (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * Real.exp (a*x^2+b*x-(A*x^2+B*x))) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbound⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, a*x^2+b*x-(A*x^2+B*x) ≤ -c*x := by
    rcases hlt with ha | ⟨rfl, hb⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      have hd := sub_pos.mpr ha
      filter_upwards [eventually_ge_atTop ((b-B+1)/(A-a)), eventually_ge_atTop (0 : ℝ)] with x hx hx0
      have hx' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hx) hx0
      linarith
    · refine ⟨B-b, sub_pos.mpr hb, Eventually.of_forall fun x => ?_⟩
      exact le_of_eq (by ring)
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simpa only [Polynomial.eval_add, add_mul, add_zero] using ihp.add ihq
  | monomial n d =>
    have hmajor : Tendsto (fun x : ℝ => x^n * Real.exp (-c*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
    have hsmall : Tendsto (fun x : ℝ => x^n * Real.exp (a*x^2+b*x-(A*x^2+B*x))) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hmajor
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le
      · filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x h hx
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (pow_nonneg hx _)
    simpa only [Polynomial.eval_monomial, mul_assoc, mul_zero] using hsmall.const_mul d

private theorem leading_not_zero (p : Polynomial ℝ) (hp : p ≠ 0) (d : ℝ) (hd : d ≠ 0)
    (h : Tendsto (fun x : ℝ => d * p.eval x) atTop (𝓝 0)) : False := by
  have hlead := p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (Polynomial.X ^ p.natDegree)
    (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp])
  have h₁ : Tendsto (fun x : ℝ => d * p.eval x / x^p.natDegree) atTop (𝓝 (d * p.leadingCoeff)) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.leadingCoeff_X_pow, div_one,
      mul_div_assoc] using hlead.const_mul d
  have h₂ : Tendsto (fun x : ℝ => d * p.eval x / x^p.natDegree) atTop (𝓝 0) := by
    simpa only [inv_pow, div_eq_mul_inv, zero_mul] using
      h.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow p.natDegree)
  exact (mul_ne_zero hd (Polynomial.leadingCoeff_ne_zero.mpr hp)) (tendsto_nhds_unique h₁ h₂)

private theorem qexp_independent_tail {k : ℕ} (α β : Fin k → ℝ) (p : Fin k → Polynomial ℝ)
    (hk : Function.Injective (fun i => (α i, β i))) (hp : ∀ i, p i ≠ 0)
    (b : Fin k → ℝ) (r : ℝ) (h : ∀ x > r, (∑ i, b i * Sentinel.qexp (α i) (β i) (p i) x) = 0) :
    ∀ i, b i = 0 := by
  classical
  intro i
  by_contra hi
  let s := Finset.univ.filter fun j => b j ≠ 0
  obtain ⟨u, hu, hα⟩ := s.exists_max_image α ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let t := s.filter fun j => α j = α u
  obtain ⟨m, hm, hβ⟩ := t.exists_max_image β ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hms, hmu⟩ := Finset.mem_filter.mp hm
  have hbm : b m ≠ 0 := (Finset.mem_filter.mp hms).2
  let f := fun (j : Fin k) (x : ℝ) =>
    b j * Sentinel.qexp (α j) (β j) (p j) x / Real.exp (α m*x^2+β m*x)
  have hf : ∀ j ∈ Finset.univ.erase m, Tendsto (f j) atTop (𝓝 0) := by
    intro j hj
    by_cases hbj : b j = 0
    · simpa only [f, hbj, zero_mul, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
    have hlt : keyLT (α j) (β j) (α m) (β m) := by
      rcases (hα j hjs).lt_or_eq with ha | ha
      · exact Or.inl (ha.trans_eq hmu.symm)
      have he := ha.trans hmu.symm
      refine Or.inr ⟨he, (hβ j (Finset.mem_filter.mpr ⟨hjs, ha⟩)).lt_of_ne ?_⟩
      intro hb
      exact (Finset.mem_erase.mp hj).1 (hk (Prod.ext he hb))
    simpa only [f, Sentinel.qexp, mul_div_assoc, Real.exp_sub, mul_zero] using
      (lower_exp_decay _ _ _ _ hlt (p j)).const_mul (b j)
  have hs : Tendsto (fun x => -(∑ j ∈ Finset.univ.erase m, f j x)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, neg_zero] using
      (tendsto_finsetSum (f := f) (a := fun _ => (0 : ℝ)) (Finset.univ.erase m) hf).neg
  apply leading_not_zero (p m) (hp m) (b m) hbm
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop r] with x hx
  have hsum : (∑ j, f j x) = 0 := by
    simp only [f, div_eq_mul_inv, ← Finset.sum_mul, h x hx, zero_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m)] at hsum
  have hfm : f m x = b m * (p m).eval x := by
    simp only [f, Sentinel.qexp, ← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  rw [hfm, add_comm] at hsum
  exact neg_eq_of_add_eq_zero_left hsum

private theorem normalize_qexp {m d : ℕ} (α β : Fin m → ℝ) (p : Fin m → Polynomial ℝ)
    (hd : ∀ i, (p i).natDegree ≤ d) :
    ∃ (k : ℕ) (A C : Fin k → ℝ) (P : Fin k → Polynomial ℝ),
      k ≤ m ∧ Function.Injective (fun i => (A i, C i)) ∧
      (∀ i, P i ≠ 0 ∧ (P i).natDegree ≤ d ∧ ∃ a, A i = α a ∧ C i = β a) ∧
      (∀ x, (∑ i, Sentinel.qexp (α i) (β i) (p i) x) = ∑ i, Sentinel.qexp (A i) (C i) (P i) x) := by
  classical
  let f := fun i => (α i, β i)
  let s := Finset.univ.image f
  let P := fun z => ∑ i with f i = z, p i
  let t := s.filter fun z => P z ≠ 0
  let e := t.equivFin.symm
  refine ⟨t.card, fun i => (e i).val.1, fun i => (e i).val.2, fun i => P (e i).val, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · exact fun i j h => e.injective (Subtype.ext h)
  · intro i
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp (e i).property
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
    exact ⟨hp, Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => hd j), a,
      congrArg Prod.fst ha.symm, congrArg Prod.snd ha.symm⟩
  · intro x
    let g := fun z : ℝ × ℝ => Sentinel.qexp z.1 z.2 (P z) x
    have hmap : ∀ i ∈ Finset.univ, f i ∈ s := fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    calc
      _ = ∑ z ∈ s, g z := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [g, Sentinel.qexp, P, Polynomial.eval_finsetSum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have he := (Finset.mem_filter.mp hi).2
        rw [show α i = z.1 from congrArg Prod.fst he, show β i = z.2 from congrArg Prod.snd he]
      _ = ∑ z ∈ t, g z := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro z hz hn
        have h : P z = 0 := by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hz,h⟩)
        simp [g, Sentinel.qexp, h]
      _ = ∑ z : t, g z := (Finset.sum_coe_sort t g).symm
      _ = _ := (Equiv.sum_comp e (fun z : t => g z)).symm

theorem Sentinel.offM_ne_zero {n : ℕ} (c μ t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (hn : Sentinel.background c μ t ≠ 0) : Sentinel.offM (Sentinel.background c μ t) ≠ 0 := by
  intro h
  let B := Sentinel.background c μ t
  let F := fun x : ℝ => Real.exp (2*x) * B x
  have hB := (Sentinel.background_expansions c μ t ht).1.differentiable (by simp)
  have hd (x : ℝ) : HasDerivAt (fun y => F y ^ 2) (Real.exp (2*x)^2 * (2*B x*(2*B x+deriv B x))) x := by
    convert ((((hasDerivAt_id' x).const_mul (2:ℝ)).exp.mul (hB x).hasDerivAt).pow 2) using 1
    simp [B]; ring
  have hm : MonotoneOn (fun y => F y ^ 2) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact mul_nonneg (sq_nonneg _) (mSlope _ _ _ (interior_subset hx) (congrFun h x))
  have hl : Tendsto F atTop (𝓝 0) := by
    let g := fun i (x : ℝ) => 2*x + (-((x-μ i)^2)/(2*t i))
    have hh (i : Fin n) : Tendsto (g i) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
      filter_upwards [eventually_ge_atTop (2*μ i),eventually_ge_atTop (24*t i)] with x hx hy
      have hp := ht i
      have hx0 : 0 ≤ x := by linarith
      have hs : 6*t i*x ≤ (x-μ i)^2 := by nlinarith [mul_le_mul_of_nonneg_right hy hx0, mul_le_mul_of_nonneg_right hx hx0, sq_nonneg (μ i)]
      change 2*x + _ ≤ -x
      have H : -((x-μ i)^2)/(2*t i) ≤ -3*x := (div_le_iff₀ (by positivity : 0 < 2*t i)).mpr (by nlinarith)
      linarith
    have H := tendsto_finsetSum (f := fun i x => c i * Real.exp (g i x)) (a := fun _ => (0:ℝ)) Finset.univ (fun i _ => by simpa using (Real.tendsto_exp_atBot.comp (hh i)).const_mul (c i))
    simp only [Finset.sum_const_zero] at H
    refine H.congr' (Eventually.of_forall fun x => ?_)
    simp only [F,B,Sentinel.background,Finset.mul_sum,g,Real.exp_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht0 (x : ℝ) (hx : 1 < x) : B x = 0 := by
    have H := ge_of_tendsto (hl.pow 2) (b := F x ^ 2) (by filter_upwards [eventually_ge_atTop x] with y hy; exact hm hx.le (hx.le.trans hy) hy)
    have he : F x = 0 := by nlinarith [sq_nonneg (F x)]
    exact (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)
  obtain ⟨α,β,p,hp,he⟩ := (Sentinel.background_expansions c μ t ht).2.1
  obtain ⟨k,A,C,P,hkm,hk,hP,hf⟩ := normalize_qexp α β p (d := 0) (fun i => (hp i).2)
  have hz := qexp_independent_tail A C P hk (fun i => (hP i).1) (fun _ => 1) 1 (by
    intro x hx
    have h1 : (∑ i, Sentinel.qexp (A i) (C i) (P i) x) = B x := by
      rw [← hf x, ← he x]
    simp only [one_mul]
    rw [h1]
    exact ht0 x hx)
  apply hn
  funext x
  rw [he x, hf x]
  exact Finset.sum_eq_zero fun i _ => (one_ne_zero (hz i)).elim
