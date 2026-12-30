module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

open scoped BigOperators

private lemma exp_hasDerivAt (a : ℝ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (a * t)) (Real.exp (a * y) * a) y := by
  have h1 : HasDerivAt (fun t : ℝ => a * t) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (a * y)).comp y h1

private lemma deriv_exp_mul (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (lam0 y : ℝ) :
    deriv (fun t : ℝ => Real.exp (-lam0 * t) * g t) y =
      Real.exp (-lam0 * y) * (deriv g y - lam0 * g y) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-lam0 * t))
      (Real.exp (-lam0 * y) * (-lam0)) y := exp_hasDerivAt (-lam0) y
  have h2 : HasDerivAt g (deriv g y) y :=
    ((hg.contDiffAt).differentiableAt (by simp)).hasDerivAt
  have hp : HasDerivAt ((fun t : ℝ => Real.exp (-lam0 * t)) * g)
      (Real.exp (-lam0 * y) * (-lam0) * g y + Real.exp (-lam0 * y) * deriv g y) y :=
    h1.mul h2
  change deriv ((fun t : ℝ => Real.exp (-lam0 * t)) * g) y =
    Real.exp (-lam0 * y) * (deriv g y - lam0 * g y)
  rw [hp.deriv]
  ring

private lemma deriv_expSum {ι : Type*} (T : Finset ι) (lam c : ι → ℝ) (y : ℝ) :
    deriv (fun y : ℝ => ∑ j ∈ T, c j * Real.exp (lam j * y)) y =
      ∑ j ∈ T, c j * lam j * Real.exp (lam j * y) := by
  rw [deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hd : HasDerivAt (fun t : ℝ => c j * Real.exp (lam j * t))
        (c j * (Real.exp (lam j * y) * lam j)) y :=
      (exp_hasDerivAt (lam j) y).const_mul (c j)
    rw [hd.deriv]
    ring
  · intro j hj
    exact ((exp_hasDerivAt (lam j) y).const_mul (c j)).differentiableAt

private lemma contDiff_expSum {ι : Type*} (T : Finset ι) (lam c : ι → ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ => ∑ i ∈ T, c i * Real.exp (lam i * y)) := by
  apply ContDiff.sum
  intro i hi
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma rolle_step {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (lam0 : ℝ)
    (s : Finset ℝ) (b : ℝ → ℕ)
    (hpos : ∀ z ∈ s, 0 < b z)
    (hjet : ∀ z ∈ s, ∀ k : ℕ, k < b z → iteratedDeriv k g z = 0)
    (hne : s.Nonempty) :
    ∃ (s' : Finset ℝ) (b' : ℝ → ℕ),
      (∀ z ∈ s', z ≤ s.max' hne) ∧
      (∑ z ∈ s', b' z ≥ (∑ z ∈ s, b z) - 1) ∧
      (∀ z ∈ s', ∀ k : ℕ, k < b' z →
        iteratedDeriv k (fun y : ℝ => deriv g y - lam0 * g y) z = 0) := by
  revert hpos hjet hne
  have hdg : ContDiff ℝ ⊤ (deriv g) := by simpa using hg.deriv' (n := ⊤)
  induction s using Finset.induction_on_max with
  | empty =>
    intro hpos hjet hne
    exact absurd hne (Finset.not_nonempty_empty)
  | insert a t hlt ih =>
    intro hpos hjet hne
    have ha_not_t : a ∉ t := by
      intro h
      have := hlt a h
      exact lt_irrefl _ this
    have hpa : 0 < b a := hpos a (Finset.mem_insert_self a t)
    have hjet_a : ∀ k : ℕ, k < b a - 1 →
        iteratedDeriv k (fun y : ℝ => deriv g y - lam0 * g y) a = 0 := by
      intro k hk
      have hlin : iteratedDeriv k (fun y : ℝ => deriv g y - lam0 * g y) a =
          iteratedDeriv k (deriv g) a - lam0 * iteratedDeriv k g a := by
        have hsub := iteratedDeriv_sub (n := k) (x := a) (f := deriv g)
          (g := fun y : ℝ => lam0 * g y)
          ((hdg.contDiffAt).of_le le_top)
          (((contDiff_const.mul hg).contDiffAt).of_le le_top)
        rw [iteratedDeriv_const_mul lam0 ((hg.contDiffAt).of_le le_top)] at hsub
        exact hsub
      rw [hlin, ← iteratedDeriv_succ']
      have h1 : iteratedDeriv (k + 1) g a = 0 := hjet a (Finset.mem_insert_self a t) (k + 1) (by omega)
      have h2 : iteratedDeriv k g a = 0 := hjet a (Finset.mem_insert_self a t) k (by omega)
      rw [h1, h2, mul_zero, sub_zero]
    by_cases ht : t.Nonempty
    · obtain ⟨s1, b1, hbound1, hsum1, hjet1⟩ := ih
        (fun z hz => hpos z (Finset.mem_insert_of_mem hz))
        (fun z hz k hk => hjet z (Finset.mem_insert_of_mem hz) k hk) ht
      have hya : t.max' ht < a := hlt (t.max' ht) (Finset.max'_mem t ht)
      have hgy : g (t.max' ht) = 0 := by
        have hb : 0 < b (t.max' ht) := hpos _ (Finset.mem_insert_of_mem (Finset.max'_mem t ht))
        have := hjet (t.max' ht) (Finset.mem_insert_of_mem (Finset.max'_mem t ht)) 0 hb
        simpa using this
      have hga : g a = 0 := by
        have := hjet a (Finset.mem_insert_self a t) 0 hpa
        simpa using this
      have hcontF : ContinuousOn (fun y : ℝ => Real.exp (-lam0 * y) * g y) (Set.Icc (t.max' ht) a) := by
        apply Continuous.continuousOn
        fun_prop
      have hFy : Real.exp (-lam0 * t.max' ht) * g (t.max' ht) =
          Real.exp (-lam0 * a) * g a := by rw [hgy, hga, mul_zero, mul_zero]
      obtain ⟨w0, hw0mem, hw0deriv⟩ := exists_deriv_eq_zero hya hcontF hFy
      have hyw0 : t.max' ht < w0 := hw0mem.1
      have hw0a : w0 < a := hw0mem.2
      have hhw0 : (fun y : ℝ => deriv g y - lam0 * g y) w0 = 0 := by
        rw [deriv_exp_mul g hg lam0 w0] at hw0deriv
        have hexp : Real.exp (-lam0 * w0) ≠ 0 := Real.exp_ne_zero _
        exact (mul_eq_zero.mp hw0deriv).resolve_left hexp
      have hnota : a ∉ s1 := by
        intro h
        have := hbound1 a h
        linarith
      have hnotw : w0 ∉ s1 := by
        intro h
        have := hbound1 w0 h
        linarith
      have hw0ne : w0 ≠ a := by linarith
      refine ⟨insert a (insert w0 s1),
        fun z => if z = a then b a - 1 else if z = w0 then 1 else b1 z, ?_, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with hza | hz
        · rw [hza]
          exact Finset.le_max' _ a (Finset.mem_insert_self a t)
        · rw [Finset.mem_insert] at hz
          rcases hz with hzw | hz
          · rw [hzw]
            exact le_trans (le_of_lt hw0a)
              (Finset.le_max' (insert a t) a (Finset.mem_insert_self a t))
          · exact le_trans (le_trans (hbound1 z hz) (le_of_lt hya))
              (Finset.le_max' (insert a t) a (Finset.mem_insert_self a t))
      · have ha_not_ins : a ∉ insert w0 s1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨by linarith, hnota⟩
        have hw_not : w0 ∉ s1 := hnotw
        have hs1_eq : ∑ x ∈ s1, (if x = a then b a - 1 else if x = w0 then 1 else b1 x)
            = ∑ x ∈ s1, b1 x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxa : x ≠ a := by intro h; subst x; exact hnota hx
          have hxw : x ≠ w0 := by intro h; subst x; exact hnotw hx
          simp [hxa, hxw]
        rw [Finset.sum_insert ha_not_ins, Finset.sum_insert hw_not,
          Finset.sum_insert ha_not_t, hs1_eq]
        have h1 : (if a = a then b a - 1 else if a = w0 then 1 else b1 a) = b a - 1 := by simp
        have h2 : (if w0 = a then b a - 1 else if w0 = w0 then 1 else b1 w0) = 1 := by
          rw [if_neg hw0ne]; simp
        rw [h1, h2]
        have hba : 1 ≤ b a := hpa
        have hTpos : 1 ≤ ∑ z ∈ t, b z := by
          have hps := Finset.sum_pos (fun z hz => hpos z (Finset.mem_insert_of_mem hz)) ht
          omega
        omega
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with hza | hz
        · rw [hza]
          intro k hk
          have : k < b a - 1 := by simpa using hk
          exact hjet_a k this
        · rw [Finset.mem_insert] at hz
          rcases hz with hzw | hz
          · rw [hzw]
            intro k hk
            dsimp only at hk
            simp only [if_true, if_neg hw0ne] at hk
            have hk0 : k = 0 := by omega
            subst hk0
            simpa using hhw0
          · intro k hk
            dsimp only at hk
            have hxa : z ≠ a := by intro h; subst z; exact hnota hz
            have hxw : z ≠ w0 := by intro h; subst z; exact hnotw hz
            have hb1 : (if z = a then b a - 1 else if z = w0 then 1 else b1 z) = b1 z := by
              simp [hxa, hxw]
            rw [hb1] at hk
            exact hjet1 z hz k hk
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      refine ⟨{a}, fun z => if z = a then b a - 1 else 0, ?_, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_singleton] at hz
        rw [hz]
        exact Finset.le_max' (insert a t) a (Finset.mem_insert_self a t)
      · have hsum_t0 : ∑ z ∈ insert a t, b z = b a := by
          rw [Finset.sum_insert ha_not_t]
          have : ∑ z ∈ t, b z = 0 := by rw [ht0]; simp
          rw [this, add_zero]
        rw [hsum_t0]
        simp
      · intro z hz
        rw [Finset.mem_singleton] at hz
        rw [hz]
        intro k hk
        simp only [if_true] at hk
        exact hjet_a k hk

private lemma deriv_sub_expSum_insert {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (lam c : ι → ℝ) (a : ι) (ha : a ∉ T) (y : ℝ) :
    deriv (fun y : ℝ => ∑ i ∈ insert a T, c i * Real.exp (lam i * y)) y -
        lam a * (∑ i ∈ insert a T, c i * Real.exp (lam i * y)) =
      ∑ i ∈ T, c i * (lam i - lam a) * Real.exp (lam i * y) := by
  rw [deriv_expSum (insert a T) lam c y]
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_insert ha]
  have hzero : c a * lam a * Real.exp (lam a * y) -
      lam a * (c a * Real.exp (lam a * y)) = 0 := by ring
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma expJet_rolle_finset {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (hlam : Function.Injective lam) (T : Finset ι) :
    ∀ (c : ι → ℝ) (s : Finset ℝ) (b : ℝ → ℕ),
      (∀ z ∈ s, 0 < b z) →
      (∀ z ∈ s, ∀ k : ℕ, k < b z →
        iteratedDeriv k (fun y : ℝ => ∑ i ∈ T, c i * Real.exp (lam i * y)) z = 0) →
      T.card ≤ ∑ z ∈ s, b z → ∀ i ∈ T, c i = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      intro c s b hpos hjet hsum i hi
      exact absurd hi (by simp)
  | insert a T ha ih =>
      intro c s b hpos hjet hsum i hi
      have hcardpos : 0 < (insert a T).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_insert_self a T⟩
      have hsumpos : 0 < ∑ z ∈ s, b z := lt_of_lt_of_le hcardpos hsum
      have hne : s.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hs0
        rw [hs0] at hsumpos
        simp at hsumpos
      have hcont : ContDiff ℝ ⊤
          (fun y : ℝ => ∑ i ∈ insert a T, c i * Real.exp (lam i * y)) :=
        contDiff_expSum (insert a T) lam c
      obtain ⟨s1, b1, hbound1, hsum1, hjet1⟩ :=
        rolle_step hcont (lam a) s b hpos hjet hne
      let s2 : Finset ℝ := s1.filter (fun z => 0 < b1 z)
      have hpos2 : ∀ z ∈ s2, 0 < b1 z := by
        intro z hz
        exact (Finset.mem_filter.mp hz).2
      have hjet2 : ∀ z ∈ s2, ∀ k : ℕ, k < b1 z →
          iteratedDeriv k (fun y : ℝ =>
            deriv (fun y : ℝ => ∑ i ∈ insert a T, c i * Real.exp (lam i * y)) y -
              lam a * (∑ i ∈ insert a T, c i * Real.exp (lam i * y))) z = 0 := by
        intro z hz k hk
        exact hjet1 z (Finset.mem_filter.mp hz).1 k hk
      have hfun_eq : (fun y : ℝ =>
            deriv (fun y : ℝ => ∑ i ∈ insert a T, c i * Real.exp (lam i * y)) y -
              lam a * (∑ i ∈ insert a T, c i * Real.exp (lam i * y)))
          = fun y : ℝ => ∑ i ∈ T, (c i * (lam i - lam a)) * Real.exp (lam i * y) := by
        funext y
        exact deriv_sub_expSum_insert T lam c a ha y
      have hjet2' : ∀ z ∈ s2, ∀ k : ℕ, k < b1 z →
          iteratedDeriv k (fun y : ℝ =>
            ∑ i ∈ T, (c i * (lam i - lam a)) * Real.exp (lam i * y)) z = 0 := by
        intro z hz k hk
        have := hjet2 z hz k hk
        rwa [hfun_eq] at this
      have hsum_s2 : ∑ z ∈ s2, b1 z = ∑ z ∈ s1, b1 z := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hxnot
        have hnot : ¬ 0 < b1 x := by
          intro hb
          exact hxnot (Finset.mem_filter.mpr ⟨hx, hb⟩)
        omega
      have hcardins : (insert a T).card = T.card + 1 :=
        Finset.card_insert_of_notMem ha
      have hsum2 : T.card ≤ ∑ z ∈ s2, b1 z := by
        rw [hsum_s2]
        omega
      have hTzero_mul : ∀ i ∈ T, c i * (lam i - lam a) = 0 :=
        ih (fun i => c i * (lam i - lam a)) s2 b1 hpos2 hjet2' hsum2
      have hTzero : ∀ i ∈ T, c i = 0 := by
        intro i hiT
        have hci := hTzero_mul i hiT
        have hne_ia : i ≠ a := by
          intro h
          subst i
          exact ha hiT
        have hlam_ne : lam i - lam a ≠ 0 := by
          intro hzero
          apply hne_ia
          apply hlam
          linarith
        exact (mul_eq_zero.mp hci).resolve_right hlam_ne
      have hex : ∃ z ∈ s, 0 < b z := by
        rcases Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsumpos) with ⟨z, hz, hbz⟩
        exact ⟨z, hz, Nat.pos_of_ne_zero hbz⟩
      obtain ⟨z0, hz0mem, hbz0⟩ := hex
      have hgz0 : ∑ j ∈ insert a T, c j * Real.exp (lam j * z0) = 0 := by
        have h0 := hjet z0 hz0mem 0 hbz0
        simpa using h0
      have hTsum0 : ∑ j ∈ T, c j * Real.exp (lam j * z0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hTzero j hj, zero_mul]
      rw [Finset.sum_insert ha, hTsum0, add_zero] at hgz0
      have hca : c a = 0 := (mul_eq_zero.mp hgz0).resolve_right (Real.exp_ne_zero _)
      rcases Finset.mem_insert.mp hi with hia | hiT
      · rw [hia]
        exact hca
      · exact hTzero i hiT

theorem Sentinel.expJet_rolle {p : ℕ} (lam : Fin p → ℝ) (hlam : Function.Injective lam)
    (c : Fin p → ℝ) (s : Finset ℝ) (b : ℝ → ℕ)
    (hjet : ∀ z ∈ s, ∀ k : ℕ, k < b z →
      iteratedDeriv k (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0)
    (hsum : p ≤ ∑ z ∈ s, b z) : ∀ i, c i = 0 := by
  classical
  let s2 : Finset ℝ := s.filter (fun z => 0 < b z)
  have hpos2 : ∀ z ∈ s2, 0 < b z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hjet2 : ∀ z ∈ s2, ∀ k : ℕ, k < b z →
      iteratedDeriv k (fun y : ℝ => ∑ i ∈ (Finset.univ : Finset (Fin p)), c i * Real.exp (lam i * y)) z = 0 := by
    intro z hz k hk
    have h := hjet z (Finset.mem_filter.mp hz).1 k hk
    simpa using h
  have hsum2 : (Finset.univ : Finset (Fin p)).card ≤ ∑ z ∈ s2, b z := by
    have hs : ∑ z ∈ s2, b z = ∑ z ∈ s, b z := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxnot
      have hnot : ¬ 0 < b x := by
        intro hb
        exact hxnot (Finset.mem_filter.mpr ⟨hx, hb⟩)
      omega
    rw [hs]
    simpa using hsum
  have hres := expJet_rolle_finset lam hlam (Finset.univ : Finset (Fin p))
    c s2 b hpos2 hjet2 hsum2
  intro i
  exact hres i (Finset.mem_univ i)
