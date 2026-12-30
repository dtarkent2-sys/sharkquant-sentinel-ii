module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ZeroCountAux
public import Lemmas.FiniteOrder
public import Lemmas.ExpJet
public import Lemmas.ExpJetExact
public import Lemmas.ExpJetSign
public import Lemmas.ExpJetSC
public import Lemmas.JetKernel
public import Lemmas.StripAtoms
public import Lemmas.GaussSplitTerms
public import Lemmas.SignChangeLib
public import Lemmas.StrictIntegral

@[expose] public section

open scoped BigOperators
open Set MeasureTheory

namespace Sentinel

private lemma density_iteratedDeriv_expSum {p : ℕ} (lam c : Fin p → ℝ) (k : ℕ) (z : ℝ) :
    iteratedDeriv k (fun y : ℝ => ∑ i : Fin p, c i * Real.exp (lam i * y)) z
      = ∑ i : Fin p, c i * lam i ^ k * Real.exp (lam i * z) := by
  rw [iteratedDeriv_expSum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [congrFun (iteratedDeriv_exp_const_mul k (lam i)) z]
  ring

set_option maxHeartbeats 800000

theorem density_zero_step {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Polynomial ℝ) (μ t : ι → ℝ) (v : ℝ) (hv : 0 < v)
    (hmin : ∀ i, v ≤ t i) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (Rbr : {i : ι // t i ≠ v} → Polynomial ℝ)
    (hRdeg : ∀ i, (Rbr i).natDegree ≤ d)
    (hRdiv : ∀ (i : {i : ι // t i ≠ v}) (x : ℝ),
      (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1)) / Sentinel.gaussKer v x =
        ∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
          ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))))
    (hBr : 1 ≤ Fintype.card {i : ι // t i ≠ v})
    (hH : ∃ y : ℝ, (∑ i : {i : ι // t i ≠ v},
        (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) ≠ 0)
    (hbound : Sentinel.boundedZeros (fun y : ℝ => ∑ i : {i : ι // t i ≠ v},
        (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v))))
        (Sentinel.r d * (Fintype.card {i : ι // t i ≠ v} - 1) + d))
    (hne : ∃ x : ℝ, (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) ≠ 0) :
    Sentinel.boundedZeros (fun x : ℝ => ∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      (Sentinel.r d * (Fintype.card ι - 1) + d) := by
  classical
  let F : ℝ → ℝ := fun x => ∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))
  let h : ℝ → ℝ := fun y => ∑ i : {i : ι // t i ≠ v},
    (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))
  let W : ℝ → ℝ := fun y => Real.exp (-(y ^ 2) / (2 * v))
  let At := {i : ι // t i = v}
  let AtomC : Finset ℝ := (Finset.univ : Finset At).image (fun i => μ i.1)
  let Zh : Finset ℝ := hbound.1.toFinset
  let SCfin : Finset ℝ := Zh.filter (fun z => SC h z)
  let sites : Finset ℝ := AtomC ∪ SCfin
  let b : ℝ → ℕ := fun z => Sentinel.r d * (if z ∈ AtomC then 1 else 0) + (if z ∈ SCfin then 1 else 0)
  have hSCfin_mem : ∀ z : ℝ, z ∈ SCfin ↔ SC h z := by
    intro z
    dsimp [SCfin, Zh]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · intro hz; exact hz.2
    · intro hz; exact ⟨hz.1, hz⟩
  have hZhset : (Zh : Set ℝ) = Sentinel.zeros h := by
    ext z
    dsimp [Zh]
    change z ∈ hbound.1.toFinset ↔ z ∈ Sentinel.zeros h
    rw [Set.Finite.mem_toFinset]
  have hS_bound : SCfin.card ≤ Sentinel.r d * (Fintype.card {i : ι // t i ≠ v} - 1) + d := by
    have hsub : SCfin ⊆ Zh := Finset.filter_subset _ _
    have hcard1 : SCfin.card ≤ Zh.card := Finset.card_le_card hsub
    have hcard2 : Zh.card = (Sentinel.zeros h).ncard := by
      rw [← Set.ncard_coe_finset Zh, hZhset]
    have hbound' : (Sentinel.zeros h).ncard ≤ Sentinel.r d * (Fintype.card {i : ι // t i ≠ v} - 1) + d := by
      simpa [h] using hbound.2
    omega
  have hsum_b : ∑ z ∈ sites, b z = Sentinel.r d * AtomC.card + SCfin.card := by
    dsimp [b]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ z ∈ sites, (if z ∈ AtomC then 1 else 0) = AtomC.card := by
      rw [Finset.sum_ite_mem]
      have hinter : sites ∩ AtomC = AtomC := by
        apply Finset.inter_eq_right.mpr
        exact Finset.subset_union_left
      rw [hinter]
      simp
    have h2 : ∑ z ∈ sites, (if z ∈ SCfin then 1 else 0) = SCfin.card := by
      rw [Finset.sum_ite_mem]
      have hinter : sites ∩ SCfin = SCfin := by
        apply Finset.inter_eq_right.mpr
        exact Finset.subset_union_right
      rw [hinter]
      simp
    rw [h1, h2]
  let K : ℕ := Sentinel.r d * AtomC.card + SCfin.card
  have hKsum : ∑ z ∈ sites, b z = K := hsum_b
  let Cond := Sigma (fun z : {z : ℝ // z ∈ sites} => Fin (b z.1))
  have hCardCond : Fintype.card Cond = K := by
    dsimp [Cond, K]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← hsum_b]
    have hattach : (∑ z : {z : ℝ // z ∈ sites}, b z.1) = ∑ z ∈ sites, b z := by
      rw [Finset.univ_eq_attach sites]
      exact Finset.sum_attach sites (fun z : ℝ => b z)
    exact hattach
  have hrd_pos : 0 < Sentinel.r d := by
    have := r_ge d; omega
  have hbpos : ∀ z ∈ sites, 0 < b z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hA | hS
    · dsimp [b]; rw [if_pos hA]; omega
    · dsimp [b]
      by_cases hA : z ∈ AtomC
      · rw [if_pos hA, if_pos hS]; omega
      · rw [if_neg hA, if_pos hS]; omega
  have hmain : ∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ Sentinel.zeros F → T.card ≤ K := by
    intro T hTsub
    by_contra hcardnot
    have hKlt : K < T.card := Nat.lt_of_not_ge hcardnot
    obtain ⟨tt, httT, httcard⟩ := Finset.exists_subset_card_eq (s := T) (n := K + 1) (by omega)
    let e : tt ≃ Fin (K + 1) := Finset.equivFinOfCardEq httcard
    let x : Fin (K + 1) → ℝ := fun j => (e.symm j).val
    have hx_inj : Function.Injective x := by
      intro j1 j2 hx
      apply e.symm.injective
      apply Subtype.ext
      exact hx
    have hx_zero : ∀ j : Fin (K + 1), F (x j) = 0 := by
      intro j
      have hmem_tt : x j ∈ tt := (e.symm j).property
      have hmem_T : x j ∈ T := httT hmem_tt
      exact hTsub hmem_T
    let lam : Fin (K + 1) → ℝ := fun j => x j / v
    have hvne : v ≠ 0 := ne_of_gt hv
    have hlam_inj : Function.Injective lam := by
      intro j1 j2 hlam
      apply hx_inj
      dsimp [lam] at hlam
      have h := congrArg (fun z : ℝ => z * v) hlam
      field_simp [hvne] at h
      exact h
    let eC : Cond ≃ Fin K := Fintype.equivFinOfCardEq hCardCond
    let A : Fin K → Fin (K + 1) → ℝ := fun r i =>
      let q := eC.symm r
      lam i ^ q.2.val * Real.exp (lam i * q.1.1)
    have hker : ∃ c : Fin (K + 1) → ℝ, c ≠ 0 ∧
        ∀ r : Fin K, ∑ i : Fin (K + 1), A r i * c i = 0 :=
      Sentinel.exists_ne_zero_jet A (by omega)
    obtain ⟨c, hcne, hker_eq⟩ := hker
    let J : ℝ → ℝ := fun y => ∑ i : Fin (K + 1), c i * Real.exp (lam i * y)
    have hcnon : ∃ i, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hcne (funext h)
    have hJderiv : ∀ (z : ℝ) (k : ℕ),
        iteratedDeriv k J z = ∑ j : Fin (K + 1), c j * lam j ^ k * Real.exp (lam j * z) := by
      intro z k
      exact density_iteratedDeriv_expSum lam c k z
    have hjet : ∀ z ∈ sites, ∀ k : ℕ, k < b z → iteratedDeriv k J z = 0 := by
      intro z hz k hk
      let q : Cond := ⟨⟨z, hz⟩, ⟨k, hk⟩⟩
      let r : Fin K := eC q
      have hAq : ∀ i : Fin (K + 1), A r i = lam i ^ k * Real.exp (lam i * z) := by
        intro i
        dsimp [A, r, q]
        rw [eC.symm_apply_apply]
      have h0 := hker_eq r
      have hsum_eq : (∑ i : Fin (K + 1), A r i * c i)
          = ∑ j : Fin (K + 1), c j * lam j ^ k * Real.exp (lam j * z) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hAq i]
        ring
      rw [hJderiv z k, ← hsum_eq]
      exact h0
    have hsum_jet : ∑ z ∈ sites, b z = (K + 1) - 1 := by
      rw [hKsum]
      omega
    have hexact := Sentinel.expJet_exact lam hlam_inj c hcnon sites b hbpos hsum_jet hjet
    have hsc := Sentinel.expJet_sc lam hlam_inj c hcnon sites b hbpos hsum_jet hjet
    have hrd_even : Even (Sentinel.r d) := by
      dsimp [Sentinel.r]
      exact even_two_mul _
    have hodd_b : ∀ z : ℝ, z ∈ sites → (Odd (b z) ↔ z ∈ SCfin) := by
      intro z hz
      have hz' := Finset.mem_union.mp hz
      by_cases hA : z ∈ AtomC <;> by_cases hS : z ∈ SCfin
      · have hb : b z = Sentinel.r d + 1 := by
          dsimp [b]; rw [if_pos hA, if_pos hS]; omega
        rw [hb]
        exact ⟨fun _ => hS, fun _ => hrd_even.add_one⟩
      · have hb : b z = Sentinel.r d := by
          dsimp [b]; rw [if_pos hA, if_neg hS]; omega
        rw [hb]
        exact ⟨fun hodd => absurd hodd (Nat.not_odd_iff_even.mpr hrd_even), fun h => absurd h hS⟩
      · have hb : b z = 1 := by
          dsimp [b]; rw [if_neg hA, if_pos hS]; omega
        rw [hb]
        exact ⟨fun _ => hS, fun _ => odd_one⟩
      · exfalso; rcases hz' with h | h <;> contradiction
    have hSC_iff : ∀ z : ℝ, SC J z ↔ SC h z := by
      intro z
      rw [hsc z]
      constructor
      · rintro ⟨hzsite, hodd⟩
        exact (hSCfin_mem z).mp ((hodd_b z hzsite).mp hodd)
      · intro hSCh
        have hS : z ∈ SCfin := (hSCfin_mem z).mpr hSCh
        have hzsite : z ∈ sites := Finset.mem_union_right AtomC hS
        exact ⟨hzsite, (hodd_b z hzsite).mpr hS⟩
    have hJcont : Continuous J := by
      dsimp [J]
      apply continuous_finset_sum
      intro i hi
      exact continuous_const.mul (by fun_prop : Continuous (fun y : ℝ => Real.exp (lam i * y)))
    have hhcont : Continuous h := by
      dsimp [h]
      apply continuous_finset_sum
      intro i hi
      have hp : Continuous (fun y : ℝ => (Rbr i).eval y) := by simpa using (Rbr i).continuous
      have he : Continuous (fun y : ℝ => Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by fun_prop
      exact hp.mul he
    have hWcont : Continuous W := by dsimp [W]; fun_prop
    have hWpos : ∀ x : ℝ, 0 < W x := by intro x; dsimp [W]; exact Real.exp_pos _
    have hJzero_fin : (Sentinel.zeros J).Finite := by
      apply (Finset.finite_toSet sites).subset
      intro y hy
      have hyJ : J y = 0 := by simpa [Sentinel.zeros] using hy
      exact hexact.2 y hyJ
    have hprod_fin : (Sentinel.zeros (fun x : ℝ => J x * h x)).Finite := by
      apply (hJzero_fin.union hbound.1).subset
      intro z hz
      have hz' : J z * h z = 0 := by simpa [Sentinel.zeros] using hz
      rcases mul_eq_zero.mp hz' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [Sentinel.zeros] using h2)
    have hnoSC : ∀ z : ℝ, ¬ SC (fun x : ℝ => J x * h x) z :=
      Sentinel.not_SC_mul_of_iff hJcont hhcont hJzero_fin hbound.1 (fun z _ => hSC_iff z)
    have hconst := Sentinel.SC_constancy (hJcont.mul hhcont) hprod_fin hnoSC
    obtain ⟨y0, hy0not⟩ := Set.Finite.exists_notMem hprod_fin
    have hy0ne : J y0 * h y0 ≠ 0 := by
      intro h0
      exact hy0not (by simpa [Sentinel.zeros] using h0)
    let Cat : {i : ι // t i = v} → ℝ := fun i =>
      Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ i.1) ^ 2 / (2 * v))
    let Lambda : ℝ → ℝ := fun x =>
      ∑ i : {i : ι // t i = v}, Cat i *
        ∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
          iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1)
    have hdecomp : ∀ x : ℝ, F x / Sentinel.gaussKer v x =
        Lambda x + ∫ y : ℝ, Real.exp (x / v * y) * (W y * h y) := by
      intro x
      have hd := gauss_decomp_aux P μ t v hv hmin hdeg Rbr hRdiv x
      have hint_eq_fun : (fun y : ℝ => Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) * h y)
          = fun y : ℝ => Real.exp (x / v * y) * (W y * h y) := by
        funext y; dsimp [W]; ring
      rw [hd, hint_eq_fun]
    have hpair_sum : (∑ j : Fin (K + 1), c j * (Lambda (x j) +
        ∫ y : ℝ, Real.exp (lam j * y) * (W y * h y))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hdiv0 : F (x j) / Sentinel.gaussKer v (x j) = 0 := by
        rw [hx_zero j, zero_div]
      have hdj := hdecomp (x j)
      have hlamj : lam j = x j / v := rfl
      rw [hlamj]
      rw [← hdj, hdiv0, mul_zero]
    have hsplit_sum : (∑ j : Fin (K + 1), c j * Lambda (x j)) +
        (∑ j : Fin (K + 1), c j * ∫ y : ℝ, Real.exp (lam j * y) * (W y * h y)) = 0 := by
      have h1 : (∑ j : Fin (K + 1), c j * Lambda (x j)) +
          (∑ j : Fin (K + 1), c j * ∫ y : ℝ, Real.exp (lam j * y) * (W y * h y))
          = ∑ j : Fin (K + 1), c j * (Lambda (x j) +
              ∫ y : ℝ, Real.exp (lam j * y) * (W y * h y)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [h1, hpair_sum]
    have hsumL : (∑ j : Fin (K + 1), c j * Lambda (x j)) = 0 := by
      dsimp [Lambda]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k hk
      have hd_eq : ∀ j : Fin (K + 1),
          iteratedDeriv k.val (fun y : ℝ => Real.exp (x j / v * y)) (μ a.1)
            = lam j ^ k.val * Real.exp (lam j * μ a.1) := by
        intro j
        have h := congrFun (iteratedDeriv_exp_const_mul k.val (x j / v)) (μ a.1)
        have hlamj : x j / v = lam j := rfl
        simpa [hlamj] using h
      have hsum_j : (∑ j : Fin (K + 1), c j *
          iteratedDeriv k.val (fun y : ℝ => Real.exp (x j / v * y)) (μ a.1)) = 0 := by
        have h1 : (∑ j : Fin (K + 1), c j *
            iteratedDeriv k.val (fun y : ℝ => Real.exp (x j / v * y)) (μ a.1))
            = ∑ j : Fin (K + 1), c j * (lam j ^ k.val * Real.exp (lam j * μ a.1)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hd_eq j]
        rw [h1]
        have h2 : (∑ j : Fin (K + 1), c j * (lam j ^ k.val * Real.exp (lam j * μ a.1)))
            = ∑ j : Fin (K + 1), c j * lam j ^ k.val * Real.exp (lam j * μ a.1) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        rw [h2, ← hJderiv (μ a.1) k.val]
        have hmemA : μ a.1 ∈ AtomC := by
          dsimp [AtomC]
          exact Finset.mem_image_of_mem (fun i : At => μ i.1) (Finset.mem_univ a)
        have hmemSites : μ a.1 ∈ sites := Finset.mem_union_left SCfin hmemA
        have hb_ge : Sentinel.r d ≤ b (μ a.1) := by
          dsimp [b]
          rw [if_pos hmemA]
          by_cases hSμ : μ a.1 ∈ SCfin
          · rw [if_pos hSμ]; omega
          · rw [if_neg hSμ]; omega
        have hklt : k.val < b (μ a.1) := by
          have hk1 : k.val < d + 1 := k.isLt
          have h1 : d + 1 ≤ Sentinel.r d := r_ge d
          omega
        exact hjet (μ a.1) hmemSites k.val hklt
      have hpoint : ∀ j : Fin (K + 1),
          c j * (Cat a * ((P a.1).coeff k.val * v ^ k.val *
            iteratedDeriv k.val (fun y : ℝ => Real.exp (x j / v * y)) (μ a.1)))
          = Cat a * ((P a.1).coeff k.val * v ^ k.val) *
              (c j * iteratedDeriv k.val (fun y : ℝ => Real.exp (x j / v * y)) (μ a.1)) := by
        intro j
        ring
      rw [Finset.sum_congr rfl (fun j hj => hpoint j)]
      rw [← Finset.mul_sum]
      rw [hsum_j, mul_zero]
    have hint_exp : ∀ j : Fin (K + 1),
        Integrable (fun y : ℝ => Real.exp (lam j * y) * (W y * h y)) := by
      intro j
      have hfun : (fun y : ℝ => Real.exp (lam j * y) * (W y * h y))
          = fun y : ℝ => ∑ i : {i : ι // t i ≠ v},
              Real.exp (lam j * y) * Real.exp (-(y ^ 2) / (2 * v)) *
                ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
        funext y
        dsimp [W, h]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum Finset.univ (fun i hi => by
        have hlt : v < t i.1 := lt_of_le_of_ne (hmin i.1) (Ne.symm i.2)
        exact integrable_exp_gauss_poly (lam j) v (μ i.1) (t i.1 - v) hv (sub_pos.mpr hlt) (Rbr i))
    have hint_WH : Integrable (fun y : ℝ => J y * (W y * h y)) := by
      have hfun : (fun y : ℝ => J y * (W y * h y))
          = fun y : ℝ => ∑ j : Fin (K + 1), c j * (Real.exp (lam j * y) * (W y * h y)) := by
        funext y
        dsimp [J]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum Finset.univ
        (fun j hj => (hint_exp j).const_mul (c j))
    have hint_eq : (∑ j : Fin (K + 1), c j *
        ∫ y : ℝ, Real.exp (lam j * y) * (W y * h y)) =
        ∫ y : ℝ, J y * (W y * h y) := by
      simpa [J] using integral_expSum_mul lam c (fun y : ℝ => W y * h y) hint_exp
    have hint_zero : ∫ y : ℝ, J y * (W y * h y) = 0 := by
      have hs := hsplit_sum
      rw [hsumL, zero_add, hint_eq] at hs
      exact hs
    have hfun_rewrite : (fun y : ℝ => (J y * h y) * W y) = fun y : ℝ => J y * (W y * h y) := by
      funext y; ring
    have hint_zero' : ∫ y : ℝ, (J y * h y) * W y = 0 := by
      rw [hfun_rewrite]
      exact hint_zero
    have hint_WH' : Integrable (fun y : ℝ => (J y * h y) * W y) := by
      rw [hfun_rewrite]
      exact hint_WH
    rcases hconst with hnonneg | hnonpos
    · have hpos_int : 0 < ∫ y : ℝ, (J y * h y) * W y := by
        apply Sentinel.integral_pos_of_nonneg_cont (f := fun x : ℝ => J x * h x) (W := W)
        · exact hJcont.mul hhcont
        · exact hWcont
        · exact hWpos
        · exact hint_WH'
        · exact hnonneg
        · refine ⟨y0, ?_⟩
          exact lt_of_le_of_ne (hnonneg y0) (Ne.symm hy0ne)
      rw [hint_zero'] at hpos_int
      exact lt_irrefl 0 hpos_int
    · have hpos_int : 0 < ∫ y : ℝ, (-(J y * h y)) * W y := by
        apply Sentinel.integral_pos_of_nonneg_cont (f := fun x : ℝ => -(J x * h x)) (W := W)
        · exact (hJcont.mul hhcont).neg
        · exact hWcont
        · exact hWpos
        · have hnegfun : (fun y : ℝ => (-(J y * h y)) * W y) = fun y : ℝ => -((J y * h y) * W y) := by
            funext y; ring
          rw [hnegfun]
          exact hint_WH'.neg
        · intro x
          exact neg_nonneg.mpr (hnonpos x)
        · refine ⟨y0, ?_⟩
          have hlt : J y0 * h y0 < 0 := lt_of_le_of_ne (hnonpos y0) hy0ne
          exact neg_pos.mpr hlt
      have hneg_int : ∫ y : ℝ, (-(J y * h y)) * W y = -(∫ y : ℝ, (J y * h y) * W y) := by
        have hnegfun : (fun y : ℝ => (-(J y * h y)) * W y) = fun y : ℝ => -((J y * h y) * W y) := by
          funext y; ring
        rw [hnegfun, MeasureTheory.integral_neg]
      rw [hneg_int, hint_zero'] at hpos_int
      norm_num at hpos_int
  have hK_bound : K ≤ Sentinel.r d * (Fintype.card ι - 1) + d := by
    dsimp [K]
    have hAtom_le : AtomC.card ≤ Fintype.card At := by
      dsimp [AtomC]
      exact Finset.card_image_le
    have hcardB_compl : Fintype.card {i : ι // t i ≠ v} =
        Fintype.card ι - Fintype.card At := by
      simpa [At] using (Fintype.card_subtype_compl (fun i : ι => t i = v))
    have hAt_le : Fintype.card At ≤ Fintype.card ι := Fintype.card_subtype_le _
    have hsum_card : Fintype.card At + Fintype.card {i : ι // t i ≠ v} = Fintype.card ι := by
      omega
    have hsub_card : Fintype.card At + (Fintype.card {i : ι // t i ≠ v} - 1) =
        Fintype.card ι - 1 := by
      omega
    have hmul1 : Sentinel.r d * AtomC.card ≤ Sentinel.r d * Fintype.card At :=
      Nat.mul_le_mul_left _ hAtom_le
    have hstep : Sentinel.r d * AtomC.card + SCfin.card ≤
        Sentinel.r d * Fintype.card At + (Sentinel.r d * (Fintype.card {i : ι // t i ≠ v} - 1) + d) := by
      have ha := Nat.add_le_add_right hmul1 SCfin.card
      have hb := Nat.add_le_add_left hS_bound (Sentinel.r d * Fintype.card At)
      omega
    have hArith : Sentinel.r d * Fintype.card At +
        (Sentinel.r d * (Fintype.card {i : ι // t i ≠ v} - 1) + d) =
        Sentinel.r d * (Fintype.card ι - 1) + d := by
      calc Sentinel.r d * Fintype.card At +
            (Sentinel.r d * (Fintype.card {i : ι // t i ≠ v} - 1) + d)
          = Sentinel.r d * (Fintype.card At + (Fintype.card {i : ι // t i ≠ v} - 1)) + d := by
              rw [Nat.mul_add]; ring
        _ = Sentinel.r d * (Fintype.card ι - 1) + d := by rw [hsub_card]
    exact le_trans hstep (le_of_eq hArith)
  have hmain' : ∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ Sentinel.zeros F →
      T.card ≤ Sentinel.r d * (Fintype.card ι - 1) + d :=
    fun T hT => le_trans (hmain T hT) hK_bound
  have hfb := Sentinel.finite_of_finset_bound (Sentinel.zeros F)
    (Sentinel.r d * (Fintype.card ι - 1) + d) hmain'
  change Sentinel.boundedZeros F (Sentinel.r d * (Fintype.card ι - 1) + d)
  exact hfb

end Sentinel
