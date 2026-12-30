module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.SimpleFlip
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Order.Filter.Finite

@[expose] public section

open Set Filter Topology
namespace Sentinel

private lemma box_unique_flip {f g : ℝ → ℝ} {L R a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ Ioo L R) (hd : ∀ x, HasDerivAt f (g x) x)
    (hn : ∀ x ∈ Ioo a b, g x ≠ 0) (hs : f a * f b < 0) :
    ∃! x, x ∈ Ioo a b ∧ x ∈ flips L R f := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have root : 0 ∈ f '' Ioo a b := by
    rcases mul_neg_iff.mp hs with h | h
    · exact intermediate_value_Ioo' hab.le hc.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hab.le hc.continuousOn h
  obtain ⟨x, hx, he⟩ := root
  refine ⟨x, ⟨hx, simple_root_flip (hsub hx) he (hn x hx) (hd x)⟩, ?_⟩
  have noPair {y z : ℝ} (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b) (hlt : y < z)
      (heq : f y = f z) : False := by
    obtain ⟨c, hc', hzero⟩ := exists_hasDerivAt_eq_zero hlt hc.continuousOn heq (fun t _ => hd t)
    exact hn c (Ioo_subset_Ioo hy.1.le hz.2.le hc') hzero
  rintro y ⟨hy, hfy⟩
  exact le_antisymm (le_of_not_gt fun h => noPair hx hy h (he.trans hfy.2.1.symm))
    (le_of_not_gt fun h => noPair hy hx h (hfy.2.1.trans he.symm))

private lemma flip_box {f g : ℝ → ℝ → ℝ} {L R w₀ x : ℝ} (hw : 0 < w₀)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p | 0 < p.1})
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p | 0 < p.1})
    (hd : ∀ w > 0, ∀ y, HasDerivAt (f w) (g w y) y)
    (hx : x ∈ Ioo L R) (hz : f w₀ x = 0) (hs : g w₀ x ≠ 0) {V : Set ℝ} (hv : V ∈ 𝓝 x) :
    ∃ B : Set ℝ, IsOpen B ∧ x ∈ B ∧ B ⊆ V ∧
      ∀ᶠ w in 𝓝 w₀, ∃! y, y ∈ B ∧ y ∈ flips L R (f w) := by
  have hop : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hrect : {p : ℝ × ℝ | g p.1 p.2 ≠ 0} ∈ 𝓝 (w₀,x) :=
    (hg.continuousAt (hop.mem_nhds (show (w₀,x) ∈ _ from hw))).eventually_ne hs
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hrect
  obtain ⟨ε, hε, he⟩ := (simple_root_flip hx hz hs (hd w₀ hw x)).2.2
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (inter_mem hv hW) (Ioo_mem_nhds hx.1 hx.2))
  obtain ⟨a, ha, hax⟩ := exists_between (max_lt hlr.1 (sub_lt_self x hε))
  obtain ⟨b, hxb, hb⟩ := exists_between (lt_min hlr.2 (lt_add_of_pos_right x hε))
  have hsmall := (Ioo_subset_Ioo (le_trans (le_max_left _ _) ha.le)
    (le_trans hb.le (min_le_left _ _))).trans hsub
  have hf' (y : ℝ) : ContinuousAt (fun w => f w y) w₀ :=
    (hf.continuousAt (hop.mem_nhds (show (w₀,y) ∈ _ from hw))).comp
      (f := fun w => (w,y)) (continuousAt_id.prodMk continuousAt_const)
  have hneg : ∀ᶠ w in 𝓝 w₀, f w a * f w b < 0 :=
    ((hf' a).mul (hf' b)).eventually (gt_mem_nhds (he a b (max_lt_iff.mp ha).2 hax hxb (lt_min_iff.mp hb).2))
  refine ⟨Ioo a b, isOpen_Ioo, ⟨hax,hxb⟩, fun y hy => (hsmall hy).1.1, ?_⟩
  filter_upwards [hU, lt_mem_nhds hw, hneg] with w hwu hw' hsign
  exact box_unique_flip (hax.trans hxb) (fun y hy => (hsmall hy).2) (hd w hw')
    (fun y hy => hUW (show (w,y) ∈ U ×ˢ W from ⟨hwu, (hsmall hy).1.2⟩)) hsign

private lemma compact_nonzero {f : ℝ → ℝ → ℝ} {w₀ : ℝ} {K : Set ℝ}
    (hw : 0 < w₀) (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p | 0 < p.1})
    (hK : IsCompact K) (hn : ∀ x ∈ K, f w₀ x ≠ 0) :
    ∀ᶠ w in 𝓝 w₀, ∀ x ∈ K, f w x ≠ 0 := by
  have hop : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have ho := hf.isOpen_inter_preimage hop (isOpen_compl_singleton (x := (0 : ℝ)))
  obtain ⟨u,v,hu,_,hbase,hkv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := w₀)) hK ho (by
      rintro ⟨w,x⟩ ⟨hw', hx⟩
      change w = w₀ at hw'
      subst w
      exact ⟨hw, hn x hx⟩)
  filter_upwards [hu.mem_nhds (hbase (mem_singleton w₀))] with w hw' x hx
  exact (hsub (show (w,x) ∈ u ×ˢ v from ⟨hw', hkv hx⟩)).2

end Sentinel

theorem Sentinel.compact_flip_continuation (f g : ℝ → ℝ → ℝ) (L R w₀ : ℝ) (hLR : L < R) (hw : 0 < w₀) (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p | 0 < p.1}) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p | 0 < p.1}) (hd : ∀ w > 0, ∀ x, HasDerivAt (f w) (g w x) x) (hL : f w₀ L ≠ 0) (hR : f w₀ R ≠ 0) (hZ : (Set.Icc L R ∩ Sentinel.zeros (f w₀)).Finite) (hs : ∀ x ∈ Set.Ioo L R, f w₀ x = 0 → g w₀ x ≠ 0) : ∀ᶠ w in nhds w₀, (Sentinel.flips L R (f w)).ncard = (Sentinel.flips L R (f w₀)).ncard := by
  classical
  let Z := Icc L R ∩ Sentinel.zeros (f w₀)
  letI : Finite Z := hZ.to_subtype
  obtain ⟨V, hV, hdis⟩ := Z.pairwiseDisjoint_nhds.exists_mem_filter hZ
  have boxes (i : Z) : ∃ B : Set ℝ, IsOpen B ∧ i.val ∈ B ∧ B ⊆ V i.val ∧
      ∀ᶠ w in 𝓝 w₀, ∃! y, y ∈ B ∧ y ∈ Sentinel.flips L R (f w) := by
    have hz : f w₀ i.val = 0 := i.property.2
    have hi : i.val ∈ Ioo L R :=
      ⟨lt_of_le_of_ne i.property.1.1 (fun he => hL (he.symm ▸ hz)),
       lt_of_le_of_ne i.property.1.2 (fun he => hR (he ▸ hz))⟩
    exact Sentinel.flip_box hw hf hg hd hi hz (hs _ hi hz) (hV _)
  choose B hB hb hsub hone using boxes
  have hK := (isCompact_Icc (a := L) (b := R)).diff (isOpen_iUnion hB)
  have haway := Sentinel.compact_nonzero hw hf hK (by
    intro x hx hz
    exact hx.2 (mem_iUnion.mpr ⟨⟨x,hx.1,hz⟩, hb ⟨x,hx.1,hz⟩⟩))
  have hall : ∀ᶠ w in 𝓝 w₀, ∀ i : Z, ∃! y, y ∈ B i ∧ y ∈ Sentinel.flips L R (f w) :=
    eventually_all.mpr hone
  have stable : ∀ᶠ w in 𝓝 w₀, Z.ncard = (Sentinel.flips L R (f w)).ncard := by
    filter_upwards [haway, hall] with w hnone huniq
    choose r hr using fun i => (huniq i).exists
    refine Set.ncard_congr (fun x hx => r ⟨x,hx⟩) (fun x hx => (hr ⟨x,hx⟩).2) ?_ ?_
    · intro x y hx hy he
      apply hdis.elim hx hy
      intro hdxy
      have hv : r ⟨x,hx⟩ ∈ V x := hsub _ (hr ⟨x,hx⟩).1
      rw [he] at hv
      exact disjoint_left.mp hdxy hv (hsub _ (hr ⟨y,hy⟩).1)
    · intro y hy
      have hyB : y ∈ ⋃ i, B i := by
        by_contra h
        exact hnone y ⟨Ioo_subset_Icc_self hy.1, h⟩ hy.2.1
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyB
      exact ⟨i.val, i.property, (huniq i).unique (hr i) ⟨hi,hy⟩⟩
  exact stable.mono fun _ h => h.symm.trans stable.self_of_nhds
