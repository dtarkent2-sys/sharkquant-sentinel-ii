module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

open Set
open scoped BigOperators
noncomputable section

namespace Sentinel

def SC (f : ℝ → ℝ) (z : ℝ) : Prop :=
  f z = 0 ∧ ∀ δ > 0, ∃ x ∈ Ioo (z - δ) z, ∃ y ∈ Ioo z (z + δ), f x * f y < 0

def Flip (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ δ > 0, ∀ x ∈ Ioo (z - δ) z, ∀ y ∈ Ioo z (z + δ), f x * f y < 0

lemma exists_punct_ne_zero {f : ℝ → ℝ} (hfin : (Sentinel.zeros f).Finite) (z : ℝ) :
    ∃ δ > 0, ∀ x, x ≠ z → |x - z| < δ → f x ≠ 0 := by
  classical
  let T : Finset ℝ := hfin.toFinset.erase z
  by_cases hT : T.Nonempty
  · obtain ⟨d0, hd0mem, hmin⟩ := Finset.exists_min_image T (fun x => |x - z|) hT
    have hd0ne : d0 ≠ z := by
      dsimp [T] at hd0mem
      exact (Finset.mem_erase.mp hd0mem).1
    have hpos : 0 < |d0 - z| := abs_pos.mpr (sub_ne_zero.mpr hd0ne)
    refine ⟨|d0 - z|, hpos, ?_⟩
    intro x hxz hdist hfx
    have hxT : x ∈ T := by
      dsimp [T]
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hxz, hfx⟩
    have hle := hmin x hxT
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro x hxz hdist hfx
    have hxT : x ∈ T := by
      dsimp [T]
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hxz, hfx⟩
    exact hT ⟨x, hxT⟩

lemma same_sign_on_Ioo {f : ℝ → ℝ} {a b x0 : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hno : ∀ x ∈ Ioo a b, f x ≠ 0)
    (hx0 : x0 ∈ Ioo a b) :
    ∀ x ∈ Ioo a b, 0 < f x0 * f x := by
  intro x hx
  by_contra hle
  have hfx0 : f x0 ≠ 0 := hno x0 hx0
  have hfx : f x ≠ 0 := hno x hx
  have hprodne : f x0 * f x ≠ 0 := mul_ne_zero hfx0 hfx
  have hprodneg : f x0 * f x < 0 := by
    have hle' : f x0 * f x ≤ 0 := le_of_not_gt hle
    exact lt_of_le_of_ne hle' hprodne
  have hgcont : ContinuousOn (fun y => f x0 * f y) (Icc a b) :=
    continuousOn_const.mul hcont
  have hxmem : x ∈ Icc a b := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hx0mem : x0 ∈ Icc a b := ⟨le_of_lt hx0.1, le_of_lt hx0.2⟩
  have hx0pos : 0 < f x0 * f x0 := mul_self_pos.mpr hfx0
  rcases lt_trichotomy x x0 with hlt | heq | hgt
  · have hsub : Icc x x0 ⊆ Icc a b := by
      intro y hy
      exact ⟨le_trans hxmem.1 hy.1, le_trans hy.2 hx0mem.2⟩
    have hc : ContinuousOn (fun y => f x0 * f y) (Icc x x0) := hgcont.mono hsub
    obtain ⟨y, hy, hyzero⟩ := intermediate_value_Ioo (le_of_lt hlt) hc ⟨hprodneg, hx0pos⟩
    have hyin : y ∈ Ioo a b := ⟨lt_trans hx.1 hy.1, lt_trans hy.2 hx0.2⟩
    apply hno y hyin
    exact (mul_eq_zero.mp hyzero).resolve_left hfx0
  · subst heq
    linarith [hx0pos, hprodneg]
  · have hsub : Icc x0 x ⊆ Icc a b := by
      intro y hy
      exact ⟨le_trans hx0mem.1 hy.1, le_trans hy.2 hxmem.2⟩
    have hc : ContinuousOn (fun y => -(f x0 * f y)) (Icc x0 x) :=
      (hgcont.mono hsub).neg
    have hneg : -(f x0 * f x0) < 0 := by linarith
    have hpos : 0 < -(f x0 * f x) := by linarith
    obtain ⟨y, hy, hyzero⟩ := intermediate_value_Ioo (le_of_lt hgt) hc ⟨hneg, hpos⟩
    have hyin : y ∈ Ioo a b := ⟨lt_trans hx0.1 hy.1, lt_trans hy.2 hx.2⟩
    have hy0 : f x0 * f y = 0 := neg_eq_zero.mp hyzero
    apply hno y hyin
    exact (mul_eq_zero.mp hy0).resolve_left hfx0

lemma SC_iff_flip {f : ℝ → ℝ} (hcont : Continuous f)
    (hfin : (Sentinel.zeros f).Finite) (z : ℝ) :
    SC f z ↔ f z = 0 ∧ Flip f z := by
  constructor
  · intro hSC
    refine ⟨hSC.1, ?_⟩
    obtain ⟨δ0, hδ0pos, hδ0⟩ := exists_punct_ne_zero hfin z
    obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hSC.2 δ0 hδ0pos
    refine ⟨δ0, hδ0pos, ?_⟩
    intro x hx y hy
    have hnoL : ∀ u ∈ Ioo (z - δ0) z, f u ≠ 0 := by
      intro u hu
      apply hδ0 u
      · linarith [hu.1, hu.2]
      · rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hnoR : ∀ u ∈ Ioo z (z + δ0), f u ≠ 0 := by
      intro u hu
      apply hδ0 u
      · linarith [hu.1, hu.2]
      · rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hcontL : ContinuousOn f (Icc (z - δ0) z) := hcont.continuousOn
    have hcontR : ContinuousOn f (Icc z (z + δ0)) := hcont.continuousOn
    have hpL0 : 0 < f x0 * f x := same_sign_on_Ioo hcontL hnoL hx0 x hx
    have hpR0 : 0 < f y0 * f y := same_sign_on_Ioo hcontR hnoR hy0 y hy
    exact (by nlinarith [hpL0, hpR0, hxy0] : f x * f y < 0)
  · rintro ⟨hz, δ, hδpos, hflip⟩
    refine ⟨hz, ?_⟩
    intro ε hεpos
    let η : ℝ := min δ ε
    have hηpos : 0 < η := lt_min hδpos hεpos
    let t : ℝ := η / 2
    have htpos : 0 < t := by positivity
    have htη : t < η := by dsimp [t]; linarith
    have htδ : t < δ := lt_of_lt_of_le htη (min_le_left _ _)
    have htε : t < ε := lt_of_lt_of_le htη (min_le_right _ _)
    refine ⟨z - t, ?_, z + t, ?_, ?_⟩
    · constructor <;> linarith [htε]
    · constructor <;> linarith [htε]
    · exact hflip (z - t) ⟨by linarith [htδ], by linarith⟩ (z + t) ⟨by linarith, by linarith [htδ]⟩

lemma near_pos_mul_of_ne_zero {f : ℝ → ℝ} (hcont : Continuous f) {z : ℝ} (hz : f z ≠ 0) :
    ∃ δ > 0, ∀ x y : ℝ, |x - z| < δ → |y - z| < δ → 0 < f x * f y := by
  have hcontz : ContinuousAt f z := hcont.continuousAt
  have hc := Metric.continuousAt_iff.mp hcontz (|f z| / 2) (by positivity)
  obtain ⟨δ, hδpos, hδ⟩ := hc
  refine ⟨δ, hδpos, ?_⟩
  intro x y hx hy
  have hdx : |f x - f z| < |f z| / 2 := by
    have := hδ (by simpa [Real.dist_eq] using hx)
    simpa [Real.dist_eq] using this
  have hdy : |f y - f z| < |f z| / 2 := by
    have := hδ (by simpa [Real.dist_eq] using hy)
    simpa [Real.dist_eq] using this
  have hfx : 0 < f x * f z := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hfz : f z < 0 := hneg
      have habs : |f z| = -f z := abs_of_neg hfz
      have := abs_lt.mp hdx
      nlinarith [habs, this.1, this.2]
    · have hfz : 0 < f z := hpos
      have habs : |f z| = f z := abs_of_pos hfz
      have := abs_lt.mp hdx
      nlinarith [habs, this.1, this.2]
  have hfy : 0 < f y * f z := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hfz : f z < 0 := hneg
      have habs : |f z| = -f z := abs_of_neg hfz
      have := abs_lt.mp hdy
      nlinarith [habs, this.1, this.2]
    · have hfz : 0 < f z := hpos
      have habs : |f z| = f z := abs_of_pos hfz
      have := abs_lt.mp hdy
      nlinarith [habs, this.1, this.2]
  have hz2 : 0 < f z * f z := mul_self_pos.mpr hz
  nlinarith [hfx, hfy, hz2]

lemma flip_or_pos {f : ℝ → ℝ} (hcont : Continuous f)
    (hfin : (Sentinel.zeros f).Finite) {z : ℝ} (hz : f z = 0) :
    Flip f z ∨ ∃ δ > 0, ∀ x ∈ Ioo (z - δ) z, ∀ y ∈ Ioo z (z + δ), 0 < f x * f y := by
  by_cases hflip : Flip f z
  · exact Or.inl hflip
  · right
    obtain ⟨δ0, hδ0pos, hδ0⟩ := exists_punct_ne_zero hfin z
    refine ⟨δ0, hδ0pos, ?_⟩
    intro x hx y hy
    have hnoL : ∀ u ∈ Ioo (z - δ0) z, f u ≠ 0 := by
      intro u hu
      exact hδ0 u (by linarith [hu.1, hu.2]) (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have hnoR : ∀ u ∈ Ioo z (z + δ0), f u ≠ 0 := by
      intro u hu
      exact hδ0 u (by linarith [hu.1, hu.2]) (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have hprodne : f x * f y ≠ 0 := mul_ne_zero (hnoL x hx) (hnoR y hy)
    by_contra hnotpos
    have hneg : f x * f y < 0 :=
      lt_of_le_of_ne (le_of_not_gt hnotpos) hprodne
    apply hflip
    refine ⟨δ0, hδ0pos, ?_⟩
    intro x' hx' y' hy'
    have hcontL : ContinuousOn f (Icc (z - δ0) z) := hcont.continuousOn
    have hcontR : ContinuousOn f (Icc z (z + δ0)) := hcont.continuousOn
    have hpx : 0 < f x * f x' := same_sign_on_Ioo hcontL hnoL hx x' hx'
    have hpy : 0 < f y * f y' := same_sign_on_Ioo hcontR hnoR hy y' hy'
    nlinarith [hpx, hpy, hneg]

lemma product_neg_contra {f g : ℝ → ℝ} {z δp δf δg : ℝ}
    (hp : 0 < δp) (hf : 0 < δf) (hg : 0 < δg)
    (hflip : ∀ x ∈ Ioo (z - δp) z, ∀ y ∈ Ioo z (z + δp),
      (f x * g x) * (f y * g y) < 0)
    (hgf : ∀ x ∈ Ioo (z - δf) z, ∀ y ∈ Ioo z (z + δf), f x * f y < 0)
    (hgg : ∀ x ∈ Ioo (z - δg) z, ∀ y ∈ Ioo z (z + δg), g x * g y < 0) : False := by
  let m := min (min δp δf) δg
  have hm : 0 < m := lt_min (lt_min hp hf) hg
  let t := m / 2
  have ht : 0 < t := by positivity
  have htm : t < m := by dsimp [t]; linarith
  have htp : t < δp := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (min_le_left _ _))
  have htf : t < δf := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (min_le_right _ _))
  have htg : t < δg := lt_of_lt_of_le htm (min_le_right _ _)
  have hp' := hflip (z - t) ⟨by linarith, by linarith⟩ (z + t) ⟨by linarith, by linarith⟩
  have hf' := hgf (z - t) ⟨by linarith, by linarith⟩ (z + t) ⟨by linarith, by linarith⟩
  have hg' := hgg (z - t) ⟨by linarith, by linarith⟩ (z + t) ⟨by linarith, by linarith⟩
  nlinarith [hp', hf', hg']

lemma product_pos_contra {f g : ℝ → ℝ} {z δp δf δg : ℝ}
    (hp : 0 < δp) (hf : 0 < δf) (hg : 0 < δg)
    (hflip : ∀ x ∈ Ioo (z - δp) z, ∀ y ∈ Ioo z (z + δp),
      (f x * g x) * (f y * g y) < 0)
    (hgf : ∀ x ∈ Ioo (z - δf) z, ∀ y ∈ Ioo z (z + δf), 0 < f x * f y)
    (hgg : ∀ x ∈ Ioo (z - δg) z, ∀ y ∈ Ioo z (z + δg), 0 < g x * g y) : False := by
  let m := min (min δp δf) δg
  have hm : 0 < m := lt_min (lt_min hp hf) hg
  let t := m / 2
  have ht : 0 < t := by positivity
  have htm : t < m := by dsimp [t]; linarith
  have htp : t < δp := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (min_le_left _ _))
  have htf : t < δf := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (min_le_right _ _))
  have htg : t < δg := lt_of_lt_of_le htm (min_le_right _ _)
  have hp' := hflip (z - t) ⟨by linarith, by linarith⟩ (z + t) ⟨by linarith, by linarith⟩
  have hf' := hgf (z - t) ⟨by linarith, by linarith⟩ (z + t) ⟨by linarith, by linarith⟩
  have hg' := hgg (z - t) ⟨by linarith, by linarith⟩ (z + t) ⟨by linarith, by linarith⟩
  nlinarith [hp', hf', hg']

lemma not_SC_mul_of_iff {f g : ℝ → ℝ} (hfcont : Continuous f) (hgcont : Continuous g)
    (hff : (Sentinel.zeros f).Finite) (hgf : (Sentinel.zeros g).Finite)
    (hiff : ∀ z, f z = 0 ∨ g z = 0 → (SC f z ↔ SC g z)) :
    ∀ z, ¬ SC (fun x => f x * g x) z := by
  intro z hSC
  have hcontprod : Continuous (fun x => f x * g x) := hfcont.mul hgcont
  have hprod_fin : (Sentinel.zeros (fun x => f x * g x)).Finite := by
    apply (hff.union hgf).subset
    intro x hx
    simp only [Sentinel.zeros, Set.mem_ofPred_eq] at hx ⊢
    exact mul_eq_zero.mp hx
  have hprod_zero : f z * g z = 0 := hSC.1
  have hflip_prod : Flip (fun x => f x * g x) z := ((SC_iff_flip hcontprod hprod_fin z).mp hSC).2
  obtain ⟨δp, hδp, hflip⟩ := hflip_prod
  rcases mul_eq_zero.mp hprod_zero with hfz | hgz
  · by_cases hfSC : SC f z
    · have hgSC : SC g z := (hiff z (Or.inl hfz)).mp hfSC
      have hgz0 : g z = 0 := hgSC.1
      have hfflip : Flip f z := ((SC_iff_flip hfcont hff z).mp hfSC).2
      have hgflip : Flip g z := ((SC_iff_flip hgcont hgf z).mp hgSC).2
      obtain ⟨δf, hδf, hfneg⟩ := hfflip
      obtain ⟨δg, hδg, hgneg⟩ := hgflip
      exact product_neg_contra hδp hδf hδg hflip hfneg hgneg
    · have hfnotflip : ¬ Flip f z := fun hfl => hfSC ((SC_iff_flip hfcont hff z).mpr ⟨hfz, hfl⟩)
      have hfpos := (flip_or_pos hfcont hff hfz).resolve_left hfnotflip
      obtain ⟨δf, hδf, hfpos'⟩ := hfpos
      by_cases hgz0 : g z = 0
      · have hgnotSC : ¬ SC g z := fun hg => hfSC ((hiff z (Or.inl hfz)).mpr hg)
        have hgnotflip : ¬ Flip g z := fun hfl => hgnotSC ((SC_iff_flip hgcont hgf z).mpr ⟨hgz0, hfl⟩)
        have hgpos := (flip_or_pos hgcont hgf hgz0).resolve_left hgnotflip
        obtain ⟨δg, hδg, hgpos'⟩ := hgpos
        exact product_pos_contra hδp hδf hδg hflip hfpos' hgpos'
      · have hgne : g z ≠ 0 := hgz0
        obtain ⟨δg, hδg, hgpos'⟩ := near_pos_mul_of_ne_zero hgcont hgne
        have hgpos'' : ∀ x ∈ Ioo (z - δg) z, ∀ y ∈ Ioo z (z + δg), 0 < g x * g y := by
          intro x hx y hy
          apply hgpos'
          · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
          · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
        exact product_pos_contra hδp hδf hδg hflip hfpos' hgpos''
  · by_cases hgSC : SC g z
    · have hfSC : SC f z := (hiff z (Or.inr hgz)).mpr hgSC
      have hfz0 : f z = 0 := hfSC.1
      have hfflip : Flip f z := ((SC_iff_flip hfcont hff z).mp hfSC).2
      have hgflip : Flip g z := ((SC_iff_flip hgcont hgf z).mp hgSC).2
      obtain ⟨δf, hδf, hfneg⟩ := hfflip
      obtain ⟨δg, hδg, hgneg⟩ := hgflip
      exact product_neg_contra hδp hδf hδg hflip hfneg hgneg
    · have hgnotflip : ¬ Flip g z := fun hfl => hgSC ((SC_iff_flip hgcont hgf z).mpr ⟨hgz, hfl⟩)
      have hgpos := (flip_or_pos hgcont hgf hgz).resolve_left hgnotflip
      obtain ⟨δg, hδg, hgpos'⟩ := hgpos
      by_cases hfz0 : f z = 0
      · have hfnotSC : ¬ SC f z := fun hf => hgSC ((hiff z (Or.inr hgz)).mp hf)
        have hfnotflip : ¬ Flip f z := fun hfl => hfnotSC ((SC_iff_flip hfcont hff z).mpr ⟨hfz0, hfl⟩)
        have hfpos := (flip_or_pos hfcont hff hfz0).resolve_left hfnotflip
        obtain ⟨δf, hδf, hfpos'⟩ := hfpos
        exact product_pos_contra hδp hδf hδg hflip hfpos' hgpos'
      · have hfne : f z ≠ 0 := hfz0
        obtain ⟨δf, hδf, hfpos'⟩ := near_pos_mul_of_ne_zero hfcont hfne
        have hfpos'' : ∀ x ∈ Ioo (z - δf) z, ∀ y ∈ Ioo z (z + δf), 0 < f x * f y := by
          intro x hx y hy
          apply hfpos'
          · rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
          · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
        exact product_pos_contra hδp hδf hδg hflip hfpos'' hgpos'

lemma sign_same_of_no_zero {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hno : ∀ x ∈ Ioo a b, f x ≠ 0)
    {x0 : ℝ} (hx0 : x0 ∈ Icc a b) (hfx0 : f x0 ≠ 0) :
    ∀ x ∈ Icc a b, f x ≠ 0 → 0 < f x0 * f x := by
  intro x hx hfx
  by_contra hle
  have hprodne : f x0 * f x ≠ 0 := mul_ne_zero hfx0 hfx
  have hprodneg : f x0 * f x < 0 := lt_of_le_of_ne (le_of_not_gt hle) hprodne
  have hx0pos : 0 < f x0 * f x0 := mul_self_pos.mpr hfx0
  have hgcont : ContinuousOn (fun y => f x0 * f y) (Icc a b) :=
    continuousOn_const.mul hcont
  rcases lt_trichotomy x x0 with hlt | heq | hgt
  · have hsub : Icc x x0 ⊆ Icc a b := by
      intro y hy
      exact ⟨le_trans hx.1 hy.1, le_trans hy.2 hx0.2⟩
    have hc : ContinuousOn (fun y => f x0 * f y) (Icc x x0) := hgcont.mono hsub
    obtain ⟨y, hy, hyzero⟩ := intermediate_value_Ioo (le_of_lt hlt) hc ⟨hprodneg, hx0pos⟩
    have hyin : y ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hy.1, lt_of_lt_of_le hy.2 hx0.2⟩
    apply hno y hyin
    exact (mul_eq_zero.mp hyzero).resolve_left hfx0
  · subst heq
    linarith
  · have hsub : Icc x0 x ⊆ Icc a b := by
      intro y hy
      exact ⟨le_trans hx0.1 hy.1, le_trans hy.2 hx.2⟩
    have hc : ContinuousOn (fun y => -(f x0 * f y)) (Icc x0 x) :=
      (hgcont.mono hsub).neg
    have hneg : -(f x0 * f x0) < 0 := by linarith
    have hpos : 0 < -(f x0 * f x) := by linarith
    obtain ⟨y, hy, hyzero⟩ := intermediate_value_Ioo (le_of_lt hgt) hc ⟨hneg, hpos⟩
    have hyin : y ∈ Ioo a b := ⟨lt_of_le_of_lt hx0.1 hy.1, lt_of_lt_of_le hy.2 hx.2⟩
    have hy0 : f x0 * f y = 0 := neg_eq_zero.mp hyzero
    apply hno y hyin
    exact (mul_eq_zero.mp hy0).resolve_left hfx0

theorem SC_constancy {f : ℝ → ℝ} (hcont : Continuous f) (hfin : (Sentinel.zeros f).Finite)
    (hno : ∀ z : ℝ, ¬ SC f z) : (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) := by
  classical
  have key : ∀ n : ℕ, ∀ a b : ℝ, a < b → f a * f b < 0 →
      (Sentinel.zeros f ∩ Icc a b).ncard = n → False := by
    intro n
    induction n with
    | zero =>
      intro a b hab hprod hcard
      have hSfin : (Sentinel.zeros f ∩ Icc a b).Finite :=
        hfin.subset (fun x hx => hx.1)
      have hzero : ∃ c ∈ Ioo a b, f c = 0 := by
        have hc : ContinuousOn f (Icc a b) := hcont.continuousOn
        rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hmem : (0 : ℝ) ∈ Ioo (f b) (f a) := ⟨h2, h1⟩
          obtain ⟨c, hcIoo, hcf⟩ := intermediate_value_Ioo' (le_of_lt hab) hc hmem
          exact ⟨c, hcIoo, hcf⟩
        · have hmem : (0 : ℝ) ∈ Ioo (f a) (f b) := ⟨h1, h2⟩
          obtain ⟨c, hcIoo, hcf⟩ := intermediate_value_Ioo (le_of_lt hab) hc hmem
          exact ⟨c, hcIoo, hcf⟩
      obtain ⟨c, hcIoo, hcf⟩ := hzero
      have hcS : c ∈ Sentinel.zeros f ∩ Icc a b :=
        ⟨hcf, ⟨le_of_lt hcIoo.1, le_of_lt hcIoo.2⟩⟩
      have hpos : 0 < (Sentinel.zeros f ∩ Icc a b).ncard :=
        (Set.ncard_pos hSfin).mpr ⟨c, hcS⟩
      omega
    | succ n ih =>
      intro a b hab hprod hcard
      have hSfin : (Sentinel.zeros f ∩ Icc a b).Finite :=
        hfin.subset (fun x hx => hx.1)
      have hpos : 0 < (Sentinel.zeros f ∩ Icc a b).ncard := by
        rw [hcard]
        exact Nat.succ_pos n
      have hne : (Sentinel.zeros f ∩ Icc a b).Nonempty :=
        (Set.ncard_pos hSfin).mp hpos
      obtain ⟨z, hzS, hzmin⟩ :=
        Set.exists_min_image (Sentinel.zeros f ∩ Icc a b) id hSfin hne
      have hfz : f z = 0 := hzS.1
      have hzIcc : z ∈ Icc a b := hzS.2
      have hfa : f a ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hprod
        exact lt_irrefl 0 hprod
      have hfb : f b ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod
        exact lt_irrefl 0 hprod
      have haz : a < z := by
        refine lt_of_le_of_ne hzIcc.1 ?_
        intro h
        apply hfa
        rw [h]
        exact hfz
      have hzb : z < b := by
        refine lt_of_le_of_ne hzIcc.2 ?_
        intro h
        apply hfb
        rw [← h]
        exact hfz
      have hnoaz : ∀ x ∈ Ioo a z, f x ≠ 0 := by
        intro x hx hfx0
        have hxS : x ∈ Sentinel.zeros f ∩ Icc a b :=
          ⟨hfx0, ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hzb)⟩⟩
        have hle := hzmin x hxS
        exact (not_lt.mpr hle) hx.2
      have hnotflip : ¬ Flip f z := by
        intro hfl
        exact hno z ((SC_iff_flip hcont hfin z).mpr ⟨hfz, hfl⟩)
      obtain ⟨δ1, hδ1pos, hposmul⟩ := (flip_or_pos hcont hfin hfz).resolve_left hnotflip
      obtain ⟨δ2, hδ2pos, hδ2⟩ := exists_punct_ne_zero hfin z
      let δ : ℝ := min δ1 δ2
      have hδpos : 0 < δ := lt_min hδ1pos hδ2pos
      have hδ1le : δ ≤ δ1 := min_le_left _ _
      have hδ2le : δ ≤ δ2 := min_le_right _ _
      let m : ℝ := min (z + δ) b
      have hzm : z < m := lt_min (by linarith) hzb
      let y : ℝ := (z + m) / 2
      have hzy : z < y := by dsimp [y]; linarith
      have hym : y < m := by dsimp [y]; linarith
      have hyb : y < b := lt_of_lt_of_le hym (min_le_right _ _)
      have hyzδ : y < z + δ := lt_of_lt_of_le hym (min_le_left _ _)
      have hfy : f y ≠ 0 := by
        apply hδ2 y (ne_of_gt hzy)
        rw [abs_lt]
        constructor <;> linarith [hzy, hyzδ, hδ2le, hδpos, hδ2pos]
      let x0 : ℝ := (max a (z - δ) + z) / 2
      have hmaxlt : max a (z - δ) < z := max_lt haz (by linarith)
      have hx0gt : max a (z - δ) < x0 := by dsimp [x0]; linarith
      have hx0z : x0 < z := by dsimp [x0]; linarith
      have hx0a : a < x0 := lt_of_le_of_lt (le_max_left _ _) hx0gt
      have hx0zδ : z - δ < x0 := lt_of_le_of_lt (le_max_right _ _) hx0gt
      have hx0Iooaz : x0 ∈ Ioo a z := ⟨hx0a, hx0z⟩
      have hcontaz : ContinuousOn f (Icc a z) := hcont.continuousOn
      have hsign_ax : 0 < f a * f x0 :=
        sign_same_of_no_zero hcontaz hnoaz ⟨le_refl a, le_of_lt haz⟩ hfa
          x0 ⟨le_of_lt hx0a, le_of_lt hx0z⟩ (hnoaz x0 hx0Iooaz)
      have hx0Ioo1 : x0 ∈ Ioo (z - δ1) z := by
        constructor
        · linarith [hx0zδ, hδ1le]
        · exact hx0z
      have hyIoo1 : y ∈ Ioo z (z + δ1) := by
        constructor
        · exact hzy
        · linarith [hyzδ, hδ1le]
      have hxypos : 0 < f x0 * f y := hposmul x0 hx0Ioo1 y hyIoo1
      have hfay : 0 < f a * f y := by
        have hx0ne : f x0 ≠ 0 := hnoaz x0 hx0Iooaz
        have hx0sq : 0 < f x0 * f x0 := mul_self_pos.mpr hx0ne
        have hmulpos : 0 < (f a * f x0) * (f x0 * f y) := mul_pos hsign_ax hxypos
        have hident : (f a * f x0) * (f x0 * f y) = (f x0 * f x0) * (f a * f y) := by ring
        rw [hident] at hmulpos
        exact (mul_pos_iff_of_pos_left hx0sq).mp hmulpos
      have hfyb : f y * f b < 0 := by
        have hfa2 : 0 < f a * f a := mul_self_pos.mpr hfa
        have hmulneg : (f a * f y) * (f a * f b) < 0 := mul_neg_of_pos_of_neg hfay hprod
        have hident : (f a * f y) * (f a * f b) = (f a * f a) * (f y * f b) := by ring
        rw [hident] at hmulneg
        have hlt : (f a * f a) * (f y * f b) < (f a * f a) * 0 := by simpa using hmulneg
        exact (mul_lt_mul_iff_of_pos_left hfa2).mp hlt
      have hSeq : Sentinel.zeros f ∩ Icc a b = insert z (Sentinel.zeros f ∩ Icc y b) := by
        ext w
        constructor
        · intro hw
          rw [Set.mem_insert_iff]
          by_cases hwz : w = z
          · exact Or.inl hwz
          · right
            have hwzw : z < w := by
              refine lt_of_le_of_ne (hzmin w hw) ?_
              intro h
              exact hwz h.symm
            have hwy : y ≤ w := by
              by_contra hle_w
              have hlt : w < y := lt_of_not_ge hle_w
              have hwzero : f w = 0 := hw.1
              have hwne : w ≠ z := hwz
              have hdist : |w - z| < δ2 := by
                rw [abs_of_pos (by linarith : 0 < w - z)]
                linarith [hzy, hyzδ, hδ2le, hlt]
              exact (hδ2 w hwne hdist) hwzero
            exact ⟨hw.1, ⟨hwy, hw.2.2⟩⟩
        · intro hw
          rw [Set.mem_insert_iff] at hw
          rcases hw with rfl | hw'
          · exact hzS
          · exact ⟨hw'.1, ⟨le_trans (le_of_lt (lt_trans haz hzy)) hw'.2.1, hw'.2.2⟩⟩
      have hznot : z ∉ Sentinel.zeros f ∩ Icc y b := by
        intro h
        have hyz : y ≤ z := h.2.1
        linarith
      have hS'fin : (Sentinel.zeros f ∩ Icc y b).Finite :=
        hfin.subset (fun x hx => hx.1)
      have hcard' : (Sentinel.zeros f ∩ Icc y b).ncard = n := by
        have hins := Set.ncard_insert_of_notMem hznot hS'fin
        rw [← hSeq] at hins
        rw [hcard] at hins
        omega
      exact ih y b hyb hfyb hcard'
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  rcases lt_trichotomy a b with hab | heq | hba
  · exact key _ a b hab (mul_neg_of_neg_of_pos ha hb) rfl
  · subst heq
    linarith
  · exact key _ b a hba (mul_neg_of_pos_of_neg hb ha) rfl

end Sentinel
