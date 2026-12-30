module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ExpJetSign
public import Lemmas.SignChangeLib

@[expose] public section

open scoped BigOperators
open Set
namespace Sentinel

theorem expJet_sc {p : ℕ} (lam : Fin p → ℝ) (hlam : Function.Injective lam)
    (c : Fin p → ℝ) (hc : ∃ i, c i ≠ 0) (s : Finset ℝ) (b : ℝ → ℕ)
    (hbpos : ∀ z ∈ s, 0 < b z) (hsum : ∑ z ∈ s, b z = p - 1)
    (hjet : ∀ z ∈ s, ∀ k : ℕ, k < b z →
      iteratedDeriv k (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0) :
    ∀ z : ℝ, SC (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z ↔ z ∈ s ∧ Odd (b z) := by
  classical
  let J : ℝ → ℝ := fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)
  obtain ⟨hDne, hzero_in, hsign⟩ :=
    Sentinel.expJet_sign lam hlam c hc s b hbpos hsum hjet
  intro z
  constructor
  · intro hSC
    have hzJ : J z = 0 := hSC.1
    have hz : z ∈ s := hzero_in z hzJ
    refine ⟨hz, ?_⟩
    by_contra hnotOdd
    have heven : Even (b z) := by simpa using hnotOdd
    let D : ℝ := iteratedDeriv (b z) J z
    have hDnz : D ≠ 0 := hDne z hz
    obtain ⟨δ, hδpos, hδ⟩ := hsign z hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hSC.2 δ hδpos
    have hx_abs : |x - z| < δ := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hy_abs : |y - z| < δ := by
      rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hx_ne : 0 < |x - z| := abs_pos.mpr (by linarith [hx.2])
    have hy_ne : 0 < |y - z| := abs_pos.mpr (by linarith [hy.1])
    have hxsign := hδ (x - z) hx_ne hx_abs
    have hysign := hδ (y - z) hy_ne hy_abs
    have hxarg : z + (x - z) = x := by ring
    have hyarg : z + (y - z) = y := by ring
    rw [hxarg] at hxsign
    rw [hyarg] at hysign
    have hpow_pos : ∀ t : ℝ, t ≠ 0 → 0 < t ^ (b z) := by
      intro t ht
      rcases heven with ⟨k, hk⟩
      rw [hk, pow_add]
      exact mul_self_pos.mpr (pow_ne_zero k ht)
    have htpx : 0 < (x - z) ^ (b z) := hpow_pos (x - z) (by linarith [hx.2])
    have htpy : 0 < (y - z) ^ (b z) := hpow_pos (y - z) (by linarith [hy.1])
    have hxD : 0 < J x * D := by
      have h1 : 0 < (x - z) ^ (b z) * (J x * D) := by
        rw [← mul_assoc]
        exact hxsign
      rcases lt_trichotomy (J x * D) 0 with hneg | hzero | hpos
      · have hneg' : (x - z) ^ (b z) * (J x * D) < 0 :=
          mul_neg_of_pos_of_neg htpx hneg
        linarith
      · rw [hzero, mul_zero] at h1
        linarith
      · exact hpos
    have hyD : 0 < J y * D := by
      have h1 : 0 < (y - z) ^ (b z) * (J y * D) := by
        rw [← mul_assoc]
        exact hysign
      rcases lt_trichotomy (J y * D) 0 with hneg | hzero | hpos
      · have hneg' : (y - z) ^ (b z) * (J y * D) < 0 :=
          mul_neg_of_pos_of_neg htpy hneg
        linarith
      · rw [hzero, mul_zero] at h1
        linarith
      · exact hpos
    have hD2 : 0 < D * D := mul_self_pos.mpr hDnz
    have hposprod : 0 < (J x * D) * (J y * D) := mul_pos hxD hyD
    have hnegprod : (J x * D) * (J y * D) < 0 := by
      have hconv : (J x * D) * (J y * D) = (J x * J y) * (D * D) := by ring
      rw [hconv]
      exact mul_neg_of_neg_of_pos hxy hD2
    linarith
  · rintro ⟨hz, hodd⟩
    have hJz : J z = 0 := by
      have h0 := hjet z hz 0 (hbpos z hz)
      simpa [iteratedDeriv_zero] using h0
    refine ⟨hJz, ?_⟩
    intro ε hεpos
    let D : ℝ := iteratedDeriv (b z) J z
    have hDnz : D ≠ 0 := hDne z hz
    obtain ⟨δ, hδpos, hδ⟩ := hsign z hz
    let η : ℝ := min δ ε
    have hηpos : 0 < η := lt_min hδpos hεpos
    let t : ℝ := η / 2
    have htpos : 0 < t := by dsimp [t]; linarith
    have htη : t < η := by dsimp [t]; linarith
    have htδ : t < δ := lt_of_lt_of_le htη (min_le_left _ _)
    have htε : t < ε := lt_of_lt_of_le htη (min_le_right _ _)
    have htabs : |t| = t := abs_of_pos htpos
    have hmtabs : |-t| = t := by rw [abs_neg, abs_of_pos htpos]
    have h1 := hδ t (by rw [htabs]; exact htpos) (by rw [htabs]; exact htδ)
    have h2 := hδ (-t) (by rw [hmtabs]; exact htpos) (by rw [hmtabs]; exact htδ)
    have hnegpow : (-t) ^ (b z) = -(t ^ (b z)) := hodd.neg_pow t
    rw [hnegpow] at h2
    have hzsub : z + -t = z - t := by ring
    rw [hzsub] at h2
    have htpow : 0 < t ^ (b z) := pow_pos htpos (b z)
    have hA : 0 < J (z + t) * D := by
      have h1' : 0 < t ^ (b z) * (J (z + t) * D) := by
        rw [← mul_assoc]
        exact h1
      rcases lt_trichotomy (J (z + t) * D) 0 with hneg | hzero | hpos
      · have hneg' : t ^ (b z) * (J (z + t) * D) < 0 :=
          mul_neg_of_pos_of_neg htpow hneg
        linarith
      · rw [hzero, mul_zero] at h1'
        linarith
      · exact hpos
    have h2' : 0 < (-(t ^ (b z))) * (J (z - t) * D) := by
      have hconv : (-(t ^ (b z))) * (J (z - t) * D) =
          -(t ^ (b z)) * J (z - t) * D := by ring
      rw [hconv]
      exact h2
    have hB : J (z - t) * D < 0 := by
      have hnegpow' : -(t ^ (b z)) < 0 := by linarith [htpow]
      rcases lt_trichotomy (J (z - t) * D) 0 with hneg | hzero | hpos
      · exact hneg
      · rw [hzero, mul_zero] at h2'
        linarith
      · have hneg' : (-(t ^ (b z))) * (J (z - t) * D) < 0 :=
          mul_neg_of_neg_of_pos hnegpow' hpos
        linarith
    have hD2 : 0 < D * D := mul_self_pos.mpr hDnz
    have hprod : (J (z + t) * D) * (J (z - t) * D) < 0 :=
      mul_neg_of_pos_of_neg hA hB
    have hconv : (J (z + t) * D) * (J (z - t) * D) =
        (J (z + t) * J (z - t)) * (D * D) := by ring
    rw [hconv] at hprod
    have hAB : J (z + t) * J (z - t) < 0 := by
      rcases lt_trichotomy (J (z + t) * J (z - t)) 0 with hneg | hzero | hpos
      · exact hneg
      · rw [hzero, zero_mul] at hprod
        linarith
      · have : 0 < (J (z + t) * J (z - t)) * (D * D) := mul_pos hpos hD2
        linarith
    refine ⟨z - t, ⟨by linarith, by linarith⟩, z + t, ⟨by linarith, by linarith⟩, ?_⟩
    simpa [mul_comm] using hAB

end Sentinel
