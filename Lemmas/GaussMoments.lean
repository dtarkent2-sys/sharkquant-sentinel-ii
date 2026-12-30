module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

open MeasureTheory
open scoped BigOperators
open Sentinel
noncomputable section

private def momPoly (m : ℕ → ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (((Nat.choose k j : ℕ) : ℝ) * m (k - j)) * Polynomial.X ^ j

private def opPoly (m : ℕ → ℝ) (d : ℕ) (R : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (R.coeff k) * momPoly m k

private lemma gauss_pow_integrable (u : ℝ) (hu : 0 < u) (j : ℕ) :
    Integrable (fun z : ℝ => z ^ j * gaussKer u z) := by
  have hu0 : u ≠ 0 := hu.ne'
  have hb : (0 : ℝ) < 1 / (2 * u) := by positivity
  have hj : (-1 : ℝ) < (j : ℝ) := by
    have : (0 : ℝ) ≤ (j : ℝ) := by positivity
    linarith
  have hbase : Integrable (fun z : ℝ => z ^ j * Real.exp (-(1 / (2 * u)) * z ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * u)) hb (s := (j : ℝ)) hj
    simpa only [Real.rpow_natCast] using h
  have h2 : Integrable (fun z : ℝ => (Real.sqrt (2 * Real.pi * u))⁻¹ * (z ^ j * Real.exp (-(1 / (2 * u)) * z ^ 2))) :=
    hbase.const_mul (Real.sqrt (2 * Real.pi * u))⁻¹
  convert h2 using 1
  funext z
  unfold gaussKer
  rw [show -(z ^ 2) / (2 * u) = -(1 / (2 * u)) * z ^ 2 by field_simp [hu0]]
  ring

private lemma gauss_m0 (u : ℝ) (hu : 0 < u) :
    ∫ z : ℝ, gaussKer u z = 1 := by
  have hu0 : u ≠ 0 := hu.ne'
  have hSne : Real.sqrt (2 * Real.pi * u) ≠ 0 := by positivity
  unfold gaussKer
  rw [MeasureTheory.integral_const_mul]
  have hexp : (fun z : ℝ => Real.exp (-(z ^ 2) / (2 * u))) = (fun z : ℝ => Real.exp (-(1 / (2 * u)) * z ^ 2)) := by
    funext z
    congr 1
    field_simp [hu0]
  rw [hexp, integral_gaussian]
  have hsq : Real.sqrt (Real.pi / (1 / (2 * u))) = Real.sqrt (2 * Real.pi * u) := by
    congr 1
    field_simp [hu0]
  rw [hsq]
  exact inv_mul_cancel₀ hSne

private lemma integral_eq_opPoly (u : ℝ) (hu : 0 < u) (R : Polynomial ℝ) (d : ℕ)
    (hR : R.natDegree ≤ d) (η : ℝ) :
    ∫ z : ℝ, R.eval (η + z) * gaussKer u z
      = (opPoly (fun j => ∫ z : ℝ, z ^ j * gaussKer u z) d R).eval η := by
  set m : ℕ → ℝ := fun j => ∫ z : ℝ, z ^ j * gaussKer u z with hm
  set K : ℝ → ℝ := fun z => gaussKer u z with hK
  have hint : ∀ j : ℕ, Integrable (fun z : ℝ => z ^ j * K z) := by
    intro j
    simpa [hK] using gauss_pow_integrable u hu j
  have hRexp : ∀ z : ℝ, R.eval (η + z) = ∑ k ∈ Finset.range (d + 1), R.coeff k * (η + z) ^ k := by
    intro z
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR) (η + z)
  have hterm_int : ∀ k : ℕ, Integrable (fun z : ℝ => (R.coeff k * (η + z) ^ k) * K z) := by
    intro k
    have hfun : (fun z : ℝ => (R.coeff k * (η + z) ^ k) * K z)
        = fun z : ℝ => ∑ j ∈ Finset.range (k + 1),
            (R.coeff k * (((Nat.choose k j : ℕ) : ℝ) * η ^ j)) * (z ^ (k - j) * K z) := by
      funext z
      rw [add_pow η z k, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ (fun j hj => (hint (k - j)).const_mul _)
  have hinner : ∀ k : ℕ,
      ∫ z : ℝ, (R.coeff k * (η + z) ^ k) * K z
        = R.coeff k * (momPoly m k).eval η := by
    intro k
    have hfun : (fun z : ℝ => (R.coeff k * (η + z) ^ k) * K z)
        = fun z : ℝ => ∑ j ∈ Finset.range (k + 1),
            (R.coeff k * (((Nat.choose k j : ℕ) : ℝ) * η ^ j)) * (z ^ (k - j) * K z) := by
      funext z
      rw [add_pow η z k, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hfun]
    rw [MeasureTheory.integral_finsetSum]
    · calc ∑ j ∈ Finset.range (k + 1), ∫ z : ℝ, (R.coeff k * (((Nat.choose k j : ℕ) : ℝ) * η ^ j)) * (z ^ (k - j) * K z)
          = ∑ j ∈ Finset.range (k + 1), (R.coeff k * (((Nat.choose k j : ℕ) : ℝ) * η ^ j)) * (∫ z : ℝ, z ^ (k - j) * K z) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [MeasureTheory.integral_const_mul]
        _ = ∑ j ∈ Finset.range (k + 1), R.coeff k * ((((Nat.choose k j : ℕ) : ℝ) * η ^ j) * m (k - j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hval : ∫ z : ℝ, z ^ (k - j) * K z = m (k - j) := by
                simp [hm, hK]
              rw [hval]
              ring
        _ = R.coeff k * ∑ j ∈ Finset.range (k + 1), (((Nat.choose k j : ℕ) : ℝ) * η ^ j) * m (k - j) := by
              rw [Finset.mul_sum]
        _ = R.coeff k * (momPoly m k).eval η := by
              congr 1
              rw [momPoly, Polynomial.eval_finsetSum]
              apply Finset.sum_congr rfl
              intro j hj
              simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              ring
    · intro j hj
      exact (hint (k - j)).const_mul _
  calc ∫ z : ℝ, R.eval (η + z) * K z
      = ∫ z : ℝ, ∑ k ∈ Finset.range (d + 1), (R.coeff k * (η + z) ^ k) * K z := by
          congr 1
          funext z
          rw [hRexp z, Finset.sum_mul]
    _ = ∑ k ∈ Finset.range (d + 1), ∫ z : ℝ, (R.coeff k * (η + z) ^ k) * K z := by
          rw [MeasureTheory.integral_finsetSum]
          intro k hk
          exact hterm_int k
    _ = ∑ k ∈ Finset.range (d + 1), R.coeff k * (momPoly m k).eval η := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hinner k
    _ = (opPoly m d R).eval η := by
          rw [opPoly, Polynomial.eval_finsetSum]
          apply Finset.sum_congr rfl
          intro k hk
          simp [Polynomial.eval_mul, Polynomial.eval_C]

private lemma momPoly_eq_X_pow_add_tail (m : ℕ → ℝ) (hm0 : m 0 = 1) (k : ℕ) :
    ∃ L : Polynomial ℝ, L.natDegree ≤ k ∧
      momPoly m (k + 1) = Polynomial.X ^ (k + 1) + L := by
  refine ⟨∑ j ∈ Finset.range (k + 1),
    Polynomial.C (((Nat.choose (k + 1) j : ℕ) : ℝ) * m (k + 1 - j)) * Polynomial.X ^ j, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (Polynomial.C (((Nat.choose (k + 1) j : ℕ) : ℝ) * m (k + 1 - j)) * Polynomial.X ^ j).natDegree
        ≤ (Polynomial.X ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ j := Polynomial.natDegree_X_pow_le j
      _ ≤ k := hjle
  · unfold momPoly
    rw [Finset.sum_range_succ]
    have hlast : Polynomial.C (((Nat.choose (k + 1) (k + 1) : ℕ) : ℝ) * m (k + 1 - (k + 1))) * Polynomial.X ^ (k + 1) = Polynomial.X ^ (k + 1) := by
      rw [Nat.choose_self, Nat.sub_self]
      norm_num [hm0]
    rw [hlast, add_comm]

private lemma opPoly_surj (m : ℕ → ℝ) (hm0 : m 0 = 1) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : Q.natDegree ≤ d) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧ opPoly m d R = Q := by
  induction d generalizing Q with
  | zero =>
    refine ⟨Q, hQ, ?_⟩
    have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
    have hmom0 : momPoly m 0 = 1 := by
      unfold momPoly
      rw [show (0 : ℕ) + 1 = 1 by norm_num]
      rw [Finset.sum_range_one]
      norm_num [hm0]
    unfold opPoly
    rw [show (0 : ℕ) + 1 = 1 by norm_num, Finset.sum_range_one]
    rw [hmom0, mul_one]
    exact hQeq.symm
  | succ d ih =>
    obtain ⟨L, hLdeg, hmom_split⟩ := momPoly_eq_X_pow_add_tail m hm0 d
    let c : ℝ := Q.coeff (d + 1)
    let Q'' : Polynomial ℝ := Q - Polynomial.C c * Polynomial.X ^ (d + 1) - Polynomial.C c * L
    have hQ''deg : Q''.natDegree ≤ d := by
      have hQd : (Q - Polynomial.C c * Polynomial.X ^ (d + 1)).natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hNd : N = d + 1
        · subst N
          simp [c]
        · have hNgt : d + 1 < N := by omega
          have hQcoeff : Q.coeff N = 0 := (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hQ) N hNgt
          simp [hQcoeff, hNd]
      have hLc : (Polynomial.C c * L).natDegree ≤ d :=
        le_trans (Polynomial.natDegree_C_mul_le c L) hLdeg
      calc Q''.natDegree
          = ((Q - Polynomial.C c * Polynomial.X ^ (d + 1)) - Polynomial.C c * L).natDegree := rfl
        _ ≤ max (Q - Polynomial.C c * Polynomial.X ^ (d + 1)).natDegree (Polynomial.C c * L).natDegree :=
              Polynomial.natDegree_sub_le _ _
        _ ≤ d := max_le hQd hLc
    obtain ⟨R', hR'deg, hR'op⟩ := ih Q'' hQ''deg
    let R : Polynomial ℝ := R' + Polynomial.C c * Polynomial.X ^ (d + 1)
    refine ⟨R, ?_, ?_⟩
    · have hpart : (Polynomial.C c * Polynomial.X ^ (d + 1)).natDegree ≤ d + 1 :=
        Polynomial.natDegree_C_mul_X_pow_le c (d + 1)
      calc R.natDegree ≤ max R'.natDegree (Polynomial.C c * Polynomial.X ^ (d + 1)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ d + 1 := max_le (le_trans hR'deg (Nat.le_succ d)) hpart
    · have hsum_first : ∑ k ∈ Finset.range (d + 1), Polynomial.C (R.coeff k) * momPoly m k = opPoly m d R' := by
        unfold opPoly
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < d + 1 := Finset.mem_range.mp hk
        have hkne : k ≠ d + 1 := by omega
        have hcoeff : R.coeff k = R'.coeff k := by
          simp [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkne]
        rw [hcoeff]
      have hlast_coeff : R.coeff (d + 1) = c := by
        have hR'zero : R'.coeff (d + 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          exact lt_of_le_of_lt hR'deg (Nat.lt_succ_self d)
        simp [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hR'zero, c]
      calc opPoly m (d + 1) R
          = (∑ k ∈ Finset.range (d + 1), Polynomial.C (R.coeff k) * momPoly m k)
              + Polynomial.C (R.coeff (d + 1)) * momPoly m (d + 1) := by
              unfold opPoly
              rw [Finset.sum_range_succ]
        _ = opPoly m d R' + Polynomial.C c * momPoly m (d + 1) := by
              rw [hsum_first, hlast_coeff]
        _ = Q'' + Polynomial.C c * (Polynomial.X ^ (d + 1) + L) := by
              rw [hR'op, hmom_split]
        _ = Q := by
              unfold Q''
              ring

theorem Sentinel.gauss_moment_surj {u : ℝ} (hu : 0 < u) (d : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ d) : ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧ ∀ η : ℝ, ∫ z : ℝ, R.eval (η + z) * Sentinel.gaussKer u z = Q.eval η := by
  have hm0 : (fun j : ℕ => ∫ z : ℝ, z ^ j * Sentinel.gaussKer u z) 0 = 1 := by
    simpa using gauss_m0 u hu
  obtain ⟨R, hRdeg, hRop⟩ := opPoly_surj (fun j : ℕ => ∫ z : ℝ, z ^ j * Sentinel.gaussKer u z) hm0 d Q hQ
  refine ⟨R, hRdeg, ?_⟩
  intro η
  rw [integral_eq_opPoly u hu R d hRdeg η, hRop]
