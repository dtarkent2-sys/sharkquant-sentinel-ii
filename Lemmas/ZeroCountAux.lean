module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.GaussMoments
public import Lemmas.GaussSquare
public import Lemmas.StripAtoms
public import Lemmas.StripBroader
public import Lemmas.ExpJetSign
public import Lemmas.ExpJet
public import Lemmas.JetKernel
public import Lemmas.ExpRate
public import Lemmas.FiniteOrder

@[expose] public section

open MeasureTheory
open scoped BigOperators

lemma iteratedDeriv_expSum_apply {p : ℕ} (lam c : Fin p → ℝ) (k : ℕ) (z : ℝ) :
    iteratedDeriv k (fun y : ℝ => ∑ i : Fin p, c i * Real.exp (lam i * y)) z
      = ∑ i : Fin p, c i * iteratedDeriv k (fun y : ℝ => Real.exp (lam i * y)) z := by
  have hcont : ∀ i : Fin p, ContDiff ℝ ⊤ (fun y : ℝ => Real.exp (lam i * y)) := by
    intro i
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hfun : (fun y : ℝ => ∑ i : Fin p, c i * Real.exp (lam i * y))
      = ∑ i : Fin p, fun y : ℝ => c i * Real.exp (lam i * y) := by
    ext y
    simp
  rw [hfun]
  rw [iteratedDeriv_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDeriv_const_mul (c i) ((hcont i).contDiffAt.of_le le_top)]
  · intro i hi
    exact (contDiff_const.mul (hcont i)).contDiffAt.of_le le_top

lemma integral_expSum_mul {p : ℕ} (lam c : Fin p → ℝ) (g : ℝ → ℝ)
    (hint : ∀ i : Fin p, Integrable (fun y : ℝ => Real.exp (lam i * y) * g y)) :
    (∑ i : Fin p, c i * ∫ y : ℝ, Real.exp (lam i * y) * g y)
      = ∫ y : ℝ, (∑ i : Fin p, c i * Real.exp (lam i * y)) * g y := by
  symm
  have hfun : (fun y : ℝ => (∑ i : Fin p, c i * Real.exp (lam i * y)) * g y)
      = fun y : ℝ => ∑ i : Fin p, c i * (Real.exp (lam i * y) * g y) := by
    funext y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hfun]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [MeasureTheory.integral_const_mul]
  · intro i hi
    exact (hint i).const_mul (c i)

lemma even_pow_nonneg (y : ℝ) (N : ℕ) : 0 ≤ y ^ (2 * N) := by
  rw [pow_mul]
  positivity

lemma integrable_poly_exp_quadratic (R : Polynomial ℝ) (a b : ℝ) (ha : 0 < a) :
    Integrable (fun y : ℝ => R.eval y * Real.exp (-a * y ^ 2 + b * y)) := by
  classical
  set N := R.natDegree with hN
  set C : ℝ := ∑ k ∈ Finset.range (N + 1), |R.coeff k| with hC
  have hCnonneg : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro k hk
    exact abs_nonneg _
  have hpoly : ∀ y : ℝ, |R.eval y| ≤ C * (1 + y ^ (2 * N)) := by
    intro y
    have heval : R.eval y = ∑ k ∈ Finset.range (N + 1), R.coeff k * y ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self N) y]
    have h1 : |R.eval y| ≤ ∑ k ∈ Finset.range (N + 1), |R.coeff k * y ^ k| := by
      rw [heval]
      exact Finset.abs_sum_le_sum_abs _ _
    have h2 : ∀ k ∈ Finset.range (N + 1), |R.coeff k * y ^ k| ≤ |R.coeff k| * (1 + y ^ (2 * N)) := by
      intro k hk
      have hklt : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : |y ^ k| ≤ 1 + y ^ (2 * N) := by
        rw [abs_pow]
        by_cases hy : |y| ≤ 1
        · have : |y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
          have hnonneg : 0 ≤ y ^ (2 * N) := even_pow_nonneg y N
          linarith
        · push Not at hy
          have hk2 : k ≤ 2 * N := by omega
          have hle : |y| ^ k ≤ |y| ^ (2 * N) := pow_le_pow_right₀ (le_of_lt hy) hk2
          have hEq : |y| ^ (2 * N) = y ^ (2 * N) := by
            rw [pow_mul, sq_abs, ← pow_mul]
          rw [hEq] at hle
          linarith
      calc |R.coeff k * y ^ k| = |R.coeff k| * |y ^ k| := abs_mul _ _
        _ ≤ |R.coeff k| * (1 + y ^ (2 * N)) := by
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    have h3 : ∑ k ∈ Finset.range (N + 1), |R.coeff k * y ^ k|
        ≤ ∑ k ∈ Finset.range (N + 1), |R.coeff k| * (1 + y ^ (2 * N)) := by
      exact Finset.sum_le_sum h2
    calc |R.eval y| ≤ ∑ k ∈ Finset.range (N + 1), |R.coeff k| * (1 + y ^ (2 * N)) := le_trans h1 h3
      _ = C * (1 + y ^ (2 * N)) := by rw [← Finset.sum_mul]
  set c : ℝ := a / 2 with hcdef
  have hc : 0 < c := by positivity
  have hexp : ∀ y : ℝ, Real.exp (-a * y ^ 2 + b * y) ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-c * y ^ 2) := by
    intro y
    have hsplit : -a * y ^ 2 + b * y = -c * y ^ 2 + (-c * (y - b / (2 * c)) ^ 2 + b ^ 2 / (2 * a)) := by
      rw [hcdef]
      field_simp
      ring
    calc Real.exp (-a * y ^ 2 + b * y) = Real.exp (-c * y ^ 2) * Real.exp (-c * (y - b / (2 * c)) ^ 2 + b ^ 2 / (2 * a)) := by
          rw [hsplit, Real.exp_add]
      _ ≤ Real.exp (-c * y ^ 2) * Real.exp (b ^ 2 / (2 * a)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ c * (y - b / (2 * c)) ^ 2 := by positivity
          linarith
      _ = Real.exp (b ^ 2 / (2 * a)) * Real.exp (-c * y ^ 2) := by ring
  set K : ℝ := C * Real.exp (b ^ 2 / (2 * a)) with hK
  have hKnonneg : 0 ≤ K := by positivity
  have hdom : ∀ y : ℝ, |R.eval y * Real.exp (-a * y ^ 2 + b * y)|
      ≤ K * ((1 : ℝ) + y ^ (2 * N)) * Real.exp (-c * y ^ 2) := by
    intro y
    have hexppos : 0 ≤ Real.exp (-a * y ^ 2 + b * y) := (Real.exp_pos _).le
    have h1 : |R.eval y * Real.exp (-a * y ^ 2 + b * y)| = |R.eval y| * Real.exp (-a * y ^ 2 + b * y) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [h1]
    have hp := hpoly y
    have he := hexp y
    have hnonneg : 0 ≤ 1 + y ^ (2 * N) := by
      have := even_pow_nonneg y N
      linarith
    calc |R.eval y| * Real.exp (-a * y ^ 2 + b * y)
        ≤ C * (1 + y ^ (2 * N)) * Real.exp (-a * y ^ 2 + b * y) := by
          exact mul_le_mul_of_nonneg_right hp hexppos
      _ ≤ C * (1 + y ^ (2 * N)) * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-c * y ^ 2)) := by
          exact mul_le_mul_of_nonneg_left he (mul_nonneg hCnonneg hnonneg)
      _ = K * ((1 : ℝ) + y ^ (2 * N)) * Real.exp (-c * y ^ 2) := by
          rw [hK]; ring
  have hg1 : Integrable (fun y : ℝ => Real.exp (-c * y ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (0 : ℝ)) (by norm_num)
    simpa [Real.rpow_natCast] using h
  have hg2 : Integrable (fun y : ℝ => y ^ (2 * N) * Real.exp (-c * y ^ 2)) := by
    have h0 : (-1 : ℝ) < ((2 * N : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by positivity
      linarith
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := ((2 * N : ℕ) : ℝ)) h0
    convert h using 1
    funext y
    rw [Real.rpow_natCast]
  have hg : Integrable (fun y : ℝ => K * ((1 : ℝ) + y ^ (2 * N)) * Real.exp (-c * y ^ 2)) := by
    have hsum : Integrable (fun y : ℝ => Real.exp (-c * y ^ 2) + y ^ (2 * N) * Real.exp (-c * y ^ 2)) := hg1.add hg2
    have hKmul := hsum.const_mul K
    convert hKmul using 1
    funext y
    ring
  have hmeas : AEStronglyMeasurable (fun y : ℝ => R.eval y * Real.exp (-a * y ^ 2 + b * y)) volume := by
    have hcont : Continuous (fun y : ℝ => R.eval y * Real.exp (-a * y ^ 2 + b * y)) := by
      have hp : Continuous (fun y : ℝ => R.eval y) := by
        simpa using R.continuous
      have he : Continuous (fun y : ℝ => Real.exp (-a * y ^ 2 + b * y)) := by
        apply Real.continuous_exp.comp
        fun_prop
      exact hp.mul he
    exact hcont.aestronglyMeasurable
  exact Integrable.mono' hg hmeas (Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact hdom y)

lemma integrable_exp_gauss_poly (lam v μ s : ℝ) (hv : 0 < v) (hs : 0 < s) (R : Polynomial ℝ) :
    Integrable (fun y : ℝ => Real.exp (lam * y) * Real.exp (-(y ^ 2) / (2 * v)) *
      (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * s)))) := by
  set a : ℝ := 1 / (2 * v) + 1 / (2 * s) with haDef
  have ha : 0 < a := by rw [haDef]; positivity
  set b : ℝ := lam + μ / s with hbDef
  let C : ℝ := Real.exp (-(μ ^ 2) / (2 * s))
  have heq : (fun y : ℝ => Real.exp (lam * y) * Real.exp (-(y ^ 2) / (2 * v)) *
      (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * s))))
      = fun y : ℝ => C * (R.eval y * Real.exp (-a * y ^ 2 + b * y)) := by
    funext y
    have hExp : Real.exp (lam * y) * Real.exp (-(y ^ 2) / (2 * v)) * Real.exp (-((y - μ) ^ 2) / (2 * s))
        = C * Real.exp (-a * y ^ 2 + b * y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [haDef, hbDef]
      field_simp [hv.ne', hs.ne']
      ring
    calc Real.exp (lam * y) * Real.exp (-(y ^ 2) / (2 * v)) * (R.eval y * Real.exp (-((y - μ) ^ 2) / (2 * s)))
        = R.eval y * (Real.exp (lam * y) * Real.exp (-(y ^ 2) / (2 * v)) * Real.exp (-((y - μ) ^ 2) / (2 * s))) := by ring
      _ = R.eval y * (C * Real.exp (-a * y ^ 2 + b * y)) := by rw [hExp]
      _ = C * (R.eval y * Real.exp (-a * y ^ 2 + b * y)) := by ring
  rw [heq]
  exact (integrable_poly_exp_quadratic R a b ha).const_mul C

lemma exp_poly_zero_bound {m d : ℕ} (lam : Fin m → ℝ) (P : Fin m → Polynomial ℝ)
    (hdeg : ∀ i, (P i).natDegree ≤ d)
    (hne : ∃ x : ℝ, (∑ i : Fin m, (P i).eval x * Real.exp (lam i * x)) ≠ 0) :
    Sentinel.boundedZeros (fun x : ℝ => ∑ i : Fin m, (P i).eval x * Real.exp (lam i * x))
      ((d + 1) * m - 1) := by
  classical
  let F : ℝ → ℝ := fun x => ∑ i : Fin m, (P i).eval x * Real.exp (lam i * x)
  let A : Finset ℝ := Finset.univ.image lam
  let κ := {a : ℝ // a ∈ A} × Fin (d + 1)
  let D : ℕ := Fintype.card κ
  have hD : D = (d + 1) * A.card := by
    dsimp [D, κ]
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    ring
  have hA_le : A.card ≤ m := by
    dsimp [A]
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := lam)
  let L : (κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ i : Fin m, ∑ k : Fin (d + 1),
        (P i).coeff k.val * u (⟨lam i, by dsimp [A]; exact Finset.mem_image_of_mem lam (Finset.mem_univ i)⟩, k)
      map_add' := by
        intro u v
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a u
        simp [Finset.mul_sum, mul_left_comm] }
  have hpoly : ∀ (i : Fin m) (x : ℝ),
      (∑ k : Fin (d + 1), (P i).coeff k.val * x ^ k.val) = (P i).eval x := by
    intro i x
    rw [Fin.sum_univ_eq_sum_range (fun k => (P i).coeff k * x ^ k) (d + 1)]
    rw [Polynomial.eval_eq_sum_range' (by have := hdeg i; omega : (P i).natDegree < d + 1) x]
  have hL : ∃ u : κ → ℝ, L u ≠ 0 := by
    obtain ⟨x0, hx0⟩ := hne
    let u0 : κ → ℝ := fun q => x0 ^ q.2.val * Real.exp (x0 * q.1.1)
    refine ⟨u0, ?_⟩
    have hLu0 : L u0 = F x0 := by
      dsimp [L, u0, F]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hpoly i x0, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hLu0]
    exact hx0
  have hmain : ∀ (T : Finset ℝ), (↑T : Set ℝ) ⊆ Sentinel.zeros F → T.card ≤ D - 1 := by
    intro T hTsub
    by_contra hcard
    have hDle : D ≤ T.card := by omega
    obtain ⟨t, htT, htcard⟩ := Finset.exists_subset_card_eq hDle
    let e : (↥t) ≃ Fin D := Finset.equivFinOfCardEq htcard
    let x : Fin D → ℝ := fun j => (e.symm j).val
    have hx_inj : Function.Injective x := by
      intro j1 j2 hx
      apply e.symm.injective
      apply Subtype.ext
      exact hx
    have hx_zero : ∀ j : Fin D, F (x j) = 0 := by
      intro j
      have hmem_t : x j ∈ t := (e.symm j).property
      have hmem_T : x j ∈ T := htT hmem_t
      exact hTsub hmem_T
    let Tmap : (Fin D → ℝ) →ₗ[ℝ] (κ → ℝ) :=
      { toFun := fun c q => ∑ j : Fin D, c j * (x j) ^ q.2.val * Real.exp (x j * q.1.1)
        map_add' := by
          intro c1 c2
          funext q
          dsimp
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        map_smul' := by
          intro a c
          funext q
          dsimp
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring }
    have hTmap_inj : Function.Injective Tmap := by
      intro c1 c2 hc12
      let c : Fin D → ℝ := c1 - c2
      have hc0 : Tmap c = 0 := by
        have hsub : Tmap (c1 - c2) = Tmap c1 - Tmap c2 := Tmap.map_sub c1 c2
        rw [hsub, hc12, sub_self]
      have hcj : ∀ j : Fin D, c j = 0 := by
        apply Sentinel.expJet_rolle x hx_inj c A (fun _ => d + 1)
        · intro z hz k hk
          have hval := congrFun hc0 (⟨z, hz⟩, ⟨k, hk⟩)
          dsimp [Tmap] at hval
          have hderiv : iteratedDeriv k (fun y : ℝ => ∑ j : Fin D, c j * Real.exp (x j * y)) z
              = ∑ j : Fin D, c j * (x j) ^ k * Real.exp (x j * z) := by
            rw [iteratedDeriv_expSum_apply]
            apply Finset.sum_congr rfl
            intro j hj
            have hEq : iteratedDeriv k (fun y : ℝ => Real.exp (x j * y)) z
                = (x j) ^ k * Real.exp (x j * z) := by
              simp
            rw [hEq]
            ring
          rw [hderiv]
          exact hval
        · have hsum_eq : D = ∑ z ∈ A, (d + 1) := by
            rw [hD, Finset.sum_const, Nat.mul_comm (d + 1) A.card]
            simp
          exact le_of_eq hsum_eq
      have : c = 0 := funext hcj
      have hsub : c1 - c2 = 0 := this
      exact sub_eq_zero.mp hsub
    have hfin : Module.finrank ℝ (Fin D → ℝ) = Module.finrank ℝ (κ → ℝ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
    have hTmap_surj : Function.Surjective Tmap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hTmap_inj
    obtain ⟨u, hu⟩ := hL
    obtain ⟨c, hcT⟩ := hTmap_surj u
    have hpair : ∀ c : Fin D → ℝ, L (Tmap c) = ∑ j : Fin D, c j * F (x j) := by
      intro c
      have hterm : ∀ (i : Fin m) (j : Fin D),
          (∑ k : Fin (d + 1), (P i).coeff k.val *
            (c j * (x j) ^ k.val * Real.exp (x j * lam i)))
            = c j * ((P i).eval (x j) * Real.exp (lam i * (x j))) := by
        intro i j
        calc (∑ k : Fin (d + 1), (P i).coeff k.val *
              (c j * (x j) ^ k.val * Real.exp (x j * lam i)))
            = c j * (∑ k : Fin (d + 1), (P i).coeff k.val * (x j) ^ k.val) *
                Real.exp (x j * lam i) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro k hk
              ring
          _ = c j * ((P i).eval (x j) * Real.exp (x j * lam i)) := by
              rw [hpoly i (x j)]
              ring
          _ = c j * ((P i).eval (x j) * Real.exp (lam i * (x j))) := by
              rw [mul_comm (x j) (lam i)]
      dsimp [L, Tmap, F]
      calc
        (∑ i : Fin m, ∑ k : Fin (d + 1), (P i).coeff k.val *
            (∑ j : Fin D, c j * (x j) ^ k.val * Real.exp (x j * lam i)))
          = ∑ i : Fin m, ∑ k : Fin (d + 1), ∑ j : Fin D,
              (P i).coeff k.val * (c j * (x j) ^ k.val * Real.exp (x j * lam i)) := by
              apply Finset.sum_congr rfl; intro i hi
              apply Finset.sum_congr rfl; intro k hk
              rw [Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ j : Fin D, ∑ k : Fin (d + 1),
              (P i).coeff k.val * (c j * (x j) ^ k.val * Real.exp (x j * lam i)) := by
              apply Finset.sum_congr rfl; intro i hi
              rw [Finset.sum_comm]
        _ = ∑ j : Fin D, ∑ i : Fin m, ∑ k : Fin (d + 1),
              (P i).coeff k.val * (c j * (x j) ^ k.val * Real.exp (x j * lam i)) := by
              rw [Finset.sum_comm]
        _ = ∑ j : Fin D, ∑ i : Fin m,
              c j * ((P i).eval (x j) * Real.exp (lam i * (x j))) := by
              apply Finset.sum_congr rfl; intro j hj
              apply Finset.sum_congr rfl; intro i hi
              exact hterm i j
        _ = ∑ j : Fin D, c j * ∑ i : Fin m,
              ((P i).eval (x j) * Real.exp (lam i * (x j))) := by
              apply Finset.sum_congr rfl; intro j hj
              rw [Finset.mul_sum]
    have hzerosum : ∑ j : Fin D, c j * F (x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hx_zero j, mul_zero]
    have hLu_eq : L u = 0 := by
      rw [← hcT, hpair c, hzerosum]
    exact hu hLu_eq
  have hcard : ∀ (T : Finset ℝ), (↑T : Set ℝ) ⊆ Sentinel.zeros F → T.card ≤ (d + 1) * m - 1 := by
    intro T hTsub
    have h1 := hmain T hTsub
    have h2 : D - 1 ≤ (d + 1) * m - 1 := by
      have hmul : (d + 1) * A.card ≤ (d + 1) * m := Nat.mul_le_mul_left _ hA_le
      omega
    exact le_trans h1 h2
  exact Sentinel.finite_of_finset_bound (Sentinel.zeros F) ((d + 1) * m - 1) hcard

lemma range_sum_fin_helper {d : ℕ} (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ d) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * u k)
      = ∑ k : Fin (d + 1), Q.coeff k.val * u k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Q.coeff k * u k) (d + 1)]
  refine Finset.sum_subset ?hsub ?hzero
  · intro k hk
    have hk1 : k < Q.natDegree + 1 := Finset.mem_range.mp hk
    have hk2 : k ≤ Q.natDegree := Nat.lt_succ_iff.mp hk1
    exact Finset.mem_range.mpr (by omega)
  · intro k hk hnot
    have hkgt : Q.natDegree < k := by
      by_contra hle
      apply hnot
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hle))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt]
    ring

lemma range_sum_fin_helper3 {d : ℕ} (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ d)
    (u w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * u k * w k)
      = ∑ k : Fin (d + 1), Q.coeff k.val * u k.val * w k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Q.coeff k * u k * w k) (d + 1)]
  refine Finset.sum_subset ?hsub ?hzero
  · intro k hk
    have hk1 : k < Q.natDegree + 1 := Finset.mem_range.mp hk
    have hk2 : k ≤ Q.natDegree := Nat.lt_succ_iff.mp hk1
    exact Finset.mem_range.mpr (by omega)
  · intro k hk hnot
    have hkgt : Q.natDegree < k := by
      by_contra hle
      apply hnot
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hle))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt]
    ring

lemma sum_split_helper {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ) (t : ι → ℝ)
    (f : ι → ℝ) :
    (∑ i : ι, f i) = (∑ i : {i : ι // t i = v}, f i) + (∑ i : {i : ι // t i ≠ v}, f i) := by
  classical
  have h1 : (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => t i = v), f i)
      = ∑ i : {i : ι // t i = v}, f i :=
    Finset.sum_subtype _ (by intro x; simp) f
  have h2 : (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬ t i = v), f i)
      = ∑ i : {i : ι // t i ≠ v}, f i :=
    Finset.sum_subtype _ (by intro x; simp) f
  rw [← h1, ← h2]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t i = v) f).symm

lemma gauss_decomp_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Polynomial ℝ) (μ t : ι → ℝ) (v : ℝ) (hv : 0 < v)
    (hmin : ∀ i, v ≤ t i) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (Rbr : {i : ι // t i ≠ v} → Polynomial ℝ)
    (hRdiv : ∀ (i : {i : ι // t i ≠ v}) (x : ℝ),
      (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1)) / Sentinel.gaussKer v x =
        ∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
          ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))))
    (x : ℝ) :
    (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) / Sentinel.gaussKer v x
      = (∑ i : {i : ι // t i = v},
          Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ i.1) ^ 2 / (2 * v)) *
            ∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
              iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1))
        + ∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
            (∑ i : {i : ι // t i ≠ v},
              (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
  classical
  have hsplit : (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      = (∑ i : {i : ι // t i = v}, (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1)))
        + (∑ i : {i : ι // t i ≠ v}, (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1))) :=
    sum_split_helper v t (fun i => (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
  rw [hsplit, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have htiv : t i.1 = v := i.2
    rw [htiv, Sentinel.atom_jet_identity v (μ i.1) hv (P i.1) x]
    congr 1
    rw [range_sum_fin_helper3 (P i.1) (hdeg i.1)
      (fun k => v ^ k) (fun k => iteratedDeriv k (fun y : ℝ => Real.exp (x / v * y)) (μ i.1))]
  · have hRHS : (∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
        (∑ i : {i : ι // t i ≠ v},
          (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))))
        = ∑ i : {i : ι // t i ≠ v}, ∫ y : ℝ,
            Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
              ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) := by
      rw [show (fun y : ℝ => Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
          (∑ i : {i : ι // t i ≠ v},
            (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))))
          = fun y : ℝ => ∑ i : {i : ι // t i ≠ v},
            Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
              ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) by
            funext y; rw [Finset.mul_sum]]
      rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset {i : ι // t i ≠ v})]
      intro i hi
      have hlt : v < t i.1 := lt_of_le_of_ne (hmin i.1) (Ne.symm i.2)
      exact integrable_exp_gauss_poly (x / v) v (μ i.1) (t i.1 - v) hv (sub_pos.mpr hlt) (Rbr i)
    rw [hRHS]
    apply Finset.sum_congr rfl
    intro i hi
    exact hRdiv i x

lemma gaussKer_pos (v x : ℝ) (hv : 0 < v) : 0 < Sentinel.gaussKer v x := by
  unfold Sentinel.gaussKer
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * v) := by
    apply Real.sqrt_pos.mpr; positivity
  positivity

lemma r_ge (d : ℕ) : d + 1 ≤ Sentinel.r d := by
  unfold Sentinel.r
  have h := Nat.div_add_mod (d + 2) 2
  have hr : (d + 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

lemma poly_eval_fin {d : ℕ} (R : Polynomial ℝ) (hR : R.natDegree ≤ d) (z : ℝ) :
    (∑ k : Fin (d + 1), R.coeff k.val * z ^ k.val) = R.eval z := by
  have h := range_sum_fin_helper R hR (fun k => z ^ k)
  rw [← h]
  exact (Polynomial.eval_eq_sum_range z).symm

lemma exp_poly_zero_bound_type {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (lam : ι → ℝ) (P : ι → Polynomial ℝ)
    (hdeg : ∀ i, (P i).natDegree ≤ d)
    (hne : ∃ x : ℝ, (∑ i : ι, (P i).eval x * Real.exp (lam i * x)) ≠ 0) :
    Sentinel.boundedZeros (fun x : ℝ => ∑ i : ι, (P i).eval x * Real.exp (lam i * x))
      ((d + 1) * Fintype.card ι - 1) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let lam' : Fin (Fintype.card ι) → ℝ := fun j => lam (e.symm j)
  let P' : Fin (Fintype.card ι) → Polynomial ℝ := fun j => P (e.symm j)
  have hfun_eq : ∀ x : ℝ, (∑ i : ι, (P i).eval x * Real.exp (lam i * x))
      = (∑ j : Fin (Fintype.card ι), (P' j).eval x * Real.exp (lam' j * x)) := by
    intro x
    apply Fintype.sum_equiv e
    intro i
    simp [P', lam']
  have hne' : ∃ x : ℝ, (∑ j : Fin (Fintype.card ι), (P' j).eval x * Real.exp (lam' j * x)) ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by rwa [← hfun_eq x]⟩
  have hdeg' : ∀ j, (P' j).natDegree ≤ d := fun j => hdeg (e.symm j)
  have hb := exp_poly_zero_bound lam' P' hdeg' hne'
  have hfun : (fun x : ℝ => ∑ i : ι, (P i).eval x * Real.exp (lam i * x))
      = fun x : ℝ => ∑ j : Fin (Fintype.card ι), (P' j).eval x * Real.exp (lam' j * x) := funext hfun_eq
  simpa [hfun] using hb

lemma gauss_zero_bound_density_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : ι → Polynomial ℝ) (μ t : ι → ℝ) (v : ℝ) (hv : 0 < v)
    (hmin : ∀ i, v ≤ t i) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (Rbr : {i : ι // t i ≠ v} → Polynomial ℝ)
    (hRdiv : ∀ (i : {i : ι // t i ≠ v}) (x : ℝ),
      (P i.1).eval x * Real.exp (-((x - μ i.1) ^ 2) / (2 * t i.1)) / Sentinel.gaussKer v x =
        ∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
          ((Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))))
    (hH0 : ∀ y : ℝ, (∑ i : {i : ι // t i ≠ v},
      (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))) = 0)
    (hne : ∃ x : ℝ, (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) ≠ 0) :
    Sentinel.boundedZeros (fun x : ℝ => ∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      (Sentinel.r d * (Fintype.card ι - 1) + d) := by
  classical
  let At := {i : ι // t i = v}
  let C : At → ℝ := fun i => Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ i.1) ^ 2 / (2 * v))
  let Q : At → Polynomial ℝ := fun i => Polynomial.C (C i) * P i.1
  let Aexp : ℝ → ℝ := fun x => ∑ i : At, (Q i).eval x * Real.exp ((μ i.1 / v) * x)
  have hQdeg : ∀ i : At, (Q i).natDegree ≤ d := by
    intro i
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg i.1)
  have hterm : ∀ (i : At) (x : ℝ),
      Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ i.1) ^ 2 / (2 * v)) *
        ∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
          iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1)
        = (Q i).eval x * Real.exp ((μ i.1 / v) * x) := by
    intro i x
    have hsum_eval : (∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
        iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1))
        = (P i.1).eval x * Real.exp ((x / v) * (μ i.1)) := by
      have hiter : ∀ k : Fin (d + 1),
          iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1)
            = (x / v) ^ k.val * Real.exp ((x / v) * (μ i.1)) := by
        intro k
        simpa using congrFun (iteratedDeriv_exp_const_mul k.val (x / v)) (μ i.1)
      have hvpow : ∀ k : ℕ, v ^ k * (x / v) ^ k = x ^ k := by
        intro k
        rw [div_pow]
        field_simp [hv.ne']
      calc (∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
            iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1))
          = ∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
              ((x / v) ^ k.val * Real.exp ((x / v) * (μ i.1))) := by
              apply Finset.sum_congr rfl; intro k hk; rw [hiter k]
        _ = ∑ k : Fin (d + 1), (P i.1).coeff k.val * x ^ k.val *
              Real.exp ((x / v) * (μ i.1)) := by
              apply Finset.sum_congr rfl; intro k hk
              rw [← hvpow k.val]
              ring
        _ = (∑ k : Fin (d + 1), (P i.1).coeff k.val * x ^ k.val) *
              Real.exp ((x / v) * (μ i.1)) := by rw [Finset.sum_mul]
        _ = (P i.1).eval x * Real.exp ((x / v) * (μ i.1)) := by rw [poly_eval_fin (P i.1) (hdeg i.1) x]
    calc Real.sqrt (2 * Real.pi * v) * Real.exp (-(μ i.1) ^ 2 / (2 * v)) *
          ∑ k : Fin (d + 1), (P i.1).coeff k.val * v ^ k.val *
            iteratedDeriv k.val (fun y : ℝ => Real.exp (x / v * y)) (μ i.1)
        = C i * ((P i.1).eval x * Real.exp ((x / v) * (μ i.1))) := by
            rw [hsum_eval]
      _ = (C i * (P i.1).eval x) * Real.exp ((μ i.1 / v) * x) := by
            rw [show (x / v) * (μ i.1) = (μ i.1 / v) * x by field_simp [hv.ne']]
            ring
      _ = (Q i).eval x * Real.exp ((μ i.1 / v) * x) := by
            simp [Q, C, Polynomial.eval_mul]
  have hGdecomp : ∀ x : ℝ,
      (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) / Sentinel.gaussKer v x
        = Aexp x := by
    intro x
    have hd := gauss_decomp_aux P μ t v hv hmin hdeg Rbr hRdiv x
    rw [hd]
    have hintzero : (∫ y : ℝ, Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
        (∑ i : {i : ι // t i ≠ v},
          (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v))))) = 0 := by
      have hzero_fun : (fun y : ℝ => Real.exp (x / v * y) * Real.exp (-(y ^ 2) / (2 * v)) *
          (∑ i : {i : ι // t i ≠ v},
            (Rbr i).eval y * Real.exp (-((y - μ i.1) ^ 2) / (2 * (t i.1 - v)))))
          = fun _ => 0 := by
        funext y
        rw [hH0 y, mul_zero]
      rw [hzero_fun]
      simp
    rw [hintzero, add_zero]
    dsimp [Aexp]
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i x
  have hAne : ∃ x : ℝ, Aexp x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    intro hAx
    have hGx : (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) /
        Sentinel.gaussKer v x = 0 := by rw [hGdecomp x, hAx]
    have hKne : Sentinel.gaussKer v x ≠ 0 := ne_of_gt (gaussKer_pos v x hv)
    have hFzero : (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) = 0 :=
      (div_eq_zero_iff.mp hGx).resolve_right hKne
    exact hx hFzero
  have hbA := exp_poly_zero_bound_type (fun i : At => μ i.1 / v) Q hQdeg hAne
  have hFKQ : ∀ x : ℝ,
      (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
        = Aexp x * Sentinel.gaussKer v x := by
    intro x
    have hKne : Sentinel.gaussKer v x ≠ 0 := ne_of_gt (gaussKer_pos v x hv)
    calc (∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
        = ((∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i))) /
            Sentinel.gaussKer v x) * Sentinel.gaussKer v x := by
            field_simp [hKne]
      _ = Aexp x * Sentinel.gaussKer v x := by rw [hGdecomp x]
  have hzeros : Sentinel.zeros (fun x : ℝ => ∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      = Sentinel.zeros Aexp := by
    ext x
    simp only [Sentinel.zeros, Set.mem_ofPred_eq]
    constructor
    · intro hF
      have hKne : Sentinel.gaussKer v x ≠ 0 := ne_of_gt (gaussKer_pos v x hv)
      have h := hFKQ x
      rw [hF] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hKne
    · intro hA
      rw [hFKQ x, hA, zero_mul]
  have hbF : Sentinel.boundedZeros (fun x : ℝ => ∑ i : ι, (P i).eval x * Real.exp (-((x - μ i) ^ 2) / (2 * t i)))
      ((d + 1) * Fintype.card At - 1) := by
    unfold Sentinel.boundedZeros
    constructor
    · rw [hzeros]; exact hbA.1
    · rw [hzeros]; exact hbA.2
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x, hx⟩ := hne
    exact hx (by simp)
  have hn : 1 ≤ Fintype.card ι := by
    have hpos := Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
    omega
  have hAt_le : Fintype.card At ≤ Fintype.card ι := Fintype.card_subtype_le _
  have harith : (d + 1) * Fintype.card At - 1 ≤ Sentinel.r d * (Fintype.card ι - 1) + d := by
    by_cases hc0 : Fintype.card At = 0
    · rw [hc0]
      simp
    · have hcpos : 1 ≤ Fintype.card At := by omega
      have hmul : (d + 1) * Fintype.card At ≤ (d + 1) * Fintype.card ι :=
        Nat.mul_le_mul_left _ hAt_le
      have h1 : (d + 1) * Fintype.card At - 1 ≤ (d + 1) * Fintype.card ι - 1 :=
        Nat.sub_le_sub_right hmul 1
      have h3 : (d + 1) * (Fintype.card ι - 1) ≤ Sentinel.r d * (Fintype.card ι - 1) :=
        Nat.mul_le_mul_right _ (r_ge d)
      have hexpand : (d + 1) * Fintype.card ι - 1 = (d + 1) * (Fintype.card ι - 1) + d := by
        have hsub : Fintype.card ι = (Fintype.card ι - 1) + 1 := (Nat.sub_add_cancel hn).symm
        conv_lhs => rw [hsub]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hexpand] at h1
      have h4 : (d + 1) * (Fintype.card ι - 1) + d ≤ Sentinel.r d * (Fintype.card ι - 1) + d := by
        have := add_le_add_right h3 d
        simpa [Nat.add_comm] using this
      exact le_trans h1 h4
  exact ⟨hbF.1, le_trans hbF.2 harith⟩

