module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.BackgroundExp
public import Lemmas.PairBudget
public import Lemmas.QexpZeroBound
public import Lemmas.OffCenterGaps
public import Lemmas.DominantSlopeTerm
public import Lemmas.FiniteGaps

@[expose] public section

open Set

private theorem zbound {n d : ℕ} {B : ℝ → ℝ} {α β : Fin n → ℝ} {p : Fin n → Polynomial ℝ}
    (h : ∀ x, B x = ∑ i, Sentinel.qexp (α i) (β i) (p i) x)
    (hα : ∀ i, α i < 0) (hd : ∀ i, (p i).natDegree ≤ d) (hb : B ≠ 0) :
    (Sentinel.zeros B).Finite ∧ (Sentinel.zeros B).ncard ≤ Sentinel.r d * (n - 1) + d := by
  have hsum : (fun x => ∑ i, Sentinel.qexp (α i) (β i) (p i) x) ≠ 0 := by
    intro e
    apply hb
    funext x
    rw [h x]
    exact congrFun e x
  have hz := Sentinel.qexp_zero_bound α β p hα hd hsum
  have heq : Sentinel.zeros B =
      Sentinel.zeros (fun x : ℝ => ∑ i, Sentinel.qexp (α i) (β i) (p i) x) := by
    ext x
    simp [Sentinel.zeros, h x]
  rw [heq]
  exact hz

private theorem zunion {X Y : Set ℝ} {a b : ℕ} (h : X.Finite ∧ X.ncard ≤ a) (g : Y.Finite ∧ Y.ncard ≤ b) :
    (X ∪ Y).Finite ∧ (X ∪ Y).ncard ≤ a + b :=
  ⟨h.1.union g.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add h.2 g.2)⟩

theorem Sentinel.offcenter_bound {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (hn : 1 ≤ n) (ht : ∀ i, 0 < t i) :
    (Sentinel.offCenterEvents (Sentinel.background c μ t) a L R).Finite ∧
    (Sentinel.offCenterEvents (Sentinel.background c μ t) a L R).ncard ≤ 4 * n ^ 2 + 8 * n - 3 := by
  classical
  let B := Sentinel.background c μ t
  let X := {x ∈ Ioo L R | x ≠ 0 ∧ B x * a < 0 ∧ deriv B x ≠ 0 ∧
    0 < Sentinel.candidateVariance B x ∧ Sentinel.residual B a x (Sentinel.candidateVariance B x) = 0}
  have he : Sentinel.offCenterEvents B a L R = Sentinel.candidateVariance B '' X := by
    ext w
    constructor
    · rintro ⟨hw,x,hx,h0,ha,hp,rfl,hr⟩
      exact ⟨x,⟨hx,h0,ha,hp,hw,hr⟩,rfl⟩
    · rintro ⟨x,⟨hx,h0,ha,hp,hw,hr⟩,rfl⟩
      exact ⟨hw,x,hx,h0,ha,hp,rfl,hr⟩
  rw [he]
  rcases X.eq_empty_or_nonempty with h | ⟨x,hx,hx0,hax,hpx,_⟩
  · simp [h]
  have hb : B ≠ 0 := fun e => left_ne_zero_of_mul hax.ne (congrFun e x)
  have hp : deriv B ≠ 0 := fun e => hpx (congrFun e x)
  obtain ⟨hs,⟨α,β,p,hd,heB⟩,⟨α',β',p',hd',heP⟩⟩ := Sentinel.background_expansions c μ t ht
  obtain ⟨A,C,P,Q,hD,hN,hM⟩ := Sentinel.pair_expansions c μ t ht
  let b0 : ℕ := Sentinel.r 0 * (n - 1) + 0
  let b1 : ℕ := Sentinel.r 1 * (n - 1) + 1
  let b3 : ℕ := Sentinel.r 3 * (n * (n + 1) / 2 - 1) + 3
  have hzB : (Sentinel.zeros B).Finite ∧ (Sentinel.zeros B).ncard ≤ b0 :=
    zbound heB (fun i => (hd i).1) (fun i => (hd i).2) hb
  have hzP : (Sentinel.zeros (deriv B)).Finite ∧ (Sentinel.zeros (deriv B)).ncard ≤ b1 :=
    zbound heP (fun i => (hd' i).1) (fun i => (hd' i).2) hp
  have hzM : (Sentinel.zeros (Sentinel.offM B)).Finite ∧
      (Sentinel.zeros (Sentinel.offM B)).ncard ≤ b3 :=
    zbound hM (fun i => (hD i).1) (fun i => (hD i).2.2) (Sentinel.offM_ne_zero c μ t ht hb)
  let N := {z | Sentinel.offN B ≠ 0 ∧ Sentinel.offN B z = 0}
  have hzN : N.Finite ∧ N.ncard ≤ b3 := by
    by_cases h : Sentinel.offN B = 0
    · simp [N, h]
    · have e : N = Sentinel.zeros (Sentinel.offN B) := by
        ext z; simp [N, h, Sentinel.zeros]
      rw [e]
      exact zbound hN (fun i => (hD i).1) (fun i => (hD i).2.1) h
  have hH0 : ({0} : Set ℝ).Finite ∧ ({0} : Set ℝ).ncard ≤ 1 := by simp
  have hH1 := zunion hzN hzM
  have hH2 := zunion hzP hH1
  have hH3 := zunion hzB hH2
  have hH4 := zunion hH0 hH3
  let H : Set ℝ := ({0} : Set ℝ) ∪
    (Sentinel.zeros B ∪ (Sentinel.zeros (deriv B) ∪ (N ∪ Sentinel.zeros (Sentinel.offM B))))
  have hH : H.Finite ∧ H.ncard ≤ 1 + (b0 + (b1 + (b3 + b3))) := by
    refine ⟨by simpa [H] using hH4.1, ?_⟩
    have ht' := hH4.2
    simp only [H] at ht' ⊢
    exact ht'
  have hdiff : Differentiable ℝ (deriv B) :=
    (ContDiff.deriv' (n := ⊤) (hs.of_le le_top)).differentiable (by simp)
  have hh := Sentinel.ordered_image_bound X H (Sentinel.candidateVariance B) (1 + (b0 + (b1 + (b3 + b3)))) hH.1 hH.2 (by
    intro u hu v hv huv hne
    obtain ⟨z,hz,hz'⟩ := Sentinel.offcenter_gap B a (hs.differentiable (by simp)) hdiff huv hu.2 hv.2 hne
    refine ⟨z, hz, ?_⟩
    rcases hz' with h0 | hBz | hPz | hNz | hMz
    · exact Or.inl h0
    · exact Or.inr (Or.inl hBz)
    · exact Or.inr (Or.inr (Or.inl hPz))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hNz)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hMz))))
  refine ⟨hh.1, hh.2.trans ?_⟩
  have harith : 1 + (b0 + (b1 + (b3 + b3))) + 1 ≤ 4 * n ^ 2 + 8 * n - 3 := by
    have hr0 : Sentinel.r 0 = 2 := by norm_num [Sentinel.r]
    have hr1 : Sentinel.r 1 = 2 := by norm_num [Sentinel.r]
    have hr3 : Sentinel.r 3 = 4 := by norm_num [Sentinel.r]
    dsimp [b0, b1, b3]
    rw [hr0, hr1, hr3]
    set M := n * (n + 1) / 2 with hMdef
    have hM1 : 1 ≤ M := by
      have h2 : 2 ≤ n * (n + 1) := by
        calc 2 = 1 * 2 := by norm_num
          _ ≤ n * (n + 1) := Nat.mul_le_mul hn (by omega)
      rw [hMdef]
      omega
    have hMle : 2 * M ≤ n * n + n := by
      have h := Nat.mul_div_le (n * (n + 1)) 2
      have e : n * (n + 1) = n * n + n := by ring
      rw [hMdef]
      omega
    have hsq : n ^ 2 = n * n := by ring
    rw [hsq]
    omega
  exact harith
