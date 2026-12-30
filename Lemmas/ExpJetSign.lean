module

public import Mathlib
public import Lemmas.SentinelDefs
public import Lemmas.ExpJetExact
public import Lemmas.SignAtZero

@[expose] public section

open scoped BigOperators

theorem Sentinel.expJet_sign {p : ℕ} (lam : Fin p → ℝ) (hlam : Function.Injective lam)
    (c : Fin p → ℝ) (hc : ∃ i, c i ≠ 0) (s : Finset ℝ) (b : ℝ → ℕ)
    (hbpos : ∀ z ∈ s, 0 < b z) (hsum : ∑ z ∈ s, b z = p - 1)
    (hjet : ∀ z ∈ s, ∀ k : ℕ, k < b z →
      iteratedDeriv k (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0) :
    (∀ z ∈ s, iteratedDeriv (b z) (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z ≠ 0) ∧
    (∀ y : ℝ, (∑ i, c i * Real.exp (lam i * y)) = 0 → y ∈ s) ∧
    (∀ z ∈ s, ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
      0 < t ^ (b z) * (∑ i, c i * Real.exp (lam i * (z + t))) *
        iteratedDeriv (b z) (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z) := by
  classical
  have hex := Sentinel.expJet_exact lam hlam c hc s b hbpos hsum hjet
  have hexact1 : ∀ z ∈ s,
      iteratedDeriv (b z) (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z ≠ 0 := hex.1
  have hexact2 : ∀ y : ℝ,
      (∑ i, c i * Real.exp (lam i * y)) = 0 → y ∈ s := hex.2
  refine ⟨hexact1, hexact2, ?_⟩
  have hcont : ContDiff ℝ ⊤ (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) := by
    apply ContDiff.sum
    intro i hi
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  intro z hz
  have hk : 0 < b z := hbpos z hz
  have hlow : ∀ j : ℕ, j < b z →
      iteratedDeriv j (fun y : ℝ => ∑ i, c i * Real.exp (lam i * y)) z = 0 :=
    fun j hj => hjet z hz j hj
  exact Sentinel.sign_at_zero hcont hk hlow (hexact1 z hz)
