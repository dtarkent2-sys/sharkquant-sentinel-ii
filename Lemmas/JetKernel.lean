module

public import Mathlib
public import Lemmas.SentinelDefs

@[expose] public section

theorem Sentinel.exists_ne_zero_jet {N K : ℕ} (A : Fin K → Fin N → ℝ) (h : K < N) : ∃ c : Fin N → ℝ, c ≠ 0 ∧ ∀ r : Fin K, ∑ i : Fin N, A r i * c i = 0 := by
  classical
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
  { toFun := fun c r => ∑ i : Fin N, A r i * c i
    map_add' := by
      intro x y
      funext r
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      funext r
      simp [Finset.mul_sum, mul_left_comm] }
  have hkerpos : 0 < Module.finrank ℝ f.ker := by
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hdom : Module.finrank ℝ (Fin N → ℝ) = N := Module.finrank_fin_fun (R := ℝ)
    have hle : Module.finrank ℝ f.range ≤ K := by
      calc Module.finrank ℝ f.range ≤ Module.finrank ℝ (Fin K → ℝ) := Submodule.finrank_le _
        _ = K := Module.finrank_fin_fun (R := ℝ)
    omega
  have : Nontrivial f.ker := Module.nontrivial_of_finrank_pos hkerpos
  obtain ⟨x, hx⟩ := exists_ne (0 : f.ker)
  refine ⟨x.1, ?_, ?_⟩
  · intro hzero
    apply hx
    apply Subtype.ext
    simpa using hzero
  · intro r
    have hxmem : x.1 ∈ f.ker := x.2
    rw [LinearMap.mem_ker] at hxmem
    exact congrFun hxmem r
