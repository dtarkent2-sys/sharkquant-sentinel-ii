module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

set_option autoImplicit false
open Set
open scoped BigOperators
noncomputable section

namespace Sentinel

/-! ## Verified V1 definitions, preserved verbatim from
sharkquant-sentinel-bifurcation-v1 (Challenge SHA-256
56042a616042ea194ac974239e757852fa308f4ba3eb7cae5b3080687c746465). -/

/-- Fixed signed sum of Gaussian terms, with coefficient, center, and variance supplied for each term. -/
def background {n : ℕ} (c μ t : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, c i * Real.exp (-((x - μ i)^2) / (2 * t i))

/-- The fixed background plus one centered Gaussian with variance `w` and amplitude `a / sqrt w * exp (-w / 8)`. -/
def exposure (B : ℝ → ℝ) (a w x : ℝ) : ℝ :=
  B x + (a / Real.sqrt w) * Real.exp (-(x^2) / (2 * w) - w / 8)

/-- Strict crossings in the open interval: every sufficiently close pair on opposite sides has opposite signs. -/
def flips (L R : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {x | x ∈ Ioo L R ∧ f x = 0 ∧
    ∃ ε > 0, ∀ y z : ℝ, x - ε < y → y < x → x < z → z < x + ε → f y * f z < 0}

def flipCount (B : ℝ → ℝ) (a L R w : ℝ) : ℕ :=
  (flips L R (exposure B a w)).ncard

/-- Positive variances admitting an interior zero with vanishing spatial derivative. -/
def interiorEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ ∃ x ∈ Ioo L R, exposure B a w x = 0 ∧ deriv (exposure B a w) x = 0}

/-- Positive variances at which either endpoint is a zero. -/
def boundaryEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ (exposure B a w L = 0 ∨ exposure B a w R = 0)}

/-- Distinct exceptional variances, including both stationary interior zeros and endpoint zeros. -/
def events (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  interiorEvents B a L R ∪ boundaryEvents B a L R

/-- The variance forced by an off-center interior tangency, when the background derivative is nonzero. -/
def candidateVariance (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  -x * B x / deriv B x

/-- Logarithmic magnitude condition for an off-center tangency, used with the sign condition `B x * a < 0`. -/
def residual (B : ℝ → ℝ) (a x w : ℝ) : ℝ :=
  Real.log (|B x| / |a|) + Real.log w / 2 + x^2 / (2 * w) + w / 8

/-- Interior event variances witnessed at the origin. -/
def centeredEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ (0 : ℝ) ∈ Ioo L R ∧ deriv B 0 = 0 ∧ exposure B a w 0 = 0}

/-- Interior event variances witnessed away from zero, via the sign and residual conditions. -/
def offCenterEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ ∃ x ∈ Ioo L R, x ≠ 0 ∧ B x * a < 0 ∧
    deriv B x ≠ 0 ∧ w = candidateVariance B x ∧ residual B a x w = 0}

/-- Older spatial-zero budget retained for comparison with Sentinel I; not the quadratic estimate. -/
def zeroBudget (m d : ℕ) : ℕ :=
  m + d * m * (m + 1) + ((m - 1) * m * (m + 1)) / 3

/-- Older Sentinel I event budget, retained only for comparison. -/
def eventBudget (n : ℕ) : ℕ :=
  7 + zeroBudget n 0 + zeroBudget n 1 + 2 * zeroBudget (n * (n + 1) / 2) 3

/-! ## Zero count for polynomial-weighted Gaussian sums

The bound counts distinct real zeros (including tangencies once) of a sum
that is not identically zero. Positive variances may coincide. -/

def zeros (f : ℝ → ℝ) : Set ℝ := {x | f x = 0}

def boundedZeros (f : ℝ → ℝ) (k : ℕ) : Prop := (zeros f).Finite ∧ (zeros f).ncard ≤ k

def qexp (α β : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  p.eval x * Real.exp (α * x^2 + β * x)

/-- r(d) = 2 * ceil((d+1)/2), computed with natural-number division. -/
def r (d : ℕ) : ℕ := 2 * ((d + 2) / 2)

theorem zero_count {m d : ℕ} (P : Fin m → Polynomial ℝ) (μ t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (hne : ∃ x, ∑ i : Fin m, (P i).eval x * Real.exp (-((x - μ i)^2) / (2 * t i)) ≠ 0) :
    boundedZeros (fun x => ∑ i : Fin m,
      (P i).eval x * Real.exp (-((x - μ i)^2) / (2 * t i))) (r d * (m - 1) + d) := by
  sorry

/-! ## V2 primary theorem: the quadratic event bound, replacing V1's
O(n^6) eventBudget with 4n^2 + 8n + 2. -/

theorem quadratic_event_bound {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ)
    (hn : 1 ≤ n) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) :
    let B := background c μ t
    let E := events B a L R
    E.Finite ∧ E.ncard ≤ 4 * n^2 + 8 * n + 2 := by
  sorry

/-! ## V2 full preservation of the V1 conclusions with the quadratic budget
and the universal representative bound 8n^2 + 16n + 5. -/

theorem sentinelBifurcationV2 {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ)
    (hn : 1 ≤ n) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) :
    let B := background c μ t
    let E := events B a L R
    interiorEvents B a L R = centeredEvents B a L R ∪ offCenterEvents B a L R ∧
    E.Finite ∧ E.ncard ≤ 4 * n^2 + 8 * n + 2 ∧
    (∀ w : ℝ, 0 < w → (flips L R (exposure B a w)).Finite) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → Disjoint (uIcc u v) E →
      flipCount B a L R u = flipCount B a L R v) ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc lo hi ∧
        S.card ≤ 2 * (E ∩ Icc lo hi).ncard + 1 ∧
        S.card ≤ 8 * n^2 + 16 * n + 5 ∧
        (∀ w ∈ Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (uIcc w s) E) ∧
          flipCount B a L R w = flipCount B a L R s) ∧
        (flipCount B a L R '' Icc lo hi) = (flipCount B a L R '' (↑S : Set ℝ))) := by
  sorry

end Sentinel
