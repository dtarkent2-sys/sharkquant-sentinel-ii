# Statement and proof map

| Selected declaration (`Main`) | Manuscript | Main dependencies |
| --- | --- | --- |
| `Sentinel.zero_count` | Theorem 1.2, §§2–3 | [`ZeroCount`](../Lemmas/ZeroCount.lean), [`ZeroCountStep`](../Lemmas/ZeroCountStep.lean), [`DensityBranch`](../Lemmas/DensityBranch.lean) |
| `Sentinel.quadratic_event_bound` | Theorem 1.1, §§4–5 | [`EventBound`](../Lemmas/EventBound.lean), [`OffCenterBound`](../Lemmas/OffCenterBound.lean), [`FixedSpot`](../Lemmas/FixedSpot.lean) |
| `Sentinel.sentinelBifurcationV2` | Theorem 6.1, §6 | [`SentinelAssembly`](../Lemmas/SentinelAssembly.lean), [`EventFreeConstancy`](../Lemmas/EventFreeConstancy.lean), [`RepresentativeGrid`](../Lemmas/RepresentativeGrid.lean) |

**Spatial zeros.** Strip the minimum variance. The broader terms transfer to a Gaussian-weighted density; the minimum-variance terms become jets at finitely many centers. An exponential test with prescribed root multiplicities kills the jets and matches the signs of a nonzero density. If the density vanishes identically, square interpolation handles the residual functional separately. The bound is for distinct zeros, not multiplicities.

**Variance events.** At an off-center tangency the variance is determined by the spot and the background derivative. The logarithmic residual uses a sign condition and its derivative yields two finite sums indexed by unordered background pairs. Choosing one spot per distinct variance makes the ordered-gap argument a count of variances, not of spot-variance pairs. The two endpoints and the possible centered tangency supply the remaining fixed-spot contribution.

**Exact count image.** Each non-event segment preserves the strict crossing count. In a closed positive variance band, include each exceptional variance and one point in each nonempty complementary interval. The image of the count over the chosen points is exactly its image over the band. The set is existential, not an efficient search algorithm.

**Formal boundary.** The manuscript separately discusses variable-order square jet surjectivity by dimension, an extended domain for a derivative formula, a decay argument replacing a witness, and illustrative calculations. These are not additional Comparator targets. The manuscript makes no claim of optimality, historical priority, or market consequences.

**Provenance.** Native Proof Finder project `sentinel-quadratic-v2`, verification 151, and native Phase C run 28. The original statement and solution hashes are in the [native receipt](native-verification.json). The publication port adds Lean module headers and visibility, reorganizes the source root, and updates documentation comments in the Challenge; its own bytes are recorded in the [release checksums](../SHA256SUMS.txt). The paper PDF and TeX retain their original Phase C source references and hashes. Sentinel I is an independent repository and was not modified.
