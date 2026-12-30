# Sentinel II · Native Phase C · Referee Audit #2

Project `sentinel-quadratic-v2`, paper run 28, revision 1, task `t_ab4c568c`. Native records read independently: manuscript 26 v1 is `approved`; verification 151 is `paranoid`, `accepted`, exit 0, with the two entry hashes below and six distinct checkers. This audit is of the revised release draft, not a new mathematical or Lean campaign.

## What holds up

### Audit #1 closure

| Prior issue | Audit #2 finding |
| --- | --- |
| B1: missing nonzero guard in the abstract | Closed. `paper.tex:41` makes the weighted-zero claim an upper bound for a sum that is not identically zero. Neither the event theorem nor recovery excludes a zero background or an identically zero slice. The README maintains the same distinction. |
| B2: overstated collision-order necessity | Closed. `paper.tex:142–152` and the README now say that the test chooses order `r+1`, not that it is necessary. This order is odd and annihilates through degree `d`. For even `d`, the odd order `d+1=r-1` suffices locally. The proof still uses the fixed additive prescription and exactly `rc+S` jet conditions. |
| B3: prose versus Lean | Closed. Section 7 and the README distinguish arbitrary-order square jet surjectivity (prose; arbitrary-order injectivity is in `ExpJet.lean:307`, and uniform square surjectivity is used at `ZeroCountAux.lean:252–303`), the two-sign domain of (4.4) (the Lean derivative lemma at `OffCenterGaps.lean:7` has `Ba<0`), and Table 1's nonzero derivative from background decay (Lean's `OffCenterBound.lean:49–72` obtains it from an off-center witness). The revised gap proof preserves the sign guard throughout the interval. The table is not a new clause of Theorem 1.1; Figure 1, the cancellation example, and the historical comparison are not formal results. |

Compared revision 1 with `history/before_revision_1/`: all three theorem environments, both table bodies and all numbered equations are byte-identical. Revision 1 snapshot matches the active TeX, PDF, README and notes; the Audit #1 report and verdict remain archived.

### Statement fidelity and scope

| Paper location | Actual Lean statement and audit finding |
| --- | --- |
| Abstract sentences 1–2; Theorem 1.1; (1.1) | `Challenge.lean:20–40,86–91`; `src/Main.lean:22–27`. The spatial derivative is tested only for interior zeros, no derivative condition is placed on endpoint zeros, and the set consists of distinct *positive variances*, not witness pairs. Real coefficients and centers, `n ≥ 1`, positive background variances, nonzero real `a` and `L<R` match. Both finiteness and `4n²+8n+2` match. The sextic comparison is against the general V1 `eventBudget` in `Challenge.lean:51–66` of V1, not a lower bound or an optimal constant. |
| Abstract sentence 3; Theorem 1.2 | `Challenge.lean:66–81`; `src/Main.lean:15–20`. The degree and term-count indices are nonnegative integers; the nonzero witness excludes `m=0`. Zero coefficient polynomials and repeated means/variances are permitted. The finite distinct count, including tangencies once, is bounded by `2 floor((d+2)/2)(m-1)+d`, not a bound counting output multiplicity. |
| Abstract sentence 4; Theorem 6.1 | `Challenge.lean:26–31,42–53,96–112`; `src/Main.lean:29–44`. The assembly retains `n ≥ 1` and the same remaining model hypotheses, the centered/off-center union (not necessarily disjoint), both event conclusions, flip finiteness at every positive variance, constancy on a positive event-free **closed unordered** segment, and both cardinality caps for `0<ell≤h`. It has the pointwise witness disjunction and equal counts **and** exact equality of count images. No constructive complexity claim is made. Table 2 has the correct declaration start lines and supporting names. |

The introduction poses this deterministic one-dimensional question for the specified model. No positivity of signed weights, distinctness, separation, noncancellation, sharpness, matching lower bound, market prediction or historical priority is asserted. The example with a zero slice distinguishes an event from a flip-count change and from an isolated spatial witness. AI assistance is disclosed, not represented as independent human review.

### Mathematical and implementation audit

- **Weighted zero proof (§§2–3):** The active-rate argument loses exactly one jet condition after normalization and differentiation, including the extra zeros in disjoint Rolle gaps. The complete-square normalization uses `vs=tu`; the Gaussian moment map has diagonal `(s/t)^j`, and the minimum-variance atom multiplier is `v^j`. This handles tied centers by summation and keeps the degree cap for every positive gap. In the nonzero-density branch, induction gives a finite zero set, only actual sign changes prescribe odd zeros, and the test kills all jets while pairing strictly positively with the remaining density. In the zero-density branch positivity would be unavailable; square interpolation instead contradicts a nonzero functional, including for equal variances and exact cancellation of broader terms. Corresponding mechanisms are in `ZeroCountStep`, `GaussTransfer`, `DensityBranch`, `ExpJetExact`, and `ZeroCountAux`.
- **Variance elimination and count (§§4–5):** At a root `F'_w=B'+xB/w`; off center the magnitude equation is reversible only with the sign guard. `H'_x` has numerator `w²+4w−4x²`, giving at most two roots per boundary and at most one at the center. The residual derivative factors as `NM/[8x B²(B')²]`; its direct spatial term cancels. `M≡0` would make the nonnegative weighted square nondecreasing on a ray while tending to zero; the resulting ray of zeros contradicts nonzero `B`. The `B≡0` and `N≡0` branches are separate. The ordered-pair polynomials have degree at most three, and the merged diagonal and off-diagonal Gaussians have positive variance. Select one witness per variance before sorting the spots. A barrier-free *open* gap gives nonzero denominators on the closed segment because both ends are witnesses; MVT or Rolle forces a contradiction without crossing any singularity. The off-center budget is `4n²+8n−3` and the fixed-spot budget adds at most five. Checked against `FixedSpot`, `OffCenterGaps`, `PairBudget`, `DominantSlopeTerm`, and `OffCenterBound`. The prose rules out a ray using the weighted-zero theorem; `DominantSlopeTerm.lean:172–188` instead uses normalized quadratic-exponential tail independence for that last step.
- **Recovery (§6):** An identically zero slice has no strict flips. Otherwise the nonzero mixture has finitely many distinct roots. Away from events, the disjoint monotone root intervals persist by joint continuity, and compactness excludes an additional root, including at the window endpoints. Connectedness gives equality of flip counts on the closed segment. Taking each band event and one representative per remaining interval handles empty event sets, endpoint events and singleton bands. `EventFreeConstancy.lean:38–65`, `RepresentativeGrid.lean:7–72`, and `SentinelAssembly.lean:12–48` implement these obligations (the grid uses ranks among the band events).
- **Independent arithmetic:** Symbolic checks passed for both Gaussian square completions, normalization, 11 transfer diagonals and jet multipliers, the fixed-spot derivative and residual factors. An exact jet fixture checked collisions and parity at eight degree caps, including a tangent density zero. Recomputed the V1 leading coefficient `1/12`, 4,000 budget instances, all 14 plotted log coordinates, and the Figure 1 end labels `6,025,427,335` and `16,898`. The all-zero slice example checks on a uniform neighborhood of variance 1. These tests are checks on the printed algebra; they do not replace the proofs.

### Prior art and novelty boundary

- The author-hosted April 8 KMV full version, Proposition 7 and Appendix D, and Moitra–Valiant's Proposition 19 bound the number of zero locations with distinct variances and not-all-zero coefficients. The attribution matches the actual hypotheses and is not a claim that ties preserve tangencies under perturbation.[1][2]
- Bonaccorsi–Hanzon–Lombardi §4, equations (13)–(16), covers polynomial–Gaussian sums and a Wronskian-based generalized Budan–Fourier sequence; §4.2 gives a recursive alternative. This is overlap in the function class and in spatial zero isolation, not a matching count of variance values. The section and equation numbers correctly refer to the preprint, not the differently titled journal publication.[3][9]
- Aldaz–Kounchev–Render §2 describes the extended Chebyshev count for real eigenvalues, applicable to repeated rates of the exponential polynomial after factoring a common width. Schoenberg pp. 165–166 states the convolution sign-variation principle and credits Pólya for the Gaussian case. Neither citation is used as though strict sign changes and all distinct roots were interchangeable.[4][5]
- Zhang–Zhang Lemma B.7 covers tied variances for **sign changes**; Lemma B.8(i) gives the exponential multiplicity lemma and B.8(ii) already uses the core double/triple-root sign test for one atom. Fact B.9 recovers the distinct-variance ordinary-Gaussian result. The revised text credits this overlap; replacing one atom with simultaneous derivative jets and performing exact weighted transfer is the relevant distinction, not the basic exponential test.[7]
- Darrow Lemmas 6.4–6.5 and p. 19 give `2p−2` ordinary-Gaussian real zeros with multiplicity, including tied positive variances, after factoring a common smoothing time. Lemma 5.5 gives uniform approximation by `d+1` ordinary Gaussians, which by itself preserves strict alternating signs, not exact tangencies. Lemma 8.5 controls temporal sign changes of the boundary flux of an odd heat field with births, not zeros or critical values of the fixed-background, single-varying-term family. Binyamini et al. §3 **states**, rather than proves there, a cubic bound for spatial critical points of a fixed positive Gaussian mixture. It is adjacent, not the event theorem. No matching parameter-event bound was found in the primary sources checked; that is not an exhaustive claim about priority. Markov/timeout transfer is inapplicable to this deterministic worst-case count.[6][8]

### Reproduction, PDF and preservation

- Ran both literal README shell blocks in an isolated Linux copy with a separate byte copy of the pinned package caches and no local `.lake/build`. Clean default `lake build` exited 0 with **9,093 jobs**, covering `Lemmas` and `Main`. The inherited manifest and Lean linter diagnostics are nonfatal; the Mathlib checkout is `56a005855ea17e0b0958f73ec801ae140b0a1679`. All 45 solution sources were scanned for proof placeholders, explicit axioms and `native_decide`; none found. Each declaration reports exactly `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator --paranoid` (no positional filename) exited 0, all three targets; `nanoda`, `lean-default`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron` all accepted. The source census returned 40 files / 4,506 lines for the Main closure and 45 / 4,598 for `src`; the closure digest is `455ff688f1a3eab518cb9808172f73f7363937e298f7e6d9a77d99cdae34a225`. README contains none of the specified inline math traps.
- Tectonic 0.17.0 rebuilt the nine letter pages with zero warnings, bad boxes, or unresolved references. `pdfinfo` reports `Author: David Tarkenton`. No leaked path or internal workflow identifier in the title, abstract, theorem headings or figure captions. Page 1 has an eight-line abstract (110 tokens treating each math expression as one), no title math to uppercase, and a substantive, legible log-log plot. Figure 2 has a visible unequal-variance label and strictly interior barrier. The two tables and running heads are legible. All nine pages were rendered at 140 dpi and visually reviewed (key pages individually, the rest by contact sheet); the rendered PNGs and layout text match the shipped PDF exactly.
- Read back the 50 protected V2 Lean/project inputs, four revision inputs and 40 V1 Lean/project inputs after replay: hashes unchanged. No V1 build or edit. No edits to the revised manuscript or protected inputs; no publishing, uploads, pushes, or submissions.

| Audited input | SHA-256 |
| --- | --- |
| `Challenge.lean` | `2a434cbf78580b3fb6be0f69b776a9f5298a245c418b8ae006bd360ce88aee51` |
| `src/Main.lean` | `a6d383e748c1a23d56ff8e3b8a9a10663e075ffe54e43a0369268b40b42e33d0` |
| `paper.tex` | `f427ff11db11f54feb555ab821aa3c0fea1c09ac2e2d22c082c64e577979b815` |
| Shipped `paper.pdf` | `faa6f01b081130d03258a549f18ab2cb5aac2c7681668c5364eddf176d9167b5` |
| Independently rebuilt `paper.pdf` | `ebabd5c49c5a56c2f48bdf8d82374ba62d0fc6390d5e8bbd32fc4193e5946fbd` |
| `README.md` | `2de810a77174ea3aaf8fed9e56baf9166ec4ff7d28d66c0b72775def8435eb58` |

## Blocking issues (must fix)

None. B1–B3 are resolved. No mathematical falsehood, theorem mismatch, broken reproduction command, missing attribution of a directly applicable theorem, or clear release-layout defect was found in the revised draft.

## Minor polish

Optional: add the peer-reviewed Bonaccorsi–Hanzon–Lombardi journal reference alongside the preprint, while retaining the preprint locator for equations (13)–(16).[3][9] No further revision is required for this audit.

## Verdict (APPROVED)

Approve revision 1 for the local Phase C release gate. All three prior issues are closed, the manuscript matches the three locked results, and the clean build, independent six-checker replay, and PDF gate passed. This records an audit verdict only; it is not publication or submission.

## Sources

[1] https://people.csail.mit.edu/moitra/docs/2g-full.pdf
[2] https://arxiv.org/pdf/1004.4223v1
[3] https://arxiv.org/pdf/2305.10313v1
[4] https://arxiv.org/pdf/0805.1618
[5] https://pmc.ncbi.nlm.nih.gov/articles/PMC1062943
[6] https://arxiv.org/pdf/2612.31705v1
[7] https://arxiv.org/pdf/2610.27265v1
[8] https://arxiv.org/pdf/2609.02871v1
[9] https://aimspress.com/article/doi/10.3934/math.20241290
