# Sentinel II: A Quadratic Event Bound for Signed Gaussian Mixtures

**David Tarkenton** · [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Research notes and review](research/README.md)

**Sentinel II bounds the exceptional variances of a signed Gaussian sum by $4n^2+8n+2$, improving the sextic bound of [Sentinel I](https://github.com/dtarkent2-sys/sharkquant-sentinel/tree/b2181fb8bd39923d268ce6d7ef499eb77f871385).** Only one centered term varies; the $n\ge1$ background terms stay fixed. An exceptional variance is positive and has a stationary interior zero or a zero at a spatial endpoint. The bound counts variance values, not witnesses or actual changes in the number of crossings.

The family is $F_w(x)=B(x)+(a/\sqrt{w})\exp(-x^2/(2w)-w/8)$, where $B$ is a signed sum of $n$ Gaussians with strictly positive variances, $a$ is real and nonzero, and $w>0$. The spatial interval has endpoints $L<R$. A strict crossing has opposite signs at all sufficiently close pairs of points on opposite sides. An identically zero slice has no strict crossings.

| Paper | Lean declaration | What is proved |
| --- | --- | --- |
| Theorem 1.1 | `Sentinel.quadratic_event_bound` | The exceptional-variance set is finite with at most $4n^2+8n+2$ elements. |
| Theorem 1.2 | `Sentinel.zero_count` | A nonzero sum of $m$ Gaussians with polynomial weights of degree at most $d$ has at most $2\lfloor(d+2)/2\rfloor(m-1)+d$ distinct real zeros. Positive widths and centers may repeat. |
| Theorem 6.1 | `Sentinel.sentinelBifurcationV2` | Centered/off-center characterization, flip finiteness, event-free constancy, and exact coverage of attained counts by at most $2k+1$ representatives on a band with $k$ events. The uniform cap is $8n^2+16n+5$. |

### Why quadratic?

The spatial zero theorem lets the proof charge gaps between off-center witnesses to zeros of polynomial-weighted Gaussian sums. The largest sums use one term per unordered background pair. The new spatial bound is linear in the number of such terms, so the resulting variance bound is quadratic in $n$. On a closed positive variance band, counting events themselves and choosing one point per complementary interval realizes every strict-crossing count, including counts attained exactly at an event. The event and representative bounds are not sharpness or complexity claims. Sentinel II does not restate Sentinel I's empty-background case or separate sharp one-background-term theorem.

### Files and reproduction

- [`Challenge.lean`](Challenge.lean) contains definitions and the three statements. Its three deliberate `sorry` placeholders are only specification slots.
- [`Main.lean`](Main.lean) is the Solution module, with the proofs in [`Lemmas/`](Lemmas/). [`comparator.json`](comparator.json) selects all three declarations together.
- [`formalization.yaml`](formalization.yaml) records attribution, scope and AI assistance. [`SHA256SUMS.txt`](SHA256SUMS.txt) pins the files in this release snapshot.
- [`research/statement-map.md`](research/statement-map.md) maps the claims and proof modules, and distinguishes the native proof and manuscript from the module-system port in this repository.

Use Linux with working `bwrap` user namespaces, Lean 4.35.0 via Elan, GNU coreutils, and the committed Lake manifest (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). From the repository root:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid
```

The comparison permits only `propext`, `Classical.choice`, and `Quot.sound`. The native Proof Finder snapshot passed all six checkers under verification 151. This repository preserves the mathematical statements and proof bodies while porting their files to Lean's module system. The paper PDF and TeX are the unchanged native Phase C outputs (run 28, revision 1). Rebuild the manuscript with `cd paper && tectonic --keep-logs paper.tex`; PDF timestamps can change the rebuilt hash.

**Disclosure:** AI systems assisted with derivation, Lean proofs, literature checks, writing and review. The automated referee approval is not human peer review. No claim is made about priority, quadratic optimality, empirical markets or trading performance.
