# Sentinel II · Phase C revision 1

Native run 28 · `sentinel-quadratic-v2` · task `t_544c73ff` · approved manuscript 26 v1 · accepted paranoid verification 151. This is the author's response to Audit 1, not a new referee verdict.

## Referee corrections

- **B1, abstract and README.** The upper bound counts distinct real zeros, tangencies included, only for a weighted sum that is not identically zero. The event and recovery results still allow a zero background or a zero slice.
- **B2, §3 and README.** Separated annihilation through derivative order d from sign reversal. The additive prescription chooses order r+1 at a collision; for even d, d+1 would suffice locally. The proof still uses K = rc + S.
- **B3, §§5 and 7 and README.** Identified the three broader arguments made only in the text: arbitrary-order square surjectivity rather than the uniform-order application, (4.4) for either sign rather than the guarded derivative lemma, and the decay argument for the derivative row of Table 1 rather than a nonzero derivative supplied by a witness. Explained why the sign guard persists on a hypothetical barrier-free gap. Added Lean locations in the README.

## Presentation and comparison

- Framed the question directly for (1.1); named and cited the V1 companion, its theorem and general budget. Figure 1 compares general upper bounds for n ≥ 1 only, with distinct open and filled markers. Recomputed all 14 plotted coordinates and both endpoint labels.
- Replaced the box diagram with two ordered witnesses of unequal variance and a strictly interior barrier. Corrected the label contrast after rendering. Both figures remain self-contained TikZ.
- Clarified Darrow's d+1 approximation and why opposite signs persist but a tangency need not. Checked the one-atom argument of Zhang and Zhang and distinguished the adjacent spatial critical-point bound stated by Binyamini et al. Added the latter and V1 to the bibliography. No priority assertion.

## Checks and preservation

- Tectonic 0.17.0: nine letter pages, no TeX warnings, bad boxes or unresolved references. `pdfinfo` author: David Tarkenton. Abstract: 109 words counting math expressions once, eight lines. Inspected all pages at 140 dpi, including the corrected figures. README math and link checks passed.
- Both README command blocks exited 0. Default Lake build: 9,093 jobs. All three targets passed the six-checker paranoid replay; each reported only `propext`, `Classical.choice`, `Quot.sound`. Main closure: 40 files / 4,506 lines; src: 45 / 4,598. The closure digest matched the README.
- All three theorem environments, both table bodies and all 12 numbered equations are unchanged. Entry hashes match verification 151. Protected V2 source and build inputs and prior reports matched the pre-edit manifest. V1 was read only. The original draft is in `history/before_revision_1/`; `history/audit_1/` and the original verdict are intact.

Final SHA-256:

```text
f427ff11db11f54feb555ab821aa3c0fea1c09ac2e2d22c082c64e577979b815  paper.tex
faa6f01b081130d03258a549f18ab2cb5aac2c7681668c5364eddf176d9167b5  paper.pdf
2de810a77174ea3aaf8fed9e56baf9166ec4ff7d28d66c0b72775def8435eb58  README.md
```
