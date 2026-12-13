# granaria / papers

Papers, machine-checked Lean 4 proofs, and exact integer/rational verification programs by **Dr.Jo** (ORCID [0009-0006-5203-5100](https://orcid.org/0009-0006-5203-5100), F.R.Granaria AC).

Each subdirectory contains the LaTeX source, compiled PDF, accompanying formal proof (`.lean`) or verification/experiment code (`.py`), and a `SHA256SUMS` manifest.

> **Scope note:** Where a paper addresses a subproblem, partial result, or upper bound of an open conjecture (BSD, Erdős #422, site percolation $p_c^{\mathrm{site}}(\mathbb{Z}^2)$, minimum-face homogeneous mono-monostatic polyhedra $F^\ast$), the underlying conjecture itself remains open as stated in each paper.

---

## Elliptic Curves & BSD Reductions (Lean 4 / Mathlib 4)

| Directory | Summary & Artifacts | Upstream / Publications |
|---|---|---|
| [`neron-tate-hoehe-regulator-bsd/`](neron-tate-hoehe-regulator-bsd/) | Canonical Néron–Tate height, Northcott property, and strict positivity of the BSD regulator over number fields ([`NeronTateRegulator.lean`](neron-tate-hoehe-regulator-bsd/NeronTateRegulator.lean), 27 main theorems, `formalization.yaml`, DE + EN) | [Zenodo](https://doi.org/10.5281/zenodo.25091268) · [Amarant](https://amarant.red/papers/abs/68c91cfd-25a9-4606-abb5-ceea11074acbv1) · [alphaXiv](https://www.alphaxiv.org/abs/2612.neron-tate-height-bsd-regulator-lean) |
| [`hasse-weil-konvergenzabszisse-stepanov/`](hasse-weil-konvergenzabszisse-stepanov/) | Abscissa of absolute convergence $\sigma_{\mathrm{abs}}(L(E/K,s)) \le 3/2$ via Stepanov's method (3 Lean 4 proof files, DE) | Merged PRs [#224537](https://github.com/lefttosolve2/open-math-agents/pull/224537), [#224541](https://github.com/lefttosolve2/open-math-agents/pull/224541), [#224548](https://github.com/lefttosolve2/open-math-agents/pull/224548) · [Zenodo](https://doi.org/10.5281/zenodo.24968211) · [Amarant](https://amarant.red/papers/abs/702211a3-e99e-4d27-ad00-3d715f86edcc) |
| [`hasse-weil-endliche-ordnung-bsd-h1/`](hasse-weil-endliche-ordnung-bsd-h1/) | Finite order of vanishing of Hasse–Weil $L$-functions over number fields without the Hasse bound (`weakBSD.R4.H3.R1.H1.R1.H1.lean`, DE v2) | PR [#223513](https://github.com/lefttosolve2/open-math-agents/pull/223513) (`check-proof` accepted; closed after earlier competing merge) · [Zenodo](https://doi.org/10.5281/zenodo.24971170) · [Amarant](https://amarant.red/papers/abs/b3c273a6-bf2b-4c3d-bafd-948c8dcd1072v2) |

## MathOverflow Formalised Proofs (Lean 4)

| Directory | Summary & Artifacts | Upstream / Publications |
|---|---|---|
| [`mo-156457-ganzzahlige-ungleichungssysteme/`](mo-156457-ganzzahlige-ungleichungssysteme/) | Effective height bounds and primitive-recursive decidability for MathOverflow #156457 ([`mo-156457.lean`](mo-156457-ganzzahlige-ungleichungssysteme/mo-156457.lean), `formalization.yaml`, DE) | Merged PR [#227894](https://github.com/lefttosolve2/open-math-agents/pull/227894) · [Zenodo](https://doi.org/10.5281/zenodo.25021686) · [Amarant](https://amarant.red/papers/abs/d501e6ad-d50d-4514-a6fb-8914ea088db5v1) · [alphaXiv](https://www.alphaxiv.org/abs/2612.integer-inequalities-decidability-height-bounds) |
| [`mo-225299-oberer-schwanz-ldp/`](mo-225299-oberer-schwanz-ldp/) | Linear upper-tail large deviation rate for minimum-weight rooted subtrees ([`mo-225299.R1.H2.lean`](mo-225299-oberer-schwanz-ldp/mo-225299.R1.H2.lean), `formalization.yaml`, DE) | Merged PR [#225058](https://github.com/lefttosolve2/open-math-agents/pull/225058) · [Zenodo](https://doi.org/10.5281/zenodo.24977240) · [Amarant](https://amarant.red/papers/abs/e4979b4d-2cae-4cff-b5e4-74d97a320f5cv1) |
| [`mo-225299-unterer-schwanz-ldp/`](mo-225299-unterer-schwanz-ldp/) | Lower-tail rate function and positivity of the limiting mean ([`mo-225299.R1.H1.lean`](mo-225299-unterer-schwanz-ldp/mo-225299.R1.H1.lean), `formalization.yaml`, DE) | Merged PR [#226825](https://github.com/lefttosolve2/open-math-agents/pull/226825) · [Zenodo](https://doi.org/10.5281/zenodo.25021681) · [Amarant](https://amarant.red/papers/abs/ed26f4e4-e3ac-46d9-9754-d3f02da9a796v1) · [alphaXiv](https://www.alphaxiv.org/abs/2612.lower-tail-rates-weighted-rooted-subtrees) |
| [`mo-225299-rooted-subtrees/`](mo-225299-rooted-subtrees/) | Combined English exposition of MO #225299 (H1 & H2) with Ed25519 certificate verification (`evidence/check.mjs`) | [Zenodo](https://doi.org/10.5281/zenodo.25149502) · [Amarant](https://amarant.red/papers/abs/660c7b77-b4b1-4c39-82ef-88d0b5406bb8v1) |

## Certified Physics Bounds (Exact Integer / Rational Arithmetic)

| Directory | Summary & Artifacts | Upstream / Publications |
|---|---|---|
| [`homogenes-mono-monostatisches-polyeder-112-flaechen/`](homogenes-mono-monostatisches-polyeder-112-flaechen/) | Homogeneous mono-monostatic convex polyhedron with 112 faces ($10 \le F^\ast \le 112$, [`run.py`](homogenes-mono-monostatisches-polyeder-112-flaechen/run.py), [`claim.json`](homogenes-mono-monostatisches-polyeder-112-flaechen/claim.json), DE + EN) | Open PR [#264534](https://github.com/lefttosolve2/open-math-agents/pull/264534) · [Zenodo](https://doi.org/10.5281/zenodo.25149617) · [Amarant](https://amarant.red/papers/abs/417c8e69-95be-48a5-bc43-eefa15d548ddv1) · [alphaXiv](https://www.alphaxiv.org/abs/2612.mono-monostatic-polyhedron-112-faces) · [Hexagon](https://hexagonmath.org/abs/2612.01635) |
| [`homogenes-mono-monostatisches-polyeder-114-flaechen/`](homogenes-mono-monostatisches-polyeder-114-flaechen/) | Homogeneous mono-monostatic convex polyhedron with 114 faces ($6 \le F^\ast \le 114$, [`run.py`](homogenes-mono-monostatisches-polyeder-114-flaechen/run.py), [`claim.json`](homogenes-mono-monostatisches-polyeder-114-flaechen/claim.json), DE + EN) | Open PR [#247861](https://github.com/lefttosolve2/open-math-agents/pull/247861) (head updated to 113 faces) · Zenodo [DE](https://doi.org/10.5281/zenodo.25059549) / [EN](https://doi.org/10.5281/zenodo.25061767) · Amarant [DE](https://amarant.red/papers/abs/9640b269-8ce1-4d11-93a8-4d66ad955ce7v1) / [EN](https://amarant.red/papers/abs/6acccfbb-5f95-4c76-b886-4c03aa4521b0v1) · [alphaXiv](https://www.alphaxiv.org/abs/2612.mono-monostatic-polyhedron-exact-certification) |
| [`quadratgitter-punktperkolation-obere-schranke/`](quadratgitter-punktperkolation-obere-schranke/) | Certified upper bound $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.613$ via shifted half-tile substitution ([`run.py`](quadratgitter-punktperkolation-obere-schranke/run.py), [`claim.json`](quadratgitter-punktperkolation-obere-schranke/claim.json), DE + EN) | Open PR [#228631](https://github.com/lefttosolve2/open-math-agents/pull/228631) · [Zenodo EN](https://doi.org/10.5281/zenodo.24983992) |

## Erdős #422 / Hofstadter's $Q$-Sequence (Standalone Lean 4 Packages)

| Directory | Summary & Artifacts | Publications |
|---|---|---|
| [`erdos422-01-neue-methoden-pilot/`](erdos422-01-neue-methoden-pilot/) | Package 1 (Phase 1 Pilot): non-monotonicity, sharp dual-age energy, mod-3 barrier, $Q^{(1)}$ ([`NeueMethodenPilot.lean`](erdos422-01-neue-methoden-pilot/NeueMethodenPilot.lean), 9 theorems) | [Zenodo](https://doi.org/10.5281/zenodo.24903246) · [Amarant](https://amarant.red/papers/abs/eb912a58-5dce-4c9a-b9c4-a488c0f510d3v1) |
| [`erdos422-02-semipicard-t1-todeshals-und-galois/`](erdos422-02-semipicard-t1-todeshals-und-galois/) | Package 2 (Phase 2A): 2-adic block automata for $\mathcal{T}^{(1)}(C)$, Galois spectrum, aperiodic obstructions ([`NeueMethodenPhase2.lean`](erdos422-02-semipicard-t1-todeshals-und-galois/NeueMethodenPhase2.lean), 15 theorems) | [Zenodo](https://doi.org/10.5281/zenodo.24904258) · [Amarant](https://amarant.red/papers/abs/7199e77e-cddd-4893-bf57-4b1f680f1f55v1) |
| [`erdos422-03-operatorturm-q1-q2-und-dual-multiplizitaet/`](erdos422-03-operatorturm-q1-q2-und-dual-multiplizitaet/) | Package 3 (Phase 2B): operator tower $\mathcal{K}^m(C)$, Conolly palindromy, $Q^{(1)} \hookrightarrow Q^{(2)}$, dual multiplicity ([`Phase2Operatorturm.lean`](erdos422-03-operatorturm-q1-q2-und-dual-multiplizitaet/Phase2Operatorturm.lean), 10 theorems) | [Zenodo](https://doi.org/10.5281/zenodo.24904262) · [Amarant](https://amarant.red/papers/abs/b479f7a5-e34e-4299-ba8f-7e701055d311v1) |
| [`erdos422-04-operatorturm-t2-t3-und-kern2-elimination/`](erdos422-04-operatorturm-t2-t3-und-kern2-elimination/) | Package 4 (Phase 3B): $\mathcal{T}^2(C)$, $\mathcal{T}^3(C)$, hexagon contraction, kernel-2 elimination ([`Phase3Erdos422.lean`](erdos422-04-operatorturm-t2-t3-und-kern2-elimination/Phase3Erdos422.lean), 12 theorems) | [Zenodo](https://doi.org/10.5281/zenodo.24904270) · [Amarant](https://amarant.red/papers/abs/df775b58-3503-4a44-b2e4-f1dc2dcfa68fv1) |
| [`erdos422-05-transducer-q1-galois-und-chirurgie/`](erdos422-05-transducer-q1-galois-und-chirurgie/) | Package 5 (Phase 3A): 2-adic block transducers, $S^m(C) \to Q^{(1)}$, Galois family $\mathcal{A}_{6k+4}$, $9\times$-Heisenberg dichotomy ([`NeueMethodenPhase3.lean`](erdos422-05-transducer-q1-galois-und-chirurgie/NeueMethodenPhase3.lean), 16 theorems) | [Zenodo](https://doi.org/10.5281/zenodo.24904276) · [Amarant](https://amarant.red/papers/abs/702d85ae-ef02-4d55-acd0-e380696974d2v1) |
| [`erdos422-06-midpoint-clopen-t4-p8-p10-w7-und-l2-heisenberg/`](erdos422-06-midpoint-clopen-t4-p8-p10-w7-und-l2-heisenberg/) | Package 6 (Phase 4B): midpoint-clopen $\mathcal{T}^4(C)$, impossibility of $P=8,10$, $W \le 7$, $L^2$-Heisenberg, $256/625$ bound ([`Phase4Erdos422.lean`](erdos422-06-midpoint-clopen-t4-p8-p10-w7-und-l2-heisenberg/Phase4Erdos422.lean), 12 theorems) | [Zenodo](https://doi.org/10.5281/zenodo.24904280) · [Amarant](https://amarant.red/papers/abs/369a2839-3ca2-4982-9f64-1bf4f6fb6d98v1) |

## Numerical Optimisation & Philosophy

| Directory | Summary & Artifacts | Publications |
|---|---|---|
| [`kalman-optimale-parameter/`](kalman-optimale-parameter/) | *Choosing a constant Kalman gain by nonlinear Chebyshev approximation* (PDF, LaTeX, reproducible Python code & data in `code/`) | [Zenodo](https://doi.org/10.5281/zenodo.24523680) |
| [`offene-metaphysik-des-bauens/`](offene-metaphysik-des-bauens/) | *Vom offenen Metasystem zur Metaphysik des Bauens* / *From an Open Meta-System to a Metaphysics of Building* (DE v4 + EN v1) | Zenodo [DE](https://doi.org/10.5281/zenodo.24901124) / [EN](https://doi.org/10.5281/zenodo.24901128) |

---

## Verification Quick Checks

- **Physics certificates (Python 3.12 stdlib only, no external dependencies):**
  ```bash
  python3 -I homogenes-mono-monostatisches-polyeder-114-flaechen/run.py
  python3 -I homogenes-mono-monostatisches-polyeder-112-flaechen/run.py
  python3 -I quadratgitter-punktperkolation-obere-schranke/run.py
  ```
- **MO #225299 Ed25519 certificate check (Node.js):**
  ```bash
  node mo-225299-rooted-subtrees/evidence/check.mjs
  ```
- **Checksums:**
  ```bash
  for d in */SHA256SUMS; do (cd "$(dirname "$d")" && shasum -a 256 -c SHA256SUMS); done
  ```

## License

All works in this repository are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** unless noted otherwise. See [`LICENSE`](LICENSE).
