# Small-Time Local Controllability in Dimension Three: Reachable-Ball Bounds and Finite-Jet Determination

**Haibo Lu**  
Shanghai Institute of Technology

[![Lean CI](https://github.com/h-lu/three-dimensional-stlc-finite-jets/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/three-dimensional-stlc-finite-jets/actions/workflows/lean.yml)

**Palomar:** [PALOMAR-2026-12-22-000073 (v1) — Lean-verified registration of the reachable-ball and finite-jet persistence theorem](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000073&version=1).

## Question

For a real analytic control-affine system in three state variables, how small can the reachable neighborhood of a drift equilibrium be? Does fixing finitely many Taylor coefficients preserve small-time local controllability (STLC)?

## Theorem 1.2

Controls are measurable and take values in the fixed cube $[-1,1]^m$, with $m$ finite. Let $R_X(T)$ consist of actual endpoints reached from the origin in time at most $T$. Assume $X_0(0)=0$ and STLC at the origin.

1. There are $c,p,T_0>0$ such that $B(0,cT^p)\subset R_X(T)$ for **every** $0<T<T_0$.
2. There is a positive integer $N=N(X)$ that works for every real analytic control-affine germ $Y$ in the same dimension with the same input dimension and control cube. If the drift and each control field agree with those of $X$ through Taylor order $N$ at zero, then $Y$ is STLC there. Its time threshold may depend on $Y$.

The implication starts from STLC of $X$ and gives no finite test for failure of STLC.

## Main contributions

A one-sided region of reachable points and an inverse flow give the jet implication. To prove the ball estimate, the paper constructs two comparison graphs with a common rule for initial heights. Independent time prices and second variations bound repetition in minimizing paths. When the leading height coefficient vanishes, the proof compares individual fields and restores each intermediate radius exactly.

## Lean formalization of Theorem 1.2

[The complete main theorem](formalization/STLC3/Theorem12.lean) proves both conclusions of the public 125-page preprint under its stated hypotheses. In particular, it proves the **whole reachable-ball lower bound for every sufficiently small positive time** using actual trajectories under measurable cube-valued controls, and **persistence under matching finite Taylor jets**, with the jet order fixed before quantifying over analytic perturbations.

The [statement comparison](formalization/scripts/PaperStatement.lean) checks the paper formulation in both directions against the [Lean statement](formalization/STLC3/Statement.lean). See the [proof-to-paper map](formalization/docs/PROOFS.md) and [verification record](formalization/docs/VERIFICATION.md). The cold local rebuild checked 1,968 project modules; axiom auditing and fresh Lean kernel replay passed. The formalization covers the main theorem, not every separately stated claim or example in the paper.

GitHub Actions uses pinned Lean and Mathlib versions, a clean project build, a transitive axiom audit, and fresh kernel replay. For local replication:

```bash
cd formalization
lake exe cache get
bash scripts/check.sh --clean
```

## Repository layout

- [Paper](paper/): the [125-page PDF](paper/paper.pdf), [LaTeX source archive](paper/source.zip), and [checksums](paper/SHA256SUMS).
- [LaTeX sources](paper/latex/): the manuscript source and its local build script.
- [Lean formalization](formalization/): the statements, proofs, and verification instructions.

## Build

Extract the source archive into a writable directory and run

```sh
sh build.sh
```

The script produces the A4 file `main.pdf` from `main.tex`. It uses a POSIX shell, standard utilities including `mktemp` and `cmp`, pdfLaTeX with `amsart`, `fontenc`, `lmodern`, `amsmath`, `amssymb`, `array`, `hyperref` and their dependencies, and Poppler's `pdfinfo`. The appendices and bibliography are included. No network, external data or shell escape is required.

Every run starts in an empty directory under `.build/`. The script checks the last two sets of references, the log and the page size before copying the PDF. A fixed build timestamp permits byte comparisons with the same TeX installation and fonts.

From a repository checkout, run `sh paper/latex/build.sh`. The rebuilt PDF is written to `paper/latex/main.pdf`; the checked-in PDF stays at `paper/paper.pdf`. To verify the released files, run `(cd paper && sha256sum -c SHA256SUMS)`.
