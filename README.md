# Small-Time Local Controllability in Dimension Three: Reachable-Ball Bounds and Finite-Jet Determination

Haibo Lu, Shanghai Institute of Technology.

This snapshot contains the full substantive Lean development and the Palomar
comparison entry points for [Theorem 1.2 of the 125-page preprint](https://github.com/h-lu/three-dimensional-stlc-finite-jets/blob/275db224d02e2b6a2bb0640f5e1b5bcd06095dc7/paper/paper.pdf).
For a three-dimensional real analytic control-affine system that is small-time
locally controllable at a drift equilibrium, the theorem proves both a
power-law ball in the actual reachable set for every sufficiently small
positive time and preservation of controllability under all analytic
perturbations matching the finite jet of the drift and all input fields.

The standalone `Challenge.lean` imports only Mathlib and gives the exact statement
and its definitions; its single placeholder is intentional. `Solution.lean`
exports the existing proof in `STLC3/Theorem12.lean`. The proof sources are
unchanged from the [audited release](https://github.com/h-lu/three-dimensional-stlc-finite-jets/tree/12ef169823aa5e469d112533b7e58995d54b632d/formalization).
The [statement equivalence and independent rebuild record](https://github.com/h-lu/three-dimensional-stlc-finite-jets/blob/12ef169823aa5e469d112533b7e58995d54b632d/formalization/docs/VERIFICATION.md)
give the exact correspondence with the paper and the local verification results.
