# Lean 4 supplement

Nonsymmetric Orthogonal Trace Optimization: Strong NP-Hardness and a Sharp Two-Thirds Range Guarantee

The references below use the equation numbers shared by the Chinese and English manuscripts. The files prove mathematical statements about the reduction, the bounds, and the examples. The scope of a statement is determined by its Lean hypotheses.

## Reproduction

The package targets Lean 4.36.0 and Mathlib v4.36.0. With Git and the corresponding Lean toolchain available, run these commands from the directory containing lakefile.toml.

```sh
lake update
lake exe cache get
lake build
lake env lean CheckAll.lean
```

The first two commands require access to the upstream dependencies. CheckAll.lean imports all 13 modules and requests the axioms of 77 selected declarations. It is a check file, outside the 13 library targets.

The recorded run used the Lean compiler directly with a local Mathlib installation and its prebuilt dependencies. The project modules were compiled from source into a fresh output directory, and a separate invocation imported all of them. The archived log lists the source SHA-256 digests, compiler version, exit status, and axiom output. A fresh network installation with Lake was not tested. Compiled dependencies and machine-specific paths are omitted.

## Correspondence to the manuscript

* Sections 1 and 2. `TraceSpectral.procrustes` and `TraceAlgorithm.split_trace` give the fit and splitting identities. `TraceLift.values_iff` connects the positive semidefinite lift to finite normalized matrix families. `TraceSpectral.spectral_bounds` and `TracePaper.sdp_bound` use supplied spectral data to bound the lifted values. The existence and numerical computation of the general spectral decompositions are external.
* Section 3. `TraceOriginal.optimal_gap` and `TraceOriginal.integer_decision` cover (17) and (18). For $M=4n^4+1$, TraceOriginal.floor_recovery proves that rounding the optimum down recovers the best diagonal sign value. The graph is encoded by a Boolean strict upper triangle, with indices starting at zero. The use of the Frobenius norm in the formal perturbation estimate suffices for the reduction and does not prove the general spectral-norm formulation of (14). The paper's cut threshold is k in Lean. The Lean parameter r is a diagonal offset, zero in the basic reduction. `TraceOriginal.integer_bounds` and `TraceOriginal.threshold_bound` bound the integer data. `TraceConsequences.graph_additive` compares an estimate of a times the true optimum with a times the integer threshold under the stated error bound. `TraceFinalCut.uniform_shift` chooses a multiplier for the offset and proves the extreme diagonal bounds for Corollary 3.3.
* Section 4. `TraceAlgorithm.conditional_algorithm` and `TracePaper.two_thirds` construct witnesses from `TracePaper.Spectra` and `TraceAlgorithm.Planes`. The four rotations are encoded by a quarter-turn bit and a sign bit. The conditional-expectation choices need not follow the same order or break ties in the same way as a block implementation. `TracePaper.benchmarks` states (22) and (23) with extrema of the actual feasible value sets. `TraceAlgorithm.from_three_points` proves the bounds in `TraceAlgorithm.Bounds`, including the two lower bounds on $3q$ in (24). `TraceRange.certificate` gives the ratio comparison in (25) under explicit positivity assumptions.
* Section 5. `TraceFour.exact_selection` and `TraceFour.realization` connect the component maximizers and the trace objective for the matrices in (27). `TraceLift.sharp_sdp` uses a single positive parameter for both ratios in (26), with 0 < t ≤ 1 sufficient for every positive tolerance. This quantitative statement avoids a separate continuity argument. TraceNested extends the estimates to intermediate intervals.
* Section 6. `TracePaper.fit_range` transfers the guarantee to the squared residual. `TraceConsequences.gaps` uses the mixed bounds for the objective and its negative. `TraceConsequences.ratios` derives (39) when the feasible range has positive width. `TraceConsequences.near_sharp` and `TraceConsequences.gap_limits` give the quantitative bound and the epsilon-N implication in (40) under their explicit scalar hypotheses.
* Appendix A. `TraceShift.no_constant` proves the shifted example of Proposition A.1 with $M=325$ and a strict separation at 4553. The code uses six rational coordinates in place of the two planar coordinates. Both representations have the same Gram matrix, with diagonal entries 1 and off-diagonal entries -1/2. `TraceConsequences.shift_identity` proves preservation of a maximizer assuming a uniform shift on the feasible set. It does not establish the dual certificate or the external randomized rounding theorem.
* Appendix B (Proposition 4.1). `TraceFinalCut.selected_decision` proves the decision equivalence for the union of the two sets of component maximizers, using the threshold from Section 3. `TraceFinalCut.signs_maximize` shows that every diagonal sign matrix maximizes the symmetric component in this reduction. The supplement does not separately formalize the decision problems for the individual maximizer sets or the new construction for the skew-symmetric component.

## Scope

The formal claims exclude the external NP-hardness theorem for Max-Cut, computational models, polynomial running time, the operation count, production of the spectral input data, general semidefinite strong duality, and results attributed to the cited literature. The archive does not claim a complete formalization of the paper. The axiom report covers the declarations listed in CheckAll.lean.
