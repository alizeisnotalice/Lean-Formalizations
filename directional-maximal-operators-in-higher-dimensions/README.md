# Directional Maximal Operators in Higher Dimensions: A Counterexample and a Characterization

## Original paper

Yibo Peng<sup>1</sup>, Haotian Tang<sup>1</sup>, Zhihao Zheng<sup>2</sup>

<sup>1</sup> School of Mathematical Sciences, Beijing Normal University, Beijing, China

<sup>2</sup> School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Hexagon 2612.07154v2](https://hexagonmath.org/2612.07154v2) lists the authors and affiliations on page 1.
On page 48 the authors describe how OpenAI Codex assisted with the mathematics, writing, figures and references.

## Lean formalization

**Zhihao Zheng** is the sole author and responsible maintainer of the formalization.
The code is licensed under Apache-2.0.

This project builds on the [earlier PTZ-Lean development](https://github.com/alizeisnotalice/PTZ-Lean/tree/603c2d48d6995f7595feeb35959787a2165b6b46/Papers/directional-maximal-operators-in-higher-dimensions).
OpenAI AI assistance was used to prepare independent Lean statements and adapt the earlier proof development. Independent machine verification is complete for the comparison targets listed below. No human or registry review is claimed.

## Comparison targets

[Statement alignment](STATEMENT-ALIGNMENT.md) relates the source paper to
[Challenge.lean](Challenge.lean). Its intentional theorem placeholders specify
the comparison tasks. The proof development must establish all of them in a
separate Solution module. [Comparator](comparator.json) selects the following
declarations.

- `PalomarR112.counterexample`
- `PalomarR112.characterization`
- `PalomarR112.geometric_realization`
- `PalomarR112.analytic_estimate`
- `PalomarR112.coordinates_of_shadow`
- `PalomarR112.annular_and_gaps`
- `PalomarR112.scale_estimates`
- `PalomarR112.first_order`
- `PalomarR112.combine_groups`
- `PalomarR112.failure_of_2014`
- `PalomarR112.scalar_depth_bound`
- `PalomarR112.weight_union`
- `PalomarR112.precision`
- `PalomarR112.simultaneous_selection`
- `PalomarR112.rank_reduction`
- `PalomarR112.bounded_complexity`
- `PalomarR112.parent_survival`
- `PalomarR112.phase_equidistribution`
- `PalomarR112.thickening_after_transport`
- `PalomarR112.kakeya_obstruction`
- `PalomarR112.pair_square_function`
- `PalomarR112.line_of_complexity`
- `PalomarR112.orthogonal_complexity`
- `PalomarR112.line_to_cylinder`
- `PalomarR112.scalar_characterization`
- `PalomarR112.fixed_observations`
- `PalomarR112.strict_separation`
- `PalomarR112.amended_implications`
- `PalomarR112.closure_stability`
- `PalomarR112.planar_lifting`
- `PalomarR112.planar_continuity`

## Reproduction

Lean is pinned to leanprover/lean4:v4.38.0-rc2. The dependency manifest fixes
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/b388042a3844422c2f0c29bb40a8c3c0595befce)
and the other libraries. See the [repository license](../LICENSE).

From a clean checkout with the pinned toolchain, Git, Python 3.11 or later and
the operating system sandbox, run `python3 scripts/verify.py OUT` in this directory.
Choose an unused directory outside the checkout for OUT. The script records
source hashes, command output, axiom lists, and the sandboxed Comparator report.
The verifier checks all 217 original axiom queries and three additional exact prior-candidate checks, together with the listed independent
theorem targets, in Lean via the pinned official batch `lake collect-axioms`.
The exact source correspondence is recorded in `scripts/original-guards.json`.

## Migration status

Independent cold builds passed all 26 local Lean source modules. The sandboxed Comparator 0.2.0 accepted all 31 listed comparison targets, with both statement comparers and all four kernels succeeding. All 251 named axiom checks (31 targets, 217 original declarations, and three additional prior-candidate declarations) use only the standard Lean axioms. No human review or registry entry is claimed.
