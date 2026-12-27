# Original statement crosswalk

Source: Hexagon [2612.08525v1](https://hexagonmath.org/2612.08525v1),
TeX SHA-256 b3bc17579c6612289685b989937fb7bb926b94382f64c7c0811bd087f0ab8cd5.

| Original result | Independent comparison target(s) | Actual proof declaration(s) |
| --- | --- | --- |
| Theorem 1.1 (explicit) | PTZ.R551.theorem_1_1 | R551.literal_explicit_window |
| Theorem 1.2 (tail) | PTZ.R551.theorem_1_2_exists; PTZ.R551.theorem_1_2_category | R551.literal_tail_positive_window; R551.literal_tail_dense_Gdelta |
| Proposition 4.1 (projections) | PTZ.R551.proposition_4_1_guarantee; PTZ.R551.proposition_4_1_optimal | R551.literal_prime_projection_guarantee; R551.literal_projection_optimal |
| Theorem 5.1 (gramtheorem) | PTZ.R551.theorem_5_1; PTZ.R551.theorem_5_1_null | R551.literal_supported_gram; R551.supportedRetrieval_null |
| Proposition 5.2 (boxtheorem) | PTZ.R551.proposition_5_2; PTZ.R551.proposition_5_2_countable_family | R551.literal_nested_boxes; R551.literal_box_fixed_countable_family |

The explicit and tail results quantify over every positive dimension, full-rank
affine parameter and finite deleted set. Signals are actual Lebesgue-square-integrable
functions, with the stipulated moment or prescribed tail condition and one unimodular
almost-everywhere phase. Tail regularity includes every iterated real Fréchet derivative, and
the category assertion is relative to the actual nonnegative real L² cone.

The prime projections are ξ + c*x on actual affine lattice samples. The zero
and all distinct prime roots are indexed by an option type. An arbitrary finite
set of up to 3d slopes covers the distinct values of any such list. The
counterexample is a true invertible dual-coordinate construction. The arithmetic proof
uses a quadratic subfield tower with parity of the rational prime valuation; the
rank argument extracts a coefficient via a genuine linear functional over that subfield.

The Gram matrix is not assumed nonsingular. The finite program uses the equivalent
quadratic norm inequality; R551.gramDefect_posSemidef_iff proves the literal
positive-semidefinite formulation. R551.gramValue_attained proves attainment.
The physical Hilbert space is L² of restricted Lebesgue measure. The target has
the enumerated Hilbert basis as in the manuscript; the null measure case is separately
trivial. The observations are genuine shifted-modulated sample vectors.

The boxes are closed rational-coordinate rectangles in the standard matrix coordinates,
of invertible operators. Sample order is represented by an arbitrary sequence of
integer vectors, so the theorem applies in particular to an enumeration of the lattice.
The conservative radius is proved to bound ordinary Euclidean operator error in
R551.RationalBox.euclidean_delta; the first N index norm bound uses the Euclidean
norm. The nested path has a unique common matrix by
R551.nested_box_parameter_unique. A fixed countable L²-dense family of Schwartz
functions satisfies the prescribed H¹-family choice. The proof gives the stated
existential characterization, not a finite termination algorithm.

The independent Challenge imports Mathlib only and defines the physical objects directly
in R551Public. Its declaration prefix is byte-identical to R551.StatementFacade
(the separate declaration-only module imported by Solution). Each target is a transparent
full quantified literal proposition; Solution proves it from the original actual R551
mathematical declaration using definitional equality; for the two box targets,
the explicit mutually inverse record maps copy exactly the rational centre, widths
and their positivity proof, preserving carrier and retention by definitional equality.
No target proof is reachable
from Challenge. Original quantifiers and objects are unchanged. The nine targets
cover all five numbered environments. Unnumbered supplementary constructions (the distinct finite-quadratic-phase
window, separately asserted compact-support category corollary, and other editorial
extensions) are not claimed as comparison targets.
