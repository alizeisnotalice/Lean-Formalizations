# Credited negative-example formalization

The original preprint [Hexagon 2612.08010v1](https://hexagonmath.org/2612.08010v1),
Remark 5.2, explicitly credits the bidisc negative construction to
N. Chalmoukis and A. Dayan, [Simply interpolating and Carleson sequences
for Hardy spaces in the polydisc](https://doi.org/10.1007/s12220-025-02155-5),
Theorem 1.1. The construction uses the finite rectangular quilt method
associated with Blasco and Pott. This is a formalization of the credited
negative result, not a separate claim of mathematical priority. The
earlier PTZ-Lean snapshot (8ffdec1ae5883e61fe7d375d686cfecc0be67418)
contained the positive theory and subunit power reduction but did not
supply an actual bidisc witness to discharge the unconditional threshold.

The new proof uses the following concrete objects and kernel lemmas:
- Actual finite half-open rectangular quilts: total rectangle areas one,
  union survival at most 4/(n+4); compression and four angular reflections
  produce actual distinct interior bidisc nodes. The countable sequence
  uses recursively chosen, separated positive scales.
- Actual normalized higher Szegő kernel rows and exact cross-scale
  estimates: the Gram-square row bound is 65537, and a single even
  integer power can be chosen so every finite off-diagonal absolute
  evaluation row and column is at most 1/2 uniformly for 1 <= p <= 2.
- Actual normalized atom radial p-moment bounds, finite to countable
  bounded synthesis in the true Hardy Banach realization, and an
  invertible identity-plus-Schur perturbation yield interpolation for
  every p in [1,2]. The central declarations are
  R466.CD.selectedQuilt_globalGram, R466.CD.selectedQuilt_eval_matrix,
  R466.CD.cd_actual_simple_receiver.
- Actual finite analytic Fejér projections, all real p >= 2 moment
  bounds on the genuine Haar torus, positive product Poisson
  reproduction, uniform approximation of the compressed quilt bump,
  and four globally holomorphic polynomial tests. Each original node
  has one reflected evaluation bounded below by 1/1250 while the
  radial Hardy p-moment is at most C epsilon^2 survival(n).
  Actual finite weighted sum contradiction and positive integer
  powers yield R466.CD.selectedQuilt_no_embedding for every p > 0.
- PTZ.R466.actual_cd_priorExample provides the literal countable
  witness, then PTZ.R466.remark_5_2_threshold gives the unconditional
  threshold for each d >= 2 and every finite p > 0. The companion
  remark_5_2 formalizes the manuscript's subunit power transfer.

The original independent Challenge definitions of Hardy and Bergman
powers remain direct nonnegative integrals in probability Haar and
normalized product area, respectively. Mathlib 4.38 changed the
definition of its total eLpNorm on inputs without the relevant
measurability predicate. The earlier unrestricted helper identities
use the preserved former three-case total formula paperELpNorm, with
explicit standard Mathlib compatibility on genuinely measurable
inputs. This is not an additional hypothesis on the seven original
statements. The actual norm compatibility is included in the auxiliary
axiom audit.

All cited mathematical objects are represented by Lean definitions
and checked proofs, not external axioms. The permitted axioms of the
project are the ordinary Lean axioms specified in comparator.json.
