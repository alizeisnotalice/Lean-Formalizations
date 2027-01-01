module
public import R587.PublicPaperVocabulary
public import R587.ActualToeplitzMeasurableInfinity
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder Topology
open Set Filter
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeTracialNorm_one_triangle (τ:ComplexTracialState A)(X Y:A):
    freeTracialNorm τ.realTrace (X+Y) 1≤freeTracialNorm τ.realTrace X 1+freeTracialNorm τ.realTrace Y 1:=by
  apply le_of_tendsto (traceNorming_one_pair_tendsto τ (X+Y))
  filter_upwards [(show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin)] with ε hε
  let Z:=traceNormingElement (X+Y) 1 ε
  have hZ:‖Z‖≤1:=traceNormingElement_one_norm _ hε
  change (τ.complexTrace (star (X+Y)*Z)).re≤_
  rw [star_add,add_mul,map_add,Complex.add_re]
  apply add_le_add
  · exact (Complex.re_le_norm _).trans ((actual_tracial_one_pair τ (star X) Z).trans (by
      rw [freeTracialNorm_star τ X (by norm_num:0<(1:ℝ))]
      exact mul_le_of_le_one_right (freeTracialNorm_nonneg τ _ (by norm_num)) hZ))
  · exact (Complex.re_le_norm _).trans ((actual_tracial_one_pair τ (star Y) Z).trans (by
      rw [freeTracialNorm_star τ Y (by norm_num:0<(1:ℝ))]
      exact mul_le_of_le_one_right (freeTracialNorm_nonneg τ _ (by norm_num)) hZ))

-- R587.TracialDataCore is defined in the literal public mathematical vocabulary.
-- R587.<anonymous>:instance (τ:ComplexTracialState A)(p:ℝ):AddCommGroup (TracialDataCore τ p):=inferInstanceAs (AddCommGroup A) is defined in the literal public mathematical vocabulary.
-- R587.<anonymous>:instance (τ:ComplexTracialState A)(p:ℝ):Module ℂ (TracialDataCore τ p):=inferInstanceAs (Module ℂ A) is defined in the literal public mathematical vocabulary.
-- R587.<anonymous>:instance (τ:ComplexTracialState A)(p:ℝ):Norm (TracialDataCore τ p):= is defined in the literal public mathematical vocabulary.

theorem actualTracialDataCore (τ:ComplexTracialState A)(p:ℝ)(hp:1≤p):
    NormedSpace.Core ℂ (TracialDataCore τ p) where
  norm_nonneg X:=freeTracialNorm_nonneg τ (show A from X) (by linarith)
  norm_smul z X:=freeTracialNorm_smul_complex τ (show A from X) z (by linarith)
  norm_triangle X Y:=by
    rcases eq_or_lt_of_le hp with h|h
    · subst p;exact freeTracialNorm_one_triangle τ (show A from X) (show A from Y)
    · exact freeTracialNorm_add_le τ (show A from X) (show A from Y) h
  norm_eq_zero_iff X:=freeTracialNorm_eq_zero_iff τ (show A from X) (by linarith)

instance (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:NormedAddCommGroup (TracialDataCore τ p):=
  NormedAddCommGroup.ofCore (actualTracialDataCore τ p Fact.out)
instance (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:NormedSpace ℂ (TracialDataCore τ p):=
  NormedSpace.ofCore (actualTracialDataCore τ p Fact.out)

end R587
