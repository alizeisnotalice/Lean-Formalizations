module
public import R587.ActualTraceMoments
public import R587.ActualWordReduction
@[expose] public section
noncomputable section
namespace R587
open scoped BigOperators
open MonoidAlgebra

def rankGeneratorInclusion {r:ℕ}(hr:2≤r):Fin 2→Fin r:=
  fun a=>⟨a.val,a.isLt.trans_le hr⟩

theorem rankGeneratorInclusion_injective {r:ℕ}(hr:2≤r):
    Function.Injective (rankGeneratorInclusion hr):=by
  intro a b h
  exact Fin.ext (congrArg (fun a:Fin r=>a.val) h)

def rankInclusion {r:ℕ}(hr:2≤r):RankFree 2→*RankFree r:=
  FreeGroup.map (rankGeneratorInclusion hr)

theorem rankInclusion_norm {r:ℕ}(hr:2≤r)(g:RankFree 2):
    FreeGroup.norm (rankInclusion hr g)=FreeGroup.norm g:=
  freeMap_norm _ (rankGeneratorInclusion_injective hr) g

theorem rankInclusion_injective {r:ℕ}(hr:2≤r):
    Function.Injective (rankInclusion hr):=by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply FreeGroup.norm_eq_zero.mp
  rw [←rankInclusion_norm hr,hg,FreeGroup.norm_one]

/-- Finite algebra cut by the actual word ball. -/
def algebraBall (r N:ℕ)(f:MonoidAlgebra ℂ (RankFree r)):
    MonoidAlgebra ℂ (RankFree r):=
  MonoidAlgebra.ofCoeff (f.coeff.filter fun g=>FreeGroup.norm g≤N)

theorem algebraBall_coeff (r N:ℕ)(f:MonoidAlgebra ℂ (RankFree r))(g:RankFree r):
    (algebraBall r N f).coeff g=if FreeGroup.norm g≤N then f.coeff g else 0:=by
  simp [algebraBall,Finsupp.filter_apply]

theorem algebraBall_actual (r N:ℕ)(f:MonoidAlgebra ℂ (RankFree r)):
    groupAlgebraRepresentation (RankFree r) (algebraBall r N f)=
      actualBallProjection r N (groupAlgebraRepresentation (RankFree r) f):=by
  rw [groupAlgebraRepresentation_eq,actualBallProjection,groupAlgebraRepresentation_eq]
  apply congrArg groupAlgebraOp
  ext g
  rw [algebraBall_coeff,ballCoefficients_apply,groupAlgebraOp_deltaIdentity]

theorem rankInclusion_ball {r:ℕ}(hr:2≤r)(N:ℕ)(f:MonoidAlgebra ℂ (RankFree 2)):
    algebraBall r N (algebraPush (rankInclusion hr) f)=
      algebraPush (rankInclusion hr) (algebraBall 2 N f):=by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [algebraBall_coeff]
  change (if FreeGroup.norm g≤N then (Finsupp.mapDomain (rankInclusion hr) f.coeff) g else 0)=
    (Finsupp.mapDomain (rankInclusion hr) (algebraBall 2 N f).coeff) g
  by_cases h:g∈Set.range (rankInclusion hr)
  · obtain ⟨u,rfl⟩:=h
    rw [Finsupp.mapDomain_apply_of_injective (rankInclusion_injective hr),
      Finsupp.mapDomain_apply_of_injective (rankInclusion_injective hr),rankInclusion_norm,
      algebraBall_coeff]
  · have hz:∀v:RankFree 2→₀ℂ,(Finsupp.mapDomain (rankInclusion hr) v) g=0:=by
      intro v
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      obtain ⟨u,hu,he⟩:=Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      exact h ⟨u,he⟩
    rw [hz,hz,ite_self]

/-- Literal test norm on every rank r≥2, with no dependence on r.
The same test is pushed into the actual group von Neumann algebra;
both p norms and the ordinary unmodulated ball agree. -/
theorem rankInclusion_test_transfer {r:ℕ}(hr:2≤r)(N:ℕ)(p:ℝ)(hp:0<p)
    (f:MonoidAlgebra ℂ (RankFree 2)):
    let A:=groupAlgebraRepresentation (RankFree r) (algebraPush (rankInclusion hr) f)
    let B:=groupAlgebraRepresentation (RankFree 2) f
    A∈groupVN (RankFree r)∧
    groupTracialLp p A=groupTracialLp p B∧
    groupTracialLp p (actualBallProjection r N A)=
      groupTracialLp p (actualBallProjection 2 N B):=by
  dsimp
  refine ⟨groupAlgebraRepresentation_mem _,algebraPush_Lp _ (rankInclusion_injective hr) _ _ hp,?_⟩
  rw [←algebraBall_actual,←algebraBall_actual,rankInclusion_ball]
  exact algebraPush_Lp _ (rankInclusion_injective hr) _ _ hp

end R587
