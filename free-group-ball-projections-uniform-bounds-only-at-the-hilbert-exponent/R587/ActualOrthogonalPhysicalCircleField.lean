module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualToeplitzPhysicalLocalized
public import R587.ActualOrthogonalHilbertSum
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology ComplexInnerProductSpace CStarAlgebra ComplexOrder
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}
attribute [local instance] originalScopeFactTwoENNRealLiteral

theorem orthogonal_scaled_normsq (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (a:ι→ℂ)(ha:Summable fun i=>a i•X i):
    ‖∑'i,a i•X i‖^2=∑'i,‖a i‖^2*‖X i‖^2:=by
  have h:=orthogonal_scaled_inner_tsum X hOrth a a ha ha
  have hr:=Complex.reCLM.hasSum h
  change HasSum (fun i=>(star (a i)*a i*(‖X i‖^2:ℝ)).re)
    (⟪∑'i,a i•X i,∑'i,a i•X i⟫.re) at hr
  have he (i:ι):(star (a i)*a i*(‖X i‖^2:ℝ)).re=‖a i‖^2*‖X i‖^2:=by
    rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [he] at hr
  have hreal:⟪∑'i,a i•X i,∑'i,a i•X i⟫.re=‖∑'i,a i•X i‖^2:=(@norm_sq_eq_re_inner ℂ H _ _ _ (∑'i,a i•X i)).symm
  rw [hreal] at hr
  exact hr.tsum_eq.symm

theorem circleMode_unit_norm (r:ℤ)(z:Circle):‖circleMode r z‖=1:=by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]

-- Shared actual orthogonal physical field.

theorem orthogonalCircleField_hasSum (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun i=>‖X i‖^2)(r:ι→ℤ)(z:Circle):
    HasSum (fun i=>circleMode (r i) z•X i) (orthogonalCircleField X r z):=
  (orthogonal_scaled_summable X hOrth hX _ 1 zero_le_one (fun i=>(circleMode_unit_norm _ _).le)).hasSum

theorem orthogonalCircleField_normsq (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun i=>‖X i‖^2)(r:ι→ℤ)(z:Circle):
    ‖orthogonalCircleField X r z‖^2=∑'i,‖X i‖^2:=by
  unfold orthogonalCircleField
  rw [orthogonal_scaled_normsq X hOrth _ (orthogonalCircleField_hasSum X hOrth hX r z).summable]
  simp_rw [circleMode_unit_norm,one_pow,one_mul]

theorem orthogonalCircleField_tail (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun i=>‖X i‖^2)(r:ι→ℤ)(S:Finset ι)(z:Circle):
    ‖orthogonalCircleField X r z-∑i∈S,circleMode (r i) z•X i‖^2=
      (∑'i,‖X i‖^2)-∑i∈S,‖X i‖^2:=by
  classical
  let T:Type _:= {i:ι//i∉S}
  let Y:T→H:=fun i=>X i.val
  let s:T→ℤ:=fun i=>r i.val
  have hY:Summable fun i=>‖Y i‖^2:=hX.subtype _
  have hO:Pairwise fun i j:T=>⟪Y i,Y j⟫=0:=fun i j hij=>hOrth (fun h=>hij (Subtype.ext h))
  have he:orthogonalCircleField X r z-∑i∈S,circleMode (r i) z•X i=orthogonalCircleField Y s z:=by
    have h:=(orthogonalCircleField_hasSum X hOrth hX r z).summable.sum_add_tsum_subtype_compl S
    change (∑i∈S,circleMode (r i) z•X i)+orthogonalCircleField Y s z=orthogonalCircleField X r z at h
    rw [←h,add_sub_cancel_left]
  rw [he,orthogonalCircleField_normsq Y hO hY s z]
  have h:=hX.sum_add_tsum_subtype_compl S
  change (∑i∈S,‖X i‖^2)+(∑'i:T,‖Y i‖^2)=∑'i,‖X i‖^2 at h
  linarith

theorem orthogonalCircleField_continuous (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun i=>‖X i‖^2)(r:ι→ℤ):Continuous (orthogonalCircleField X r):=by
  classical
  let F:=fun (S:Finset ι) (z:Circle)=>∑i∈S,circleMode (r i) z•X i
  have hC:∀S,Continuous (F S):=fun S=>continuous_finsetSum _ (fun i _=>(circleMode _).continuous.smul continuous_const)
  have hU:TendstoUniformly F (orthogonalCircleField X r) atTop:=by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht:=Metric.tendsto_nhds.mp hX.hasSum (ε^2) (by positivity)
    filter_upwards [ht] with S hS z
    rw [dist_comm,dist_eq_norm]
    have hm:=orthogonalCircleField_tail X hOrth hX r S z
    have H:|(∑i∈S,‖X i‖^2)-(∑'i,‖X i‖^2)|<ε^2:=by simpa [dist_eq_norm,Real.norm_eq_abs] using hS
    have hN:‖orthogonalCircleField X r z-F S z‖^2<ε^2:=by
      dsimp [F]
      rw [hm]
      exact (abs_lt.mp H).1 |> fun h=>by linarith
    rw [norm_sub_rev]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hN
  exact hU.continuous (Eventually.of_forall hC).frequently

/-- The original orthogonal expansion itself is a genuine continuous
tracial L²-valued circle field, even for an arbitrary index type.
No countable-index assumption or polynomial operator-norm density. -/
theorem orthogonalCircleField_memLp (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun i=>‖X i‖^2) 1)(r:ι→ℤ):
    MemLp (orthogonalCircleField X r) (ENNReal.ofReal 2) circleProbability:=by
  apply (orthogonalCircleField_continuous X hOrth hX.summable r).memLp_of_hasCompactSupport
  exact HasCompactSupport.of_compactSpace _

end R587
