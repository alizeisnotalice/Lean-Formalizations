module
public import R587.ActualTracialLpInclusion
@[expose] public section
noncomputable section
namespace R587
open Set Filter UniformSpace Completion
open scoped CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def tracialTestCoreLM (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](Y:A):
    TracialDataCore τ p→ₗ[ℂ]ℂ where
  toFun x:=τ.complexTrace (star Y*(show A from x))
  map_add' x y:=by
    change τ.complexTrace (star Y*((show A from x)+(show A from y)))=τ.complexTrace (star Y*(show A from x))+τ.complexTrace (star Y*(show A from y))
    rw [mul_add,map_add]
  map_smul' c x:=by
    change τ.complexTrace (star Y*(c•(show A from x)))=c•τ.complexTrace (star Y*(show A from x))
    rw [mul_smul_comm,map_smul]

theorem tracialTestCore_bound (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](Y:A)(x:TracialDataCore τ p):
    ‖tracialTestCoreLM τ p Y x‖≤‖Y‖*‖x‖:=by
  let a:A:=x
  change ‖τ.complexTrace (star Y*a)‖≤‖Y‖*‖x‖
  rw [τ.tracial (star Y) a]
  have H:=actual_tracial_one_pair τ a (star Y)
  rw [norm_star,mul_comm] at H
  exact H.trans (mul_le_mul_of_nonneg_left (freeTracialNorm_monotone τ a (by norm_num:0<(1:ℝ)) Fact.out) (norm_nonneg Y))

def tracialTest (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](Y:A):
    Completion (TracialDataCore τ p)→L[ℂ]ℂ:=
  ((tracialTestCoreLM τ p Y).mkContinuous ‖Y‖ (tracialTestCore_bound τ p Y)).fromCompletion

theorem tracialTest_on_core (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](a Y:A):
    tracialTest τ p Y ((show TracialDataCore τ p from a):Completion (TracialDataCore τ p))=
      τ.complexTrace (star Y*a):=by
  let x:TracialDataCore τ p:=a
  change tracialTest τ p Y (x:Completion _)=_
  rw [tracialTest,ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem tracialTest_inclusion (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)](hpq:p≤q)
    (Y:A)(x:Completion (TracialDataCore τ q)):
    tracialTest τ p Y (completedTracialInclusion τ p q hpq x)=tracialTest τ q Y x:=by
  induction x using Completion.induction_on with
  | hp=>exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x=>
    rw [completedTracialInclusion,ContinuousLinearMap.completion_apply_coe]
    exact (tracialTest_on_core τ p (show A from x) Y).trans (tracialTest_on_core τ q (show A from x) Y).symm

theorem tracialTest_dual_bound (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)]
    (hp:1<p)(hq:1<q)(hpq:1/p+1/q=1)(Y:A)(x:Completion (TracialDataCore τ p)):
    ‖tracialTest τ p Y x‖≤freeTracialNorm τ.realTrace Y q*‖x‖:=by
  induction x using Completion.induction_on with
  | hp=>exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x=>
    let a:A:=x
    change ‖tracialTest τ p Y ((show TracialDataCore τ p from a):Completion _)‖≤_
    rw [tracialTest_on_core,Completion.norm_coe]
    exact actual_tracial_Holder τ Y a hq hp (by linarith)

theorem tracialTest_separates (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](hp:1<p)
    (x:Completion (TracialDataCore τ p))
    (hx:∀Y:A,tracialTest τ p Y x=0):x=0:=by
  let q:=p/(p-1)
  have hq:1<q:=by dsimp [q];exact (lt_div_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
  have hpq:1/p+1/q=1:=by
    have h0:p≠0:=by linarith
    have h1:p-1≠0:=by linarith
    dsimp [q];field_simp [h0,h1];ring
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ:=ε/3
  have hδ:0<δ:=by unfold δ;positivity
  have H:=Completion.denseRange_coe x
  obtain ⟨z,hz,hD⟩:=Metric.mem_closure_iff.mp H δ hδ
  obtain ⟨a,rfl⟩:=hz
  let b:A:=a
  have hdist:‖(a:Completion (TracialDataCore τ p))-x‖<δ:=by
    rwa [dist_comm,dist_eq_norm] at hD
  have hTest:∀Y:A,(τ.complexTrace (star b*Y)).re≤δ*freeTracialNorm τ.realTrace Y q:=by
    intro Y
    have ht:=tracialTest_dual_bound τ p q hp hq hpq Y ((a:Completion (TracialDataCore τ p))-x)
    rw [map_sub,hx Y,sub_zero] at ht
    change ‖tracialTest τ p Y ((show TracialDataCore τ p from b):Completion _)‖≤_ at ht
    rw [tracialTest_on_core] at ht
    have hConj: (τ.complexTrace (star b*Y)).re=(τ.complexTrace (star Y*b)).re:=by
      have h:=τ.star_eq (star Y*b)
      rw [star_mul,star_star] at h
      rw [h]
      rfl
    rw [hConj]
    have hn:0≤freeTracialNorm τ.realTrace Y q:=freeTracialNorm_nonneg τ Y (by linarith)
    exact (Complex.re_le_norm _).trans (ht.trans (by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left hdist.le hn))
  have hb:=actual_tracial_norm_dual τ b hp hq hpq hδ.le hTest
  have hb':‖a‖≤δ:=hb
  have ht:‖x‖≤‖(a:Completion (TracialDataCore τ p))‖+‖x-(a:Completion (TracialDataCore τ p))‖:=by
    convert norm_add_le (a:Completion (TracialDataCore τ p)) (x-(a:Completion (TracialDataCore τ p))) using 1 <;> abel
  rw [Completion.norm_coe,norm_sub_rev] at ht
  unfold δ at hdist hb'
  linarith

/-- The canonical exponent lowering between finite tracial completions
does not identify different actual fields in the stronger space. -/
theorem completedTracialInclusion_injective (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)]
    (hpq:p≤q)(hq:1<q):Function.Injective (completedTracialInclusion τ p q hpq):=by
  intro x y h
  apply sub_eq_zero.mp
  apply tracialTest_separates τ q hq
  intro Y
  rw [←tracialTest_inclusion τ p q hpq Y,map_sub,h,sub_self,map_zero]

end R587
