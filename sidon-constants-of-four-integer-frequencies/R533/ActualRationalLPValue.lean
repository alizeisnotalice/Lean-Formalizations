module
public import R533.ActualLPRationalRows
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Filter.Finite

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Finite rational LP optimum is a rational number, with no duality or
nondegenerate vertex assumption. Rational linear projection preserves the
active equalities. Every vector annihilating them is a feasible infinitesimal
direction in both signs, hence has zero objective variation. -/
theorem finite_rational_lp_value {I J:Type*}[Fintype I][Fintype J]
    (a:I→J→ℚ)(b:I→ℚ)(c:J→ℚ)(x:J→ℝ)
    (hF:∀i,∑j,(a i j:ℝ)*x j≤b i)
    (hOpt:∀y:J→ℝ,(∀i,∑j,(a i j:ℝ)*y j≤b i)→
      (∑j,(c j:ℝ)*y j)≤∑j,(c j:ℝ)*x j):
    ∃q:ℚ,(q:ℝ)=∑j,(c j:ℝ)*x j:=by
  classical
  let f:=Algebra.linearMap ℚ ℝ
  have hf:Function.Injective f:=Rat.cast_injective
  obtain ⟨g,hg⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hg' (r:ℚ):g (r:ℝ)=r:=by
    have h:=LinearMap.congr_fun hg r
    exact h
  let q:J→ℚ:=fun j=>g (x j)
  let v:J→ℝ:=fun j=>(q j:ℝ)-x j
  have hrow(i:I)(he:(∑j,(a i j:ℝ)*x j)=(b i:ℝ)):(∑j,(a i j:ℝ)*v j)=0:=by
    have hq:(∑j,a i j*q j)=b i:=by
      have h:=congrArg g he
      rw[hg',map_sum] at h
      have hTerm(j:J):g ((a i j:ℝ)*x j)=a i j*g (x j):=by
        simpa only[Algebra.smul_def,eq_ratCast,Algebra.algebraMap_self_apply,Rat.cast_id] using g.map_smul (a i j) (x j)
      simp_rw[hTerm] at h
      exact h
    have hr:(∑j,(a i j:ℝ)*(q j:ℝ))=(b i:ℝ):=by exact_mod_cast hq
    simp_rw[v,mul_sub,Finset.sum_sub_distrib]
    linarith
  let y:ℝ→J→ℝ:=fun t j=>x j+t*v j
  have hy(i:I)(t:ℝ):(∑j,(a i j:ℝ)*y t j)=(∑j,(a i j:ℝ)*x j)+t*(∑j,(a i j:ℝ)*v j):=by
    simp_rw[y,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _=>by ring
  have hNear(i:I):∀ᶠt in 𝓝 (0:ℝ),(∑j,(a i j:ℝ)*y t j)≤b i:=by
    by_cases hi:(∑j,(a i j:ℝ)*x j)=(b i:ℝ)
    · exact Filter.Eventually.of_forall (fun t=>by rw[hy,hrow i hi,hi,mul_zero,add_zero])
    · have hlt:(∑j,(a i j:ℝ)*x j)<b i:=lt_of_le_of_ne (hF i) hi
      have hcont:Continuous (fun t:ℝ=>(∑j,(a i j:ℝ)*x j)+t*(∑j,(a i j:ℝ)*v j)):=by fun_prop
      have he:∀ᶠt in 𝓝 (0:ℝ),(∑j,(a i j:ℝ)*x j)+t*(∑j,(a i j:ℝ)*v j)<b i:=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      exact he.mono fun t ht=>by rw[hy];exact ht.le
  have hA:∀ᶠt in 𝓝 (0:ℝ),∀i,(∑j,(a i j:ℝ)*y t j)≤b i:=Filter.eventually_all.2 hNear
  obtain ⟨ε,hε,hN⟩:=Metric.eventually_nhds_iff.mp hA
  have hP:=hOpt (y (ε/2)) (hN (by rw[Real.dist_eq,sub_zero,abs_of_pos (by positivity)];linarith))
  have hM:=hOpt (y (-ε/2)) (hN (by rw[Real.dist_eq,sub_zero,abs_of_neg (by linarith)];linarith))
  have hObj(t:ℝ):(∑j,(c j:ℝ)*y t j)=(∑j,(c j:ℝ)*x j)+t*(∑j,(c j:ℝ)*v j):=by
    simp_rw[y,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _=>by ring
  rw[hObj] at hP hM
  have hZ:(∑j,(c j:ℝ)*v j)=0:=by nlinarith
  refine ⟨∑j,c j*q j,?_⟩
  simp only[Rat.cast_sum,Rat.cast_mul]
  simp_rw[v,mul_sub,Finset.sum_sub_distrib] at hZ
  linarith

def rationalRowCoefficient (q:Fin 4→RationalComplex)(p:Fin 4×Bool):ℚ:=
  if p.2 then -(q p.1).2 else (q p.1).1

theorem rationalRowCoefficient_eq (q:Fin 4→RationalComplex)(x:Fin 4×Bool→ℝ):
    ∑p,(rationalRowCoefficient q p:ℝ)*x p=realLPRow q x:=by
  rw[Fintype.sum_prod_type]
  unfold realLPRow
  apply Finset.sum_congr rfl
  intro i _
  rw[Fintype.sum_bool]
  simp[rationalRowCoefficient]
  ring

theorem rationalLPV_is_rational {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1<N):
    ∃r:ℚ,(r:ℝ)=rationalLPV (fourTuple A B H) N:=by
  classical
  let Grid:=rationalLPGrid N
  letI:Fintype Grid:=(rationalLPGrid_finite N).fintype
  let n:=fourTuple A B H
  have hG:=rationalLPV_greatest hn hN
  obtain ⟨p,hp,hv⟩:=hG.1
  change rationalLPObjective p.1.1 p.1.2 p.2=rationalLPV (fourTuple A B H) N at hv
  have hξ:p.1.1∈Grid:=hp.1.1
  have hη:p.1.2∈Grid:=hp.1.2
  have hFeas:rationalLPFeasible n N p.2:=hp.2
  choose q hq using (fun i:Grid×Grid=>rationalLP_constraint_row (A:=A) (B:=B) (H:=H) i.1.property i.2.property)
  obtain ⟨c,hc⟩:=rationalLP_objective_row hξ hη
  let a:Grid×Grid→Fin 4×Bool→ℚ:=fun i=>rationalRowCoefficient (q i)
  let x:=realLPCoord p.2
  have hF(i:Grid×Grid):∑j,(a i j:ℝ)*x j≤(1:ℚ):=by
    simp only[Rat.cast_one,a,rationalRowCoefficient_eq,x,←hq]
    exact hFeas i.1 i.1.property i.2 i.2.property
  have hOpt(y:Fin 4×Bool→ℝ)(hy:∀i:Grid×Grid,∑j,(a i j:ℝ)*y j≤(1:ℚ)):
      (∑j,(rationalRowCoefficient c j:ℝ)*y j)≤∑j,(rationalRowCoefficient c j:ℝ)*x j:=by
    let z:=complexLPCoord y
    have hz:realLPCoord z=y:=complexLPCoord_inverse y
    have hFeas':rationalLPFeasible n N z:=by
      intro u hu w hw
      have h:=hy (⟨u,hu⟩,⟨w,hw⟩)
      simpa only[Rat.cast_one,a,rationalRowCoefficient_eq,←hz,←hq] using h
    have hO:rationalLPObjective p.1.1 p.1.2 z≤rationalLPV (fourTuple A B H) N:=
      hG.2 ⟨(p.1,z),⟨⟨hξ,hη⟩,hFeas'⟩,rfl⟩
    rw[←hv] at hO
    rw[rationalRowCoefficient_eq,rationalRowCoefficient_eq,←hz,←hc,show x=realLPCoord p.2 by rfl,←hc]
    exact hO
  obtain ⟨r,hr⟩:=finite_rational_lp_value a (fun _=>1) (rationalRowCoefficient c) x hF hOpt
  refine ⟨r,?_⟩
  rwa[rationalRowCoefficient_eq,show x=realLPCoord p.2 by rfl,←hc,hv] at hr

end
end R533.Actual
