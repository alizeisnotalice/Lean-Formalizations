module
public import R533.ActualTwoRowDistance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
namespace R533.Actual
open Real Finset Set Filter
open scoped BigOperators Topology
noncomputable section

theorem cos_taylor_lower (a h:ℝ):
    cos a-h*sin a-h^2/2≤cos (a+h):=by
  let G:=fun t:ℝ=>cos (a+t)+t*sin a+t^2/2
  have hd(t:ℝ):HasDerivAt G (-sin (a+t)+sin a+t) t:=by
    unfold G
    convert (((Real.hasDerivAt_cos (a+t)).comp t ((hasDerivAt_id t).const_add a)).add
      ((hasDerivAt_id t).mul_const (sin a))).add (((hasDerivAt_id t).pow 2).div_const 2) using 1
    · funext y; simp[Function.comp_def,Pi.add_apply,Pi.pow_apply] <;> ring
    · simp <;> ring
  have hg:Continuous G:=continuous_iff_continuousAt.mpr fun t=>(hd t).continuousAt
  have H: G 0≤G h:=by
    by_cases hh:0≤h
    · have H:=monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hg.continuousOn
        (fun t ht=>(hd t).differentiableAt.differentiableWithinAt)
        (fun t ht=>by
          rw[(hd t).deriv]
          have ht' : 0≤t:=interior_subset ht
          have hh:=abs_sin_sub_sin_le (a+t) a
          rw[show a+t-a=t by ring,abs_of_nonneg ht'] at hh
          linarith[(abs_le.mp hh).2])
      exact H (by simp) hh hh
    · have H:=antitoneOn_of_deriv_nonpos (convex_Iic (0:ℝ)) hg.continuousOn
        (fun t ht=>(hd t).differentiableAt.differentiableWithinAt)
        (fun t ht=>by
          rw[(hd t).deriv]
          have ht' : t≤0:=interior_subset ht
          have hh:=abs_sin_sub_sin_le (a+t) a
          rw[show a+t-a=t by ring,abs_of_nonpos ht'] at hh
          linarith[(abs_le.mp hh).1])
      exact H (le_of_not_ge hh) (by simp) (le_of_not_ge hh)
  dsimp[G] at H
  simp at H
  linarith

theorem relationDot_wrapped {m:ℕ}(k:Fin m→ℤ)(x:Fin m→ℝ):
    phaseCongruent (relationDot k (fun i=>wrappedAngle (x i))) (relationDot k x):=by
  refine ⟨∑i,k i*(-toIocDiv Real.two_pi_pos (-π) (x i)),?_⟩
  unfold relationDot
  simp_rw[wrappedAngle_eq,mul_sub,Finset.sum_sub_distrib]
  push_cast
  have h(i:Fin m):(k i:ℝ)*((toIocDiv Real.two_pi_pos (-π) (x i):ℤ):ℝ)*(2*π)=
    (k i:ℝ)*(((toIocDiv Real.two_pi_pos (-π) (x i):ℤ):ℝ)*(2*π)):=by ring
  simp_rw[←mul_assoc,←Finset.sum_mul,mul_neg,Finset.sum_neg_distrib]
  ring

theorem cosineWeight_wrapped {m:ℕ}(w x:Fin m→ℝ):
    cosineWeight w (fun i=>wrappedAngle (x i))=cosineWeight w x:=by
  unfold cosineWeight
  simp_rw[cos_wrappedAngle]

theorem row_maximum {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(w:Fin m→ℝ)(t:ℝ):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t∧
      ∀y:Fin m→ℝ,phaseCongruent (relationDot k y) t→cosineWeight w y≤cosineWeight w x:=by
  let K: Set (Fin m→ℝ):=phaseCube m∩{x|phaseCongruent (relationDot k x) t}
  have hc:Continuous (fun x:Fin m→ℝ=>relationDot k x):=by unfold relationDot;fun_prop
  have hcis:Continuous cis:=Circle.exp.continuous.subtype_val
  have hclosed:IsClosed {x:Fin m→ℝ|phaseCongruent (relationDot k x) t}:=by
    have he:{x:Fin m→ℝ|phaseCongruent (relationDot k x) t}={x|cis (relationDot k x)=cis t}:=by
      ext x;exact (cis_congruent_iff _ _).symm
    rw[he]
    exact isClosed_eq (hcis.comp hc) continuous_const
  have hK:IsCompact K:=(isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right hclosed
  obtain ⟨x,hx,_⟩:=rank_one_equal_angle k hl t
  have hw(x:Fin m→ℝ): (fun i=>wrappedAngle (x i))∈phaseCube m:=fun i _=>wrappedAngle_mem _
  have hN:K.Nonempty:=⟨fun i=>wrappedAngle (x i),hw x,phaseCongruent_trans (relationDot_wrapped k x) hx⟩
  have hF:Continuous (cosineWeight w):=by unfold cosineWeight;fun_prop
  obtain ⟨x,hx,hMax⟩:=hK.exists_isMaxOn hN hF.continuousOn
  refine ⟨x,hx.2,fun y hy=>?_⟩
  have H:=hMax (show (fun i=>wrappedAngle (y i))∈K from ⟨hw y,phaseCongruent_trans (relationDot_wrapped k y) hy⟩)
  change cosineWeight w (fun i=>wrappedAngle (y i))≤cosineWeight w x at H
  simpa only[cosineWeight_wrapped] using H

theorem row_taylor_at_max {m:ℕ}(k:Fin m→ℤ)(w x v:Fin m→ℝ)(hw:probabilityWeights w)
    (hv:∀i,|v i|≤1)(hkv:relationDot k v=0)
    (hMax:∀y:Fin m→ℝ,phaseCongruent (relationDot k y) (relationDot k x)→cosineWeight w y≤cosineWeight w x):
    ∀h:ℝ,cosineWeight w x-h^2/2≤cosineWeight w (fun i=>x i+h*v i):=by
  let F:=fun h:ℝ=>cosineWeight w (fun i=>x i+h*v i)
  have hMaxF:IsMaxOn F univ 0:=by
    intro h _
    have he:relationDot k (fun i=>x i+h*v i)=relationDot k x:=by
      unfold relationDot at *
      simp_rw[mul_add,Finset.sum_add_distrib,show ∀i,(k i:ℝ)*(h*v i)=h*((k i:ℝ)*v i) by intro;ring,←Finset.mul_sum,hkv,mul_zero,add_zero]
    have H:=hMax (fun i=>x i+h*v i) (by rw[he];exact phaseCongruent_refl _)
    simpa[F] using H
  have hd:HasDerivAt F (∑i,-(w i*sin (x i)*v i)) 0:=by
    unfold F cosineWeight
    apply HasDerivAt.fun_sum
    intro i _
    have H:=((Real.hasDerivAt_cos (x i+0*v i)).comp 0 (((hasDerivAt_id 0).mul_const (v i)).const_add (x i))).const_mul (w i)
    simp only[zero_mul,add_zero,id_eq,one_mul] at H
    convert H using 1
    · funext y; simp[Function.comp_def] <;> ring
    · ring
  have hlocal:IsLocalMax F 0:=Filter.Eventually.of_forall fun t=>hMaxF (mem_univ t)
  have hz:=hlocal.hasDerivAt_eq_zero hd
  have hs:∑i,w i*sin (x i)*v i=0:=by
    rw[Finset.sum_neg_distrib,neg_eq_zero] at hz
    exact hz
  intro h
  have H:∀i, w i*(cos (x i)-(h*v i)*sin (x i)-(h*v i)^2/2)≤w i*cos (x i+h*v i):=
    fun i=>mul_le_mul_of_nonneg_left (cos_taylor_lower _ _) (hw.1 i)
  have hS:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>H i)
  simp only[mul_sub,Finset.sum_sub_distrib] at hS
  have hlin:∑i,w i*(h*v i*sin (x i))=0:=by
    calc
      _=h*(∑i,w i*sin (x i)*v i):=by rw[Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by ring
      _=0:=by rw[hs,mul_zero]
  have hquad:∑i,w i*((h*v i)^2/2)≤h^2/2:=by
    calc
      _=(h^2/2)*(∑i,w i*(v i)^2):=by rw[Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by ring
      _≤(h^2/2)*(∑i,w i):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        have H:=pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
        rw[sq_abs,one_pow] at H
        simpa only[mul_one] using mul_le_mul_of_nonneg_left H (hw.1 i)
      _=_:=by rw[hw.2,mul_one]
  rw[hlin,sub_zero] at hS
  unfold cosineWeight
  linarith
end
end R533.Actual
