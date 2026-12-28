module
public import R533.ActualFullSupportRigidityGradient
public import R533.ActualContactCompactVariation

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem full_optimal_direction {m:ℕ}(k b:Fin m→ℤ)(w:Fin m→ℝ)(t s U:ℝ)
    (hOpt:fullTwoRowOptimal k b w t s U)(hw:∀i,0<w i)(u v:Fin m→ℝ)(hu:∑i,u i=0):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t∧phaseCongruent (relationDot b x) s∧
      cosineWeight w x=U∧0≤∑i,(u i*cos (x i)-w i*v i*sin (x i)):=by
  let K:=phaseCube m∩{x|phaseCongruent (relationDot k x) t}∩{x|phaseCongruent (relationDot b x) s}
  have hK:IsCompact K:=by
    apply (phaseCube_row_compact k t).inter_right
    have he:{x:Fin m→ℝ|phaseCongruent (relationDot b x) s}={x|cis (relationDot b x)=cis s}:=by
      ext x;exact (cis_congruent_iff _ _).symm
    rw[he]
    have hc:Continuous (fun x:Fin m→ℝ=>relationDot b x):=by unfold relationDot;fun_prop
    exact isClosed_eq (Circle.exp.continuous.subtype_val.comp hc) continuous_const
  let F:ℝ×(Fin m→ℝ)→ℝ:=fun p=>∑i,(w i+p.1*u i)*cos (p.2 i+p.1*v i)
  let D:ℝ×(Fin m→ℝ)→ℝ:=fun p=>∑i,(u i*cos (p.2 i+p.1*v i)-(w i+p.1*u i)*v i*sin (p.2 i+p.1*v i))
  have hF:Continuous F:=by unfold F;fun_prop
  have hD:Continuous D:=by unfold D;fun_prop
  have hDer(x:Fin m→ℝ)(q:ℝ):HasDerivAt (fun a=>F (a,x)) (D (q,x)) q:=by
    unfold F D
    apply HasDerivAt.fun_sum
    intro i _
    have h1:HasDerivAt (fun a:ℝ=>w i+a*u i) (u i) q:=by
      simpa using (((hasDerivAt_id q).mul_const (u i)).const_add (w i))
    have h2:HasDerivAt (fun a:ℝ=>cos (x i+a*v i)) (-sin (x i+q*v i)*v i) q:=by
      have H:HasDerivAt (fun a:ℝ=>x i+a*v i) (v i) q:=by
        simpa using (((hasDerivAt_id q).mul_const (v i)).const_add (x i))
      exact (Real.hasDerivAt_cos _).comp q H
    convert h1.mul h2 using 1 <;> ring
  let E:=1+(∑i,|u i|/w i)
  let ε:=E⁻¹
  have hE:0<E:=by unfold E; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>div_nonneg (abs_nonneg (u i)) (hw i).le)]
  have hε:0<ε:=inv_pos.2 hE
  have hFeasible(q:ℝ)(hq:0<q)(hq':q<ε):probabilityWeights (fun i=>w i+q*u i):=by
    constructor
    · intro i
      have hi:|u i|/w i≤∑j,|u j|/w j:=Finset.single_le_sum
        (f:=fun j=>|u j|/w j) (fun j _=>div_nonneg (abs_nonneg _) (hw j).le) (mem_univ i)
      have hiE:|u i|/w i≤E:=by unfold E;linarith
      have hqE:q*E≤1:=by have H:q≤E⁻¹:=hq'.le; rw[←one_div,le_div_iff₀ hE] at H;exact H
      have HH:q*(|u i|/w i)≤1:=(mul_le_mul_of_nonneg_left hiE hq.le).trans hqE
      have hwu:q*|u i|≤w i:=by
        rw[show q*(|u i|/w i)=q*|u i|/w i by ring] at HH
        exact (div_le_one (hw i)).1 HH
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (u i)) hq.le]
    · simp_rw[Finset.sum_add_distrib,←Finset.mul_sum,hOpt.1.2,hu,mul_zero,add_zero]
  have hMax:∀x∈K,F (0,x)≤U:=by
    intro x hx
    have H:=hOpt.2.1 x hx.1.2 hx.2
    simpa[F,cosineWeight] using H
  have hMin:∀q,0<q→q<ε→∃x∈K,U≤F (q,x):=by
    intro q hq hq'
    obtain ⟨y,hy,hb,hVal⟩:=hOpt.2.2 _ (hFeasible q hq hq') (t+q*relationDot k v) (s+q*relationDot b v)
    let z:=fun i=>y i+(-q)*v i
    let x:=fun i=>wrappedAngle (z i)
    have hZ(a:Fin m→ℤ)(c:ℝ)(ha:phaseCongruent (relationDot a y) (c+q*relationDot a v)):
        phaseCongruent (relationDot a z) c:=by
      obtain ⟨j,hj⟩:=ha
      refine ⟨j,?_⟩
      unfold z
      rw[relationDot_shift,hj]
      ring
    have hxK:x∈K:=⟨⟨fun i _=>wrappedAngle_mem _,phaseCongruent_trans (relationDot_wrapped k z) (hZ k t hy)⟩,
      phaseCongruent_trans (relationDot_wrapped b z) (hZ b s hb)⟩
    refine ⟨x,hxK,hVal.trans_eq ?_⟩
    unfold cosineWeight F
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply phaseCongruent_cos
    refine ⟨toIocDiv Real.two_pi_pos (-π) (z i),?_⟩
    change y i=wrappedAngle (z i)+q*v i+(toIocDiv Real.two_pi_pos (-π) (z i):ℝ)*(2*π)
    rw[wrappedAngle_eq]
    unfold z
    ring
  obtain ⟨x,hx,hVal,hG⟩:=compact_envelope_direction hK F D hF.continuousOn hD.continuousOn (fun x _=>hDer x) U ε hε hMax hMin
  exact ⟨x,hx.1.2,hx.2,by simpa[F,cosineWeight] using hVal,by simpa[D] using hG⟩

theorem full_scaled_optimal_direction {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(w:Fin m→ℝ)(t s U:ℝ)(hOpt:fullTwoRowOptimal k b w t s U)(hw:∀i,0<w i)
    (a d f:ℝ):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) t∧phaseCongruent (relationDot b x) s∧cosineWeight w x=U∧
      0≤a*fullTauGradient k w x+d*fullVGradient k b w x+f*fullBetaGradient k b x:=by
  let M:=fullM k b
  let l:ℝ:=relationLength k
  let g:=tan (π/l)
  let u:=fun i=>f*fullSign k i*fullB0 k b i/(M*g)
  let v:=fun i=>a/(M*l)*fullSign k i+d/M*(fullB0 k b i/relationWeight k i)
  have hu:∑i,u i=0:= (fullWitness_properties k b hl hk hM f).1
  obtain ⟨x,hx,hb,hVal,hD⟩:=full_optimal_direction k b w t s U hOpt hw u v hu
  refine ⟨x,hx,hb,hVal,?_⟩
  have hEq:M*(∑i,(u i*cos (x i)-w i*v i*sin (x i)))=
      a*fullTauGradient k w x+d*fullVGradient k b w x+f*fullBetaGradient k b x:=by
    unfold fullTauGradient fullVGradient fullBetaGradient
    change M*(_)=a*(-(∑i,w i*fullSign k i*sin (x i))/l)+
      d*(-(∑i,w i*(fullB0 k b i/relationWeight k i)*sin (x i)))+
      f*((∑i,fullSign k i*fullB0 k b i*cos (x i))/g)
    rw[Finset.mul_sum]
    rw[←Finset.sum_neg_distrib,←Finset.sum_neg_distrib,Finset.sum_div,Finset.sum_div]
    simp_rw[Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold u v
    field_simp [show M≠0 from hM.ne'] <;> ring
  rw[←hEq]
  exact mul_nonneg hM.le hD

end
end R533.Actual
