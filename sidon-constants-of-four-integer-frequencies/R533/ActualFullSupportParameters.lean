module
public import R533.ActualFullSupportTaylorShift
public import R533.ActualMissingEventualCore

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem full_row_parameter_phase {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)
    (hD:0<transverseDistance k b)(w:Fin m→ℝ)(hw:probabilityWeights w)(T s:ℝ)(hT:|T|≤π)
    (hMax:∀x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)→phaseCongruent (relationDot b x) s→
      cosineWeight w x≤cos (π/(relationLength k:ℝ))):
    ((1-cos (π/(relationLength k:ℝ)))/π)*|T|≤π^2/(2*transverseDistance k b^2) ∧
    (∀x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)→
      cosineWeight w x≤cos (π/(relationLength k:ℝ))+π^2/(2*transverseDistance k b^2)):=by
  obtain ⟨x,y,_,hX,hy,hb,hLoss⟩:=two_row_phase_loss k b hl hD w hw (π+T) s
  have hY:=hMax y hy hb
  have hBound:∀z:Fin m→ℝ,phaseCongruent (relationDot k z) (π+T)→
      cosineWeight w z≤cos (π/(relationLength k:ℝ))+π^2/(2*transverseDistance k b^2):=by
    intro z hz
    linarith[hX z hz]
  obtain ⟨z,hz,hcz⟩:=first_phase_optimal_branch k hl w hw T hT
  exact ⟨by linarith[first_phase_linear_gain k hl T hT,hBound z hz,hcz],hBound⟩

theorem full_weight_gain {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (w:Fin m→ℝ)(hw:probabilityWeights w)(T:ℝ):
    ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)∧
      cos ((π+T)/(relationLength k:ℝ))+
      (sin ((π+T)/(relationLength k:ℝ)))^2/(2*(relationLength k:ℝ))*
        fullDeltaEnergy k (fun i=>w i-relationWeight k i)≤cosineWeight w x:=by
  let l:ℝ:=relationLength k
  let U:ℝ:=(π+T)/l
  let Δ:Fin m→ℝ:=fun i=>w i-relationWeight k i
  let E:=fullDeltaEnergy k Δ
  let v:Fin m→ℝ:=fun i=>fullSign k i*Δ i/relationWeight k i
  let h:ℝ:= -sin U/l
  let x:Fin m→ℝ:=fun i=>U*fullSign k i+h*v i
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hΔ:∑i,Δ i=0:=by simp[Δ,Finset.sum_sub_distrib,hw.2,(relationWeight_probability k (by omega)).2]
  have hV:relationDot k v=0:=by
    unfold relationDot v
    have H(i:Fin m):(k i:ℝ)*(fullSign k i*Δ i/relationWeight k i)=l*Δ i:=by
      rw[fullK_eq_weight_sign k hl i]
      field_simp [ne_of_gt (fullWeight_pos k hl hk i)]
      ring_nf
      rw[fullSign_sq k hk i]
      unfold l;ring
    simp_rw[H,←Finset.mul_sum,hΔ,mul_zero]
  have hc(i:Fin m):cos (U*fullSign k i)=cos U:=by
    rcases angleSign_cases (k i) (hk i) with HH|HH <;> simp[fullSign,HH,show U*(-1)= -U by ring]
  have hs(i:Fin m):sin (U*fullSign k i)=fullSign k i*sin U:=by
    rcases angleSign_cases (k i) (hk i) with HH|HH <;> simp[fullSign,HH,show U*(-1)= -U by ring]
  have hder:(∑i,w i*v i*sin (U*fullSign k i))=sin U*E:=by
    unfold v E fullDeltaEnergy
    simp_rw[hs]
    have HH(i:Fin m):w i*(fullSign k i*Δ i/relationWeight k i)*(fullSign k i*sin U)=
        sin U*((Δ i)^2/relationWeight k i+Δ i):=by
      have hw':w i=relationWeight k i+Δ i:=by unfold Δ;ring
      rw[show w i*(fullSign k i*Δ i/relationWeight k i)*(fullSign k i*sin U)=
        w i*Δ i/relationWeight k i*sin U*(fullSign k i)^2 by ring,fullSign_sq k hk i,mul_one,hw']
      field_simp [ne_of_gt (fullWeight_pos k hl hk i)] <;> ring
    simp_rw[HH,←Finset.mul_sum,Finset.sum_add_distrib,hΔ,add_zero]
  have hquad:∑i,w i*(v i)^2≤l*E:=by
    unfold E fullDeltaEnergy
    rw[Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hwi:w i≤1:=by
      rw[←hw.2]
      exact Finset.single_le_sum (f:=w) (fun i _=>hw.1 i) (mem_univ i)
    have hri:1≤l*relationWeight k i:=by
      have H:=mul_le_mul_of_nonneg_left (fullWeight_lower k hl hk i) hlp.le
      change l*(l⁻¹)≤_ at H
      rwa[mul_inv_cancel₀ hlp.ne'] at H
    have hv2:(v i)^2=(Δ i)^2/(relationWeight k i)^2:=by
      unfold v;rw[div_pow,mul_pow,fullSign_sq k hk i,one_mul]
    rw[hv2]
    have hh:=mul_le_mul_of_nonneg_right (hwi.trans hri) (by positivity : 0≤(Δ i)^2/(relationWeight k i)^2)
    calc
      _≤l*relationWeight k i*((Δ i)^2/(relationWeight k i)^2):=hh
      _=_:=by field_simp [ne_of_gt (fullWeight_pos k hl hk i)] <;> ring
  have hcos:∑i,w i*cos (U*fullSign k i)=cos U:=by simp_rw[hc,←Finset.sum_mul,hw.2,one_mul]
  have hTaylor:cos U-h*(sin U*E)-h^2/2*(∑i,w i*(v i)^2)≤cosineWeight w x:=by
    have HH:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left
      (cos_taylor_lower (U*fullSign k i) (h*v i)) (hw.1 i)
    have hLHS:∑i,w i*(cos (U*fullSign k i)-h*v i*sin (U*fullSign k i)-(h*v i)^2/2)=
      (∑i,w i*cos (U*fullSign k i))-h*(∑i,w i*v i*sin (U*fullSign k i))-
         h^2/2*(∑i,w i*(v i)^2):=by
      simp_rw[mul_sub,Finset.sum_sub_distrib]
      have H1:∑i,w i*(h*v i*sin (U*fullSign k i))=h*(∑i,w i*v i*sin (U*fullSign k i)):=by
        rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
      have H2:∑i,w i*((h*v i)^2/2)=h^2/2*(∑i,w i*(v i)^2):=by
        rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
      rw[H1,H2]
    rw[hLHS,hcos,hder] at HH
    exact HH
  have hRel:relationDot k x=π+T:=by
    have H:=relationDot_shift k (fun i=>U*fullSign k i) v h
    rw[hV,mul_zero,add_zero] at H
    change relationDot k x=_ at H
    rw[H]
    unfold relationDot
    simp_rw[show ∀i,(k i:ℝ)*(U*fullSign k i)=U*((k i:ℝ)*fullSign k i) by intro;ring,←Finset.mul_sum]
    change U*relationDot k (fullSign k)=_
    rw[fullSign_relation]
    change (π+T)/l*l=_
    exact div_mul_cancel₀ _ hlp.ne'
  refine ⟨x,⟨0,by rw[hRel];simp⟩,?_⟩
  have HH:=mul_le_mul_of_nonneg_left hquad (by positivity:0≤h^2/2)
  have heq:cos U-h*(sin U*E)-h^2/2*(l*E)=cos U+(sin U)^2/(2*l)*E:=by
    unfold h;field_simp <;> ring
  change cos U+(sin U)^2/(2*l)*E≤_
  rw[←heq]
  linarith
end
end R533.Actual
