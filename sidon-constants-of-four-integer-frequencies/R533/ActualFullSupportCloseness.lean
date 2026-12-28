module
public import R533.ActualFullSupportParameters

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Bounds on the actual minimizing phase and every weight; all constants
depend on the fixed first row only. -/
theorem full_parameters_close {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0):
    ∃A B D0:ℝ,0<A∧0<B∧1≤D0∧
      ∀(b:Fin m→ℤ),D0≤transverseDistance k b→
      ∀(w:Fin m→ℝ),probabilityWeights w→∀(T s:ℝ),|T|≤π→
      (∀x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)→phaseCongruent (relationDot b x) s→
      cosineWeight w x≤cos (π/(relationLength k:ℝ)))→
      |T|≤A*(transverseDistance k b)⁻¹^2∧∀i,|w i-relationWeight k i|≤B*(transverseDistance k b)⁻¹:=by
  let l:ℝ:=relationLength k
  let θ:=π/l
  let c:=cos θ
  let h:=sin θ
  let a:ℝ:=(1-c)/π
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hθ:=branch_theta_pos k hl
  have hh:0<h:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith[hθ.2.1,Real.pi_pos])
  have ha:0<a:=first_phase_gain_pos k hl
  let A:=π^2/(2*a)
  let K:=8*l/h^2*(π^2/2+A/l)
  let B:=√K+1
  let D0:=1+2*A/(l*h)
  have hA:0<A:=by unfold A;positivity
  have hK:0<K:=by unfold K;positivity
  have hB:0<B:=by unfold B;positivity
  have hD0:1≤D0:=by unfold D0; linarith [show 0≤2*A/(l*h) by positivity]
  refine ⟨A,B,D0,hA,hB,hD0,fun b hD w hw T s hT hMax=>?_⟩
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  let Δ:Fin m→ℝ:=fun i=>w i-relationWeight k i
  let E:=fullDeltaEnergy k Δ
  have hD1:1≤D:=hD0.trans hD
  have hDp:0<D:=by linarith
  have hρ:0<ρ:=inv_pos.mpr hDp
  have hρ1:ρ≤1:=inv_le_one_of_one_le₀ hD1
  obtain ⟨hTloss,hRow⟩:=full_row_parameter_phase k b hl hDp w hw T s hT hMax
  have hTbd:|T|≤A*ρ^2:=by
    have H:|T|≤(π^2/(2*D^2))/a:=(le_div_iff₀ ha).2 (by linarith[hTloss])
    convert H using 1
    unfold A ρ;field_simp <;> ring
  refine ⟨hTbd,fun i=>?_⟩
  have hShift:|T/l|≤(A/l)*ρ^2:=by
    rw[abs_div,abs_of_pos hlp]
    calc _≤A*ρ^2/l:=div_le_div_of_nonneg_right hTbd hlp.le
         _=_:=by ring
  have hsSmall:(A/l)*ρ^2≤h/2:=by
    have H:2*A/(l*h)≤D:=by unfold D0 at hD;linarith
    have H':2*A≤l*h*D:=by
      have HH:=(div_le_iff₀ (mul_pos hlp hh)).1 H
      nlinarith only [HH]
    have HH:(A/l)*ρ≤h/2:=by
      unfold ρ
      have Hx:2*(A/l)*D⁻¹≤h:=by
        apply (le_of_mul_le_mul_right ?_ hDp)
        rw[show 2*(A/l)*D⁻¹*D=2*A/l by field_simp <;> ring]
        apply (div_le_iff₀ hlp).2
        nlinarith only [H']
      linarith
    calc
      _=(A/l)*ρ*ρ:=by ring
      _≤(h/2)*1:=mul_le_mul HH hρ1 hρ.le (by positivity)
      _=_:=mul_one _
  have hU:sin ((π+T)/l)≥h/2:=by
    have H:=abs_le.mp (abs_sin_sub_sin_le ((π+T)/l) θ)
    have heq:(π+T)/l-θ=T/l:=by unfold θ;ring
    rw[heq] at H
    linarith[hShift,hsSmall,H.1]
  have hCos:cos ((π+T)/l)≥c-(A/l)*ρ^2:=by
    have H:=abs_le.mp (abs_cos_sub_cos_le ((π+T)/l) θ)
    have heq:(π+T)/l-θ=T/l:=by unfold θ;ring
    rw[heq] at H
    linarith[hShift,H.1]
  obtain ⟨x,hx,hGain⟩:=full_weight_gain k hl hk w hw T
  have hE:0≤E:=Finset.sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk i).le
  have hquad:(h/2)^2/(2*l)*E≤(sin ((π+T)/l))^2/(2*l)*E:=by
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hU 2) (by positivity)) hE
  have hLoss:π^2/(2*D^2)=π^2/2*ρ^2:=by unfold ρ;field_simp <;> ring
  have heq:(h/2)^2/(2*l)=h^2/(8*l):=by ring
  have hEbound:E≤K*ρ^2:=by
    have hR:=hRow x hx
    change cosineWeight w x≤c+π^2/(2*D^2) at hR
    rw[hLoss] at hR
    change cos ((π+T)/l)+(sin ((π+T)/l))^2/(2*l)*E≤cosineWeight w x at hGain
    rw[heq] at hquad
    have H:h^2/(8*l)*E≤(π^2/2+A/l)*ρ^2:=by linarith
    apply (le_of_mul_le_mul_left ?_ (show 0<h^2/(8*l) by positivity))
    calc
      _≤_:=H
      _=_:=by unfold K;field_simp <;> ring
  have hri:relationWeight k i≤1:=by
    rw[←(relationWeight_probability k (by omega)).2]
    exact Finset.single_le_sum (f:=relationWeight k) (fun j _=>(fullWeight_pos k hl hk j).le) (mem_univ i)
  have hsingle:(Δ i)^2/relationWeight k i≤E:=Finset.single_le_sum
    (f:=fun j=>(Δ j)^2/relationWeight k j) (fun j _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk j).le) (mem_univ i)
  have hsq:(Δ i)^2≤K*ρ^2:=by
    have H:=(div_le_iff₀ (fullWeight_pos k hl hk i)).1 hsingle
    calc
      _≤E*relationWeight k i:=H
      _≤E*1:=mul_le_mul_of_nonneg_left hri hE
      _≤_:=by rw[mul_one];exact hEbound
  change |Δ i|≤B*ρ
  have hhS:|Δ i|≤√K*ρ:=by
    have hS:(√K*ρ)^2=K*ρ^2:=by rw[mul_pow,Real.sq_sqrt hK.le]
    have hA':|Δ i|^2≤(√K*ρ)^2:=by rw[sq_abs,hS];exact hsq
    nlinarith [abs_nonneg (Δ i),show 0≤√K*ρ by positivity]
  exact hhS.trans (mul_le_mul_of_nonneg_right (by unfold B;linarith) hρ.le)
end
end R533.Actual
