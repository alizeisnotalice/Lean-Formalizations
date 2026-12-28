module
public import R533.ActualFullSupportFourActive

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Reflection symmetry is used at actual feasible maximizing points.
The bound is strict unless both deviations are zero. -/
theorem full_reflection_rigidity {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:1≤fullM k b)(w:Fin m→ℝ)(T s v U β0:ℝ)(j:ℤ)
    (hOpt:fullTwoRowOptimal k b w (π+T) s U)
    (hPhase:phaseCongruent (fullShiftedPhase k b T s) (((j:ℝ)+1)*π+v))
    (hSmallT:|fullM k b*T|≤sin (π/(relationLength k:ℝ))*(relationLength k:ℝ)/16)
    (hSmallV:|v|≤cos (π/(relationLength k:ℝ))*π/(16*(relationLength k:ℝ)^2))
    (hAll:∀e d:ℝ,(e=1∨e= -1)→(d=1∨d= -1)→
      ∃x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)∧phaseCongruent (relationDot b x) s∧
      cosineWeight w x=U∧fullContactPattern k b w x β0 e d):
    T=0∧v=0:=by
  let l:ℝ:=relationLength k
  let c:=cos (π/l)
  let h:=sin (π/l)
  let M:=fullM k b
  let τ:=M*T
  have hMp:0<M:=by linarith
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hh:0<h:=Real.sin_pos_of_pos_of_lt_pi (branch_theta_pos k hl).1 (by linarith[(branch_theta_pos k hl).2.1,Real.pi_pos])
  let e:ℝ:=if 0≤τ then 1 else -1
  let d:ℝ:=if 0≤v then 1 else -1
  have he:e=1∨e= -1:=by unfold e;split_ifs <;> simp
  have hd:d=1∨d= -1:=by unfold d;split_ifs <;> simp
  have hET:e*τ=|τ|:=by unfold e;split_ifs with H <;> simp[abs_of_nonneg,abs_of_nonpos,H,le_of_not_ge]
  have hDV:d*v=|v|:=by unfold d;split_ifs with H <;> simp[abs_of_nonneg,abs_of_nonpos,H,le_of_not_ge]
  obtain ⟨x,hx,hb,hU,hPat⟩:=hAll e d he hd
  let r:=relationWeight k
  let σ:=fullSign k
  let B:=fun i=>fullB0 k b i/r i
  let a:Fin m→ℝ:=fun i=> -2*T/l*σ i-2*v/M*B i
  let y:Fin m→ℝ:=fun i=>x i+a i
  have hB:=fullB0_tangent_direction k b hl hk
  change relationDot k B=0∧relationDot b B=M at hB
  have hA(q:Fin m→ℤ):relationDot q y=relationDot q x-2*T/l*relationDot q σ-2*v/M*relationDot q B:=by
    unfold y a relationDot
    simp_rw[mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have H1:∑i,(q i:ℝ)*(-2*T/l*σ i)= -2*T/l*(∑i,(q i:ℝ)*σ i):=by
      rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
    have H2:∑i,(q i:ℝ)*(2*v/M*B i)=2*v/M*(∑i,(q i:ℝ)*B i):=by
      rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
    rw[H1,H2]
    ring
  have hKy:phaseCongruent (relationDot k (fun i=> -y i)) (π+T):=by
    obtain ⟨p,hp⟩:=hx
    refine ⟨-p-1,?_⟩
    have heq:relationDot k (fun i=> -y i)= -relationDot k y:=by unfold relationDot;simp_rw[mul_neg,Finset.sum_neg_distrib]
    rw[heq,hA,hp,hB.1,mul_zero,sub_zero]
    change -(π+T+(p:ℝ)*(2*π)-2*T/l*relationDot k (fullSign k))=_
    rw[fullSign_relation]
    push_cast;field_simp [hlp.ne'] <;> ring
  have hBy:phaseCongruent (relationDot b (fun i=> -y i)) s:=by
    obtain ⟨p,hp⟩:=hb
    obtain ⟨q,hq⟩:=hPhase
    have heq:relationDot b (fun i=> -y i)= -relationDot b y:=by unfold relationDot;simp_rw[mul_neg,Finset.sum_neg_distrib]
    refine ⟨-p-((j+1)+2*q),?_⟩
    rw[heq,hA,hp,hB.2,div_mul_cancel₀ _ hMp.ne']
    unfold fullShiftedPhase at hq
    change s-T/l*relationDot b σ=((j:ℝ)+1)*π+v+(q:ℝ)*(2*π) at hq
    push_cast
    linear_combination -2*hq
  have hY:cosineWeight w y≤U:=by
    have H:=hOpt.2.1 _ hKy hBy
    simpa[cosineWeight,Real.cos_neg] using H
  have hG1:|fullScaledGradient1 k w x-e|≤1/24:=hPat.1
  have hG2:|fullScaledGradient2 k b w x-d|≤1/24:=hPat.2.1
  have he1:23/24*|τ|≤τ*fullScaledGradient1 k w x:=by
    have H:|τ*(fullScaledGradient1 k w x-e)|≤|τ| *(1/24):=by rw[abs_mul];exact mul_le_mul_of_nonneg_left hG1 (abs_nonneg _)
    have heq:τ*e=|τ|:=by rw[mul_comm,hET]
    nlinarith only [(abs_le.mp H).1,heq]
  have hd1:23/24*|v|≤v*fullScaledGradient2 k b w x:=by
    have H:|v*(fullScaledGradient2 k b w x-d)|≤|v| *(1/24):=by rw[abs_mul];exact mul_le_mul_of_nonneg_left hG2 (abs_nonneg _)
    have heq:v*d=|v|:=by rw[mul_comm,hDV]
    nlinarith only [(abs_le.mp H).1,heq]
  have hGradEq:-(∑i,w i*a i*sin (x i))*M=
      2*(h/l)*(τ*fullScaledGradient1 k w x)+2*(c*π)*(v*fullScaledGradient2 k b w x):=by
    unfold a fullScaledGradient1 fullScaledGradient2 fullTauGradient fullVGradient τ
    change _=2*(h/l)*(M*T*(-l/h*(-(∑i,w i*σ i*sin (x i))/l)))+
      2*(c*π)*(v*(-1/(c*π)*(-(∑i,w i*B i*sin (x i)))))
    have H:∑i,w i*(-2*T/l*σ i-2*v/M*B i)*sin (x i)=
      -2*T/l*(∑i,w i*σ i*sin (x i))-2*v/M*(∑i,w i*B i*sin (x i)):=by
      rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw[H]
    field_simp [hMp.ne',hlp.ne',hh.ne',hc.ne',Real.pi_ne_zero] <;> ring
  have hGrad:2*(h/l)*(23/24*|τ|)+2*(c*π)*(23/24*|v|)≤-(∑i,w i*a i*sin (x i))*M:=by
    rw[hGradEq]
    exact add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity)) (mul_le_mul_of_nonneg_left hd1 (by positivity))
  have hBbound(i:Fin m):|B i|≤l*√M:=by
    unfold B
    have hr:=fullWeight_pos k hl hk i
    have hRinv:(r i)⁻¹≤l:=(inv_le_comm₀ hr hlp).2 (fullWeight_lower k hl hk i)
    rw[abs_div,abs_of_pos hr,div_eq_mul_inv]
    calc
      _≤√M*l:=mul_le_mul (fullB0_component_le_sqrt k b hl hk hMp i) hRinv (inv_nonneg.mpr hr.le) (by positivity)
      _=_:=by ring
  have hBsq(i:Fin m):(B i)^2≤l^2*M:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hBbound i) 2
    rw[sq_abs,mul_pow,Real.sq_sqrt hMp.le] at H
    exact H
  have haSq(i:Fin m):(a i)^2≤8*T^2/l^2+8*v^2*l^2/M:=by
    unfold a
    have H:(-2*T/l*σ i-2*v/M*B i)^2≤2*((-2*T/l*σ i)^2+(2*v/M*B i)^2):=by nlinarith[sq_nonneg ((-2*T/l*σ i)+(2*v/M*B i))]
    have H1:(-2*T/l*σ i)^2=4*T^2/l^2:=by rw[mul_pow,fullSign_sq k hk i];ring
    have H2:(2*v/M*B i)^2≤4*v^2*l^2/M:=by
      rw[mul_pow]
      calc
        _≤(2*v/M)^2*(l^2*M):=mul_le_mul_of_nonneg_left (hBsq i) (sq_nonneg _)
        _=_:=by field_simp [hMp.ne'] <;> ring
    rw[H1] at H
    calc
      _≤_:=H
      _≤2*(4*T^2/l^2+4*v^2*l^2/M):=mul_le_mul_of_nonneg_left (add_le_add (le_refl _) H2) (by norm_num)
      _=_:=by ring
  have hS:∑i,w i*(a i)^2≤8*T^2/l^2+8*v^2*l^2/M:=by
    calc
      _≤∑i,w i*(8*T^2/l^2+8*v^2*l^2/M):=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (haSq i) (hOpt.1.1 i)
      _=_:=by rw[←Finset.sum_mul,hOpt.1.2,one_mul]
  have hScaled:M/2*(∑i,w i*(a i)^2)≤4*τ^2/(M*l^2)+4*l^2*v^2:=by
    have H:=mul_le_mul_of_nonneg_left hS (show 0≤M/2 by positivity)
    have heq:M/2*(8*T^2/l^2+8*v^2*l^2/M)=4*τ^2/(M*l^2)+4*l^2*v^2:=by unfold τ;field_simp [hMp.ne',hlp.ne'] <;> ring
    rw[heq] at H
    exact H
  have hSmallT':|τ|≤h*l/16:=hSmallT
  have hSmallV':|v|≤c*π/(16*l^2):=hSmallV
  have hR1:4*τ^2/(M*l^2)≤h/l/4*|τ|:=by
    have H:τ^2≤h*l/16*|τ|:=by
      rw[←sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right hSmallT' (abs_nonneg τ)]
    calc
      _≤4*τ^2/l^2:=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg l)])
      _≤4*(h*l/16*|τ|)/l^2:=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _=_:=by field_simp [hlp.ne'];ring
  have hR2:4*l^2*v^2≤c*π/4*|v|:=by
    have H:v^2≤c*π/(16*l^2)*|v|:=by
      rw[←sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right hSmallV' (abs_nonneg v)]
    calc
      _≤4*l^2*(c*π/(16*l^2)*|v|):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by field_simp [hlp.ne'];ring
  have hTaylor:cosineWeight w x-(∑i,w i*a i*sin (x i))-(∑i,w i*(a i)^2)/2≤cosineWeight w y:=by
    have H:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (cos_taylor_lower (x i) (a i)) (hOpt.1.1 i)
    unfold cosineWeight y
    simp_rw[mul_sub,Finset.sum_sub_distrib,show ∀i,w i*(a i*sin (x i))=w i*a i*sin (x i) by intro;ring,
      show ∀i,w i*((a i)^2/2)=w i*(a i)^2/2 by intro;ring,←Finset.sum_div] at H
    exact H
  have hN:-(∑i,w i*a i*sin (x i))*M≤M/2*(∑i,w i*(a i)^2):=by
    have H:-(∑i,w i*a i*sin (x i))≤(∑i,w i*(a i)^2)/2:=by linarith[hTaylor,hY,hU]
    nlinarith only [mul_le_mul_of_nonneg_right H hMp.le]
  have H: (h/l)*|τ|+(c*π)*|v|≤0:=by linarith[hGrad,hN,hScaled,hR1,hR2]
  have hT0:τ=0:=by
    have HH:(h/l)*|τ|≤0:=by linarith[show 0≤(c*π)*|v| by positivity]
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right HH (show 0<h/l by positivity)) (abs_nonneg _))
  have hv0:v=0:=by
    have HH:(c*π)*|v|≤0:=by linarith[show 0≤(h/l)*|τ| by positivity]
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right HH (show 0<c*π by positivity)) (abs_nonneg _))
  exact ⟨(mul_eq_zero.mp hT0).resolve_left hMp.ne',hv0⟩
end
end R533.Actual
