module
public import R533.ActualFullSupportPatternAssembly

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Actual eventual real-phase rigidity of every global minimizer of the
rank-two phase problem at fixed full-support first row. The proof uses
compact first variation and direct reflected feasible competitors. -/
theorem full_twoRow_eventual_real_phase {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hNon:∃i,k i≠0):
    ∃D0:ℝ,1≤D0∧∀b:Fin m→ℤ,D0≤transverseDistance k b→
      ∀(w:Fin m→ℝ)(t s U:ℝ),fullTwoRowOptimal k b w t s U→
      phaseCongruent t π∧∃j:ℤ,phaseCongruent s ((j:ℝ)*π):=by
  obtain ⟨A,B,K,D1,hA,hB,hK,hD1,hParam⟩:=full_actual_rigidity_parameters k hl hk hNon
  obtain ⟨C,D2,hC,hD2,hLocal⟩:=full_active_point_local k hl hk A B hA.le hB.le
  obtain ⟨K0,D3,hK0,hD3,hLower⟩:=full_actual_lower k hl hk hNon
  let l:ℝ:=relationLength k
  let h:=sin (π/l)
  let c:=cos (π/l)
  let g:=tan (π/l)
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hh:0<h:=Real.sin_pos_of_pos_of_lt_pi (branch_theta_pos k hl).1 (by linarith[(branch_theta_pos k hl).2.1,Real.pi_pos])
  have hg:0<g:=fullTan_pos k hl
  let R:=4*(m:ℝ)*l
  let L:=√R
  let Z:=C+A/l
  let K3:=fullTaylorConstant m l A B C
  let W:=4*R/c*(K0+K3)
  let J:=10*K/π
  let VErr:=l*L*Z^2+(m:ℝ)*B*l*L*Z
  let BErr:=(m:ℝ)*L*Z^2/g
  let PErr:=2*K/π
  let H1:=Z/h
  let H2:=(VErr+c*J)/(c*π)
  let H3:=(BErr+c*(PErr+J))/(c*π)
  let Kall:=1+B*l+K+(4*K+W)+J+H1+H2+H3
  have hR:0≤R:=by unfold R;positivity
  have hL:0≤L:=Real.sqrt_nonneg _
  have hZ:0<Z:=by unfold Z;positivity
  have hK3:0≤K3:=by unfold K3 fullTaylorConstant;positivity
  have hW:0≤W:=by unfold W;positivity
  have hJ:0<J:=by unfold J;positivity
  have hVE:0≤VErr:=by unfold VErr;positivity
  have hBE:0≤BErr:=by unfold BErr;positivity
  have hPE:0≤PErr:=by unfold PErr;positivity
  have hH1:0≤H1:=by unfold H1;positivity
  have hH2:0≤H2:=by unfold H2;positivity
  have hH3:0≤H3:=by unfold H3;positivity
  have hKa:0<Kall:=by unfold Kall;positivity
  let μ:=min (1/48:ℝ) (min (π^2/16) (min (h^2/(24*c)) (min (c*π^2/(128*l^2)) (π/4))))
  have hμ:0<μ:=by unfold μ;repeat' apply lt_min <;> positivity
  have hμ1:μ≤1/48:=min_le_left _ _
  have hμ2:μ≤π^2/16:=(min_le_right _ _).trans (min_le_left _ _)
  have hμ3:μ≤h^2/(24*c):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ4:μ≤c*π^2/(128*l^2):=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ5:μ≤π/4:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let D0:=max (max D1 D2) (max D3 (1+Kall/μ))
  have hD0:1≤D0:=hD1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨D0,hD0,fun b hd w t s U hOpt=>?_⟩
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  let M:=fullM k b
  have hD:1≤D:=hD0.trans hd
  have hDp:0<D:=by linarith
  have hρ:0<ρ:=inv_pos.mpr hDp
  have hρ1:ρ≤1:=inv_le_one_of_one_le₀ hD
  have hKaSmall:Kall*ρ≤μ:=by
    have H:1+Kall/μ≤D:=((le_max_right _ _).trans (le_max_right _ _)).trans hd
    unfold ρ
    rw[←div_eq_mul_inv,div_le_iff₀ hDp]
    have H':Kall/μ≤D:=by linarith
    nlinarith only [(div_le_iff₀ hμ).1 H']
  have hSmall(a:ℝ)(ha:a≤Kall):a*ρ≤μ:=(mul_le_mul_of_nonneg_right ha hρ.le).trans hKaSmall
  have hBl:B*l*ρ≤1/48:=(hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])).trans hμ1
  have hKr:K*ρ≤μ:=hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])
  have hJr:J*ρ≤π/4:=(hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])).trans hμ5
  have hWr:(4*K+W)*ρ≤π^2:= (hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])).trans
    (hμ2.trans (by nlinarith[sq_nonneg π]))
  have hH1r:H1*ρ≤1/48:=(hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])).trans hμ1
  have hH2r:H2*ρ≤1/48:=(hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])).trans hμ1
  have hH3r:H3*ρ≤1/48:=(hSmall _ (by unfold Kall;linarith[show 0≤B*l by positivity])).trans hμ1
  let T:=wrappedAngle (t-π)
  have ht:phaseCongruent (π+T) t:=by
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (t-π),?_⟩
    unfold T;rw[wrappedAngle_eq];push_cast;ring
  have htB:|T|≤π:=abs_le.mpr (wrappedAngle_mem _)
  have ho:=fullTwoRowOptimal_phase_congr k b w t (π+T) s s U ht (phaseCongruent_refl _) hOpt
  have hw:=ho.1
  have hd1:D1≤D:=((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have hd2:D2≤D:=((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have hd3:D3≤D:=((le_max_left _ _).trans (le_max_right _ _)).trans hd
  obtain ⟨hm,hmU⟩:=fullM_D_bounds k b hl hk hNon
  have hM:1≤M:= (by simpa using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hD 2 : 1≤D^2).trans hm
  have hMp:0<M:=by linarith
  let Δ:=fun i=>w i-relationWeight k i
  let β:=fullBeta k b Δ
  let α:=fullAlpha k b
  let a:=fullA k b
  let s':=fullShiftedPhase k b T s
  let η:=K*ρ
  let E:=M*g^2*fullDeltaEnergy k Δ
  obtain ⟨hTb,hΔ,hap,hEp,hβlow,hEU,hTscaled,j,hj,hv⟩:=hParam b hd1 w T s U htB ho
  let p:=α-β-(j:ℝ)*π
  let β0:=α-(j:ℝ)*π
  let v:=wrappedAngle (s'-((j:ℝ)+1)*π)
  have hvabs:|v|≤8*η/π:=hv
  have hp:|p|≤PErr*ρ:=by
    change |p|≤_ 
    change |p|=halfCircularDistance (α-β) at hj
    rw[hj]
    exact hap.trans_eq (by unfold PErr ρ D;ring)
  have hβp:|β-β0|≤PErr*ρ:=by
    rw[show β-β0= -p by unfold β0 p;ring,abs_neg]
    exact hp
  have hvcong:phaseCongruent s' (((j:ℝ)+1)*π+v):=by
    refine ⟨toIocDiv Real.two_pi_pos (-π) (s'-((j:ℝ)+1)*π),?_⟩
    unfold v;rw[wrappedAngle_eq];ring
  have hPos(i:Fin m):0<w i:=by
    have hr:=fullWeight_lower k hl hk i
    have hdi:|Δ i|≤B*ρ:=hΔ i
    have H:B*ρ≤(1/48)/l:=(le_div_iff₀ hlp).2 (by nlinarith only [hBl])
    have hlo:(1/48)/l<l⁻¹:=by rw[←one_div];exact div_lt_div_of_pos_right (by norm_num) hlp
    unfold Δ at hdi
    change l⁻¹≤relationWeight k i at hr
    linarith[(abs_le.mp hdi).1]
  have hBeta2:β^2≤a^2+η:=(fullBeta_cauchy k b hl hk Δ).trans hEU
  have ha:=fullHalfDistance_bounds α
  change 0≤a∧a≤π/2 at ha
  have hBetaAbs:|β|≤5*π/8:=by
    have H:β^2≤π^2/4+π^2/16:=by nlinarith [pow_le_pow_left₀ ha.1 ha.2 2,hKr.trans hμ2]
    have H':|β|^2≤(5*π/8)^2:=by rw[sq_abs];nlinarith
    nlinarith [abs_nonneg β,Real.pi_pos]
  have hPsmall:PErr*ρ≤π/8:=by
    unfold PErr
    have H:K*ρ≤π^2/16:=hKr.trans hμ2
    apply (le_of_mul_le_mul_right ?_ Real.pi_pos)
    field_simp [Real.pi_ne_zero]
    nlinarith only [H]
  have hB0:|β0|≤3*π/4:=by
    have H:β0=β+p:=by unfold β0 p;ring
    rw[H]
    exact (abs_add_le _ _).trans ((add_le_add hBetaAbs (hp.trans hPsmall)).trans_eq (by ring))
  have hTauSmall:|M*T|≤h*l/16:=by
    change |2*M*h*T/(c*l)|≤3*η at hTscaled
    rw[show 2*M*h*T/(c*l)=(2*h/(c*l))*(M*T) by ring,abs_mul,abs_of_pos (by positivity:0<2*h/(c*l))] at hTscaled
    have H:3*η≤(2*h/(c*l))*(h*l/16):=by
      have HH:=hKr.trans hμ3
      unfold η
      have H':3*(K*ρ)≤3*(h^2/(24*c)):=by linarith
      exact H'.trans_eq (by field_simp [hc.ne',hlp.ne'];ring)
    exact le_of_mul_le_mul_left (hTscaled.trans H) (by positivity)
  have hvSmall:|v|≤c*π/(16*l^2):=by
    refine hvabs.trans ?_
    have H:=hKr.trans hμ4
    unfold η
    calc
      _≤8*(c*π^2/(128*l^2))/π:=div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
      _=_:=by field_simp [hlp.ne',Real.pi_ne_zero];ring
  have hNearU:c-π^2/2*ρ^2≤U:=by
    obtain ⟨x,y,_,hMax,hy,hby,hLoss⟩:=two_row_phase_loss k b hl hDp w hw (π+T) s
    obtain ⟨z,hz,hVal⟩:=rank_one_uniform_lower k hl w hw (π+T)
    have H:=ho.2.1 y hy hby
    have heq:π^2/(2*D^2)=π^2/2*ρ^2:=by unfold ρ;field_simp [hDp.ne'] <;> ring
    rw[heq] at hLoss
    change c≤cosineWeight w z at hVal
    linarith[hMax z hz]
  have hLo:fullLeading k b-K0*ρ^3≤U:=hLower b hd3 w hw (π+T) s U ho.2.1
  have hSum:∑i,Δ i=0:=by simp[Δ,Finset.sum_sub_distrib,hw.2,(relationWeight_probability k (by omega)).2]
  have hPattern(x:Fin m→ℝ)(hx:phaseCongruent (relationDot k x) (π+T))(hb:phaseCongruent (relationDot b x) s)(hVal:cosineWeight w x=U):
      ∃e d:ℝ,(e=1∨e= -1)∧(d=1∨d= -1)∧fullContactPattern k b w x β0 e d:=by
    obtain ⟨e,z,he,hz,hbz,hX,hZb⟩:=hLocal b hd2 w hw T s hTb hΔ x hx hb (by rw[hVal];exact hNearU)
    let E0:=(K0+K3)*ρ^3
    let q:=relationDot b z+e*β
    have hTaylor:=fullBranch_taylor k hl hk w Δ z hw (by intro i;unfold Δ;ring) hz e T he A B C ρ hA.le hB.le hC.le hρ.le hρ1 hTb hΔ hZb
    have hErr:|cosineWeight w (fullBranchPoint k T e z)-fullBranchQuadratic k Δ T e z|≤E0:=
      hTaylor.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hUL:fullLeading k b-U≤E0:=by
      have hE0:K0*ρ^3≤E0:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hQ:=full_active_residual_bound k b hl hk hMp w Δ z x hw (by intro i;unfold Δ;ring) hSum hz T e U E0 η he hVal hX hErr hUL hEU hTscaled
    have hWBound:4*M/c*E0≤W*ρ:=by
      have H:4*M/c≤4*(R*D^2)/c:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmU (by norm_num)) hc.le
      calc
        _≤4*(R*D^2)/c*E0:=mul_le_mul_of_nonneg_right H (by unfold E0;positivity)
        _=_:=by unfold W E0 ρ;field_simp [hDp.ne'] <;> ring
    have hQ':q^2≤π^2+(4*K+W)*ρ:=by
      change q^2≤π^2+4*η+4*M/c*E0 at hQ
      unfold η at hQ
      linarith
    have hqCong:phaseCongruent q (s'-e*(α-β)):=by
      obtain ⟨j',hj'⟩:=hbz
      exact ⟨j',by unfold q;rw[hj'];change _=s'-e*(α-β)+(j':ℝ)*(2*π);ring⟩
    have hqCong':phaseCongruent q (π+(v-e*p)):=full_residual_congruent α β s' q v j e he hvcong hqCong
    have hea:|e|=1:=by rcases he with rfl|rfl <;> norm_num
    have hVP:|v-e*p|≤J*ρ:=by
      calc
        _≤|v|+|e*p|:=abs_sub _ _
        _≤8*η/π+PErr*ρ:=by rw[abs_mul,hea,one_mul];exact add_le_add hvabs hp
        _=_:=by unfold η J PErr;ring
    obtain ⟨d,hd,hqd⟩:=full_residual_sign (hVP.trans hJr) hWr hQ' hqCong'
    have hqD:|q-d*π|≤J*ρ:=by rw[hqd,add_sub_cancel_left];exact hVP
    have hB0bound(i:Fin m):|fullB0 k b i|≤L/ρ:=by
      have hmU':M≤R*D^2:=hmU
      calc
        _≤√M:=fullB0_component_le_sqrt k b hl hk hMp i
        _≤√(R*D^2):=Real.sqrt_le_sqrt hmU'
        _=L/ρ:=by unfold L ρ;rw[Real.sqrt_mul hR,Real.sqrt_sq hDp.le,div_inv_eq_mul]
    have hZbound(i:Fin m):|z i+T/l*fullSign k i|≤Z*ρ:=by
      have hTa:|T/l|≤A/l*ρ^2:=by rw[abs_div,abs_of_pos hlp];exact (div_le_div_of_nonneg_right hTb hlp.le).trans_eq (by ring)
      have hr2:ρ^2≤ρ:=by nlinarith[mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
      calc
        _≤|z i|+|T/l*fullSign k i|:=abs_add_le _ _
        _≤C*ρ+A/l*ρ:=by rw[abs_mul,fullSign_abs k hk i,mul_one];exact add_le_add (hZb i) (hTa.trans (mul_le_mul_of_nonneg_left hr2 (by positivity)))
        _=_:=by unfold Z;ring
    obtain ⟨g1,g2,g3⟩:=full_gradient_model k b hl hk w Δ z x hw (by intro i;unfold Δ;ring) hz T e he hX B L Z ρ hB.le hL hZ.le hρ hΔ hB0bound hZbound
    have hG1:l/h*(Z/l*ρ)≤1/24:=by
      have heq:l/h*(Z/l*ρ)=H1*ρ:=by unfold H1;field_simp [hlp.ne'] <;> ring
      rw[heq];linarith
    have hG2:(VErr*ρ+c*(J*ρ))/(c*π)≤1/24:=by
      have heq:(VErr*ρ+c*(J*ρ))/(c*π)=H2*ρ:=by unfold H2;ring
      rw[heq];linarith
    have hG3:(BErr*ρ+c*(PErr*ρ+J*ρ))/(c*π)≤1/24:=by
      have heq:(BErr*ρ+c*(PErr*ρ+J*ρ))/(c*π)=H3*ρ:=by unfold H3;ring
      rw[heq];linarith
    exact ⟨e,d,he,hd,full_contact_pattern_of_errors k b hl w x z e d β β0 q
      (Z/l*ρ) (VErr*ρ) (BErr*ρ) (PErr*ρ) (J*ρ) he rfl hβp hqD g1 g2 g3 hG1 hG2 hG3⟩
  have hAll:=full_all_four_active k b hl hk hMp w (π+T) s U β0 ho hPos hB0 hPattern
  obtain ⟨hTz,hvz⟩:=full_reflection_rigidity k b hl hk hM w T s v U β0 j ho hvcong hTauSmall hvSmall hAll
  constructor
  · exact phaseCongruent_symm (by rw[hTz,add_zero] at ht;exact ht)
  · refine ⟨j+1,?_⟩
    unfold s' fullShiftedPhase at hvcong
    rw[hTz,hvz,zero_div,zero_mul,sub_zero,add_zero] at hvcong
    simpa only[Int.cast_add,Int.cast_one] using hvcong
end
end R533.Actual
