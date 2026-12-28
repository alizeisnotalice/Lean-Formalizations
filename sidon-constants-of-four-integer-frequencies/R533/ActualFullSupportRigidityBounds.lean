module
public import R533.ActualFullSupportRigidityNumerics

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual global minimizers of the literal two-row phase problem.
Both the upper bound and the universal comparison use genuine feasible
phase points; no analytic or asymptotic hypothesis is encoded. -/
def fullTwoRowOptimal {m:ℕ}(k b:Fin m→ℤ)(w:Fin m→ℝ)(t s U:ℝ):Prop:=
  probabilityWeights w∧
  (∀x:Fin m→ℝ,phaseCongruent (relationDot k x) t→phaseCongruent (relationDot b x) s→cosineWeight w x≤U)∧
  (∀w':Fin m→ℝ,probabilityWeights w'→∀t' s':ℝ,∃x:Fin m→ℝ,
    phaseCongruent (relationDot k x) t'∧phaseCongruent (relationDot b x) s'∧U≤cosineWeight w' x)

theorem fullTwoRowOptimal_phase_congr {m:ℕ}(k b:Fin m→ℤ)(w:Fin m→ℝ)(t t' s s' U:ℝ)
    (ht:phaseCongruent t' t)(hs:phaseCongruent s' s)(h:fullTwoRowOptimal k b w t s U):
    fullTwoRowOptimal k b w t' s' U:=
  ⟨h.1,fun x hx hy=>h.2.1 x (phaseCongruent_trans hx ht) (phaseCongruent_trans hy hs),h.2.2⟩

theorem fullTwoRowOptimal_value_upper {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)
    (w:Fin m→ℝ)(t s U:ℝ)(h:fullTwoRowOptimal k b w t s U):
    U≤cos (π/(relationLength k:ℝ)):=by
  obtain ⟨x,hx,_,hu⟩:=h.2.2 (relationWeight k) (relationWeight_probability k (by omega)) π 0
  exact hu.trans (relation_repeated_upper k hl x hx).1

/-- The actual optimizing parameters obey the numerical near-equalities, with
a uniform error O_k(D⁻¹) after rescaling. -/
theorem full_actual_rigidity_parameters {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hNon:∃i,k i≠0):
    ∃A B K D0:ℝ,0<A∧0<B∧0<K∧1≤D0∧
      ∀b:Fin m→ℤ,D0≤transverseDistance k b→∀(w:Fin m→ℝ)(T s U:ℝ),|T|≤π→
      fullTwoRowOptimal k b w (π+T) s U→
      let D:=transverseDistance k b
      let ρ:=D⁻¹
      let Δ:=fun i=>w i-relationWeight k i
      let c:=cos (π/(relationLength k:ℝ))
      let h:=sin (π/(relationLength k:ℝ))
      let M:=fullM k b
      let β:=fullBeta k b Δ
      let a:=fullA k b
      let a':=halfCircularDistance (fullAlpha k b-β)
      let s':=fullShiftedPhase k b T s
      let E:=M*(tan (π/(relationLength k:ℝ)))^2*fullDeltaEnergy k Δ
      let η:=K*ρ
      |T|≤A*ρ^2∧(∀i,|Δ i|≤B*ρ)∧a'≤2*η/π∧E-β^2≤η∧a^2-2*η≤β^2∧
      E≤a^2+η∧|2*M*h*T/(c*(relationLength k:ℝ))|≤3*η∧
      ∃j:ℤ,|fullAlpha k b-β-(j:ℝ)*π|=a'∧circularDistance (s'-((j:ℝ)+1)*π)≤8*η/π:=by
  obtain ⟨A,B,D1,hA,hB,hD1,hClose⟩:=full_parameters_close k hl hk
  obtain ⟨K2,D2,hK2,hD2,hUpper⟩:=full_actual_branch_upper k hl hk hNon
  let l:ℝ:=relationLength k
  let c:=cos (π/l)
  let h:=sin (π/l)
  let g:=tan (π/l)
  let C:=l*(g*B+π)
  let K1:=fullTaylorConstant m l A B C
  let K:=2/c*(4*(m:ℝ)*l)*(K1+K2)+1
  let D0:=max D1 D2
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hg:0<g:=fullTan_pos k hl
  have hC:0<C:=by unfold C;positivity
  have hK1:0≤K1:=by unfold K1 fullTaylorConstant;positivity
  have hK:0<K:=by unfold K;positivity
  have hD0:1≤D0:=hD1.trans (le_max_left _ _)
  refine ⟨A,B,K,D0,hA,hB,hK,hD0,fun b hd w T s U hT hOpt=>?_⟩
  dsimp only
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  let Δ:Fin m→ℝ:=fun i=>w i-relationWeight k i
  let M:=fullM k b
  let β:=fullBeta k b Δ
  let α:=fullAlpha k b
  let a:=fullA k b
  let s':=fullShiftedPhase k b T s
  let E:=M*g^2*fullDeltaEnergy k Δ
  let η:=K*ρ
  have hD:1≤D:=hD0.trans hd
  have hDp:0<D:=by linarith
  have hρ:0<ρ:=inv_pos.mpr hDp
  have hρ1:ρ≤1:=inv_le_one_of_one_le₀ hD
  obtain ⟨hm,hmU⟩:=fullM_D_bounds k b hl hk hNon
  have hM:0<M:=(sq_pos_of_pos hDp).trans_le hm
  have hη:0≤η:=by unfold η;positivity
  have hw:=hOpt.1
  have hU:=fullTwoRowOptimal_value_upper k b hl w (π+T) s U hOpt
  obtain ⟨hTb,hΔ⟩:=hClose b ((le_max_left _ _).trans hd) w hw T s hT
    (fun x hx hb=>(hOpt.2.1 x hx hb).trans hU)
  have hSum:∑i,Δ i=0:=by simp[Δ,Finset.sum_sub_distrib,hw.2,(relationWeight_probability k (by omega)).2]
  obtain ⟨w',hw',s'',hs''⟩:=hUpper b ((le_max_right _ _).trans hd)
  obtain ⟨x',hx',hb',hU'⟩:=hOpt.2.2 w' hw' π s''
  have hUpper':U≤fullLeading k b+K2*ρ^3:=hU'.trans (hs'' x' hx' hb')
  have hBranch (e:ℝ)(he:e=1∨e= -1):fullBranchValue k b Δ T s' e-K1*ρ^3≤U:=by
    let z:=fullCorrection k b Δ s' e
    obtain ⟨hz,hb,hV⟩:=fullCorrection_exact k b hl hk hM Δ hSum T s' e he
    have hzb(i:Fin m):|z i|≤C*ρ:=by
      rw[←div_eq_mul_inv]
      exact fullCorrection_bound k b hl hk hM hDp hm Δ B hB.le (by intro j;rw[div_eq_mul_inv];exact hΔ j) s' e he i
    obtain ⟨hkz,hbz⟩:=fullBranchPoint_feasible k b hl s T e he z hz hb
    have hL:=hOpt.2.1 _ hkz hbz
    have hTaylor:=fullBranch_taylor k hl hk w Δ z hw (by intro j;unfold Δ;ring) hz e T he A B C ρ hA.le hB.le hC.le hρ.le hρ1 hTb hΔ hzb
    change |cosineWeight w (fullBranchPoint k T e z)-fullBranchQuadratic k Δ T e z|≤K1*ρ^3 at hTaylor
    rw[hV] at hTaylor
    linarith[(abs_le.mp hTaylor).1]
  have hηB:2*M/c*((K1+K2)*ρ^3)≤η:=by
    have HH:2*M/c*((K1+K2)*ρ^3)≤2*(4*(m:ℝ)*l*D^2)/c*((K1+K2)*ρ^3):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ hc.le
      exact mul_le_mul_of_nonneg_left hmU (by norm_num)
    refine HH.trans ?_
    have he:2*(4*(m:ℝ)*l*D^2)/c*((K1+K2)*ρ^3)=
      (2/c*(4*(m:ℝ)*l)*(K1+K2))*ρ:=by unfold ρ;field_simp [hDp.ne'] <;> ring
    rw[he]
    unfold η K
    nlinarith only [hρ.le]
  have hI(e:ℝ)(he:e=1∨e= -1):
      -e*(2*M*h*T/(c*l))+E-(circularDistance (s'-e*(α-β)))^2≤a^2-π^2+η:=by
    have HH:fullBranchValue k b Δ T s' e-fullLeading k b≤(K1+K2)*ρ^3:=by linarith[hBranch e he]
    have hMult:=mul_le_mul_of_nonneg_left HH (show 0≤2*M/c by positivity)
    have hEq:2*M/c*(fullBranchValue k b Δ T s' e-fullLeading k b)=
      -e*(2*M*h*T/(c*l))+E-(circularDistance (s'-e*(α-β)))^2+(π^2-a^2):=by
      unfold fullBranchValue fullLeading
      change 2*M/c*((c-e*h*T/l+c/2*g^2*fullDeltaEnergy k Δ-c/(2*M)*(circularDistance (s'-e*(α-β)))^2)-(c-c/(2*M)*(π^2-a^2)))=_
      unfold E;field_simp [hc.ne',hM.ne',hlp.ne'] <;> ring
    rw[hEq] at hMult
    linarith
  have hI1:=hI 1 (Or.inl rfl)
  have hI2:=hI (-1) (Or.inr rfl)
  simp only[neg_mul,one_mul] at hI1 hI2
  rw[show s'- -(α-β)=s'+(α-β) by ring] at hI2
  have he1:- (2*M*h*T/(c*l))+E-circularDistance (s'-(α-β))^2≤halfCircularDistance α^2-π^2+η:=hI1
  have he2:2*M*h*T/(c*l)+E-circularDistance (s'+(α-β))^2≤halfCircularDistance α^2-π^2+η:=by simpa only[neg_neg] using! hI2
  have hBe:β^2≤E:=fullBeta_cauchy k b hl hk Δ
  obtain ⟨h1,h2,h3,h4,_,_,h5,j,hj,h6⟩:=full_rigidity_numeric α β s' E (2*M*h*T/(c*l)) η hη hBe he1 he2
  exact ⟨hTb,hΔ,h1,h2,h3,h4,h5,j,hj,h6⟩
end
end R533.Actual
