module
public import R533.ActualFullSupportRigidityBounds

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem full_phase_shift_value_bound {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)
    (w x:Fin m→ℝ)(hw:probabilityWeights w)(T:ℝ):
    |cosineWeight w (fun i=>x i-T/(relationLength k:ℝ)*fullSign k i)-cosineWeight w x|≤|T|/(relationLength k:ℝ):=by
  let l:ℝ:=relationLength k
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  unfold cosineWeight
  rw[←Finset.sum_sub_distrib]
  calc
    _≤∑i,|w i*cos (x i-T/l*fullSign k i)-w i*cos (x i)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,w i*(|T|/l):=by
      apply Finset.sum_le_sum
      intro i _
      rw[←mul_sub,abs_mul,abs_of_nonneg (hw.1 i)]
      apply mul_le_mul_of_nonneg_left _ (hw.1 i)
      calc
        _≤|x i-T/l*fullSign k i-x i|:=abs_cos_sub_cos_le _ _
        _=|T|/l*|fullSign k i|:=by rw[show x i-T/l*fullSign k i-x i= -(T/l*fullSign k i) by ring,abs_neg,abs_mul,abs_div,abs_of_pos hlp]
        _≤_:=mul_le_of_le_one_right (by positivity) (angleSign_abs_le _)
    _=_:=by rw[←Finset.sum_mul,hw.2,one_mul]

theorem full_active_point_local {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (A B:ℝ)(hA:0≤A)(hB:0≤B):
    ∃C D0:ℝ,0<C∧1≤D0∧∀b:Fin m→ℤ,D0≤transverseDistance k b→
      ∀(w:Fin m→ℝ),probabilityWeights w→∀(T s:ℝ),|T|≤A*(transverseDistance k b)⁻¹^2→
      (∀i,|w i-relationWeight k i|≤B*(transverseDistance k b)⁻¹)→
      ∀x:Fin m→ℝ,phaseCongruent (relationDot k x) (π+T)→phaseCongruent (relationDot b x) s→
      cos (π/(relationLength k:ℝ))-π^2/2*(transverseDistance k b)⁻¹^2≤cosineWeight w x→
      ∃e:ℝ,∃z:Fin m→ℝ,(e=1∨e= -1)∧relationDot k z=0∧
        phaseCongruent (relationDot b z) (fullShiftedPhase k b T s-e*fullAlpha k b)∧
        (∀i,phaseCongruent (fullBranchPoint k T e z i) (x i))∧
        ∀i,|z i|≤C*(transverseDistance k b)⁻¹:=by
  let l:ℝ:=relationLength k
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  let C0:=π^2/2+A/l
  obtain ⟨C,hC,hLoc⟩:=full_localization_quantitative k hl hk B C0 hB (by unfold C0;positivity)
  let D0:=1+C*l/π
  have hD0:1≤D0:=by unfold D0;linarith[show 0≤C*l/π by positivity]
  refine ⟨C,D0,hC,hD0,fun b hd w hw T s hT hΔ x hx hb hNear=>?_⟩
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  have hD:0<D:=by have H:=hD0.trans hd;linarith
  have hρ:0<ρ:=inv_pos.mpr hD
  let y0:Fin m→ℝ:=fun i=>x i-T/l*fullSign k i
  let y:Fin m→ℝ:=fun i=>wrappedAngle (y0 i)
  have hy:y∈phaseCube m:=fun i _=>wrappedAngle_mem _
  have hY0:phaseCongruent (relationDot k y0) π:=by
    obtain ⟨j,hj⟩:=hx
    have he:relationDot k y0=relationDot k x-T:=by
      unfold y0 relationDot
      simp_rw[mul_sub,Finset.sum_sub_distrib,show ∀i,(k i:ℝ)*(T/l*fullSign k i)=T/l*((k i:ℝ)*fullSign k i) by intro;ring,←Finset.mul_sum]
      change relationDot k x-T/l*relationDot k (fullSign k)=_
      rw[fullSign_relation,div_mul_cancel₀ _ hlp.ne'];rfl
    exact ⟨j,by rw[he,hj];ring⟩
  have hY:=phaseCongruent_trans (relationDot_wrapped k y0) hY0
  have hB0:phaseCongruent (relationDot b y0) (fullShiftedPhase k b T s):=by
    obtain ⟨j,hj⟩:=hb
    have he:relationDot b y0=relationDot b x-T/l*relationDot b (fullSign k):=by
      unfold y0 relationDot
      simp_rw[mul_sub,Finset.sum_sub_distrib,show ∀i,(b i:ℝ)*(T/l*fullSign k i)=T/l*((b i:ℝ)*fullSign k i) by intro;ring,←Finset.mul_sum]
    exact ⟨j,by rw[he,hj];unfold fullShiftedPhase l;ring⟩
  have hBY:=phaseCongruent_trans (relationDot_wrapped b y0) hB0
  have hVal:cos (π/l)-C0*ρ^2≤cosineWeight w y:=by
    rw[cosineWeight_wrapped]
    have hShift:=full_phase_shift_value_bound k hl w x hw T
    change |cosineWeight w y0-cosineWeight w x|≤|T|/l at hShift
    have H:|T|/l≤A/l*ρ^2:=by calc
          _≤A*ρ^2/l:=div_le_div_of_nonneg_right hT hlp.le
          _=_:=by ring
    unfold C0
    change cos (π/l)-π^2/2*ρ^2≤cosineWeight w x at hNear
    linarith [(abs_le.mp hShift).1]
  obtain ⟨e,he,heC⟩:=hLoc ρ hρ w hw hΔ y hy hY hVal
  let z:=branchDeviation k e y
  have hS:C*ρ≤π/l:=by
    have H:C*l/π≤D:=by unfold D0 at hd;linarith
    unfold ρ
    rw[←div_eq_mul_inv,div_le_div_iff₀ hD hlp]
    simpa only[mul_comm D π] using (div_le_iff₀ Real.pi_pos).1 H
  have hz:=relationDot_branchDeviation_zero k hl e he y hY (heC.trans hS)
  have hRep:∀i,fullBranchPoint k T e z i=y i+T/l*fullSign k i:=by
    intro i;unfold fullBranchPoint z branchDeviation;simp[hk i,l]
  have hP:∀i,phaseCongruent (fullBranchPoint k T e z i) (x i):=by
    intro i
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (y0 i),?_⟩
    rw[hRep]
    unfold y
    rw[wrappedAngle_eq]
    unfold y0
    push_cast;ring
  have hBz:phaseCongruent (relationDot b z) (fullShiftedPhase k b T s-e*fullAlpha k b):=by
    have heq:relationDot b y=e*fullAlpha k b+relationDot b z:=by
      have he':fullBranchPoint k 0 e z=y:=by
        funext i;simp[fullBranchPoint,z,branchDeviation,hk i]
      rw[←he',fullBranchPoint_relation];ring
    obtain ⟨j,hj⟩:=hBY
    exact ⟨j,by linarith⟩
  exact ⟨e,z,he,hz,hBz,hP,fun i=>(branchDeviation_abs_bound k e y i).trans heC⟩

end
end R533.Actual
