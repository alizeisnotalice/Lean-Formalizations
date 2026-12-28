module
public import R533.ActualFullSupportResidual

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def fullTauGradient {m:ℕ}(k:Fin m→ℤ)(w x:Fin m→ℝ):ℝ:=
  -(∑i,w i*fullSign k i*sin (x i))/(relationLength k:ℝ)
def fullVGradient {m:ℕ}(k b:Fin m→ℤ)(w x:Fin m→ℝ):ℝ:=
  -(∑i,w i*(fullB0 k b i/relationWeight k i)*sin (x i))
def fullBetaGradient {m:ℕ}(k b:Fin m→ℤ)(x:Fin m→ℝ):ℝ:=
  (∑i,fullSign k i*fullB0 k b i*cos (x i))/tan (π/(relationLength k:ℝ))

theorem fullB0_component_le_sqrt {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(i:Fin m):|fullB0 k b i|≤√(fullM k b):=by
  have hR:=fullWeight_pos k hl hk i
  have hr:relationWeight k i≤1:=by
    rw[←(relationWeight_probability k (by omega)).2]
    exact Finset.single_le_sum (f:=relationWeight k) (fun j _=>(fullWeight_pos k hl hk j).le) (mem_univ i)
  have H:(fullB0 k b i)^2/relationWeight k i≤fullM k b:=
    Finset.single_le_sum (f:=fun j=>(fullB0 k b j)^2/relationWeight k j)
      (fun j _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk j).le) (mem_univ i)
  apply (Real.le_sqrt (abs_nonneg _) hM.le).2
  rw[sq_abs]
  calc
    _≤fullM k b*relationWeight k i:=(div_le_iff₀ hR).1 H
    _≤fullM k b*1:=mul_le_mul_of_nonneg_left hr hM.le
    _=_:=mul_one _

/-- Uniform gradient errors at a true near-maximal branch. These are direct
derivatives with respect to the three scaled variables, not derivatives of
a hypothetical smooth choice of maximizer. -/
theorem full_gradient_model {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (w Δ z x:Fin m→ℝ)(hw:probabilityWeights w)(hW:∀i,w i=relationWeight k i+Δ i)
    (hz:relationDot k z=0)(T e:ℝ)(he:e=1∨e= -1)
    (hX:∀i,phaseCongruent (fullBranchPoint k T e z i) (x i))
    (B L Z ρ:ℝ)(hB:0≤B)(hL:0≤L)(hZ:0≤Z)(hρ:0<ρ)
    (hΔ:∀i,|Δ i|≤B*ρ)(hB0:∀i,|fullB0 k b i|≤L/ρ)
    (hZ':∀i,|z i+T/(relationLength k:ℝ)*fullSign k i|≤Z*ρ):
    let l:ℝ:=relationLength k
    let c:=cos (π/l)
    let h:=sin (π/l)
    let g:=tan (π/l)
    let q:=relationDot b z+e*fullBeta k b Δ
    |fullTauGradient k w x+e*h/l|≤Z/l*ρ∧
    |fullVGradient k b w x+c*q|≤(l*L*Z^2+(m:ℝ)*B*l*L*Z)*ρ∧
    |fullBetaGradient k b x+e*c*relationDot b z|≤((m:ℝ)*L*Z^2/g)*ρ:=by
  dsimp only
  let l:ℝ:=relationLength k
  let θ:=π/l
  let c:=cos θ
  let h:=sin θ
  let g:=tan θ
  let d:=fun i=>z i+T/l*fullSign k i
  let σ:=fullSign k
  let a:=fun i=>branchCenter k e i
  let r:=relationWeight k
  let v:=fun i=>fullB0 k b i/r i
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have hc:0<c:=(branch_theta_pos k hl).2.2
  have hc1:c≤1:=Real.cos_le_one _
  have hg:0<g:=fullTan_pos k hl
  have hgc:g*c=h:=by unfold g θ c h;rw[Real.tan_eq_sin_div_cos];exact div_mul_cancel₀ _ hc.ne'
  have hE:e^2=1:=by rcases he with rfl|rfl <;> norm_num
  have heAbs:|e|=1:=by rcases he with rfl|rfl <;> norm_num
  have hCos(i:Fin m):cos (a i)=c:=(branchCenter_cos_sin k e he i (hk i)).1
  have hSin(i:Fin m):sin (a i)=e*σ i*h:=(branchCenter_cos_sin k e he i (hk i)).2
  have hXc(i:Fin m):cos (x i)=cos (a i+d i):=by
    have H:fullBranchPoint k T e z i=a i+d i:=by unfold fullBranchPoint a d l;ring
    exact (phaseCongruent_cos (H ▸ hX i)).symm
  have hXs(i:Fin m):sin (x i)=sin (a i+d i):=by
    have H:fullBranchPoint k T e z i=a i+d i:=by unfold fullBranchPoint a d l;ring
    exact (phaseCongruent_sin (H ▸ hX i)).symm
  have hSA(i:Fin m):|sin (x i)-e*σ i*h|≤Z*ρ:=by
    rw[hXs,←hSin]
    have H:=abs_sin_sub_sin_le (a i+d i) (a i)
    rw[add_sub_cancel_left] at H
    exact H.trans (hZ' i)
  have hS2(i:Fin m):|sin (x i)-e*σ i*h-c*d i|≤Z^2*ρ^2:=by
    rw[hXs,←hSin,←hCos]
    calc
      _≤|d i|^2:=sin_taylor_quadratic_bound _ _
      _≤(Z*ρ)^2:=pow_le_pow_left₀ (abs_nonneg _) (hZ' i) 2
      _=_:=by ring
  have hC2(i:Fin m):|cos (x i)-c+e*σ i*h*d i|≤Z^2*ρ^2:=by
    rw[hXc,←hCos,←hSin]
    have H1:=cos_taylor_lower (a i) (d i)
    have H2:=cos_taylor_upper (a i) (d i)
    have H:|cos (a i+d i)-cos (a i)+sin (a i)*d i|≤(d i)^2/2:=
      abs_le.mpr ⟨by linarith,by linarith⟩
    have hSq:(d i)^2≤(Z*ρ)^2:=by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hZ' i) 2
    nlinarith only [H,hSq,sq_nonneg (d i)]
  have hV(i:Fin m):|v i|≤l*L/ρ:=by
    have hR:=fullWeight_pos k hl hk i
    have hRinv:(r i)⁻¹≤l:=(inv_le_comm₀ hR hlp).2 (fullWeight_lower k hl hk i)
    unfold v
    rw[abs_div,abs_of_pos hR,div_eq_mul_inv]
    calc
      _≤(L/ρ)*l:=mul_le_mul (hB0 i) hRinv (inv_nonneg.mpr hR.le) (by positivity)
      _=_:=by ring
  have hSD:∑i,fullB0 k b i*d i=relationDot b z:=by
    unfold d
    simp_rw[mul_add,Finset.sum_add_distrib,show ∀i,fullB0 k b i*(T/l*fullSign k i)=T/l*(fullB0 k b i*fullSign k i) by intro;ring,←Finset.mul_sum,fullB0_sign_zero k b hl,mul_zero,add_zero]
    exact fullB0_eval k b z hz
  have hWV:∑i,w i*v i*(e*σ i*h)=e*c*fullBeta k b Δ:=by
    have H(i:Fin m):w i*v i*(e*σ i*h)=
      e*h*(fullB0 k b i*σ i)+e*h*(fullB0 k b i*(σ i*Δ i/r i)):=by
      rw[hW i];unfold v
      change (r i+Δ i)*(fullB0 k b i/r i)*(e*σ i*h)=_
      field_simp [show r i≠0 from ne_of_gt (fullWeight_pos k hl hk i)] <;> ring
    have hSσ:∑i,fullB0 k b i*σ i=0:=fullB0_sign_zero k b hl
    simp_rw[H,Finset.sum_add_distrib,←Finset.mul_sum,hSσ,mul_zero,zero_add]
    unfold fullBeta
    change e*h*(∑i,fullB0 k b i*(σ i*Δ i/r i))=e*c*(g*(∑i,fullB0 k b i*(σ i*Δ i/r i)))
    rw[show e*c*(g*(∑i,fullB0 k b i*(σ i*Δ i/r i)))=e*(g*c)*(∑i,fullB0 k b i*(σ i*Δ i/r i)) by ring,hgc]
  have hRV:∑i,r i*v i*(c*d i)=c*relationDot b z:=by
    rw[←hSD,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold v
    field_simp [show r i≠0 from ne_of_gt (fullWeight_pos k hl hk i)] <;> ring
  constructor
  · have heq:fullTauGradient k w x+e*h/l= -(∑i,w i*σ i*(sin (x i)-e*σ i*h))/l:=by
      unfold fullTauGradient
      change -(∑i,w i*σ i*sin (x i))/l+e*h/l=_
      simp_rw[mul_sub,Finset.sum_sub_distrib,show ∀i,w i*σ i*(e*σ i*h)=w i*(e*h)*(σ i)^2 by intro;ring,show ∀i,(σ i)^2=1 from fullSign_sq k hk,mul_one,←Finset.sum_mul,hw.2,one_mul]
      ring
    rw[heq,abs_div,abs_neg,abs_of_pos hlp]
    have H:|∑i,w i*σ i*(sin (x i)-e*σ i*h)|≤Z*ρ:=by
      calc
        _≤∑i,|w i*σ i*(sin (x i)-e*σ i*h)|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑i,w i*(Z*ρ):=by
          apply Finset.sum_le_sum
          intro i _
          rw[abs_mul,abs_mul,abs_of_nonneg (hw.1 i),fullSign_abs k hk i,mul_one]
          exact mul_le_mul_of_nonneg_left (hSA i) (hw.1 i)
        _=_:=by rw[←Finset.sum_mul,hw.2,one_mul]
    calc _≤Z*ρ/l:=div_le_div_of_nonneg_right H hlp.le
         _=_:=by ring
  constructor
  · let S:=∑i,w i*v i*(sin (x i)-e*σ i*h-c*d i)
    let U:=∑i,Δ i*v i*(c*d i)
    have hEq:fullVGradient k b w x+c*(relationDot b z+e*fullBeta k b Δ)= -S-U:=by
      unfold fullVGradient S U
      simp_rw[mul_sub,Finset.sum_sub_distrib]
      rw[hWV]
      have H:∑i,w i*v i*(c*d i)=(∑i,r i*v i*(c*d i))+(∑i,Δ i*v i*(c*d i)):=by
        rw[←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw[hW i];ring
      rw[H,hRV]
      ring
    have hS:|S|≤l*L*Z^2*ρ:=by
      unfold S
      calc
        _≤∑i,|w i*v i*(sin (x i)-e*σ i*h-c*d i)|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑i,w i*((l*L/ρ)*(Z^2*ρ^2)):=by
          apply Finset.sum_le_sum
          intro i _
          rw[abs_mul,abs_mul,abs_of_nonneg (hw.1 i),mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hV i) (hS2 i) (abs_nonneg _) (by positivity)) (hw.1 i)
        _=_:=by rw[←Finset.sum_mul,hw.2,one_mul];field_simp [hρ.ne'] <;> ring
    have hU:|U|≤(m:ℝ)*B*l*L*Z*ρ:=by
      unfold U
      calc
        _≤∑i,|Δ i*v i*(c*d i)|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑i,B*ρ*(l*L/ρ)*(Z*ρ):=by
          apply Finset.sum_le_sum
          intro i _
          rw[abs_mul,abs_mul,abs_mul,abs_of_pos hc]
          have HH:c*|d i|≤Z*ρ:=by
            calc _≤1*(Z*ρ):=mul_le_mul hc1 (hZ' i) (abs_nonneg _) (by norm_num)
                 _=_:=one_mul _
          exact mul_le_mul (mul_le_mul (hΔ i) (hV i) (abs_nonneg _) (by positivity)) HH (mul_nonneg hc.le (abs_nonneg _)) (by positivity)
        _=_:=by simp;field_simp [hρ.ne'] <;> ring
    rw[hEq]
    calc
      _≤|S|+|U|:=by simpa only[abs_neg] using (abs_sub (-S) U)
      _≤_:=add_le_add hS hU |>.trans_eq (by ring)
  · have hEq:fullBetaGradient k b x+e*c*relationDot b z=
      (∑i,σ i*fullB0 k b i*(cos (x i)-c+e*σ i*h*d i))/g:=by
      unfold fullBetaGradient
      change (∑i,σ i*fullB0 k b i*cos (x i))/g+e*c*relationDot b z=_
      simp_rw[mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      have H1:∑i,σ i*fullB0 k b i*c=c*(∑i,fullB0 k b i*σ i):=by
        rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
      have H2:∑i,σ i*fullB0 k b i*(e*σ i*h*d i)=e*h*(∑i,fullB0 k b i*d i):=by
        rw[Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw[show σ i*fullB0 k b i*(e*σ i*h*d i)= e*h*(fullB0 k b i*d i)*(σ i)^2 by ring,fullSign_sq k hk i,mul_one]
      rw[H1,H2,fullB0_sign_zero k b hl,mul_zero,sub_zero,hSD,←hgc]
      field_simp [hg.ne'] <;> ring
    rw[hEq,abs_div,abs_of_pos hg]
    have H:|∑i,σ i*fullB0 k b i*(cos (x i)-c+e*σ i*h*d i)|≤(m:ℝ)*L*Z^2*ρ:=by
      calc
        _≤∑i,|σ i*fullB0 k b i*(cos (x i)-c+e*σ i*h*d i)|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑i,(L/ρ)*(Z^2*ρ^2):=by
          apply Finset.sum_le_sum
          intro i _
          rw[abs_mul,abs_mul,fullSign_abs k hk i,one_mul]
          exact mul_le_mul (hB0 i) (hC2 i) (abs_nonneg _) (by positivity)
        _=_:=by simp;field_simp [hρ.ne'] <;> ring
    calc _≤(m:ℝ)*L*Z^2*ρ/g:=div_le_div_of_nonneg_right H hg.le
         _=_:=by ring
end
end R533.Actual
