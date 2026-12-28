module
public import R533.ActualFullSupportTaylor

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def fullBranchPoint {m:ℕ}(k:Fin m→ℤ)(T e:ℝ)(z:Fin m→ℝ):Fin m→ℝ:=
  fun i=>branchCenter k e i+z i+(T/(relationLength k:ℝ))*fullSign k i

theorem fullBranch_shift_error {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (w z:Fin m→ℝ)(hw:probabilityWeights w)(T e C ρ:ℝ)(he:e=1∨e= -1)
    (hC:0≤C)(hρ:0≤ρ)(hz:∀i,|z i|≤C*ρ):
    |cosineWeight w (fullBranchPoint k T e z)-cosineWeight w (fun i=>branchCenter k e i+z i)+
      e*sin (π/(relationLength k:ℝ))*T/(relationLength k:ℝ)|≤
      |T/(relationLength k:ℝ)| *C*ρ+(T/(relationLength k:ℝ))^2/2:=by
  let l:ℝ:=relationLength k
  let h:=sin (π/l)
  let A:=T/l
  let x:Fin m→ℝ:=fun i=>branchCenter k e i+z i
  let f:Fin m→ℝ:=fun i=>cos (x i+A*fullSign k i)-cos (x i)+A*fullSign k i*sin (x i)
  have hF(i:Fin m):|f i|≤A^2/2:=by
    have hUp:=cos_taylor_upper (x i) (A*fullSign k i)
    have hLo:=cos_taylor_lower (x i) (A*fullSign k i)
    rw[mul_pow,fullSign_sq k hk i,mul_one] at hUp hLo
    unfold f
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hSum:|∑i,w i*f i|≤A^2/2:=by
    calc
      _≤∑i,|w i*f i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i,w i*(A^2/2):=by
        apply Finset.sum_le_sum
        intro i _
        rw[abs_mul,abs_of_nonneg (hw.1 i)]
        exact mul_le_mul_of_nonneg_left (hF i) (hw.1 i)
      _=_:=by rw[←Finset.sum_mul,hw.2,one_mul]
  have hSin(i:Fin m):|fullSign k i*sin (x i)-e*h|≤C*ρ:=by
    have hCenter:fullSign k i*sin (branchCenter k e i)=e*h:=by
      rw[(branchCenter_cos_sin k e he i (hk i)).2]
      change fullSign k i*(e*fullSign k i*h)=e*h
      rw[show fullSign k i*(e*fullSign k i*h)=e*h*(fullSign k i)^2 by ring,fullSign_sq k hk i,mul_one]
    rw[←hCenter,←mul_sub,abs_mul,fullSign_abs k hk i,one_mul]
    have H:=abs_sin_sub_sin_le (x i) (branchCenter k e i)
    unfold x at H
    rw[add_sub_cancel_left] at H
    exact H.trans (hz i)
  have hDer:|(∑i,w i*(fullSign k i*sin (x i)))-e*h|≤C*ρ:=by
    have heq:(∑i,w i*(fullSign k i*sin (x i)))-e*h=∑i,w i*(fullSign k i*sin (x i)-e*h):=by
      simp_rw[mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hw.2,one_mul]
    rw[heq]
    calc
      _≤∑i,|w i*(fullSign k i*sin (x i)-e*h)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i,w i*(C*ρ):=by
        apply Finset.sum_le_sum
        intro i _
        rw[abs_mul,abs_of_nonneg (hw.1 i)]
        exact mul_le_mul_of_nonneg_left (hSin i) (hw.1 i)
      _=_:=by rw[←Finset.sum_mul,hw.2,one_mul]
  have heq:cosineWeight w (fullBranchPoint k T e z)-cosineWeight w (fun i=>branchCenter k e i+z i)+
      e*sin (π/(relationLength k:ℝ))*T/(relationLength k:ℝ)=
      (∑i,w i*f i)-A*((∑i,w i*(fullSign k i*sin (x i)))-e*h):=by
    unfold cosineWeight fullBranchPoint f
    change (∑i,w i*cos (x i+A*fullSign k i))-(∑i,w i*cos (x i))+e*h*T/l=_
    simp_rw[mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have H:∑i,w i*(A*fullSign k i*sin (x i))=A*(∑i,w i*(fullSign k i*sin (x i))):=by
      rw[Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by ring
    rw[H]
    unfold A
    ring
  rw[heq]
  calc
    _≤|∑i,w i*f i|+|A*((∑i,w i*(fullSign k i*sin (x i)))-e*h)|:=abs_sub _ _
    _≤A^2/2+|A| *(C*ρ):=by rw[abs_mul];exact add_le_add hSum (mul_le_mul_of_nonneg_left hDer (abs_nonneg _))
    _=_:=by unfold A l;ring

def fullTaylorConstant (m:ℕ)(l A B C:ℝ):ℝ:=C^3+(m:ℝ)*B*C^2/2+A/l*C+(A/l)^2/2

theorem fullBranch_taylor {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (w Δ z:Fin m→ℝ)(hw:probabilityWeights w)(hEq:∀i,w i=relationWeight k i+Δ i)
    (hK:relationDot k z=0)(e T:ℝ)(he:e=1∨e= -1)
    (A B C ρ:ℝ)(hA:0≤A)(hB:0≤B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ≤1)
    (hT:|T|≤A*ρ^2)(hΔ:∀i,|Δ i|≤B*ρ)(hz:∀i,|z i|≤C*ρ):
    |cosineWeight w (fullBranchPoint k T e z)-fullBranchQuadratic k Δ T e z|≤
      fullTaylorConstant m (relationLength k:ℝ) A B C*ρ^3:=by
  let l:ℝ:=relationLength k
  have hlp:0<l:=by unfold l;exact_mod_cast (show 0<relationLength k by omega)
  have H:=fullBranch_taylor_unshifted k hl hk w Δ z hw hEq hK e he B C ρ hB hC hρ hΔ hz
  have S:=fullBranch_shift_error k hl hk w z hw T e C ρ he hC hρ hz
  have hShift:|T/l|≤(A/l)*ρ^2:=by
    rw[abs_div,abs_of_pos hlp]
    calc _≤A*ρ^2/l:=div_le_div_of_nonneg_right hT hlp.le
         _=_:=by ring
  have hρpow:ρ^4≤ρ^3:=by nlinarith[mul_nonneg (pow_nonneg hρ 3) (sub_nonneg.mpr hρ1)]
  have hShift2:(T/l)^2/2≤(A/l)^2/2*ρ^3:=by
    calc
      _≤(((A/l)*ρ^2)^2)/2:=by rw[←sq_abs];exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hShift 2) (by norm_num)
      _=(A/l)^2/2*ρ^4:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hρpow (by positivity)
  have hShift1:|T/l| *C*ρ≤(A/l*C)*ρ^3:=by
    calc
      _≤((A/l)*ρ^2)*C*ρ:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hShift hC) hρ
      _=_:=by ring
  have heq:cosineWeight w (fullBranchPoint k T e z)-fullBranchQuadratic k Δ T e z=
    (cosineWeight w (fun i=>branchCenter k e i+z i)-fullBranchQuadratic k Δ 0 e z)+
    (cosineWeight w (fullBranchPoint k T e z)-cosineWeight w (fun i=>branchCenter k e i+z i)+e*sin (π/l)*T/l):=by
    unfold fullBranchQuadratic l
    ring
  rw[heq]
  calc
    _≤_:=abs_add_le _ _
    _≤(C^3+(m:ℝ)*B*C^2/2)*ρ^3+((A/l*C)*ρ^3+(A/l)^2/2*ρ^3):=
      add_le_add H (S.trans (add_le_add hShift1 hShift2))
    _=_:=by unfold fullTaylorConstant l;ring

end
end R533.Actual
