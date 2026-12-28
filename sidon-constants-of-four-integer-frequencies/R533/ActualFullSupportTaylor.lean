module
public import R533.ActualFullSupportCorrection

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem sin_taylor_quadratic_bound (a t:ℝ):
    |sin (a+t)-sin a-cos a*t|≤|t|^2:=by
  let f:ℝ→ℝ:=fun s=>sin (a+s)-sin a-cos a*s
  have hD(s:ℝ):HasDerivAt f (cos (a+s)-cos a) s:=by
    unfold f
    convert (((Real.hasDerivAt_sin (a+s)).comp s ((hasDerivAt_id s).const_add a)).sub_const (sin a)).sub
      ((hasDerivAt_id s).const_mul (cos a)) using 1 <;> first | rfl | simp
  let I:=Icc (-|t|) |t|
  have hB(s:ℝ)(hs:s∈I):‖deriv f s‖≤|t|:=by
    rw[(hD s).deriv,Real.norm_eq_abs]
    exact (by simpa only[add_sub_cancel_left] using Real.abs_cos_sub_cos_le (a+s) a : |cos (a+s)-cos a|≤|s|).trans
      (abs_le.mpr hs)
  have H:‖f t-f 0‖≤|t| *‖t-0‖:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _=>(hD s).differentiableAt) hB (convex_Icc _ _) (by unfold I;constructor <;> linarith[abs_nonneg t])
    (by unfold I;exact abs_le.mp (le_rfl:|t|≤|t|))
  simpa[f,Real.norm_eq_abs,pow_two] using H

theorem cos_taylor_cubic_bound (a t:ℝ):
    |cos (a+t)-cos a+sin a*t+cos a*t^2/2|≤|t|^3:=by
  let f:ℝ→ℝ:=fun s=>cos (a+s)-cos a+sin a*s+cos a*s^2/2
  have hD(s:ℝ):HasDerivAt f (-sin (a+s)+sin a+cos a*s) s:=by
    unfold f
    convert (((((Real.hasDerivAt_cos (a+s)).comp s ((hasDerivAt_id s).const_add a)).sub_const (cos a)).add
      ((hasDerivAt_id s).const_mul (sin a))).add ((((hasDerivAt_id s).pow 2).const_mul (cos a)).div_const 2)) using 1
    · funext x;simp[Function.comp_def,Pi.add_apply,Pi.pow_apply,Pi.sub_apply] <;> ring
    · simp <;> ring
  let I:=Icc (-|t|) |t|
  have hB(s:ℝ)(hs:s∈I):‖deriv f s‖≤|t|^2:=by
    rw[(hD s).deriv,Real.norm_eq_abs,show -sin (a+s)+sin a+cos a*s= -(sin (a+s)-sin a-cos a*s) by ring,abs_neg]
    exact (sin_taylor_quadratic_bound a s).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) 2)
  have H:‖f t-f 0‖≤|t|^2*‖t-0‖:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _=>(hD s).differentiableAt) hB (convex_Icc _ _) (by unfold I;constructor <;> linarith[abs_nonneg t])
    (by unfold I;exact abs_le.mp (le_rfl:|t|≤|t|))
  simpa[f,Real.norm_eq_abs,pow_succ] using H

/-- Genuine weighted second-order Taylor estimate at the two rank-one
branches, including the entire cubic error from the actual cosines. -/
theorem fullBranch_taylor_unshifted {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (w Δ z:Fin m→ℝ)(hw:probabilityWeights w)(hEq:∀i,w i=relationWeight k i+Δ i)
    (hK:relationDot k z=0)(e:ℝ)(he:e=1∨e= -1)
    (B C ρ:ℝ)(hB:0≤B)(hC:0≤C)(hρ:0≤ρ)
    (hΔ:∀i,|Δ i|≤B*ρ)(hz:∀i,|z i|≤C*ρ):
    |cosineWeight w (fun i=>branchCenter k e i+z i)-fullBranchQuadratic k Δ 0 e z|≤
      (C^3+(m:ℝ)*B*C^2/2)*ρ^3:=by
  let θ:=π/(relationLength k:ℝ)
  let c:=cos θ
  let h:=sin θ
  let f(i:Fin m):ℝ:=cos (branchCenter k e i+z i)-c+e*h*fullSign k i*z i+c*(z i)^2/2
  have hF(i:Fin m):|f i|≤|z i|^3:=by
    have H:=cos_taylor_cubic_bound (branchCenter k e i) (z i)
    rw[(branchCenter_cos_sin k e he i (hk i)).1,(branchCenter_cos_sin k e he i (hk i)).2] at H
    have heq:f i=cos (branchCenter k e i+z i)-c+(e*fullSign k i*h)*z i+c*z i^2/2:=by unfold f;ring
    rw[heq]
    exact H
  have hE:|∑i,w i*f i|≤C^3*ρ^3:=by
    calc
      _≤∑i,|w i*f i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i,w i*(C*ρ)^3:=by
        apply Finset.sum_le_sum
        intro i _
        rw[abs_mul,abs_of_nonneg (hw.1 i)]
        exact mul_le_mul_of_nonneg_left ((hF i).trans (pow_le_pow_left₀ (abs_nonneg _) (hz i) 3)) (hw.1 i)
      _=_:=by rw[←Finset.sum_mul,hw.2,one_mul,mul_pow]
  have hErr:|∑i,Δ i*z i^2|≤(m:ℝ)*B*C^2*ρ^3:=by
    calc
      _≤∑i,|Δ i*z i^2|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_i:Fin m,(B*ρ)*(C*ρ)^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw[abs_mul,abs_of_nonneg (sq_nonneg (z i))]
        exact mul_le_mul (hΔ i) (by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2)
          (sq_nonneg _) (by positivity)
      _=_:=by simp;ring
  have hLin:∑i,relationWeight k i*fullSign k i*z i=0:=by
    have H(i:Fin m):relationWeight k i*fullSign k i*z i=(relationLength k:ℝ)⁻¹*((k i:ℝ)*z i):=by
      rw[fullK_eq_weight_sign k hl i]
      have hL:(relationLength k:ℝ)≠0:=by exact_mod_cast (show relationLength k≠0 by omega)
      field_simp <;> ring
    simp_rw[H,←Finset.mul_sum]
    change (relationLength k:ℝ)⁻¹*relationDot k z=0
    rw[hK,mul_zero]
  have H:cosineWeight w (fun i=>branchCenter k e i+z i)-fullBranchQuadratic k Δ 0 e z=
      (∑i,w i*f i)-c/2*(∑i,Δ i*z i^2):=by
    unfold cosineWeight fullBranchQuadratic f
    rw[show e*sin (π/(relationLength k:ℝ))*0/(relationLength k:ℝ)=0 by ring,sub_zero]
    simp_rw[mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have hConst:∑i,w i*c=c:=by rw[←Finset.sum_mul,hw.2,one_mul]
    have hLin':∑i,w i*(e*h*fullSign k i*z i)=e*h*(∑i,fullSign k i*Δ i*z i):=by
      rw[Finset.mul_sum]
      calc
        _=∑i,((e*h)*(relationWeight k i*fullSign k i*z i)+(e*h)*(fullSign k i*Δ i*z i)):=by
          apply Finset.sum_congr rfl
          intro i _
          rw[hEq i]
          ring
        _=_:=by rw[Finset.sum_add_distrib,←Finset.mul_sum,hLin,mul_zero,zero_add]
      -- coefficient ordering is dealt with by ring
    have hQ(i:Fin m):w i*(c*(z i)^2/2)=c/2*(relationWeight k i*z i^2+Δ i*z i^2):=by rw[hEq i];ring
    simp_rw[hQ,←Finset.mul_sum,Finset.sum_add_distrib] 
    rw[hConst]
    rw[hLin']
    change _=_
    ring
  rw[H]
  calc
    _≤|∑i,w i*f i|+|c/2*(∑i,Δ i*z i^2)|:=abs_sub _ _
    _≤C^3*ρ^3+(1/2)*((m:ℝ)*B*C^2*ρ^3):=by
      apply add_le_add hE
      rw[abs_mul,abs_div,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      exact mul_le_mul (div_le_div_of_nonneg_right (abs_cos_le_one θ) (by norm_num)) hErr (abs_nonneg _) (by norm_num)
    _=_:=by ring

end
end R533.Actual
