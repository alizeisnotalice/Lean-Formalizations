module

public import R543.ActualHalfInverse
public import R543.ActualNormalizedBox

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology Interval
noncomputable section
set_option maxHeartbeats 7000000

variable {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}

theorem halfTangent_bound (P:HalfMotionData d γ a b t₀ m){t:ℝ}(ht:t∈Icc a b):
    ‖halfTangent P t‖ ≤ 2 :=by
  have h:0< scalarProjection P.θ (P.V t):=P.cpos.trans_le (P.Vnormal t ht)
  unfold halfTangent
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  exact (mul_le_mul_of_nonneg_left (P.Vratio t ht) (inv_nonneg.mpr h.le)).trans_eq (by field_simp [h.ne'])

theorem halfTangent_continuous (P:HalfMotionData d γ a b t₀ m):
    ContinuousOn (halfTangent P) (Icc a b) :=by
  unfold halfTangent
  exact (((scalarProjection_continuous P.θ).comp_continuousOn P.Vcont).inv₀
    (fun x hx=>(P.cpos.trans_le (P.Vnormal x hx)).ne')).smul P.Vcont

theorem halfGraphTangent_continuous (P:HalfMotionData d γ a b t₀ m):
    Continuous (halfGraphTangent P):=(halfTangent_continuous P).comp_continuous (halfInverse_continuous P) (halfInverse_mem P)

theorem halfTangent_lipschitz (P:HalfMotionData d γ a b t₀ m){x y:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b):
    ‖halfTangent P x-halfTangent P y‖ ≤ (3*P.L/P.c)*|x-y| :=by
  let X:=scalarProjection P.θ (P.V x)
  let Y:=scalarProjection P.θ (P.V y)
  have hX:=P.Vnormal x hx
  have hY:=P.Vnormal y hy
  have hXp:0< X:=P.cpos.trans_le hX
  have hYp:0< Y:=P.cpos.trans_le hY
  have hXY:|X-Y| ≤ ‖P.V x-P.V y‖:=by
    unfold X Y scalarProjection
    rw [←inner_sub_right]
    simpa [P.θunit] using abs_real_inner_le_norm P.θ (P.V x-P.V y)
  have hEq:halfTangent P x-halfTangent P y=X⁻¹•(P.V x-P.V y)+(X⁻¹-Y⁻¹)•P.V y :=by
    unfold halfTangent X Y
    simp_rw [smul_sub,sub_smul]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hXp.le),Real.norm_eq_abs]
  have h1:X⁻¹*‖P.V x-P.V y‖ ≤ P.c⁻¹*(P.L*|x-y|):=
    mul_le_mul (inv_anti₀ P.cpos hX) (P.VLip x hx y hy) (norm_nonneg _) (inv_nonneg.mpr P.cpos.le)
  have hRatio:|X⁻¹-Y⁻¹|=|X-Y|/(X*Y) :=by
    rw [show X⁻¹-Y⁻¹=(Y-X)/(X*Y) by field_simp [hXp.ne',hYp.ne'] <;> ring,
      abs_div,abs_of_pos (mul_pos hXp hYp),abs_sub_comm]
  rw [hRatio]
  have h2:(|X-Y|/(X*Y))*‖P.V y‖ ≤ 2*P.c⁻¹*(P.L*|x-y|) :=by
    have hB:=P.Vratio y hy
    change ‖P.V y‖ ≤ 2*Y at hB
    calc
      _ ≤ (|X-Y|/(X*Y))*(2*Y):=mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 2*X⁻¹*|X-Y|:=by field_simp [hXp.ne',hYp.ne'] <;> ring
      _ ≤ 2*P.c⁻¹*(P.L*|x-y|):=by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ P.cpos hX) (by norm_num)) (hXY.trans (P.VLip x hx y hy))
          (abs_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr P.cpos.le))
  calc
    _ ≤ P.c⁻¹*(P.L*|x-y|)+2*P.c⁻¹*(P.L*|x-y|):=add_le_add h1 h2
    _ = _:=by ring

theorem halfWeight_tangent (P:HalfMotionData d γ a b t₀ m){t:ℝ}(ht:t∈Icc a b):
    halfWeight P t•halfTangent P t=|t-t₀|^m•P.V t :=by
  have h:0< scalarProjection P.θ (P.V t):=P.cpos.trans_le (P.Vnormal t ht)
  unfold halfWeight halfTangent
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

def halfChordConstant (P:HalfMotionData d γ a b t₀ m):ℝ:=max 4 ((3*P.L/P.c)*halfInverseConstant P)

theorem halfTangent_holder_on_radius (P:HalfMotionData d γ a b t₀ m){k₀:ℕ}(hk₀:m+1 ≤ k₀)
    {x y r:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b)(hr:0< r)(hDist:|halfProjection P x-halfProjection P y| ≤ r):
    ‖halfTangent P x-halfTangent P y‖ ≤ halfChordConstant P*r^(1/(k₀:ℝ)) :=by
  let C:=halfChordConstant P
  have hC:0 ≤ C:=(by norm_num :0 ≤ (4:ℝ)).trans (le_max_left _ _)
  have hk:0<(k₀:ℝ):=by exact_mod_cast (show 0< k₀ by omega)
  have hm':0<(m+1:ℝ):=by positivity
  have hL:0 ≤ 3*P.L/P.c:=by have:=P.Lpos;have:=P.cpos;positivity
  by_cases hR:r ≤ 1
  · have hpow:1/(k₀:ℝ) ≤ 1/(m+1:ℝ):=by
      apply one_div_le_one_div_of_le hm'
      exact_mod_cast hk₀
    have hInv:=halfProjection_abs_inverse P hx hy
    have hT:=halfTangent_lipschitz P hx hy
    calc
      _ ≤ (3*P.L/P.c)*(halfInverseConstant P*|halfProjection P x-halfProjection P y|^(1/(m+1:ℝ))):=
        hT.trans (mul_le_mul_of_nonneg_left hInv hL)
      _ ≤ ((3*P.L/P.c)*halfInverseConstant P)*r^(1/(m+1:ℝ)):=by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hDist (by positivity)) (mul_nonneg hL (halfInverseConstant_pos P).le)
      _ ≤ C*r^(1/(k₀:ℝ)):=mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hr hR hpow) (Real.rpow_nonneg hr.le _) hC
  · have hNorm:‖halfTangent P x-halfTangent P y‖ ≤ 4:=(norm_sub_le _ _).trans (by linarith [halfTangent_bound P hx,halfTangent_bound P hy])
    exact hNorm.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hC (Real.one_le_rpow (le_of_not_ge hR) (by positivity))))

/-- Actual curve graph chord control at the original exponent; proves
the endpoint-compatible graph estimate directly by integration. -/
theorem halfGraph_chordControl (P:HalfMotionData d γ a b t₀ m){k₀:ℕ}(hk:m+1 ≤ k₀):
    chordControl (halfGraph P) (halfGraphTangent P) (halfLeft P) (halfRight P) (halfChordConstant P) (1/(k₀:ℝ)) :=by
  have hAux (S T Z r:ℝ)(hS:S∈Icc (halfLeft P) (halfRight P))(hT:T∈Icc (halfLeft P) (halfRight P))
      (hZ:Z∈Icc (halfLeft P) (halfRight P))(hST:S ≤ T)(hr:0< r)(hSZ:|S-Z| ≤ r)(hTZ:|T-Z| ≤ r):
      ‖halfGraph P T-halfGraph P S-(T-S)•halfGraphTangent P Z‖ ≤ halfChordConstant P*r^(1/(k₀:ℝ))*(T-S) :=by
    let x:=halfInverse P S
    let y:=halfInverse P T
    let z:=halfInverse P Z
    have hx:=halfInverse_mem P S
    have hy:=halfInverse_mem P T
    have hz:=halfInverse_mem P Z
    have hpx:halfProjection P x=S:= (halfInverse_proj P S).trans (clampReal_eq hS)
    have hpy:halfProjection P y=T:= (halfInverse_proj P T).trans (clampReal_eq hT)
    have hpz:halfProjection P z=Z:= (halfInverse_proj P Z).trans (clampReal_eq hZ)
    have hxy:x ≤ y:=by
      by_contra! hh
      have:=halfProjection_strictMono P hy hx hh
      linarith
    let F (t:ℝ):EVec d:=γ t-halfProjection P t•halfTangent P z
    let F' (t:ℝ):EVec d:=|t-t₀|^m•P.V t-halfWeight P t•halfTangent P z
    have hF:ContinuousOn F (Icc a b):=P.γcont.sub ((halfProjection_continuous P).smul continuousOn_const)
    have hF':ContinuousOn F' (Icc a b):=
      (((continuous_id.sub continuous_const).abs.pow m).continuousOn.smul P.Vcont).sub ((halfWeight_continuous P).smul continuousOn_const)
    have hDer:∀t∈Icc a b,HasDerivWithinAt F (F' t) (Icc a b) t:=by
      intro t ht
      exact (P.γderiv t ht).sub ((halfProjection_hasDeriv P ht).smul_const _)
    have hFTC:=interval_FTC_closed hxy hx hy F F' hF hF' hDer
    have hEq:halfGraph P T-halfGraph P S-(T-S)•halfGraphTangent P Z=F y-F x :=by
      unfold F halfGraph halfGraphTangent
      change γ y-γ x-(T-S)•halfTangent P z=
        (γ y-halfProjection P y•halfTangent P z)-(γ x-halfProjection P x•halfTangent P z)
      rw [hpx,hpy,sub_smul]
      abel
    rw [hEq,hFTC]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    let K:=halfChordConstant P*r^(1/(k₀:ℝ))
    have hK:0 ≤ K:=by unfold K halfChordConstant;positivity
    have hBound:∀t∈Icc x y,‖F' t‖ ≤ K*halfWeight P t:=by
      intro t ht
      have hta:t∈Icc a b:=Icc_subset_Icc hx.1 hy.2 ht
      have h₁:= (halfProjection_strictMono P).monotoneOn hx hta ht.1
      have h₂:= (halfProjection_strictMono P).monotoneOn hta hy ht.2
      rw [hpx] at h₁;rw [hpy] at h₂
      have hDist:|halfProjection P t-halfProjection P z| ≤ r:=by
        rw [hpz]
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hSZ).1],by linarith [(abs_le.mp hTZ).2]⟩
      have hTan:=halfTangent_holder_on_radius P hk hta hz hr hDist
      unfold F'
      rw [←halfWeight_tangent P hta,←smul_sub,norm_smul,Real.norm_of_nonneg (halfWeight_nonneg P hta),mul_comm K]
      exact mul_le_mul_of_nonneg_left hTan (halfWeight_nonneg P hta)
    have hI:IntervalIntegrable (fun t=>‖F' t‖) volume x y:=hF'.norm.mono (by rw [uIcc_of_le hxy];exact Icc_subset_Icc hx.1 hy.2) |>.intervalIntegrable
    have hJ:IntervalIntegrable (fun t=>K*halfWeight P t) volume x y:=((halfWeight_continuous P).const_mul K).mono (by rw [uIcc_of_le hxy];exact Icc_subset_Icc hx.1 hy.2) |>.intervalIntegrable
    refine (intervalIntegral.integral_mono_on hxy hI hJ hBound).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,←halfProjection_FTC P hxy hx hy,hpx,hpy]
  intro S hS T hT Z hZ r hr hSZ hTZ
  rcases le_total T S with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hAux T S Z r hT hS hZ h hr hTZ hSZ
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    have he:halfGraph P S-halfGraph P T-(S-T)•halfGraphTangent P Z=
        -(halfGraph P T-halfGraph P S-(T-S)•halfGraphTangent P Z):=by rw [sub_smul,sub_smul];abel
    rw [he,norm_neg]
    exact hAux S T Z r hS hT hZ h hr hSZ hTZ

end
end R543.Actual
