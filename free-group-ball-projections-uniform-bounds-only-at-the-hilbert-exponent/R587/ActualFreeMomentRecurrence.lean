module
public import R587.ActualFreeMomentCauchy
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeRawMoment (τ:RealTracialState A)(D:A)(a:ℝ):ℝ:=
  ∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t

theorem freeMoment_pos (τ:RealTracialState A){D:A}(hD:0  ≤  D)(hm:τ D=1){a:ℝ}(ha:0 < a):
    0 < freeMoment τ D a:=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  have hX:∀x:spectrum ℝ D,0  ≤  (x:ℝ):=fun x=>spectrum_nonneg_of_nonneg hD x.property
  have hC:Continuous (fun x:spectrum ℝ D=>(x:ℝ)^a):=
    (Real.continuous_rpow_const ha.le).comp continuous_subtypeVal
  have hInt:Integrable (fun x:spectrum ℝ D=>(x:ℝ)^a) μ:=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [freeMoment_spectral τ hD ha.le]
  have hn:0 ≤ ∫ x:spectrum ℝ D,(x:ℝ)^a ∂μ:=integral_nonneg (fun x=>Real.rpow_nonneg (hX x) a)
  apply lt_of_le_of_ne hn
  intro hz
  have hz':∀ᵐ x:spectrum ℝ D ∂μ,(x:ℝ)^a=0:=
    (integral_eq_zero_iff_of_nonneg (fun x=>Real.rpow_nonneg (hX x) a) hInt).mp hz.symm
  have hzero:∀ᵐ x:spectrum ℝ D ∂μ,(x:ℝ)=0:=hz'.mono fun x hx=>by
    by_contra hn
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hX x) (Ne.symm hn)) a).ne' hx
  have hmean:(∫ x:spectrum ℝ D,(x:ℝ) ∂μ)=1:=by
    have H:=tracialSpectral_integral τ D hD.isSelfAdjoint (fun x:ℝ=>x) continuous_id.continuousOn
    rw [cfc_id' ℝ D hD.isSelfAdjoint,hm] at H
    exact H
  rw [integral_congr_ae hzero,integral_zero] at hmean
  norm_num at hmean

theorem freeRawMoment_pos (τ:RealTracialState A){D:A}(hD:0  ≤  D)(hm:τ D=1)
    {a:ℝ}(ha:a∈Ioo 0 1):0 < freeRawMoment τ D a:=by
  have H:freeMoment τ D a=freeMomentConstant a*freeRawMoment τ D a:=(freeMoment_integral τ hD ha).2
  have hp:=freeMoment_pos τ hD hm ha.1
  rw [H] at hp
  exact pos_of_mul_pos_right hp (freeMomentConstant_pos ha).le

theorem free_sandwich_mean (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
    (H:CenteredPairRelations τ P Q){D B:A}(hDP:D∈P)(hBQ:B∈Q)(hD:0  ≤  D)(hB:0≤B)(hBmean:τ B=1):
    τ (freeSqrt D*B*freeSqrt D)=τ D:=by
  rw [freeSqrt_sandwich_trace τ hD]
  have he:B=1+(B-1):=by abel
  rw [he,mul_add,mul_one,τ.map_add]
  have hz:τ (B-1)=0:=by rw [τ.map_sub,hBmean,τ.normalized,sub_self]
  have hBS:IsSelfAdjoint (B-1):=by change star (B-1)=B-1;rw [star_sub,show star B=B from hB.isSelfAdjoint,star_one]
  rw [centeredPair_single τ H D (B-1) hDP (Q.sub_mem hBQ Q.one_mem) hD.isSelfAdjoint hBS hz,add_zero]

/-- The positive moment recursion for the actual sandwich. The
constant is chosen before all algebras, traces, D and free B. -/
theorem freeRawMoment_step {a K:ℝ}(ha:a∈Ioo 0 1)(hK:1  ≤  K):
    ∃ C:ℝ,0 < C ∧
    ∀ (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
      (hP:IsClosed (P:Set A))(H:CenteredPairRelations τ P Q)
      {D B:A}(hDP:D∈P)(hBQ:B∈Q)(hD:0  ≤  D)(hB:0  ≤  B)(hm:τ D=1)(hBm:τ B=1)(hBK:B ≤ K•1),
      let E:=freeSqrt D*B*freeSqrt D
      C*τ ((B-1)^2)*(freeRawMoment τ D a)^(1+1/(1-a)) ≤ 
        freeRawMoment τ D a-freeRawMoment τ E a:=by
  obtain ⟨C₀,hC₀,hCauchy⟩:=freeMoment_square_lower ha
  have hk:0 < K:=by linarith
  let C:=a*C₀/(2*K)
  refine ⟨C,div_pos (mul_pos ha.1 hC₀) (by positivity),?_⟩
  intro τ P Q hP H D B hDP hBQ hD hB hm hBm hBK
  dsimp only
  let E:=freeSqrt D*B*freeSqrt D
  let v:=τ ((B-1)^2)
  have hE:0  ≤  E:=(freeSqrt_sandwich hD hB hBK).1
  have hEm:τ E=1:=(free_sandwich_mean τ H hDP hBQ hD hB hBm).trans hm
  have hV:0  ≤  v:=by
    unfold v
    apply τ.nonneg
    have hstar:star (B-1)=B-1:=by rw [star_sub,show star B=B from hB.isSelfAdjoint,star_one]
    simpa only [hstar,←pow_two] using star_mul_self_nonneg (B-1)
  obtain ⟨hG,hH,hIBP⟩:=freeMoment_ibp τ hD hm ha
  have hDint:IntegrableOn (fun t:ℝ=>t^(a-1)*freeResolventDeficit τ D t) (Ioi 0):=(freeMoment_integral τ hD ha).1
  have hEint:IntegrableOn (fun t:ℝ=>t^(a-1)*freeResolventDeficit τ E t) (Ioi 0):=(freeMoment_integral τ hE ha).1
  have Hsub:∀t∈Ioi (0:ℝ),
     (v/K)*(t^(a-1)*freeResolventDeficit τ D t*(-t*deriv (freeResolventDeficit τ D) t)) ≤ 
       t^(a-1)*freeResolventDeficit τ D t-t^(a-1)*freeResolventDeficit τ E t:=by
    intro t ht
    have HS:=free_resolvent_deficit_step τ hP H hDP hBQ hD hB hBm hK hBK ht
    dsimp only at HS
    have hb:=mul_le_mul_of_nonneg_left HS (Real.rpow_nonneg (le_of_lt ht) (a-1))
    dsimp [v,E]
    nlinarith only [hb]
  have HInt:=setIntegral_mono_on (hH.const_mul (v/K)) (hDint.sub hEint) measurableSet_Ioi Hsub
  have heq:(∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t-t^(a-1)*freeResolventDeficit τ E t)=
      freeRawMoment τ D a-freeRawMoment τ E a:=integral_sub hDint hEint
  change (∫ t in Ioi 0,(v/K)*(t^(a-1)*freeResolventDeficit τ D t*(-t*deriv (freeResolventDeficit τ D) t)))≤
    (∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t-t^(a-1)*freeResolventDeficit τ E t) at HInt
  rw [integral_const_mul,heq,hIBP] at HInt
  have hJ:=hCauchy (freeResolventDeficit τ D)
    (fun t ht=>(freeResolventDeficit_bounds τ hD hm ht).1)
    (fun t ht=>(freeResolventDeficit_bounds τ hD hm ht).2.2)
    hDint hG _ (freeRawMoment_pos τ hD hm ha) rfl
  have hlow:=mul_le_mul_of_nonneg_left hJ (show 0 ≤ (v/K)*(a/2) from mul_nonneg (div_nonneg hV hk.le) (div_nonneg ha.1.le (by norm_num)))
  calc
    _=(v/K)*(a/2)*(C₀*(freeRawMoment τ D a)^(1+1/(1-a))):=by
      dsimp [C,v];ring
    _ ≤ _:=hlow
    _ ≤ _:=by
      change (v/K)*(a/2)*(∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t^2)≤freeRawMoment τ D a-freeRawMoment τ E a
      rw [mul_assoc]
      exact HInt

end R587
