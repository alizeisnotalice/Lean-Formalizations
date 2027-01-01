module
public import R604.ActualKernelDyadicEnvelope

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def formalLinear {n s:ℕ} (v:Fin s→Ambient n):Ambient s→L[ℝ] Ambient n:=
  ({toFun:=fun t=>∑i:Fin s,t i • v i
    map_add':=by intro x y;simp [add_smul,Finset.sum_add_distrib]
    map_smul':=by intro c x;simp [smul_smul,Finset.smul_sum]}:Ambient s→ₗ[ℝ] Ambient n).toContinuousLinearMap

theorem formalLinear_apply {n s:ℕ} (v:Fin s→Ambient n) (t:Ambient s):
    formalLinear v t=∑i:Fin s,t i • v i:=rfl

theorem formalLinear_adjoint_coord {n s:ℕ} (v:Fin s→Ambient n) (ξ:Ambient n) (i:Fin s):
    (formalLinear v).adjoint ξ i=⟪ξ,v i⟫_ℝ:=by
  have h:= (formalLinear v).adjoint_inner_left (EuclideanSpace.single i (1:ℝ)) ξ
  rw [formalLinear_apply] at h
  simpa [EuclideanSpace.inner_single_right,PiLp.single_apply] using h

theorem groupShiftNorm_packet_integrable {n s:ℕ} (v:Fin s→Ambient n) (f:AmbientPacket n)
    (x:Ambient n) (r:Fin s→ℝ):
    IntegrableOn (groupShiftNorm v f x) (groupRadiusBox r):=by
  have hC:IntegrableOn (fun _:Ambient s=>SchwartzMap.seminorm ℝ 0 0 f) (groupRadiusBox r):=
    integrableOn_const (by rw [groupRadiusBox_volume];exact groupRadiusVolume_finite r)
  apply hC.mono' (groupShiftNorm_measurable v f.continuous.measurable x).aestronglyMeasurable
  filter_upwards [] with t
  change ‖‖f (x-∑i:Fin s,t i • v i)‖‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact SchwartzMap.norm_le_seminorm ℝ f _

theorem kernelCubeIntegral_le {n s:ℕ} (v:Fin s→Ambient n) (f:AmbientPacket n) (x:Ambient n)
    (j:ℕ):
    (∫⁻t in kernelDyadicCube s j,ENNReal.ofReal ‖f (x-formalLinear v t)‖)≤
      groupRadiusVolume (fun _:Fin s=>(2:ℝ)^j)*groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  let r:Fin s→ℝ:=fun _=>(2:ℝ)^j
  have hr:∀i,0<r i:=fun _=>by dsimp [r];positivity
  have hAvg:=groupAverage_eq_radiusAvg v r hr f f.continuous.measurable x
    (groupShiftNorm_packet_integrable v f x r)
  have H:ENNReal.ofReal (groupAverage v r f x)≤groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
    unfold groupMaximal
    exact le_iSup_of_le () (le_iSup_of_le (Finset.mem_singleton_self ()) (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal (groupAverage v r f x)) hr)))
  rw [hAvg] at H
  have H':=mul_le_mul' (a:=groupRadiusVolume r) le_rfl H
  unfold groupRadiusAvg at H'
  rw [mul_comm (groupRadiusVolume r),ENNReal.div_mul_cancel (groupRadiusVolume_pos hr).ne' (groupRadiusVolume_finite r)] at H'
  change (∫⁻ t in groupRadiusBox r,ENNReal.ofReal ‖f (x-formalLinear v t)‖)≤_
  simpa only [r,groupShiftNorm,formalLinear_apply] using H'

/-- Actual formal-coordinate Schwartz convolution is pointwise
majorized by the original independent positive-radius box maximal
function.  Neither full rank nor distinct directions are required. -/
theorem formalKernel_group_majorant {n s:ℕ} (v:Fin s→Ambient n) (f:AmbientPacket n)
    (K:AmbientPacket s) (x:Ambient n):
    ENNReal.ofReal ‖∫t,K t*f (x-formalLinear v t)‖≤
      (2*ENNReal.ofReal (kernelDyadicConstant K*(2:ℝ)^s))*
        groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  let F:=fun t:Ambient s=>f (x-formalLinear v t)
  let G:=fun t:Ambient s=>ENNReal.ofReal ‖F t‖
  let C:=kernelDyadicConstant K
  let M:=groupMaximal ({()}:Finset Unit) (fun _=>v) f x
  have hF:Measurable F:=f.continuous.measurable.comp (by fun_prop)
  have hG:Measurable G:=hF.norm.ennreal_ofReal
  have hI:Integrable (fun t=>‖K t*F t‖) volume:=by
    apply (K.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      (K.continuous.measurable.mul hF).norm.aestronglyMeasurable
    filter_upwards [] with t
    change ‖‖K t*F t‖‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_mul]
    exact (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have H:ENNReal.ofReal ‖∫t,K t*F t‖≤∫⁻t,ENNReal.ofReal ‖K t‖*G t:=by
    apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
    rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _=>norm_nonneg _))]
    apply lintegral_congr
    intro t
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  let A:=fun j:ℕ=>fun t:Ambient s=>(kernelDyadicCube s j).indicator (fun _=>kernelDyadicWeight K j) t*G t
  have hA:∀j,AEMeasurable (A j) volume:=fun j=>((measurable_const.indicator (kernelDyadicCube_measurable s j)).mul hG).aemeasurable
  refine H.trans ?_
  have H1:(∫⁻t,ENNReal.ofReal ‖K t‖*G t)≤∫⁻t,∑'j,A j t:=by
    apply lintegral_mono
    intro t
    have h:=mul_le_mul' (actual_kernel_dyadic_envelope K t) (le_refl (G t))
    rw [←ENNReal.tsum_mul_right] at h
    exact h
  apply H1.trans
  rw [lintegral_tsum hA]
  have H2:∀j,(∫⁻t,A j t)≤ENNReal.ofReal (C*(2:ℝ)^s)*((2:ℝ≥0∞)⁻¹)^j*M:=by
    intro j
    have hEq:A j=(kernelDyadicCube s j).indicator (fun t=>kernelDyadicWeight K j*G t):=by
      funext t
      by_cases ht:t∈kernelDyadicCube s j <;> simp [A,ht]
    rw [hEq,lintegral_indicator (kernelDyadicCube_measurable s j),lintegral_const_mul _ hG]
    calc
      _≤kernelDyadicWeight K j*(groupRadiusVolume (fun _:Fin s=>(2:ℝ)^j)*M):=
        mul_le_mul' le_rfl (kernelCubeIntegral_le v f x j)
      _=_:=by rw [←mul_assoc,kernelDyadic_cube_mass]
  have H3:=ENNReal.tsum_le_tsum H2
  apply H3.trans_eq
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  change ENNReal.ofReal (C*2^s)*2*M=2*ENNReal.ofReal (C*2^s)*M
  ac_rfl

end
end R604
