module
public import R604.ActualGroupL2Density

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

theorem kernelCubeIntegral_l2_bound {n s:ℕ} (v:Fin s→Ambient n) (f:Ambient n→ℂ) (hf:Measurable f) (x:Ambient n)
    (hI:∀r:Fin s→ℝ,(∀i,0<r i)→IntegrableOn (groupShiftNorm v f x) (groupRadiusBox r)) (j:ℕ):
    (∫⁻t in kernelDyadicCube s j,ENNReal.ofReal ‖f (x-formalLinear v t)‖)≤
      groupRadiusVolume (fun _:Fin s=>(2:ℝ)^j)*groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  let r:Fin s→ℝ:=fun _=>(2:ℝ)^j
  have hr:∀i,0<r i:=fun _=>by dsimp [r];positivity
  have hAvg:=groupAverage_eq_radiusAvg v r hr f hf x (hI r hr)
  have H:ENNReal.ofReal (groupAverage v r f x)≤groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
    unfold groupMaximal
    exact le_iSup_of_le () (le_iSup_of_le (Finset.mem_singleton_self ()) (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal (groupAverage v r f x)) hr)))
  rw [hAvg] at H
  have H':=mul_le_mul' (a:=groupRadiusVolume r) le_rfl H
  unfold groupRadiusAvg at H'
  rw [mul_comm (groupRadiusVolume r),ENNReal.div_mul_cancel (groupRadiusVolume_pos hr).ne' (groupRadiusVolume_finite r)] at H'
  change (∫⁻ t in groupRadiusBox r,ENNReal.ofReal ‖f (x-formalLinear v t)‖)≤_
  simpa only [r,groupShiftNorm,formalLinear_apply] using H'

theorem formalKernel_lintegral_bound {n s:ℕ} (v:Fin s→Ambient n) (f:Ambient n→ℂ) (hf:Measurable f)
    (K:AmbientPacket s) (x:Ambient n)
    (hI:∀r:Fin s→ℝ,(∀i,0<r i)→IntegrableOn (groupShiftNorm v f x) (groupRadiusBox r)):
    (∫⁻t,ENNReal.ofReal ‖K t‖*ENNReal.ofReal ‖f (x-formalLinear v t)‖)≤
      (2*ENNReal.ofReal (kernelDyadicConstant K*(2:ℝ)^s))*
        groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  let F:=fun t:Ambient s=>f (x-formalLinear v t)
  let G:=fun t:Ambient s=>ENNReal.ofReal ‖F t‖
  let C:=kernelDyadicConstant K
  let M:=groupMaximal ({()}:Finset Unit) (fun _=>v) f x
  have hF:Measurable F:=hf.comp (by fun_prop)
  have hG:Measurable G:=hF.norm.ennreal_ofReal
  let A:=fun j:ℕ=>fun t:Ambient s=>(kernelDyadicCube s j).indicator (fun _=>kernelDyadicWeight K j) t*G t
  have hA:∀j,AEMeasurable (A j) volume:=fun j=>((measurable_const.indicator (kernelDyadicCube_measurable s j)).mul hG).aemeasurable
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
        mul_le_mul' le_rfl (kernelCubeIntegral_l2_bound v f hf x hI j)
      _=_:=by rw [←mul_assoc,kernelDyadic_cube_mass]
  have H3:=ENNReal.tsum_le_tsum H2
  apply H3.trans_eq
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  change ENNReal.ofReal (C*2^s)*2*M=2*ENNReal.ofReal (C*2^s)*M
  ac_rfl


/-- Actual Bochner convolution is well-defined a.e. on every L²
input, with the original independent-radius box majorant. -/
theorem formalKernel_l2_integrable_bound {n s:ℕ} (v:Fin s→Ambient (n+1)) (K:AmbientPacket s)
    (f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,Integrable (fun t=>K t*f (x-formalLinear v t)) ∧
      ENNReal.ofReal ‖∫t,K t*f (x-formalLinear v t)‖≤
        2*ENNReal.ofReal (kernelDyadicConstant K*(2:ℝ)^s)*groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  have hf:= (Lp.stronglyMeasurable f).measurable
  filter_upwards [groupLocal_integrable v f hf (memLp_two_power_finite (Lp.memLp f)),
    groupMaximalL2_finite_ae ({()}:Finset Unit) (fun _=>v) f] with x hx hFin
  have H:=formalKernel_lintegral_bound v f hf K x hx
  have hI:Integrable (fun t=>K t*f (x-formalLinear v t)):=by
    refine ⟨(K.continuous.measurable.mul (hf.comp (by fun_prop))).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    exact (ne_top_of_le_ne_top (by finiteness) H).lt_top
  refine ⟨hI,?_⟩
  apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Filter.Eventually.of_forall (fun _=>norm_nonneg _))]
  simp_rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  exact H

end
end R604
