module
public import R604.HelperHilbertSmoothSignApprox
public import R604.HelperHilbertRealFormalKernel
public import R604.HelperHilbertSchwartzLine
public import R604.HelperHilbertMultiplierLimit
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric FourierTransform
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

def realLineMap {n:ℕ}(v:Ambient n):ℝ→L[ℝ]Ambient n:=(ContinuousLinearMap.id ℝ ℝ).smulRight v

theorem realLineMap_apply {n:ℕ}(v:Ambient n)(t:ℝ):realLineMap v t=t • v:=rfl

theorem realLineMap_adjoint {n:ℕ}(v ξ:Ambient n):(realLineMap v).adjoint ξ=⟪ξ,v⟫_ℝ:=by
  have H:⟪(realLineMap v) 1,ξ⟫_ℝ=⟪(1:ℝ),(realLineMap v).adjoint ξ⟫_ℝ:=((realLineMap v).adjoint_inner_right _ _).symm
  rw [realLineMap_apply,one_smul,real_inner_comm ξ v] at H
  simpa [Real.inner_apply] using H.symm

def actualCompactHilbertSymbol {n:ℕ}(v:Ambient n):BoundedFrequencySymbol n where
  value ξ:=compactHilbertSymbol ⟪ξ,v⟫_ℝ
  measurable:=compactHilbertSymbol_measurable.comp (by fun_prop)
  bound:=1
  bounded ξ:=(compactHilbertSymbol_norm_le _).trans (by rw [smoothExtraCutoff_value,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wideCutoffBump.nonneg' _)];exact wideCutoffBump.le_one)

theorem compactHilbertApprox_symbol_norm_le {n:ℕ}(v:Ambient n)(j:ℕ)(ξ:Ambient n):
    ‖(realFormalKernelSymbol (realLineMap v) (𝓕⁻ (compactHilbertApprox j))).value ξ‖≤1:=by
  change ‖(𝓕 (𝓕⁻ (compactHilbertApprox j))) ((realLineMap v).adjoint ξ)‖≤1
  rw [fourier_fourierInv_eq,realLineMap_adjoint]
  exact (compactHilbertApprox_norm_le _ _).trans (by rw [smoothExtraCutoff_value,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wideCutoffBump.nonneg' _)];exact wideCutoffBump.le_one)

theorem actual_compactHilbert_signed_physical_schwartz {n:ℕ}(v:Ambient n)(hv:v≠0)(f:AmbientPacket n):
    (actualBoundedMultiplier (actualCompactHilbertSymbol v) (f.toLp 2):Ambient n→ℂ)=ᵐ[volume]
      fun x=>∫t:ℝ,(compactHilbertSine t:ℂ)*f (x-t • v):=by
  let m:=fun j:ℕ=>realFormalKernelSymbol (realLineMap v) (𝓕⁻ (compactHilbertApprox j))
  let l:=actualCompactHilbertSymbol v
  have hLim:∀ξ,Tendsto (fun j=>(m j).value ξ) atTop (𝓝 (l.value ξ)):=by
    intro ξ
    simp only [m,l,realFormalKernelSymbol,actualCompactHilbertSymbol,fourier_fourierInv_eq,realLineMap_adjoint]
    exact compactHilbertApprox_tendsto _
  have hF:=actual_bounded_multiplier_dominated_limit m l 1 (by norm_num)
    (compactHilbertApprox_symbol_norm_le v) l.bounded hLim (f.toLp 2)
  obtain ⟨ns,hns,hAe⟩:=(tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hAll:∀ᵐx:Ambient n∂volume,∀j:ℕ,
      (actualBoundedMultiplier (m j) (f.toLp 2):Ambient n→ℂ) x=
        ∫t:ℝ,(𝓕⁻ (compactHilbertApprox j)) t*f (x-t • v):=by
    apply ae_all_iff.mpr;intro j
    have H:=realFormalKernel_actualMultiplier_ae (realLineMap v) (𝓕⁻ (compactHilbertApprox j)) f
    filter_upwards [H] with x hx
    exact hx
  filter_upwards [hAe,hAll] with x hx hAllx
  have hInt:Integrable (fun t:ℝ=>f (x-t • v)):=actual_schwartz_line_integrable v hv f x
  have hD:Tendsto (fun j=>∫t:ℝ,(𝓕⁻ (compactHilbertApprox j)) t*f (x-t • v)) atTop
      (𝓝 (∫t:ℝ,(compactHilbertSine t:ℂ)*f (x-t • v))):=by
    apply tendsto_integral_of_dominated_convergence (fun t=>(∫s,‖smoothExtraCutoff s‖)*‖f (x-t • v)‖)
    · intro j;exact ((𝓕⁻ (compactHilbertApprox j)).continuous.mul (f.continuous.comp (by fun_prop))).aestronglyMeasurable
    · exact hInt.norm.const_mul _
    · intro j;filter_upwards [] with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (compactHilbertApprox_inverse_bound j t) (norm_nonneg _)
    · filter_upwards [] with t
      exact (compactHilbertApprox_inverse_tendsto t).mul_const _
  have hD':=hD.comp hns.tendsto_atTop
  have hAe':=hx.congr (fun j=>hAllx (ns j))
  exact tendsto_nhds_unique hAe' hD'

end
end R604
