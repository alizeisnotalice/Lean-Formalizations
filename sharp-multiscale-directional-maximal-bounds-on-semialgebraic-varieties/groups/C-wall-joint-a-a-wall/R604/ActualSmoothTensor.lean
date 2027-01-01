module
public import R604.ActualAlternativeGood
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def smoothTensorCutoff (s:ℕ):AmbientPacket s:=jointFormalPacket (jointCoord s) 1 le_rfl

theorem smoothTensorCutoff_apply {s:ℕ} (y:Ambient s):
    smoothTensorCutoff s y=∏i:Fin s,smoothMainCutoff (y i):=by
  rw [smoothTensorCutoff,jointFormalPacket_apply,jointFormalValue_apply]
  simp only [jointCoord_apply,inv_one,one_mul]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h:|y i|≤1
  · rw [smoothExtraCutoff_one h,mul_one]
  · rw [smoothMainCutoff_zero _ (lt_of_not_ge h),zero_mul]

def smoothTensorKernel (s:ℕ):AmbientPacket s:=𝓕⁻ (smoothTensorCutoff s)

theorem ambientPhase_product {s:ℕ} (y x:Ambient s):
    ambientPhase y x=∏i:Fin s,linePhase (y i) (x i):=by
  unfold ambientPhase linePhase
  rw [←Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem smoothTensorKernel_apply {s:ℕ} (x:Ambient s):
    smoothTensorKernel s x=∏i:Fin s,(𝓕⁻ smoothMainCutoff) (x i):=by
  rw [smoothTensorKernel,←SchwartzMap.fourierInv_coe,ambientFourierInv_function]
  have hEq:∀y:Ambient s,ambientPhase y x*smoothTensorCutoff s y=
      ∏i:Fin s,linePhase (y i) (x i)*smoothMainCutoff (y i):=by
    intro y
    rw [ambientPhase_product,smoothTensorCutoff_apply,Finset.prod_mul_distrib]
  simp_rw [hEq]
  let e:=MeasurableEquiv.toLp 2 (Fin s→ℝ)
  have hMP:=PiLp.volume_preserving_toLp (Fin s)
  rw [←hMP.integral_comp e.measurableEmbedding]
  change (∫y:Fin s→ℝ,∏i:Fin s,linePhase (y i) (x i)*smoothMainCutoff (y i))=_
  rw [integral_fintype_prod_volume_eq_prod (fun i (t:ℝ)=>linePhase t (x i)*smoothMainCutoff t)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←SchwartzMap.fourierInv_coe,lineFourierInv_function]

theorem smoothTensorKernel_real {s:ℕ} (x:Ambient s):
    smoothTensorKernel s x=(∏i:Fin s,((𝓕⁻ smoothMainCutoff) (x i)).re:ℝ):=by
  rw [smoothTensorKernel_apply]
  have h:∀i:Fin s,(𝓕⁻ smoothMainCutoff) (x i)=((((𝓕⁻ smoothMainCutoff) (x i)).re:ℝ):ℂ):=by
    intro i
    apply Complex.ext <;> simp [(smoothMainCutoff_inverse_nonnegative (x i)).1]
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl (fun i _=>h i)

theorem smoothTensorKernel_nonnegative {s:ℕ} (x:Ambient s):0≤(smoothTensorKernel s x).re:=by
  rw [smoothTensorKernel_real,Complex.ofReal_re]
  exact Finset.prod_nonneg (fun i _=>(smoothMainCutoff_inverse_nonnegative (x i)).2)

theorem smoothTensorKernel_lower (s:ℕ):
    ∃c:ℝ,0<c∧∀x∈groupRadiusBox (fun _:Fin s=>1),c≤(smoothTensorKernel s x).re:=by
  obtain ⟨c,hc,h1,h2,h3,h4,h5⟩:=actual_smooth_cutoff
  refine ⟨c^s,by positivity,fun x hx=>?_⟩
  rw [smoothTensorKernel_real,Complex.ofReal_re]
  calc
    c^s=∏i:Fin s,c:=by simp
    _≤_:=Finset.prod_le_prod₀ (fun _ _=>hc.le) (fun i _=>h5 _ (abs_le.mpr (hx i)))

theorem smoothGroupSymbol_tensor {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ) (ξ:Ambient n):
    (actualSmoothGroupSymbol v r).value ξ=
      (formalKernelSymbol (formalLinear (fun i=>r i • v i)) (smoothTensorKernel s)).value ξ:=by
  change (∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ))=
    (𝓕 (𝓕⁻ (smoothTensorCutoff s))) ((formalLinear (fun i=>r i • v i)).adjoint ξ)
  rw [fourier_fourierInv_eq,smoothTensorCutoff_apply]
  simp only [formalLinear_adjoint_coord,inner_smul_right,RCLike.conj_to_real]

end
end R604
