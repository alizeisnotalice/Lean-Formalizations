module
public import R532.ActualAnnularFourierProduct

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate InnerProductSpace
noncomputable section

abbrev LineL2:=Lp ℂ 2 (volume:Measure ℝ)

theorem lineInv_toLp {f:ℝ→ℂ}(hf:MemLp f 2)(hf1:Integrable f):
    (𝓕⁻ (hf.toLp f):LineL2)=ᵐ[volume] 𝓕⁻ f:=by
  have hI:Integrable (hf.toLp f:LineL2):=hf1.congr hf.coeFn_toLp.symm
  filter_upwards [lineFourierInv_L1L2 _ hI] with x hx
  exact hx.trans (Real.fourierInv_congr_ae hf.coeFn_toLp x)

theorem lineSquareVol_orthogonal {f g:ℝ→ℂ}(hf:MemLp f 2)(hg:MemLp g 2)
    (hf1:Integrable f)(hg1:Integrable g)(hfpos:∀ᵐ x∂volume,0<x∨f x=0)
    (hgneg:∀ᵐ x∂volume,x≤0∨g x=0):
    (∫x,conj ((𝓕⁻ f x)^2)*(𝓕⁻ g x)^2)=0:=by
  let FF:=lineConvolution_memLp hf hf hf1 hf1
  let GG:=lineConvolution_memLp hg hg hg1 hg1
  let u:LineL2:=FF.toLp _
  let v:LineL2:=GG.toLp _
  have hu:(𝓕⁻ u:LineL2)=ᵐ[volume] fun x=>(𝓕⁻ f x)^2:=by
    filter_upwards [lineInv_toLp FF (lineConvolution_integrable hf1 hf1)] with x hx
    simpa only [lineConvolution_fourierInv hf1 hf1,pow_two] using hx
  have hv:(𝓕⁻ v:LineL2)=ᵐ[volume] fun x=>(𝓕⁻ g x)^2:=by
    filter_upwards [lineInv_toLp GG (lineConvolution_integrable hg1 hg1)] with x hx
    simpa only [lineConvolution_fourierInv hg1 hg1,pow_two] using hx
  have horth:inner ℂ u v=0:=by
    rw[L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [FF.coeFn_toLp,GG.coeFn_toLp] with x hx hy
    change u x=lineConvolution f f x at hx
    change v x=lineConvolution g g x at hy
    rw[hx,hy]
    by_cases h:0<x
    · rw[lineConvolution_negative hgneg hgneg h,inner_zero_right];rfl
    · rw[lineConvolution_positive hfpos hfpos (le_of_not_gt h),inner_zero_left];rfl
  have horth':inner ℂ (𝓕⁻ u) (𝓕⁻ v)=0:=by
    have H:=Lp.inner_fourier_eq (𝓕⁻ u) (𝓕⁻ v)
    simpa only [fourier_fourierInv_eq,horth,eq_comm] using H
  rw[L2.inner_def] at horth'
  rw[←horth']
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  change (𝓕⁻ u:LineL2) x=(𝓕⁻ f x)^2 at hx
  change (𝓕⁻ v:LineL2) x=(𝓕⁻ g x)^2 at hy
  rw[hx,hy];simp [RCLike.inner_apply,mul_comm]

end
end R532.CFJLZSelection
