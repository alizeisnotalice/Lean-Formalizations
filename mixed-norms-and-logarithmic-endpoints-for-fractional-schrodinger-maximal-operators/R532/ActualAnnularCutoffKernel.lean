module
public import R532.ActualAnnularConvolutionYoung

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate InnerProductSpace ContDiff
noncomputable section

def lineCutoff (a r:ℝ)(ξ:ℝ):ℂ:=localFrequencyCutoff ((ξ-a)/r)

theorem lineCutoff_smooth (a r:ℝ):ContDiff ℝ ∞ (lineCutoff a r):=
    localFrequencyCutoff_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem lineCutoff_support {a r:ℝ}(hr:0<r):
    support (lineCutoff a r)⊆Icc (a-r) (a+r):=by
  intro ξ hξ
  have H:(ξ-a)/r ∈ Icc (-1:ℝ) 1:=localFrequencyCutoff_support hξ
  exact ⟨by have:= (le_div_iff₀ hr).mp H.1;linarith,
    by have:= (div_le_iff₀ hr).mp H.2;linarith⟩

theorem lineCutoff_compact {a r:ℝ}(hr:0<r):HasCompactSupport (lineCutoff a r):=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (lineCutoff_support hr)

theorem lineCutoff_norm (a r ξ:ℝ):‖lineCutoff a r ξ‖≤1:=localFrequencyCutoff_norm _

theorem lineCutoff_one {a r ξ:ℝ}(hr:0<r)(hx:ξ∈Icc (a-r/2) (a+r/2)):
    lineCutoff a r ξ=1:=by
  unfold lineCutoff localFrequencyCutoff
  rw[actualLocalCutoff_one]
  · norm_num
  · exact ⟨(le_div_iff₀ hr).mpr (by linarith[hx.1]),
      (div_le_iff₀ hr).mpr (by linarith[hx.2])⟩

theorem lineInv_dilate (f:ℝ→ℂ){r:ℝ}(hr:0<r)(x:ℝ):
    𝓕⁻ (fun ξ=>f (ξ/r)) x=(r:ℂ)*𝓕⁻ f (r*x):=by
  simp only [lineFourierInv_function]
  have H:=Measure.integral_comp_mul_left (fun ξ=>linePhase ξ (r*x)*f ξ) r⁻¹
  rw[abs_of_pos (inv_pos.mpr (inv_pos.mpr hr)),inv_inv,Complex.real_smul] at H
  rw[←H]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    have he: ξ/r=r⁻¹*ξ:=by rw[div_eq_mul_inv,mul_comm]
    rw[he]
    have hp:linePhase ξ x=linePhase (r⁻¹*ξ) (r*x):=by
      unfold linePhase
      congr 2
      push_cast
      field_simp [hr.ne']
    rw[hp]

theorem lineCutoff_inverse_norm {a r:ℝ}(hr:0<r)(x:ℝ):
    ‖𝓕⁻ (lineCutoff a r) x‖=r*‖𝓕⁻ localFrequencyCutoff (r*x)‖:=by
  change ‖𝓕⁻ (fun ξ=>(fun y=>localFrequencyCutoff (y/r)) (ξ+(-a))) x‖=_
  rw[lineInv_translate (fun y=>localFrequencyCutoff (y/r)) (-a) x,lineInv_dilate _ hr,norm_mul,linePhase_norm,one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]

theorem lineCutoff_inverse_integrable {a r:ℝ}(hr:0<r):Integrable (𝓕⁻ (lineCutoff a r)):=by
  let q:LinePacket:=(lineCutoff_compact (a:=a) hr).toSchwartzMap (lineCutoff_smooth a r)
  change Integrable (𝓕⁻ (q:ℝ→ℂ))
  rw[SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

theorem lineCutoff_inverse_L1 {a r:ℝ}(hr:0<r):
    (∫x,‖𝓕⁻ (lineCutoff a r) x‖)=(∫x,‖𝓕⁻ localFrequencyCutoff x‖):=by
  simp_rw[lineCutoff_inverse_norm hr]
  rw[integral_const_mul,Measure.integral_comp_mul_left (fun x=>‖𝓕⁻ localFrequencyCutoff x‖) r,
    abs_of_pos (inv_pos.mpr hr),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

end
end R532.CFJLZSelection
