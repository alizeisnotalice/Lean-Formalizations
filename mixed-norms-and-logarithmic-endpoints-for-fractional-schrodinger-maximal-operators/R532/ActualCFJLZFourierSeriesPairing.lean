module
public import R532.ActualCFJLZProp26Parameters
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory AddCircle
open scoped Classical BigOperators ENNReal NNReal Topology ComplexConjugate InnerProductSpace

def cfjlzFourierCoeff (f:ℝ→ℂ)(j:ℤ):ℂ:=
  AddCircle.fourierCoeffOn (show (-2:ℝ)<2 by norm_num) f (-j)

def cfjlzFourierMode (j:ℤ)(s:ℝ):ℂ:=Complex.exp (-(Complex.I*((Real.pi*(j:ℝ)*s/2:ℝ):ℂ)))

theorem cfjlzFourierMode_norm (j:ℤ)(s:ℝ):‖cfjlzFourierMode j s‖=1:=by
  simp [cfjlzFourierMode,Complex.norm_exp,Complex.mul_re]

theorem cfjlzFourierCoeff_parseval (f:ℝ→ℂ)(hf:MemLp f 2 (volume.restrict (Ioc (-2:ℝ) 2))):
    HasSum (fun j:ℤ=>‖cfjlzFourierCoeff f j‖^2) ((1/4)*(∫s in (-2:ℝ)..2,‖f s‖^2)):=by
  have H:=AddCircle.hasSum_sq_fourierCoeffOn (by norm_num:(-2:ℝ)<2) hf
  have HH:= (Equiv.neg ℤ).hasSum_iff.mpr H
  simpa [cfjlzFourierCoeff,Function.comp_def,smul_eq_mul,show (2:ℝ)-(-2)=4 by norm_num] using HH

theorem cfjlzFourierMode_eq_circle (j:ℤ)(s:ℝ):
    AddCircle.fourier (-j) (s:AddCircle (4:ℝ))=cfjlzFourierMode j s:=by
  rw [AddCircle.fourier_coe_apply]
  unfold cfjlzFourierMode
  congr 1
  push_cast
  ring

/-- Actual Fourier basis weak reconstruction against any square
integrable test on the length-four interval, with original sign and
normalization. This is sufficient for the physical oscillatory
integral and for true finite/counted tube decompositions. -/
theorem cfjlzFourierSeries_pairing (f g:ℝ→ℂ)
    (hf:MemLp f 2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (hg:MemLp g 2 (volume.restrict (Ioc (-2:ℝ) 2))):
    HasSum (fun j:ℤ=>cfjlzFourierCoeff f j*(∫s in (-2:ℝ)..2,cfjlzFourierMode j s*g s))
      (∫s in (-2:ℝ)..2,f s*g s):=by
  letI : Fact (0<(4:ℝ)):=⟨by norm_num⟩
  let F:=AddCircle.liftIoc (4:ℝ) (-2) f
  let G:=AddCircle.liftIoc (4:ℝ) (-2) (fun s=>conj (g s))
  have hf':MemLp f 2 (volume.restrict (Ioc (-2:ℝ) ((-2:ℝ)+4))):=by norm_num;exact hf
  have hg':MemLp (fun s=>conj (g s)) 2 (volume.restrict (Ioc (-2:ℝ) ((-2:ℝ)+4))):=by
    have hg0:MemLp g 2 (volume.restrict (Ioc (-2:ℝ) ((-2:ℝ)+4))):=by norm_num;exact hg
    exact hg0.congr_norm (Complex.conjCLE.continuous.measurable.comp_aemeasurable hg0.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun _=>by simp)
  have hF:MemLp F 2 haarAddCircle:=hf'.memLp_liftIoc.haarAddCircle
  have hG:MemLp G 2 haarAddCircle:=hg'.memLp_liftIoc.haarAddCircle
  let FL:=hF.toLp F
  let gLp:=hG.toLp G
  have H:=AddCircle.hasSum_fourier_series_L2 FL
  have H':= (Equiv.neg ℤ).hasSum_iff.mpr H
  let L:MeasureTheory.Lp ℂ 2 (@haarAddCircle (4:ℝ) _) →L[ℂ] ℂ:=innerSL ℂ gLp
  have HL:=L.hasSum H'
  have hFcoef:∀j,AddCircle.fourierCoeff FL (-j)=cfjlzFourierCoeff f j:=by
    intro j
    rw [AddCircle.fourierCoeff_congr_ae hF.coeFn_toLp]
    unfold F cfjlzFourierCoeff
    rw [AddCircle.fourierCoeff_liftIoc_eq]
    congr 1
    norm_num
  have hInt:∀u:MeasureTheory.Lp ℂ 2 (@haarAddCircle (4:ℝ) _),
      L u=∫t:AddCircle (4:ℝ),conj (gLp t)*u t∂haarAddCircle:=by
    intro u
    simp only [L,innerSL_apply_apply,MeasureTheory.L2.inner_def,RCLike.inner_apply']

  have hPair:∀j,L (AddCircle.fourierLp 2 (-j))=
      (1/4:ℂ)*(∫s in (-2:ℝ)..2,cfjlzFourierMode j s*g s):=by
    intro j
    rw [hInt]
    have he:(fun t:AddCircle (4:ℝ)=>conj (gLp t)*(AddCircle.fourierLp 2 (-j):AddCircle (4:ℝ)→ℂ) t)=ᵐ[haarAddCircle]
      fun t=>conj (G t)*AddCircle.fourier (-j) t:=by
      filter_upwards [hG.coeFn_toLp,AddCircle.coeFn_fourierLp 2 (-j)] with t ht ht'
      change conj (hG.toLp G t)*(AddCircle.fourierLp 2 (-j):AddCircle (4:ℝ)→ℂ) t = _
      rw [ht,ht']
    rw [integral_congr_ae he,AddCircle.integral_haarAddCircle]
    have hLift:(fun t:AddCircle (4:ℝ)=>conj (G t)*AddCircle.fourier (-j) t)=
        AddCircle.liftIoc (4:ℝ) (-2) (fun s=>cfjlzFourierMode j s*g s):=by
      funext t
      let s:ℝ:=(AddCircle.equivIoc (4:ℝ) (-2) t).val
      have hs:s∈Ioc (-2:ℝ) ((-2:ℝ)+4):=(AddCircle.equivIoc (4:ℝ) (-2) t).property
      have ht:(s:AddCircle (4:ℝ))=t:=AddCircle.coe_equivIoc
      rw [←ht]
      rw [AddCircle.liftIoc_coe_apply hs,show G (s:AddCircle (4:ℝ))=conj (g s) by unfold G;rw [AddCircle.liftIoc_coe_apply hs],
          cfjlzFourierMode_eq_circle]
      simp [mul_comm]
    rw [hLift,AddCircle.integral_liftIoc_eq_intervalIntegral]
    norm_num [smul_eq_mul]
  have hTarget:L FL=(1/4:ℂ)*(∫s in (-2:ℝ)..2,f s*g s):=by
    rw [hInt]
    have he:(fun t:AddCircle (4:ℝ)=>conj (gLp t)*FL t)=ᵐ[haarAddCircle] fun t=>conj (G t)*F t:=by
      filter_upwards [hG.coeFn_toLp,hF.coeFn_toLp] with t ht ht'
      change conj (hG.toLp G t)*(hF.toLp F t)=_
      rw [ht,ht']
    rw [integral_congr_ae he,AddCircle.integral_haarAddCircle]
    have hLift:(fun t:AddCircle (4:ℝ)=>conj (G t)*F t)=
        AddCircle.liftIoc (4:ℝ) (-2) (fun s=>f s*g s):=by
      funext t
      let s:ℝ:=(AddCircle.equivIoc (4:ℝ) (-2) t).val
      have hs:s∈Ioc (-2:ℝ) ((-2:ℝ)+4):=(AddCircle.equivIoc (4:ℝ) (-2) t).property
      have ht:(s:AddCircle (4:ℝ))=t:=AddCircle.coe_equivIoc
      rw [←ht]
      rw [AddCircle.liftIoc_coe_apply hs,show G (s:AddCircle (4:ℝ))=conj (g s) by unfold G;rw [AddCircle.liftIoc_coe_apply hs],
          show F (s:AddCircle (4:ℝ))=f s by unfold F;rw [AddCircle.liftIoc_coe_apply hs]]
      simp [mul_comm]
    rw [hLift,AddCircle.integral_liftIoc_eq_intervalIntegral]
    norm_num [smul_eq_mul]
  simp only [Function.comp_def,Equiv.neg_apply] at HL
  simp_rw [map_smul,hFcoef,hPair] at HL
  rw [hTarget] at HL
  have HH:=HL.mul_left (4:ℂ)
  convert HH using 1
  · funext j
    simp [smul_eq_mul]
    ring
  · ring

end R532.CFJLZSelection
