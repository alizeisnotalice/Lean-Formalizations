module
public import R532.ActualAnnularPhysicalLocalization
public import R532.ActualAnnularGraphBroad

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section

/-- Genuine measurable representative of the frequency L² vector used
in Hilbert localization (not a new input). -/
def annularFrequencyRep {a b:ℝ}(g:AnnularL2 (volume.restrict (Ioc a b)))(χ:ℝ→ℂ):ℝ→ℂ:=
  (Ioc a b).indicator (fun ξ=>χ ξ*((Lp.memLp g).aestronglyMeasurable.mk g) ξ)

theorem annularFrequencyRep_measurable {a b:ℝ}(g:AnnularL2 (volume.restrict (Ioc a b)))(χ:ℝ→ℂ)
    (hχ:Measurable χ):Measurable (annularFrequencyRep g χ):=
  (hχ.mul (Lp.memLp g).aestronglyMeasurable.measurable_mk).indicator measurableSet_Ioc

theorem annularFrequencyRep_ae {a b:ℝ}(g:AnnularL2 (volume.restrict (Ioc a b)))(χ:ℝ→ℂ):
    annularFrequencyRep g χ=ᵐ[volume.restrict (Ioc a b)] fun ξ=>χ ξ*g ξ:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(Lp.memLp g).aestronglyMeasurable.ae_eq_mk] with ξ hξ h
  rw[annularFrequencyRep,indicator_of_mem hξ,←h]

theorem annularFrequencyRep_L2 {a b:ℝ}(g:AnnularL2 (volume.restrict (Ioc a b)))(χ:ℝ→ℂ)
    (D:ℝ)(hD:0≤D)(hχ:Measurable χ)(hχD:∀ξ,‖χ ξ‖≤D):
    MemLp (annularFrequencyRep g χ) 2 volume∧
    ∫ξ,‖annularFrequencyRep g χ ξ‖^2≤D^2*‖g‖^2:=by
  let ν:=volume.restrict (Ioc a b)
  let f:=fun ξ=>χ ξ*((Lp.memLp g).aestronglyMeasurable.mk g) ξ
  have hf:Measurable f:=hχ.mul (Lp.memLp g).aestronglyMeasurable.measurable_mk
  have hg:MemLp (g:ℝ→ℂ) 2 ν:=Lp.memLp g
  have hfn:∀ᵐ ξ∂ν,‖f ξ‖≤D*‖g ξ‖:=by
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk] with ξ h
    change ‖χ ξ*hg.aestronglyMeasurable.mk g ξ‖≤_
    rw[←h,norm_mul]
    exact mul_le_mul_of_nonneg_right (hχD ξ) (norm_nonneg _)
  have hfl:MemLp f 2 ν:=by
    have H:MemLp (fun ξ=>D*‖g ξ‖) 2 ν:=hg.norm.const_mul D
    refine H.mono' hf.aestronglyMeasurable ?_
    filter_upwards [hfn] with ξ h
    simpa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hD (norm_nonneg (g ξ)))] using h
  have hRep:MemLp (annularFrequencyRep g χ) 2 volume:= (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hfl
  refine ⟨hRep,?_⟩
  have h1:∫ξ,‖annularFrequencyRep g χ ξ‖^2=∫ξ,‖f ξ‖^2∂ν:=by
    rw[←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by by_cases h:ξ∈Ioc a b <;> simp [annularFrequencyRep,h,f]
  rw[h1]
  have h2:∫ξ,‖f ξ‖^2∂ν≤∫ξ,(D*‖g ξ‖)^2∂ν:=by
    apply integral_mono_ae
    · exact hfl.norm.integrable_sq
    · have H:=hg.norm.integrable_sq.const_mul (D^2)
      convert H using 1
      funext ξ;ring
    · filter_upwards [hfn] with ξ h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine h2.trans_eq ?_
  simp_rw[mul_pow,integral_const_mul]
  rw[←annularLp_norm_square ν g hg]
  simp
end
end R532
