module
public import R604.ActualGroupAE

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
noncomputable section

def groupRadiusBox {s:ℕ} (r:Fin s→ℝ):Set (Ambient s):={t|∀i:Fin s, t i∈Icc (-r i) (r i)}

def groupRadiusVolume {s:ℕ} (r:Fin s→ℝ):ℝ≥0∞:=∏i:Fin s,ENNReal.ofReal (2*r i)

theorem groupRadiusBox_measurable {s:ℕ} (r:Fin s→ℝ):MeasurableSet (groupRadiusBox r):=by
  have hEq:groupRadiusBox r=⋂i:Fin s,{t:Ambient s|t i∈Icc (-r i) (r i)}:=by ext t;simp [groupRadiusBox]
  rw [hEq]
  exact MeasurableSet.iInter fun i=>measurableSet_Icc.preimage (by fun_prop)

theorem groupRadiusBox_volume {s:ℕ} (r:Fin s→ℝ):
    volume (groupRadiusBox r)=groupRadiusVolume r:=by
  let e:=MeasurableEquiv.toLp 2 (Fin s→ℝ)
  have hp:=PiLp.volume_preserving_toLp (Fin s)
  have hPre:e ⁻¹' groupRadiusBox r=Set.pi univ (fun i=>Icc (-r i) (r i)):=by
    ext t;simp only [groupRadiusBox,mem_preimage,mem_setOf_eq,Set.mem_pi,mem_univ,true_implies];rfl
  rw [←hp.measure_preimage (groupRadiusBox_measurable r).nullMeasurableSet]
  change volume (e ⁻¹' groupRadiusBox r)=_
  rw [hPre]
  change (Measure.pi fun _:Fin s=>(volume:Measure ℝ)) (Set.pi univ (fun i=>Icc (-r i) (r i)))=_
  rw [Measure.pi_pi]
  unfold groupRadiusVolume
  simp [Real.volume_Icc,show ∀i:Fin s,r i-(-r i)=2*r i from fun _=>by ring]

theorem groupRadiusVolume_pos {s:ℕ} {r:Fin s→ℝ} (hr:∀i,0<r i):0<groupRadiusVolume r:=by
  unfold groupRadiusVolume
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _=>(ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (hr i))).ne')

theorem groupRadiusVolume_finite {s:ℕ} (r:Fin s→ℝ):groupRadiusVolume r≠⊤:=by
  unfold groupRadiusVolume
  exact ENNReal.prod_ne_top fun _ _=>ENNReal.ofReal_ne_top

theorem groupRadiusVolume_one (s:ℕ):groupRadiusVolume (fun _:Fin s=>1)=(2:ℝ≥0∞)^s:=by
  simp [groupRadiusVolume]

theorem groupDilation_preimageBox {s:ℕ} (r:Fin s→ℝ) (hr:∀i,0<r i):
    groupDilation r hr ⁻¹' groupRadiusBox r=groupRadiusBox (fun _=>1):=by
  ext t
  simp only [mem_preimage,groupRadiusBox,mem_setOf_eq,groupDilation_eval,mem_Icc]
  constructor
  · intro h i
    have H:=h i
    constructor
    · have H1: r i*(-1)≤ r i*t i:=by simpa using H.1
      exact le_of_mul_le_mul_left H1 (hr i)
    · have H2:r i*t i≤r i*1:=by simpa using H.2
      exact le_of_mul_le_mul_left H2 (hr i)
  · intro h i
    exact ⟨by simpa using mul_le_mul_of_nonneg_left (h i).1 (hr i).le,
      by simpa using mul_le_mul_of_nonneg_left (h i).2 (hr i).le⟩

theorem groupDilation_map_volume {s:ℕ} (r:Fin s→ℝ) (hr:∀i,0<r i):
    volume.map (groupDilation r hr)=((2:ℝ≥0∞)^s/groupRadiusVolume r) • volume:=by
  let e:=groupDilation r hr
  have he:Measurable e:=e.toContinuousLinearEquiv.continuous.measurable
  haveI:IsAddHaarMeasure (volume.map e):=e.toContinuousLinearEquiv.isAddHaarMeasure_map _
  have hMap:=isAddLeftInvariant_eq_smul (volume.map e) volume
  let c:=addHaarScalarFactor (volume.map e) volume
  have H:(2:ℝ≥0∞)^s=(c:ℝ≥0∞)*groupRadiusVolume r:=by
    have H:=congrArg (fun μ:Measure (Ambient s)=>μ (groupRadiusBox r)) hMap
    rw [Measure.map_apply he (groupRadiusBox_measurable r),show e ⁻¹' groupRadiusBox r=groupRadiusBox (fun _=>1) from groupDilation_preimageBox r hr,
      groupRadiusBox_volume,groupRadiusVolume_one,Measure.smul_apply,groupRadiusBox_volume] at H
    exact H
  have hC:(c:ℝ≥0∞)=(2:ℝ≥0∞)^s/groupRadiusVolume r:=by
    rw [H,ENNReal.mul_div_cancel_right (groupRadiusVolume_pos hr).ne' (groupRadiusVolume_finite r)]
  rw [hMap]
  change (c:ℝ≥0∞) • volume=_
  rw [hC]

theorem groupDilation_lintegral {s:ℕ} (r:Fin s→ℝ) (hr:∀i,0<r i)
    {g:Ambient s→ℝ≥0∞} (hg:Measurable g):
    (∫⁻t in groupRadiusBox (fun _=>1),g (groupDilation r hr t) ∂volume)=
      ((2:ℝ≥0∞)^s/groupRadiusVolume r)*(∫⁻u in groupRadiusBox r,g u ∂volume) :=by
  let e:=groupDilation r hr
  have he:Measurable e:=e.toContinuousLinearEquiv.continuous.measurable
  have hS:=groupRadiusBox_measurable r
  rw [←groupDilation_preimageBox r hr,←lintegral_indicator (hS.preimage he)]
  have H:(e ⁻¹' groupRadiusBox r).indicator (fun t=>g (e t))=(groupRadiusBox r).indicator g ∘ e:=by
    funext t
    by_cases ht:e t∈groupRadiusBox r
    · rw [indicator_of_mem (show t∈e ⁻¹' groupRadiusBox r from ht)]
      change g (e t)=(groupRadiusBox r).indicator g (e t)
      rw [indicator_of_mem ht]
    · rw [indicator_of_notMem (show t∉e ⁻¹' groupRadiusBox r from ht)]
      change 0=(groupRadiusBox r).indicator g (e t)
      rw [indicator_of_notMem ht]
  change (∫⁻t,(e ⁻¹' groupRadiusBox r).indicator (fun t=>g (e t)) t ∂volume)=_
  rw [H]
  change (∫⁻t,(groupRadiusBox r).indicator g (e t) ∂volume)=_
  rw [←lintegral_map (hg.indicator hS) he,show volume.map e=((2:ℝ≥0∞)^s/groupRadiusVolume r) • volume from groupDilation_map_volume r hr,
    lintegral_smul_measure,lintegral_indicator hS,smul_eq_mul]

end
end R604
