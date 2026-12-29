module
public import R532.Gliding.LocalStationaryIntegral

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem glideNormalized_stationaryUniform {α a γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)
    {ε:ℝ}(hε:0<ε):
    ∀ᶠ N:ℝ in atTop,∀M t:ℝ,N^(3/4:ℝ)≤M→M≤N^(3/2:ℝ)→a≤t→
      ‖glideNormalizedIntegral α γ κ N M (Real.sqrt (t*M^α))-
        ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)‖<ε:=by
  by_contra! h
  have hFr:∃ᶠ N:ℝ in atTop,∃M t:ℝ,N^(3/4:ℝ)≤M ∧ M≤N^(3/2:ℝ) ∧ a≤t ∧
      ε≤‖glideNormalizedIntegral α γ κ N M (Real.sqrt (t*M^α))-
        ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)‖:=by
    simpa only [Filter.Frequently,not_forall,not_lt,not_imp] using h
  have hs:∀i:ℕ,∃N M t:ℝ,(i:ℝ)≤N ∧ N^(3/4:ℝ)≤M ∧ M≤N^(3/2:ℝ) ∧ a≤t ∧
      ε≤‖glideNormalizedIntegral α γ κ N M (Real.sqrt (t*M^α))-
        ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)‖:=by
    intro i
    obtain ⟨N,hN,M,t,hL,hU,ht,hE⟩:=(frequently_atTop.mp hFr) i
    exact ⟨N,M,t,hN,hL,hU,ht,hE⟩
  choose N M t hN hL hU ht hE using hs
  have hNt:Tendsto N atTop atTop:=tendsto_atTop_mono hN tendsto_natCast_atTop_atTop
  have hMt:Tendsto M atTop atTop:=tendsto_atTop_mono hL ((tendsto_rpow_atTop (show 0<(3/4:ℝ) by norm_num)).comp hNt)
  let L:=fun i=>Real.sqrt (t i*(M i)^α)
  have hLt:Tendsto L atTop atTop:=by
    apply Real.tendsto_sqrt_atTop.comp
    apply tendsto_atTop_mono' _ _ (((tendsto_rpow_atTop hα).comp hMt).const_mul_atTop ha)
    filter_upwards [hMt.eventually_gt_atTop 0] with i hi
    exact mul_le_mul_of_nonneg_right (ht i) (Real.rpow_nonneg hi.le _)
  have H:=glideNormalized_stationary (γ:=γ) (κ:=κ) hα hα₁ hNt hMt hLt (Eventually.of_forall (fun i=>⟨hL i,hU i⟩))
  change Tendsto (fun i=>glideNormalizedIntegral α γ κ (N i) (M i) (L i)) atTop _ at H
  obtain ⟨i,hi⟩:=(Metric.tendsto_nhds.mp H ε hε).exists
  rw [dist_eq_norm] at hi
  exact (not_lt_of_ge (hE i)) hi

theorem glideStationary_scale_factor {α N t d:ℝ}(hα:0<α)(hα₁:α<1)(hN:0<N)(ht:0<t)(hd:0 < |d|):
    let M:=glideStationaryPoint α N t d
    glidePhysicalStep α N*(M^(1-α/2)/Real.sqrt (t*M^α))=α*Real.sqrt t/|d|:=by
  let M:=glideStationaryPoint α N t d
  have hM:0<M:=glideStationaryPoint_pos hα hN ht hd
  have hT:0<Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hPow:Real.sqrt (t*M^α)=Real.sqrt t*M^(α/2):=by
    rw [Real.sqrt_mul ht.le,Real.sqrt_eq_rpow (M^α),← Real.rpow_mul hM.le];congr 2;ring
  have hP:M^(1-α/2)/M^(α/2)=M^(1-α):=by
    rw [← Real.rpow_sub hM];congr 1;ring
  change _*(M^(1-α/2)/Real.sqrt (t*M^α))=_
  rw [hPow,show M^(1-α/2)/(Real.sqrt t*M^(α/2))=(M^(1-α/2)/M^(α/2))/Real.sqrt t by ring,hP,← mul_div_assoc,glideStationaryPoint_constant hα hα₁ hN ht hd]
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

end
end R532
