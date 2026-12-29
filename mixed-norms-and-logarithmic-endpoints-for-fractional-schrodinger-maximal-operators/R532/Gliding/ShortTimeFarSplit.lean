module
public import R532.Gliding.ShortTimeLowBounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def shortNormalizedWave (α δ s γ N t r y:ℝ):ℂ:=
  (actualBesselWeight s γ 0 0 N y:ℂ)*actualPhaseExp (actualEnvelopePhase α (δ*r) t) y

def shortLowFullWave (α δ s γ N t r y:ℝ):ℂ:=
  shortLowWave α s γ N t y*actualPhaseExp (fun y=>δ*r*y) y

theorem shortNormalizedWave_split (α δ s γ N t r y:ℝ):
    shortNormalizedWave α δ s γ N t r y=
      shortLowFullWave α δ s γ N t r y+shortHighWave α δ s γ N t r y:=by
  unfold shortNormalizedWave shortLowFullWave shortLowWave shortHighWave shortScaledCutoffAmplitude shortTimeCutoff
    actualPhaseExp actualEnvelopePhase
  simp only [Bool.false_eq_true,if_false,if_true]
  push_cast
  rw [show ((δ:ℂ)*(r:ℂ)*(y:ℂ)+(t:ℂ)*((y^α:ℝ):ℂ))*Complex.I=
      (t:ℂ)*((y^α:ℝ):ℂ)*Complex.I+((δ:ℂ)*(r:ℂ)*(y:ℂ))*Complex.I by ring,Complex.exp_add]
  ring

theorem shortLowFullWave_limit {α:ℝ}(hα:0<α)(δ s γ N t r:ℝ):
    Tendsto (fun R:ℝ=>∫y in 0..R,shortLowFullWave α δ s γ N t r y) atTop
      (𝓝 (∫y in (0:ℝ)..4,shortLowFullWave α δ s γ N t r y)):=by
  have hF:Continuous (shortLowFullWave α δ s γ N t r):=by
    unfold shortLowFullWave
    exact (shortLowWave_continuous hα s γ N t).mul (by unfold actualPhaseExp;fun_prop)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with R hR
  change (∫y in (0:ℝ)..4,shortLowFullWave α δ s γ N t r y)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 4) (hF.intervalIntegrable 4 R)]
  have hZ:(∫y in (4:ℝ)..R,shortLowFullWave α δ s γ N t r y)=0:=by
    rw [←intervalIntegral.integral_zero (a:=4) (b:=R)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hR] at hy
    have H:shortScaledCutoffAmplitude false s γ N y=0:=
      (shortLowAmplitude_vanish (s:=s) (γ:=γ) (N:=N) (y:=y) ((by norm_num:(3:ℝ)<4).trans_le hy.1)).eq_of_nhds
    simp [shortLowFullWave,shortLowWave,H]
  rw [hZ,add_zero]

theorem shortNormalizedWave_physical (α δ s γ t x:ℝ){N y:ℝ}(hN:1≤N)(hy:0≤y):
    shortNormalizedWave α δ s γ N (t*N^α) (x*N) y=
      ((N^s*actualLogWeight γ 0 0 N:ℝ):ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ 0 0 t x (N*y):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hJ:0<actualJapanese (N*y):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  unfold shortNormalizedWave actualFractionalPhysicalRayIntegrand actualPhaseExp
  rw [actualBesselWeight_exact s γ 0 0 hN,Real.div_rpow hJ.le hN0.le,Real.rpow_neg hN0.le s,div_inv_eq_mul]
  dsimp only
  have hPhase:actualEnvelopePhase α (δ*(x*N)) (t*N^α) y=δ*x*(N*y)+t*|N*y|^α:=by
    unfold actualEnvelopePhase
    rw [abs_of_nonneg (mul_nonneg hN0.le hy),Real.mul_rpow hN0.le hy]
    ring
  rw [hPhase]
  push_cast
  ring

theorem shortNormalizedWave_rescale (α δ s γ t x:ℝ){N R:ℝ}(hN:1≤N)(hR:0≤R):
    (∫y in 0..R,shortNormalizedWave α δ s γ N (t*N^α) (x*N) y)=
      ((N^(s-1)*actualLogWeight γ 0 0 N:ℝ):ℂ)*(∫ξ in 0..N*R,actualFractionalPhysicalRayIntegrand α δ s γ 0 0 t x ξ):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  calc
    _=∫y in 0..R,((N^s*actualLogWeight γ 0 0 N:ℝ):ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ 0 0 t x (N*y):=by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hR] at hy
      exact shortNormalizedWave_physical α δ s γ t x hN hy.1
    _=_:=by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hN0.ne',mul_zero]
      simp only [Algebra.smul_def]
      rw [Real.rpow_sub hN0,Real.rpow_one]
      push_cast
      let I:ℂ:=∫ξ in 0..N*R,actualFractionalPhysicalRayIntegrand α δ s γ 0 0 t x ξ
      change ((N^s:ℝ):ℂ)*(actualLogWeight γ 0 0 N:ℂ)*((N:ℂ)⁻¹*I)=((N^s:ℝ):ℂ)/(N:ℂ)*(actualLogWeight γ 0 0 N:ℂ)*I
      ring

theorem shortPhysicalRay_split {α s N t x δ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hN:1≤N)
    (ht:|t| ≤1)(hx:0<x)(hδ:δ=1∨δ= -1)(γ:ℝ)
    (hHigh:Tendsto (fun R:ℝ=>∫y in 0..R,shortHighWave α δ s γ N (t*N^α) (x*N) y) atTop
      (𝓝 (actualImproperPositiveRay (shortHighWave α δ s γ N (t*N^α) (x*N))))):
    ((N^(s-1)*actualLogWeight γ 0 0 N:ℝ):ℂ)*actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ 0 0 t x)=
      (∫y in (0:ℝ)..4,shortLowFullWave α δ s γ N (t*N^α) (x*N) y)+
        actualImproperPositiveRay (shortHighWave α δ s γ N (t*N^α) (x*N)):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have HP:=actual_kernel_physical_ray_limit hα hα1 hs ht hx hδ γ 0 0
  have Hs:Tendsto (fun R:ℝ=>N*R) atTop atTop:=by
    simpa only [id_eq,mul_comm] using tendsto_id.atTop_mul_const hN0
  have H1:=((HP.comp Hs).const_mul ((N^(s-1)*actualLogWeight γ 0 0 N:ℝ):ℂ))
  have H1':Tendsto (fun R:ℝ=>∫y in 0..R,shortNormalizedWave α δ s γ N (t*N^α) (x*N) y) atTop
    (𝓝 (((N^(s-1)*actualLogWeight γ 0 0 N:ℝ):ℂ)*actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ 0 0 t x))):=by
    apply H1.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (shortNormalizedWave_rescale α δ s γ t x hN hR).symm
  have HL:Continuous (shortLowFullWave α δ s γ N (t*N^α) (x*N)):=by
    unfold shortLowFullWave
    exact (shortLowWave_continuous hα s γ N (t*N^α)).mul (by unfold actualPhaseExp;fun_prop)
  have HH:=shortHighWave_continuous hα δ s γ N (t*N^α) (x*N)
  have H2:=(shortLowFullWave_limit hα δ s γ N (t*N^α) (x*N)).add hHigh
  have H2':Tendsto (fun R:ℝ=>∫y in 0..R,shortNormalizedWave α δ s γ N (t*N^α) (x*N) y) atTop
    (𝓝 ((∫y in (0:ℝ)..4,shortLowFullWave α δ s γ N (t*N^α) (x*N) y)+actualImproperPositiveRay (shortHighWave α δ s γ N (t*N^α) (x*N)))):=by
    apply H2.congr'
    filter_upwards [] with R
    change ((∫y in 0..R,shortLowFullWave α δ s γ N (t*N^α) (x*N) y)+
      (∫y in 0..R,shortHighWave α δ s γ N (t*N^α) (x*N) y))=_
    rw [←intervalIntegral.integral_add (HL.intervalIntegrable _ _) (HH.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y _
    exact (shortNormalizedWave_split α δ s γ N (t*N^α) (x*N) y).symm
  exact tendsto_nhds_unique H1' H2'

end
end R532
