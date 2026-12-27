module

public import R543.ActualSlabDilation
public import R543.SlabEnergy

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution R543.SlabContact
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem measurePower_ball_support {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {r:ℝ}(hr:0≤ r)(hμ:∀ᵐx∂μ,‖x‖≤ r)(m:ℕ):
    ∀ᵐx∂measurePower μ m,‖x‖≤(m:ℝ)*r :=by
  induction m with
  | zero=>simp [measurePower]
  | succ m ih=>
    change ∀ᵐx∂((measurePower μ m).prod μ).map (fun p:EVec d×EVec d=>p.1+p.2),
      ‖x‖≤((m+1:ℕ):ℝ)*r
    rw [ae_map_iff (by fun_prop) (measurableSet_le continuous_norm.measurable measurable_const)]
    have hMeas:MeasurableSet {p:EVec d×EVec d|‖p.1+p.2‖≤((m+1:ℕ):ℝ)*r}:=
      measurableSet_le (by fun_prop) measurable_const
    rw [Measure.ae_prod_iff_ae_ae hMeas]
    filter_upwards [ih] with x hx
    filter_upwards [hμ] with y hy
    refine (norm_add_le x y).trans ?_
    push_cast
    linarith

theorem positiveFrequency_kernel_near {d:ℕ}:
    ∃δ>0,∃c>0,∀x:EVec d,‖x‖≤δ→c≤ inverseKernel (positiveFrequency d 1) (fun _=>1) x :=by
  let f (x:EVec d):ℝ:=inverseKernel (positiveFrequency d 1) (fun _=>1) x
  have hC:Continuous f:=by
    unfold f
    simp_rw [positiveFrequency_inverseKernel]
    exact continuous_const.mul ((continuous_charFun.comp (by fun_prop)).norm.pow 2)
  have h0:0< f 0:=by
    unfold f
    rw [positiveFrequency_inverseKernel]
    have hM:0<(freqMass d 1).toReal:=ENNReal.toReal_pos (freqMass_pos d (by norm_num)).ne' (freqMass_ne_top d 1)
    have he:‖fourierMeasure (freqBall d 1) 0‖=(freqMass d 2).toReal:=by
      simp [fourierMeasure,charFun_zero,freqMass,freqBall,measureReal_def,Measure.restrict_apply]
    rw [he,ENNReal.toReal_inv]
    have hM2:0<(freqMass d 2).toReal:=ENNReal.toReal_pos (freqMass_pos d (by norm_num)).ne' (freqMass_ne_top d 2)
    positivity
  have hN:{x:EVec d|f 0/2< f x}∈𝓝 (0:EVec d):=hC.continuousAt (Ioi_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp hN
  refine ⟨δ/2,by positivity,f 0/2,by positivity,?_⟩
  intro x hx
  have hIn:x∈ball (0:EVec d) δ:=by rw [mem_ball,dist_zero_right];linarith
  exact (hδ' hIn).le

/-- Transform the physical measure, not the frequency measure. Near the
origin the actual positive inverse kernel controls the full restricted
mass, then its Jacobian supplies exactly one power of slab thickness. -/
theorem actual_slab_transformed_lower {d:ℕ}(σ τ:Measure (EVec d))[IsFiniteMeasure σ][IsFiniteMeasure τ]
    (hτ:τ≤σ)(T:EVec d→L[ℝ]EVec d)(m:ℕ){r c:ℝ}(hr:0< r)(hc:0< c)
    (hK:∀x:EVec d,‖x‖≤ 2*(m:ℝ)*r→c≤ inverseKernel (positiveFrequency d 1) (fun _=>1) x)
    (hSmall:∀ᵐx∂τ,‖T x‖≤ r):
    c*(τ.real univ)^(2*m)≤∫ξ,‖fourierMeasure (affineMeasure σ 0 T) ξ‖^(2*m) ∂positiveFrequency d 1 :=by
  let μ:=affineMeasure τ 0 T
  let ν:=affineMeasure σ 0 T
  let μm:=measurePower μ m
  letI:=positiveFrequency_finite (d:=d) (by norm_num :0<(1:ℝ))
  have hμ:∀ᵐx∂μ,‖x‖≤ r:=by
    unfold μ affineMeasure
    rw [ae_map_iff (by fun_prop) (measurableSet_le continuous_norm.measurable measurable_const)]
    simpa using hSmall
  have hSup:∀ᵐx∂μm,x∈closedBall (0:EVec d) ((m:ℝ)*r):=by
    filter_upwards [measurePower_ball_support μ hr.le hμ m] with x hx
    simpa [mem_closedBall,dist_zero_right] using hx
  let S:=closedBall (0:EVec d) ((m:ℝ)*r)
  have hLow:∀x∈S,∀y∈S,c≤ inverseKernel (positiveFrequency d 1) (fun _=>1) (x-y):=by
    intro x hx y hy
    apply hK
    have hxx:‖x‖≤(m:ℝ)*r:=by simpa [S,mem_closedBall,dist_zero_right] using hx
    have hyy:‖y‖≤(m:ℝ)*r:=by simpa [S,mem_closedBall,dist_zero_right] using hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hS:μm S=μm univ:=by
    have hR:μm.restrict S=μm:=Measure.restrict_eq_self_of_ae_mem hSup
    have he:=congrArg (fun η:Measure (EVec d)=>η univ) hR
    rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter] at he
  have hμMass:μ univ=τ univ:=by
    unfold μ affineMeasure
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  have hMass:μm.real S=(τ.real univ)^m:=by
    unfold Measure.real
    rw [hS,measurePower_univ,hμMass,ENNReal.toReal_pow]
  have hEnergy:=mass_sq_le_weighted_fourier_energy (positiveFrequency d 1) (fun _=>1) (integrable_const _)
    (positiveFrequency_kernel_nonneg d 1) μm S measurableSet_closedBall c hLow
  rw [hMass,←pow_mul,mul_comm m 2] at hEnergy
  have hDom:μ≤ν:=Measure.map_mono hτ (by fun_prop)
  refine hEnergy.trans ?_
  unfold weightedFourierEnergy
  simp only [μm,one_mul,fourierMeasure_finitePower,norm_pow,←pow_mul,mul_comm m 2]
  exact positiveFourierMoment_mono (R:=1) (by norm_num) μ ν hDom m

end
end R543.Actual
