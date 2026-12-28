module
public import R545.ActualSharpFrequencyBase
public import R543.ActualSlabDilation
public import R545.ActualFejerFourier

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000

def sharpNormal (d:ℕ):EVec (d+1):=graphAppend 0 1

theorem sharpNormal_norm (d:ℕ):‖sharpNormal d‖=1:=by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  unfold sharpNormal
  rw[graphAppend_norm_sq,norm_zero]
  norm_num

def sharpFreqDilation (d:ℕ)(r:ℝ):EVec (d+1) →L[ℝ] EVec (d+1):=
  slabDilation (sharpNormal d) r ((1000*r)⁻¹)

theorem sharpFreqDilation_det {d:ℕ}{r:ℝ}(hr:0 < r):
    (LinearMap.det (sharpFreqDilation d r).toLinearMap)⁻¹=1000^(d+1)*r^(d+2):=by
  rw[sharpFreqDilation,slabDilation_det _ (sharpNormal_norm d) hr,inv_div,div_eq_mul_inv,inv_pow,inv_inv,mul_pow,pow_succ r (d+1)]
  ring

theorem sharpFreqDilation_det_ne {d:ℕ}{r:ℝ}(hr:0 < r):
    LinearMap.det (sharpFreqDilation d r).toLinearMap≠0:=by
  rw[sharpFreqDilation,slabDilation_det _ (sharpNormal_norm d) hr]
  positivity

theorem sharpFreqDilation_norm {d:ℕ}{r:ℝ}(hr:0 < r)(hr1:r ≤ 1):
    ‖sharpFreqDilation d r‖≤(1000*r^2)⁻¹:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (slabDilation_norm_bound (sharpNormal d) x (sharpNormal_norm d) hr hr1 (by positivity:0≤(1000*r)⁻¹)).trans_eq ?_
  congr 1
  field_simp[hr.ne']

theorem sharpFreqDilation_graph_norm {d:ℕ}{r:ℝ}(hr:0 < r)(hr1:r ≤ 1)(x:EVec d)(hx:‖x‖≤r):
    ‖sharpFreqDilation d r (paraboloidMap x)‖≤3/1000:=by
  have hNorm:‖paraboloidMap x‖≤2*r:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw[paraboloidMap,graphMap,graphAppend_norm_sq]
    have h1:‖x‖^2 ≤ r^2:=pow_le_pow_left₀ (norm_nonneg _) hx 2
    have h2:‖x‖^2 ≤ r:=h1.trans (by nlinarith)
    nlinarith [pow_le_pow_left₀ (sq_nonneg ‖x‖) h2 2]
  have hVert:|⟪sharpNormal d,paraboloidMap x⟫|≤r*r:=by
    rw[sharpNormal,paraboloidMap,graphMap,graphAppend_inner_both,inner_zero_left,zero_add,one_mul,abs_of_nonneg (sq_nonneg _)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2]
  have H:=slabDilation_small (sharpNormal d) (paraboloidMap x) (sharpNormal_norm d)
    hr hr1 (by positivity:0≤(1000*r)⁻¹) hNorm hVert
  exact H.trans_eq (by field_simp[hr.ne'];ring)

def sharpFreqTest (d:ℕ)(r:ℝ):Measure (EVec (d+1)):=
  (sharpFreqBase (d+1)).map (sharpFreqDilation d r).adjoint

theorem sharpFreqTest_probability (d:ℕ)(r:ℝ):IsProbabilityMeasure (sharpFreqTest d r):=by
  letI:=sharpFreqBase_probability (d+1)
  exact (Measure.isProbabilityMeasure_map_iff (sharpFreqDilation d r).adjoint.continuous.aemeasurable).2 inferInstance

def sharpFreqTestConst (d:ℕ):ℝ:=((freqMass (d+1) 2).toReal)⁻¹*1000^(d+1)

theorem sharpFreqTestConst_pos (d:ℕ):0 < sharpFreqTestConst d:=by
  unfold sharpFreqTestConst
  have H:0<(freqMass (d+1) 2).toReal:=ENNReal.toReal_pos (freqMass_pos _ (by norm_num)).ne' (freqMass_ne_top _ _)
  positivity

theorem sharpFreqTest_dominated {d:ℕ}{r:ℝ}(hr:0 < r)(hr1:r ≤ 1):
    sharpFreqTest d r ≤ ENNReal.ofReal (sharpFreqTestConst d*r^(d+2))•volume.restrict (ball 0 (r⁻¹^2)):=by
  let A:=sharpFreqDilation d r
  let C:ℝ:=(1000*r^2)⁻¹
  let W:ℝ≥0∞:=(freqMass (d+1) 2)⁻¹
  have H:=adjoint_restricted_volume_map_le A (sharpFreqDilation_det_ne hr) (R:=4) (C:=C)
    (by norm_num) (sharpFreqDilation_norm hr hr1)
  have hMap:=Measure.map_mono (sharpFreqBase_dominated (d+1)) A.adjoint.continuous.measurable
  rw[Measure.map_smul _ A.adjoint.continuous.aemeasurable] at hMap
  have hSub:closedBall (0:EVec (d+1)) (C*4)⊆ball 0 (r⁻¹^2):=by
    apply closedBall_subset_ball
    dsimp[C]
    rw[inv_pow]
    field_simp [hr.ne'] <;> nlinarith
  refine hMap.trans ?_
  apply Measure.le_iff.mpr
  intro S hS
  have H' := Measure.le_iff.mp H S hS
  rw[smul_apply,smul_eq_mul] at H'
  rw[smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  refine (mul_le_mul_right H' _).trans ?_
  rw[←mul_assoc,sharpFreqDilation_det hr,abs_of_nonneg (by positivity)]
  have hW:W=ENNReal.ofReal ((freqMass (d+1) 2).toReal)⁻¹:=by
    dsimp[W];rw[ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (freqMass_pos _ (by norm_num)).ne' (freqMass_ne_top _ _)),
      ENNReal.ofReal_toReal (freqMass_ne_top _ _)]
  change (W*ENNReal.ofReal (1000^(d+1)*r^(d+2)))*((volume:Measure (EVec (d+1))).restrict (closedBall 0 (C*4))) S≤_
  rw[show W*ENNReal.ofReal (1000^(d+1)*r^(d+2))=ENNReal.ofReal (sharpFreqTestConst d*r^(d+2)) from by
    rw[hW,←ENNReal.ofReal_mul (by positivity),sharpFreqTestConst];congr 1;ring]
  exact mul_le_mul_right ((Measure.restrict_mono hSub le_rfl) S) _

theorem sharpFreqTest_kernel_nonneg (d:ℕ)(r:ℝ)(z:EVec (d+1)):
    0 ≤ inverseKernel (sharpFreqTest d r) (fun _=>1) z:=by
  letI:=sharpFreqBase_probability (d+1)
  rw[sharpFreqTest,actual_inverseKernel_adjoint_map]
  exact sharpFreqBase_kernel_nonneg _ _

theorem sharpFreqTest_kernel_graph {d:ℕ}{r:ℝ}(hr:0 < r)(hr1:r ≤ 1)(x:EVec d)(hx:‖x‖≤r):
    1/4 ≤ inverseKernel (sharpFreqTest d r) (fun _=>1) (paraboloidMap x):=by
  letI:=sharpFreqBase_probability (d+1)
  rw[sharpFreqTest,actual_inverseKernel_adjoint_map]
  exact sharpFreqBase_kernel_near _ _ (sharpFreqDilation_graph_norm hr hr1 x hx)

end
end R545.Actual
