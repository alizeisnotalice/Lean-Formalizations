module
public import R604.ActualPlaneGraphMeasure
public import R604.ActualPlaneBallDilation

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def actualPlaneGraphFactor (n d:ℕ):ℝ≥0∞:=
  ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin d)):ℝ)*(n:ℝ)^d+1)

/-- Original Hausdorff disk average is bounded by the actual graph
coordinate integral with an ambient-only surface measure factor.
No regularity assumption on the individual x-slice is needed
for the positive extended integral majorant. -/
theorem actual_plane_graph_ball_majorant {n d:ℕ}{P:PlaneMatrix n}{e:Fin d↪Fin n}
    {J:Matrix (Fin n) (Fin d) ℝ}(hP:IsPlaneProjection d P)(hJ:ActualPlaneGraphChart P e J)
    {R:ℝ}(hR:0<R)(f:Ambient n→ℂ)(hf:Measurable f)(x:Ambient n):
    ENNReal.ofReal (planeAverage d P R f x)≤
      actualPlaneGraphFactor n d*(((ENNReal.ofReal R)^d)⁻¹*
        ∫⁻t in ball (0:Ambient d) R,ENNReal.ofReal ‖f (x-actualGraphLinear J t)‖):=by
  let μ:Measure (Ambient n):=(Measure.euclideanHausdorffMeasure d).restrict (planeRange P∩ball (0:Ambient n) R)
  let g:Ambient n→ℝ:=fun h=>‖f (x-h)‖
  let G:Ambient n→ℝ≥0∞:=fun h=>ENNReal.ofReal (g h)
  have hG:Measurable G:=((hf.comp (by fun_prop)).norm).ennreal_ofReal
  have hI:ENNReal.ofReal (∫h,g h∂μ)≤∫⁻h,G h∂μ:=by
    by_cases hi:Integrable g μ
    · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _=>norm_nonneg _))
    · rw [integral_undef hi,ENNReal.ofReal_zero]
      exact zero_le
  unfold planeAverage
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (pow_pos hR _),ENNReal.ofReal_pow hR.le]
  change ((ENNReal.ofReal R)^d)⁻¹*ENNReal.ofReal (∫h,g h∂μ)≤_
  apply (mul_le_mul' le_rfl hI).trans
  have hMass:∫⁻h,G h∂μ=ENNReal.ofReal (actualGraphLinear J).toLinearMap.normDet*
      ∫⁻t in (actualGraphLinear J) ⁻¹' ball (0:Ambient n) R,G (actualGraphLinear J t)∂volume:=by
    unfold μ
    rw [inter_comm (planeRange P),←Measure.restrict_restrict measurableSet_ball,actualGraphLinear_measure hP hJ]
    rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,←lintegral_indicator measurableSet_ball]
    rw [lintegral_map (hG.indicator measurableSet_ball) (actualGraphLinear J).continuous.measurable]
    have HE:(fun t:Ambient d=>(ball (0:Ambient n) R).indicator G (actualGraphLinear J t))=
        ((actualGraphLinear J) ⁻¹' ball (0:Ambient n) R).indicator (G∘actualGraphLinear J):=by
      funext t
      by_cases ht:actualGraphLinear J t∈ball (0:Ambient n) R
      · rw [indicator_of_mem ht,indicator_of_mem (show t∈(actualGraphLinear J) ⁻¹' ball (0:Ambient n) R from ht)];rfl
      · rw [indicator_of_notMem ht,indicator_of_notMem (show t∉(actualGraphLinear J) ⁻¹' ball (0:Ambient n) R from ht)]
    rw [HE,lintegral_indicator (measurableSet_ball.preimage (actualGraphLinear J).continuous.measurable)]
    rfl
  rw [hMass]
  have hSub:(actualGraphLinear J) ⁻¹' ball (0:Ambient n) R⊆ball (0:Ambient d) R:=by
    intro t ht
    change dist (actualGraphLinear J t) 0<R at ht
    change dist t 0<R
    simp only [dist_zero_right] at *
    exact (actualGraphLinear_norm_lower hJ t).trans_lt ht
  have hCoeff:=ENNReal.ofReal_le_ofReal (actualGraphLinear_normDet_bound J hJ.2.2)
  have hBall:=lintegral_mono_set (μ:=volume) (f:=G∘actualGraphLinear J) hSub
  calc
    _≤((ENNReal.ofReal R)^d)⁻¹*(actualPlaneGraphFactor n d*
        ∫⁻t in ball (0:Ambient d) R,G (actualGraphLinear J t)):=mul_le_mul' le_rfl (mul_le_mul' hCoeff hBall)
    _=_:=by ac_rfl

end
end R604
