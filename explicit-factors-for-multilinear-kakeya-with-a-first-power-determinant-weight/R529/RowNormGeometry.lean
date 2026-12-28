module
public import R529.StepProjectedRows

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n d:ℕ}

lemma shiftAverage_smul (A:RadialMatrix n d)(s:ℝ)(x:Coord n)(c:ℝ)(v:Space n):
    shiftAverage A s x (c•v)=|c| *shiftAverage A s x v:=by
  unfold shiftAverage directionalSpeed
  simp_rw [map_smul,norm_smul,Real.norm_eq_abs]
  rw [integral_const_mul]

lemma shiftAverage_add_le (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v w:Space n):
    shiftAverage A s x (v+w)≤shiftAverage A s x v+shiftAverage A s x w:=by
  unfold shiftAverage
  rw [←integral_add (shiftAverage_integrable A hA hs x v) (shiftAverage_integrable A hA hs x w)]
  apply integral_mono (shiftAverage_integrable A hA hs x (v+w))
    ((shiftAverage_integrable A hA hs x v).add (shiftAverage_integrable A hA hs x w))
  intro z
  change directionalSpeed A (WithLp.toLp 2 (x+z)) (v+w)≤directionalSpeed A (WithLp.toLp 2 (x+z)) v+directionalSpeed A (WithLp.toLp 2 (x+z)) w
  unfold directionalSpeed
  rw [map_add]
  exact norm_add_le _ _

lemma shiftAverage_norm_bound (A:RadialMatrix n d)(hA:IsUnit A){s:ℝ}(hs:0<s)(x:Coord n)(v:Space n):
    shiftAverage A s x v≤‖v‖*(∑i:Fin n,shiftAverage A s x (coordinateUnit i)):=by
  by_cases hv:v=0
  · subst v; simp [shiftAverage,directionalSpeed]
  · let u:=‖v‖⁻¹•v
    have hp:0<‖v‖:=norm_pos_iff.mpr hv
    have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    have he:‖v‖•u=v:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    calc
      shiftAverage A s x v=‖v‖*shiftAverage A s x u:=by
        nth_rw 1 [←he]
        rw [shiftAverage_smul,abs_of_nonneg hp.le]
      _≤_:=mul_le_mul_of_nonneg_left (shiftAverage_coord_dom A hA hs x u hu) hp.le

lemma norm_le_coordinate_sum (v:Space n):‖v‖≤∑i:Fin n,|v i|:=by
  conv_lhs => rw [coordinateUnit_expansion v]
  apply (norm_sum_le _ _).trans
  exact le_of_eq (by simp [norm_smul,Real.norm_eq_abs,coordinateUnit_norm])

lemma rowNorm_coercive (A:RadialMatrix n d)(s:ℝ){a:ℝ}(ha:0≤a)(x:Coord n)(v:Space n):
    a*‖v‖≤rowNorm A s a x v:=
  (mul_le_mul_of_nonneg_left (norm_le_coordinate_sum v) ha).trans
    (le_add_of_nonneg_right (mul_nonneg gaussianAbsConstant_pos.le (shiftAverage_nonneg _ _ _ _)))

lemma rowNorm_smul (A:RadialMatrix n d)(s a:ℝ)(x:Coord n)(c:ℝ)(v:Space n):
    rowNorm A s a x (c•v)=|c| *rowNorm A s a x v:=by
  unfold rowNorm
  have h(i:Fin n):|(c•v) i|=|c| *|v i|:=abs_mul _ _
  simp_rw [h,←Finset.mul_sum,shiftAverage_smul]
  ring

lemma rowNorm_triangle (A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0≤a)(x:Coord n)(v w:Space n):
    rowNorm A s a x (v+w)≤rowNorm A s a x v+rowNorm A s a x w:=by
  unfold rowNorm
  have h:∑i:Fin n,|(v+w) i|≤∑i:Fin n,|v i|+∑i:Fin n,|w i|:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _=>abs_add_le _ _
  have H:=add_le_add (mul_le_mul_of_nonneg_left h ha)
      (mul_le_mul_of_nonneg_left (shiftAverage_add_le A hA hs x v w) gaussianAbsConstant_pos.le)
  linarith only [H]

def rowNormBound (A:RadialMatrix n d)(s a:ℝ)(x:Coord n):ℝ:=
  a*n+gaussianAbsConstant*(∑i:Fin n,shiftAverage A s x (coordinateUnit i))

lemma rowNormBound_nonneg (A:RadialMatrix n d)(s:ℝ){a:ℝ}(ha:0≤a)(x:Coord n):0≤rowNormBound A s a x:=
  add_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (mul_nonneg gaussianAbsConstant_pos.le (sum_nonneg fun _ _=>shiftAverage_nonneg _ _ _ _))

lemma rowNorm_le_bound (A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0≤a)(x:Coord n)(v:Space n):
    rowNorm A s a x v≤rowNormBound A s a x*‖v‖:=by
  have h:∑i:Fin n,|v i|≤n*‖v‖:=by
    calc
      _≤∑i:Fin n,‖v‖:=Finset.sum_le_sum fun i _=>by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      _=_:=by simp
  unfold rowNorm rowNormBound
  have H:=add_le_add (mul_le_mul_of_nonneg_left h ha)
    (mul_le_mul_of_nonneg_left (shiftAverage_norm_bound A hA hs x v) gaussianAbsConstant_pos.le)
  linarith only [H]

lemma rowNorm_continuous (A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0≤a)(x:Coord n):
    Continuous (rowNorm A s a x):=by
  let K:=rowNormBound A s a x
  have hK:0≤K:=rowNormBound_nonneg A s ha x
  apply (show LipschitzWith (Real.toNNReal K) (rowNorm A s a x) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ hK,abs_le]
  have h1:=rowNorm_triangle A hA hs ha x (v-w) w
  rw [sub_add_cancel] at h1
  have h2:=rowNorm_triangle A hA hs ha x (w-v) v
  rw [sub_add_cancel] at h2
  have H1:=rowNorm_le_bound A hA hs ha x (v-w)
  have H2:=rowNorm_le_bound A hA hs ha x (w-v)
  rw [norm_sub_rev w v] at H2
  exact ⟨by linarith only [h2,H2],by linarith only [h1,H1]⟩

lemma rowNorm_unitBall_compact (A:RadialMatrix n d)(hA:IsUnit A){s a:ℝ}(hs:0<s)(ha:0<a)(x:Coord n):
    IsCompact {v:Space n|rowNorm A s a x v≤1}:=by
  apply (isCompact_closedBall (0:Space n) a⁻¹).of_isClosed_subset
  · exact isClosed_le (rowNorm_continuous A hA hs ha.le x) continuous_const
  · intro v hv
    rw [Metric.mem_closedBall,dist_zero_right,←one_div]
    exact (le_div_iff₀ ha).mpr (by rw [mul_comm];exact (rowNorm_coercive A s ha.le x v).trans hv)

end
end R529
