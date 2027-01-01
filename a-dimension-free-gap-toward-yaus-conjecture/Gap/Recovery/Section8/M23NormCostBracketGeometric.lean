module
public import Gap.Recovery.Section10.PhaseNormalGeometricSum

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving

set_option maxHeartbeats 2500000 in
theorem M23_norm_cost_bracket_geometric {κ:Type*}{n:ℕ}{E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E] (μ:Measure (Amb n)) [SFinite μ]
    (indices:Finset κ)(weight:κ→ℝ≥0∞)(T:ℝ)
    (u:ℕ→κ→ℝ→Amb n→E)
    (hu:∀j i,i∈indices→Measurable (Function.uncurry (fun t x=>ENNReal.ofReal (‖u j i t x‖^2))))
    {b:ℝ}(hb:0<b)(hb₁:b<1){A₀:ℝ≥0∞}
    (hBin:∀j,recoveryBracket indices weight T (fun i t=>∫⁻x,
      ENNReal.ofReal (‖u j i t x‖^2)∂μ)≤A₀*ENNReal.ofReal ((b^2)^j))
    (N:ℕ):
    recoveryBracket indices weight T (fun i t=>∫⁻x,ENNReal.ofReal (‖∑j∈Finset.range N,u j i t x‖^2)∂μ)≤A₀*ENNReal.ofReal ((1-b)⁻¹)^2:=by
  let τ:=μ
  let C:=(1-b)⁻¹
  let F j i t x:=ENNReal.ofReal (‖u j i t x‖^2)
  let W j i t:=∫⁻x,F j i t x∂τ
  have hC:0≤C:=inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)
  have hm(j:ℕ)(i:κ)(hi:i∈indices):Measurable (Function.uncurry (F j i)):=hu j i hi
  have hW(j:ℕ)(i:κ)(hi:i∈indices):Measurable (W j i):=(hm j i hi).lintegral_prod_right'
  let G i t:=ENNReal.ofReal C*(∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*W j i t)
  refine (recoveryBracket_mono_ae indices weight T (G:=G) ?_).trans ?_
  · intro i hi
    filter_upwards [] with t
    unfold G W
    have hFj(j:ℕ):Measurable (fun x=>F j i t x):=(hm j i hi).comp (measurable_const.prodMk measurable_id)
    have hWj(j:ℕ):Measurable (fun x=>ENNReal.ofReal ((b^j)⁻¹)*F j i t x):=(hFj j).const_mul _
    have he : (∑ j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*∫⁻x,F j i t x∂τ)=
        ∫⁻x,∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*F j i t x∂τ:=by
      rw [lintegral_finsetSum _ (fun j _=>hWj j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [lintegral_const_mul _ (hFj j)]
    rw [he,←lintegral_const_mul _ (Finset.measurable_sum _ (fun j _=>hWj j))]
    apply lintegral_mono_ae
    apply ae_of_all
    intro x
    have hP:=short_dyadic_weighted_sq (fun j=>u j i t x) hb hb₁ N
    refine (ENNReal.ofReal_le_ofReal hP).trans_eq ?_
    rw [ENNReal.ofReal_mul hC,
      ENNReal.ofReal_sum_of_nonneg (fun j _=>div_nonneg (sq_nonneg _) (pow_nonneg hb.le _))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    unfold F
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hb.le _))]
    congr 1
    ring
  · have hM j i (hi:i∈indices):Measurable (fun t=>ENNReal.ofReal ((b^j)⁻¹)*W j i t):=(hW j i hi).const_mul _
    unfold G
    rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*W j i t)
      (fun i hi=>Finset.measurable_sum _ (fun j _=>hM j i hi)),recoveryBracket_finset_sum _ _ _ _ _ (fun j _ i hi=>hM j i hi)]
    have hJ (j:ℕ):recoveryBracket indices weight T (fun i t=>ENNReal.ofReal ((b^j)⁻¹)*W j i t)≤A₀*ENNReal.ofReal (b^j):=by
      rw [recoveryBracket_const_mul _ _ _ (hW j)]
      refine (mul_le_mul' le_rfl (hBin j)).trans_eq ?_
      rw [mul_comm (ENNReal.ofReal ((b^j)⁻¹)),mul_assoc A₀,←ENNReal.ofReal_mul (pow_nonneg (sq_nonneg b) _)]
      congr 1
      rw [←pow_mul,show (2*j:ℕ)=j*2 by omega,pow_mul]
      field_simp
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum (fun j _=>hJ j))).trans ?_
    rw [←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun j _=>pow_nonneg hb.le _)]
    have hG := (summable_geometric_of_lt_one hb.le hb₁).sum_le_tsum (Finset.range N) (fun i _=>pow_nonneg hb.le i)
    rw [tsum_geometric_of_lt_one hb.le hb₁] at hG
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hG))).trans_eq ?_
    unfold C
    ring
end YauGap.Recovery
