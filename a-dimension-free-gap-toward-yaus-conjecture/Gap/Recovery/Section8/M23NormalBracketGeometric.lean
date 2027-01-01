module
public import Gap.Recovery.Section10.PhaseNormalGeometricSum

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving

set_option maxHeartbeats 2500000 in
theorem M23_normal_bracket_geometric {κ:Type*}{n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    (indices:Finset κ)(weight:κ→ℝ≥0∞)(T:ℝ)
    (u:ℕ→κ→ℝ→Amb n→RoundBivector n)
    (hu:∀j i,i∈indices→Measurable (Function.uncurry (u j i)))
    (V:κ→ℝ→Amb n→ℝ)(hV:∀i∈indices,Measurable (Function.uncurry (V i)))
    (hV₀:∀i∈indices,∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,0≤V i t x)
    {b:ℝ}(hb:0<b)(hb₁:b<1){A₀:ℝ≥0∞}
    (hBin:∀j,recoveryBracket indices weight T (fun i t=>∫⁻x,
      ENNReal.ofReal (V i t x*roundBivectorStressQuad n A x (u j i t x))∂weighted ρ)≤A₀*ENNReal.ofReal ((b^2)^j))
    (N:ℕ):
    recoveryBracket indices weight T (fun i t=>∫⁻x,ENNReal.ofReal (V i t x*
      roundBivectorStressQuad n A x (∑j∈Finset.range N,u j i t x))∂weighted ρ)≤A₀*ENNReal.ofReal ((1-b)⁻¹)^2:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let C:=(1-b)⁻¹
  let F j i t x:=ENNReal.ofReal (V i t x*roundBivectorStressQuad n A x (u j i t x))
  let W j i t:=∫⁻x,F j i t x∂τ
  have hC:0≤C:=inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)
  have hA:Continuous (fun (q:Amb n×RoundBivector n)=>roundBivectorStressQuad n A q.1 q.2):=by
    unfold roundBivectorStressQuad
    have hLine:Continuous (fun q:Amb n×RoundBivector n=>lineTensor q.2):=
      ((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp continuous_snd).clm_apply continuous_snd
    have hr:Continuous (fun q:Amb n×RoundBivector n=>(Real.sqrt (n:ℝ))⁻¹ • q.1):=(continuous_const (y:=(Real.sqrt (n:ℝ))⁻¹)).smul continuous_fst
    have hB:Continuous (fun q:Amb n×RoundBivector n=>bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • q.1) (complement A q.1)):=
      continuous_bivectorTensor (Heat.basis n) hr ((continuous_complement pair.2.1.continuous).comp continuous_fst)
    exact (continuous_snd.norm.pow 2).sub (hLine.inner hB)
  have hm(j:ℕ)(i:κ)(hi:i∈indices):Measurable (Function.uncurry (F j i)):=
    ((hV i hi).mul (hA.measurable.comp (measurable_snd.prodMk (hu j i hi)))).ennreal_ofReal
  have hW(j:ℕ)(i:κ)(hi:i∈indices):Measurable (W j i):=(hm j i hi).lintegral_prod_right'
  let G i t:=ENNReal.ofReal C*(∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*W j i t)
  refine (recoveryBracket_mono_ae indices weight T (G:=G) ?_).trans ?_
  · intro i hi
    filter_upwards [hV₀ i hi] with t hv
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
    filter_upwards [pair.2.2.1.2.1,hv] with x hx hVx
    have hP:=mul_le_mul_of_nonneg_left (stressQuad_geometric_sum hn pair hx (fun j=>u j i t x) hb hb₁ N) hVx
    refine (ENNReal.ofReal_le_ofReal hP).trans_eq ?_
    rw [mul_left_comm,ENNReal.ofReal_mul hC,Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hVx
        (div_nonneg (roundBivectorStressQuad_nonneg_le_norm hn pair hx _).1 (pow_nonneg hb.le _)))]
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
