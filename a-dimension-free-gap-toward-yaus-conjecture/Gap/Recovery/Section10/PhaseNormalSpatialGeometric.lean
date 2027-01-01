module
public import Gap.Recovery.Section10.PhaseNormalGeometricSum
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 2300000 in
theorem phase_normal_spatial_geometric {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {κ:Type*}(indices:Finset κ)(weight:κ→ℝ≥0∞)
    (u:ℕ→κ→Amb n→RoundBivector n)(hu:∀j i,i∈indices→Measurable (u j i))
    (V:κ→Amb n→ℝ)(hV:∀i∈indices,Measurable (V i))(hV₀:∀i∈indices,∀x,‖x‖=Real.sqrt n→0≤V i x)
    {b:ℝ}(hb:0<b)(hb₁:b<1){A₀:ℝ≥0∞}
    (hBin:∀j,(∑i∈indices,weight i*(∫⁻x,ENNReal.ofReal (V i x*roundBivectorStressQuad n A x (u j i x))∂weighted ρ))≤A₀*ENNReal.ofReal ((b^2)^j))
    (N:ℕ):
    (∑i∈indices,weight i*(∫⁻x,ENNReal.ofReal (V i x*roundBivectorStressQuad n A x (∑j∈Finset.range N,u j i x))∂weighted ρ))≤A₀*ENNReal.ofReal ((1-b)⁻¹)^2:=by
  let τ:=weighted ρ
  let C:=(1-b)⁻¹
  let F j i x:=ENNReal.ofReal (V i x*roundBivectorStressQuad n A x (u j i x))
  let W j i:=∫⁻x,F j i x∂τ
  have hC:0≤C:=inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)
  have hA:Continuous (fun (q:Amb n×RoundBivector n)=>roundBivectorStressQuad n A q.1 q.2):=by
    unfold roundBivectorStressQuad
    have hLine:Continuous (fun q:Amb n×RoundBivector n=>lineTensor q.2):=
      ((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp continuous_snd).clm_apply continuous_snd
    have hr:Continuous (fun q:Amb n×RoundBivector n=>(Real.sqrt (n:ℝ))⁻¹ • q.1):=(continuous_const (y:=(Real.sqrt (n:ℝ))⁻¹)).smul continuous_fst
    have hB:Continuous (fun q:Amb n×RoundBivector n=>bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • q.1) (complement A q.1)):=
      continuous_bivectorTensor (Heat.basis n) hr ((continuous_complement pair.2.1.continuous).comp continuous_fst)
    exact (continuous_snd.norm.pow 2).sub (hLine.inner hB)
  have hm(j:ℕ)(i:κ)(hi:i∈indices):Measurable (F j i):=
    ((hV i hi).mul (hA.measurable.comp (measurable_id.prodMk (hu j i hi)))).ennreal_ofReal
  let G i:=ENNReal.ofReal C*(∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*W j i)
  have hPoint(i:κ)(hi:i∈indices): (∫⁻x,ENNReal.ofReal (V i x*roundBivectorStressQuad n A x (∑j∈Finset.range N,u j i x))∂τ)≤G i:=by
    unfold G W
    have hFj(j:ℕ):Measurable (F j i):=hm j i hi
    have hWj(j:ℕ):Measurable (fun x=>ENNReal.ofReal ((b^j)⁻¹)*F j i x):=(hFj j).const_mul _
    have he : (∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*∫⁻x,F j i x∂τ)=
        ∫⁻x,∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*F j i x∂τ:=by
      rw [lintegral_finsetSum _ (fun j _=>hWj j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [lintegral_const_mul _ (hFj j)]
    rw [he,←lintegral_const_mul _ (Finset.measurable_sum _ (fun j _=>hWj j))]
    apply lintegral_mono_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hP:=mul_le_mul_of_nonneg_left (stressQuad_geometric_sum hn pair hx (fun j=>u j i x) hb hb₁ N) (hV₀ i hi x hx)
    refine (ENNReal.ofReal_le_ofReal hP).trans_eq ?_
    rw [mul_left_comm,ENNReal.ofReal_mul hC,Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (hV₀ i hi x hx)
        (div_nonneg (roundBivectorStressQuad_nonneg_le_norm hn pair hx _).1 (pow_nonneg hb.le _)))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    unfold F
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hb.le _))]
    congr 1
    ring
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (hPoint i hi)).trans ?_
  have hSwap:(∑i∈indices,weight i*G i)=ENNReal.ofReal C*(∑j∈Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*(∑i∈indices,weight i*W j i)):=by
    unfold G
    simp_rw [←mul_assoc,mul_comm _ (ENNReal.ofReal C),mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    ac_rfl
  rw [hSwap]
  have hJ(j:ℕ):ENNReal.ofReal ((b^j)⁻¹)*(∑i∈indices,weight i*W j i)≤A₀*ENNReal.ofReal (b^j):=by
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
