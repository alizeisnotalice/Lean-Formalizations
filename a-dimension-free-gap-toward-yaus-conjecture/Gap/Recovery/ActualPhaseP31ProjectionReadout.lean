module
public import Gap.Recovery.ActualPhaseP31M22BudgetRow
public import Gap.Core.Transfer.LineMoment
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer Comparison Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ w g:Amb n→ℝ}{A:Amb n→End n}

theorem actual_directionCost_congr (hn:0<n)(l:ℝ)(he:w=ᵐ[round n]g) :
    ∀ᵐx∂round n,∀a,directionCost hn l ρ A w x a=directionCost hn l ρ A g x a :=by
  filter_upwards [rotation_ae hn l.toNNReal he] with x hx
  have hT:tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x=
    tensorRotationHeat hn l.toNNReal (stressSource ρ A g) x:=by
    unfold tensorRotationHeat
    apply integral_congr_ae
    filter_upwards [hx] with z hz
    unfold rotateTensor stressSource
    rw [hz]
  intro a
  unfold directionCost
  rw [hT]

set_option maxHeartbeats 1300000 in
theorem actual_directionCost_integrable (hn:0<n){l:ℝ}(hl:0<l)
    (pair:SmoothPair ρ A)(hw:Measurable w)(hL:MemLp w 2 (round n))
    (hw0:0≤ᵐ[round n] w){d:Amb n→Amb n}(hd:MemLp d 2 (round n)) :
    Integrable (fun x=>directionCost hn l ρ A w x (d x)) (round n)∧
      (∀ᵐx∂round n,0≤directionCost hn l ρ A w x (d x)):=by
  let μ:=round n
  let Z:=tensorRotationHeat hn l.toNNReal (stressSource ρ A w)
  have hTm : Measurable (stressSource ρ A w):=(pair.1.continuous.measurable.mul hw).smul pair.2.1.continuous.measurable
  have hTL:MemLp (fun x=>Geometry.tensorCoordinates (stressSource ρ A w x)) 2 μ:=
    actual_projected_source_coordinate_memLp pair hL
  obtain ⟨M,hM⟩:=actual_tensor_heat_opBound hn hl hTm (hTL.integrable (by norm_num))
  have hZ : Measurable Z:=moving_tensor hn (measurable_const (a:=l)) measurable_id (hTm.comp measurable_snd)
  have hQ : AEStronglyMeasurable (fun x=>⟪Z x (d x),d x⟫_ℝ) μ :=
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hZ.aestronglyMeasurable.prodMk hd.aestronglyMeasurable)).inner hd.aestronglyMeasurable
  have hB : ∀ᵐx∂μ,‖⟪Z x (d x),d x⟫_ℝ‖≤max M 0*‖d x‖^2:=by
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hOp:‖Z x (d x)‖≤max M 0*‖d x‖:=((Z x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right hOp (norm_nonneg _)).trans_eq (by ring)
  have hI:Integrable (fun x=>directionCost hn l ρ A w x (d x)) μ:=
    ((hd.integrable_norm_pow (by norm_num)).const_mul (max M 0)).mono' hQ hB
  have hP:=rotation_ae hn l.toNNReal (actual_weak_source_fisher (dw:=fun _=>0) pair hw0 (ae_of_all _ fun _ _=>rfl)).positive
  refine ⟨hI,?_⟩
  filter_upwards [round_support n,hP] with x hx hp
  unfold directionCost
  rw [actual_tensor_heat_pair hn hl hTm (hTL.integrable (by norm_num)) hx]
  exact integral_nonneg_of_ae (hp.mono fun _ hy=>hy _)

set_option maxHeartbeats 1000000 in
theorem actual_P31_projected_lintegral (hn:0<n){l:ℝ}(hl:0<l)
    (pair:SmoothPair ρ A)(hw:Measurable w)(hL:MemLp w 2 (round n))
    (hw0:0≤ᵐ[round n] w)(he:w=ᵐ[round n]g)
    {d:Amb n→Amb n}(hd:MemLp d 2 (round n)) :
    let U:=tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A w)
    let q:=scalarRotationHeat hn l.toNNReal (ρ*w)
    (∫⁻x,ENNReal.ofReal (directionCost hn l ρ A g x (d x))∂round n)=
      ENNReal.ofReal (∫x,⟪projected U q x (d x),d x⟫_ℝ∂round n) :=by
  intro U q
  have hI:=actual_directionCost_integrable hn hl pair hw hL hw0 hd
  have hProj: (fun x=>directionCost hn l ρ A w x (d x))=ᵐ[round n]
      fun x=>⟪projected U q x (d x),d x⟫_ℝ:=(round_support n).mono fun x hx=>by
    change ⟪tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x (d x),d x⟫_ℝ=
      ⟪projected U q x (d x),d x⟫_ℝ
    rw [show projected U q x=tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x from actual_projected_heat_eq hn hl pair hw hL hx]
  rw [←integral_congr_ae hProj,ofReal_integral_eq_lintegral_ofReal hI.1 hI.2]
  apply lintegral_congr_ae
  filter_upwards [actual_directionCost_congr (ρ:=ρ) (A:=A) hn l he] with x hx
  rw [hx]
end YauGap.Recovery
