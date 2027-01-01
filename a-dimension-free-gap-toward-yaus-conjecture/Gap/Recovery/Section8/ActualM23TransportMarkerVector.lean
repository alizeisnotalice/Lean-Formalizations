module
public import Gap.Recovery.Section8.ActualM23TransportMarkerScalar
public import Gap.Recovery.Section8.ActualM20VectorVolume
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
  {κ:Type*}[Fintype κ]
def M23ComponentsValue (b:OrthonormalBasis κ ℝ E)(V:κ→Amb n→ℝ)(x:Amb n):E:=∑j,V j x • b j

theorem M23ComponentsValue_norm_sq (b:OrthonormalBasis κ ℝ E)(V:κ→Amb n→ℝ)(x:Amb n):
    ‖M23ComponentsValue b V x‖^2=∑j,(V j x)^2:=by
  classical
  have hCoord(j:κ):⟪b j,M23ComponentsValue b V x⟫_ℝ=V j x:=by
    unfold M23ComponentsValue
    rw [inner_sum]
    simp only [real_inner_smul_right,OrthonormalBasis.inner_eq_ite]
    simp
  have h:=b.sum_sq_norm_inner_right (M23ComponentsValue b V x)
  simp only [hCoord,Real.norm_eq_abs,sq_abs] at h
  exact h.symm

set_option maxHeartbeats 2100000 in
theorem actual_M23_transport_marker_components (hs:0<s){δ M B:ℝ}(hδ:0<δ)(hM:0≤M)(hB:0≤B)
    (G:Lp ℝ 2 (weighted ρ))(hG:∀ᵐx∂weighted ρ,|G x|≤B)(hGW:∀ᵐx∂weighted ρ,(G x)^2≤M*Q.weight x)
    (b:OrthonormalBasis κ ℝ E)(V:κ→Amb n→ℝ)(dV:κ→Amb n→Amb n)(hV:∀j,VolumeHOne (V j) (dV j))
    {K₁ K₂:ℝ≥0∞}(hK₁:(∑j,∫⁻x,‖V j x‖ₑ^2∂Q.law)≤K₁)
    (hK₂:ENNReal.ofReal (s*(∑j,∫x,‖dV j x‖^2∂round n))≤K₂):
    let U:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
    let F:=roundH2Value U
    let dF:=roundH2Gradient U
    let W:=M23ComponentsValue b V
    (∫⁻x,ENNReal.ofReal ((F x)^2*‖W x‖^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖dF x‖^2*‖W x‖^2)∂round n)≤
      ENNReal.ofReal M*K₁+ENNReal.ofReal (4*δ*B^2)*K₂:=by
  intro U F dF W
  let τ:=weighted ρ
  let μ:=round n
  have hVτ(j:κ):MemLp (V j) 2 τ:=(hV j).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hFτ:MemLp (⇑F) 2 τ:=(Lp.memLp F).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hA(j:κ):AEMeasurable (fun x=>ENNReal.ofReal ((F x)^2*(V j x)^2)) τ:=(hFτ.aestronglyMeasurable.aemeasurable.pow_const 2 |>.mul ((hVτ j).aestronglyMeasurable.aemeasurable.pow_const 2)).ennreal_ofReal
  have hB'(j:κ):AEMeasurable (fun x=>ENNReal.ofReal (‖dF x‖^2*(V j x)^2)) μ:=((Lp.aestronglyMeasurable dF).aemeasurable.norm.pow_const 2 |>.mul ((hV j).1.aestronglyMeasurable.aemeasurable.pow_const 2)).ennreal_ofReal
  have hTrace:(∫⁻x,ENNReal.ofReal ((F x)^2*‖W x‖^2)∂τ)=∑j,∫⁻x,ENNReal.ofReal ((F x)^2*(V j x)^2)∂τ:=by
    rw [←lintegral_finsetSum' _ (fun j _=>hA j)]
    apply lintegral_congr
    intro x
    unfold W
    rw [M23ComponentsValue_norm_sq,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hWedge:(∫⁻x,ENNReal.ofReal (‖dF x‖^2*‖W x‖^2)∂μ)=∑j,∫⁻x,ENNReal.ofReal (‖dF x‖^2*(V j x)^2)∂μ:=by
    rw [←lintegral_finsetSum' _ (fun j _=>hB' j)]
    apply lintegral_congr
    intro x
    unfold W
    rw [M23ComponentsValue_norm_sq,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [hTrace,hWedge,Finset.mul_sum,←Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun j _=>actual_M23_transport_marker_scalar (Q:=Q) hs hδ hM hB G hG hGW (hV j)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hs.le (integral_nonneg fun _=>sq_nonneg _)),←Finset.mul_sum]
  exact add_le_add (mul_le_mul' le_rfl hK₁) (mul_le_mul' le_rfl hK₂)
end YauGap.Recovery
