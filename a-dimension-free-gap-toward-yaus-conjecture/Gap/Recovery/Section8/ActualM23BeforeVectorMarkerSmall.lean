module
public import Gap.Recovery.Section8.ActualM23BeforeScalarMarkerSmall
public import Gap.Recovery.Section8.ActualM23TransportMarkerVector
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Rough
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 6000000 in
theorem actual_M23_before_vector_marker_small (B:Transport.Range Q c C T){r δ M B₀ L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)(hδ:0<δ)(hM:0≤M)(hB₀:0≤B₀)
    {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
    {κ:Type*}[Fintype κ](b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:κ→ℝ→ℝ)(hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))(hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component b Y j t) (N j t))
    (G:ℝ→Lp ℝ 2 (weighted ρ))(hG:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,|G t x|≤B₀)
    (hGW:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,(G t x)^2≤M*Q.weight x)
    (F:ℝ→Amb n→ℝ)(Z:ℝ→Amb n→Amb n)(hF:Measurable (Function.uncurry F))(hZ:Measurable (Function.uncurry Z))
    (hRep:∀ᵐt∂logTime T,let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)
      (roundH2Value u : Amb n→ℝ)=ᵐ[round n]F t ∧ (roundH2Gradient u : Amb n→Amb n)=ᵐ[round n]Z t):
    let V t:=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x)
    (∫⁻t,((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V t x‖^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V t x‖^2)∂round n))∂logTime T)≤
      ENNReal.ofReal M*(ENNReal.ofReal (4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))/s)*ENNReal.ofReal (∑j,∫t,(N j t)^2∂logTime T)+
        ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent))*sourceCost Q T Y)+
      ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (4/s)*ENNReal.ofReal (∑j,∫t,(N j t)^2∂logTime T):=by
  intro V
  classical
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let v j t x:=s⁻¹*integrateHeat (r*t) τ (M20Component b Y j t) x
  have hv(j:κ):Measurable (Function.uncurry (v j)):=(M20_scalar_heat_joint pair r (M20Component.measurable b hY j)).const_mul s⁻¹
  let P j t:=∫⁻x,ENNReal.ofReal ((F t x)^2*v j t x^2)∂τ
  let R j t:=∫⁻x,ENNReal.ofReal (‖Z t x‖^2*v j t x^2)∂round n
  have hp(j:κ):Measurable (P j):=((hF.pow_const 2).mul ((hv j).pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  have hR(j:κ):Measurable (R j):=((hZ.norm.pow_const 2).mul ((hv j).pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  have heV(t:ℝ)(x:Amb n):‖V t x‖^2=∑j,(v j t x)^2:=M23ComponentsValue_norm_sq b _ _
  have heP(t:ℝ):(∫⁻x,ENNReal.ofReal ((F t x)^2*‖V t x‖^2)∂τ)=∑j,P j t:=by
    have hm(j:κ):Measurable (fun x=>ENNReal.ofReal ((F t x)^2*v j t x^2)):=((Measurable.of_uncurry_left hF).pow_const 2 |>.mul ((Measurable.of_uncurry_left (hv j)).pow_const 2)).ennreal_ofReal
    unfold P
    rw [←lintegral_finsetSum' _ (fun j _=>(hm j).aemeasurable)]
    apply lintegral_congr
    intro x
    rw [heV,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    try rfl
  have heR(t:ℝ):(∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V t x‖^2)∂round n)=∑j,R j t:=by
    have hm(j:κ):Measurable (fun x=>ENNReal.ofReal (‖Z t x‖^2*v j t x^2)):=(((Measurable.of_uncurry_left hZ).norm.pow_const 2).mul ((Measurable.of_uncurry_left (hv j)).pow_const 2)).ennreal_ofReal
    unfold R
    rw [←lintegral_finsetSum' _ (fun j _=>(hm j).aemeasurable)]
    apply lintegral_congr
    intro x
    rw [heV,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    try rfl
  have he:(∫⁻t,((∫⁻x,ENNReal.ofReal ((F t x)^2*‖V t x‖^2)∂τ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V t x‖^2)∂round n))∂μ)=∑j,∫⁻t,P j t+ENNReal.ofReal (δ*s)*R j t∂μ:=by
    simp_rw [heP,heR,Finset.mul_sum,←Finset.sum_add_distrib]
    have hm(j:κ):Measurable (fun t=>P j t+ENNReal.ofReal (δ*s)*R j t):=(hp j).add ((hR j).const_mul _)
    exact lintegral_finsetSum' _ (fun j _=>(hm j).aemeasurable)
  rw [he]
  have hSum:=M20Component.cost_sum (T:=T) Q B.hs b hY
  have hFi(j:κ):sourceCost Q T (M20Component b Y j)≠⊤:=by
    have hb:sourceCost Q T (M20Component b Y j)≤sourceCost Q T Y:=by
      rw [←hSum]
      exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b Y j)) (fun _ _=>bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top hFin hb
  rw [←hSum,ENNReal.ofReal_sum_of_nonneg (fun j _=>integral_nonneg (fun _=>sq_nonneg _)),Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have ht:=actual_M23_before_scalar_marker_small B hr hL B' hδ hM hB₀ (M20Component.measurable b hY j) (M20Component.central Q b hBand j) (hFi j) (N j) (hN j) (hDual j) G hG hGW
  refine le_trans ?_ ht
  apply lintegral_mono_ae
  filter_upwards [hRep] with t ht
  let U:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)
  have hp':P j t=∫⁻x,ENNReal.ofReal ((roundH2Value U x)^2*v j t x^2)∂τ:=by
    unfold P
    apply lintegral_congr_ae
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le ht.1] with x hx
    rw [←hx]
  have hr':R j t=∫⁻x,ENNReal.ofReal (‖roundH2Gradient U x‖^2*v j t x^2)∂round n:=by
    unfold R
    apply lintegral_congr_ae
    filter_upwards [ht.2] with x hx
    rw [←hx]
  rw [hp',hr']
end YauGap.Recovery
