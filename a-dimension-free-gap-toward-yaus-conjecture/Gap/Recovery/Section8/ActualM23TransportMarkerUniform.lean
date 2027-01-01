module
public import Gap.Recovery.Section8.ActualM23TransportMarkerVector
public import Gap.Recovery.Section8.ActualM20VectorVolume
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2600000 in
theorem actual_M23_transport_marker_uniform {c C M B₀ δ:ℝ}(hc:0<c)(hcc:c≤C)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ):
    ∃ D≥0,∀{n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T)(hT:T≤1){r:ℝ}(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
      {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
      {κ:Type*}[Fintype κ](b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
      (G:Lp ℝ 2 (weighted ρ))(hG:∀ᵐx∂weighted ρ,|G x|≤B₀)(hGW:∀ᵐx∂weighted ρ,(G x)^2≤M*Q.weight x),
      let U:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm G
      let V:=M23ComponentsValue b (fun j=>Transport.projected s r T ρ (M20Component b Y j))
      (∫⁻x,ENNReal.ofReal ((roundH2Value U x)^2*‖V x‖^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖roundH2Gradient U x‖^2*‖V x‖^2)∂round n)≤
        ENNReal.ofReal (D*r^(49/100:ℝ))*sourceCost Q T Y:=by
  obtain ⟨D,hD,hVol⟩:=actual_M20_vector_volume hc hcc
  let C₁:=transportConstant C*residence c C
  have hC₁:0≤C₁:=by unfold C₁ transportConstant massConstant;have hC:=hc.trans_le hcc;have hR:=residence_nonneg hc hcc;positivity
  let K:=M*C₁+4*δ*B₀^2*D
  refine ⟨K,by positivity,?_⟩
  intro n hn ρ A s T p pair ι Q B hT r hr hU E _ _ _ _ _ κ _ b Y hY hBand hFin G hG hGW U V
  classical
  let v j:=Transport.projected s r T ρ (M20Component b Y j)
  obtain ⟨dv,hdv,hEner⟩:=hVol hn Q B hT hr hU b hY hBand hFin
  have hPow:r^(2*Comparison.gainExponent)≤r^(49/100:ℝ):=by
    unfold Comparison.gainExponent
    exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by norm_num)
  have hSum:=M20Component.cost_sum (T:=T) Q B.hs b hY
  have hF(j:κ):sourceCost Q T (M20Component b Y j)≠⊤:=by
    have hb:sourceCost Q T (M20Component b Y j)≤sourceCost Q T Y:=by
      rw [←hSum]
      exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b Y j)) (fun _ _=>bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top hFin hb
  have hTr:(∑j,∫⁻x,‖v j x‖ₑ^2∂Q.law)≤ENNReal.ofReal (C₁*r^(49/100:ℝ))*sourceCost Q T Y:=by
    refine (Finset.sum_le_sum fun j _=>(M20_trace B hr (M20Component.measurable b hY j).aestronglyMeasurable (M20Component.central Q b hBand j) (hF j)).2).trans ?_
    rw [←Finset.mul_sum,hSum]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPow hC₁)) le_rfl
  have hGrad:s*(∑j,∫x,‖dv j x‖^2∂round n)≤D*r^(49/100:ℝ)*(sourceCost Q T Y).toReal:=by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>?_ ) B.hs.le) hEner
    have h₁:Integrable (fun x=>(v j x)^2) (round n):=(hdv j).1.integrable_sq
    have h₂:Integrable (fun x=>‖dv j x‖^2) (round n):=(hdv j).2.1.integrable_norm_pow (p:=2) (by norm_num)
    rw [integral_add h₁ h₂]
    exact le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)
  have hGrad':ENNReal.ofReal (s*(∑j,∫x,‖dv j x‖^2∂round n))≤ENNReal.ofReal (D*r^(49/100:ℝ))*sourceCost Q T Y:=by
    refine (ENNReal.ofReal_le_ofReal hGrad).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hD.le (Real.rpow_nonneg hr.1.le _)),ENNReal.ofReal_toReal hFin]
  have hMain:=actual_M23_transport_marker_components (Q:=Q) B.hs hδ hM hB₀ G hG hGW b v dv hdv hTr hGrad'
  refine hMain.trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←add_mul,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (by positivity :0≤4*δ*B₀^2),←ENNReal.ofReal_add (mul_nonneg hM (mul_nonneg hC₁ (Real.rpow_nonneg hr.1.le _))) (mul_nonneg (by positivity) (mul_nonneg hD.le (Real.rpow_nonneg hr.1.le _)))]
  congr 1;unfold K;ring
end YauGap.Recovery
