module
public import Gap.Core.Rough.Physical
public import Gap.Core.Components.Scaled
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Rough
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
/- The weak scalar component of the original (M:20), derived from the
actual L2 moving-band M15 via the original M16. No smooth source assumption. -/
set_option maxHeartbeats 2200000 in
theorem actual_M20_weak_scalar_volume {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D>0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      {ι:Type*}{s T r:ℝ}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(hT:T≤1)(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
      {Y:ℝ→Amb n→ℝ}
      (hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
      (hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤),
      let V:=Transport.projected s r T ρ Y
      ∃ dV,VolumeHOne V dV ∧
      s*(∫ x,V x^2+‖dV x‖^2∂round n)≤D*r^(49/100:ℝ)*(sourceCost Q T Y).toReal:=by
  obtain ⟨D,hD,hM15⟩:=Rough.M15_sum (radius_nonneg c C)
  have hTr:=traceConstant_nonneg (hc.le.trans hcc)
  refine ⟨1+D*traceConstant C,by positivity,?_⟩
  intro n hn ρ A p pair ι s T r Q B hT hr hU Y hY hBand hFin V
  obtain ⟨g,hG⟩:=Rough.borel_exists B hY hBand
  let W:Window (commonMovingHeatLevel Q B.hs) T r:=⟨B.hT,hT,hr,hU⟩
  obtain ⟨N,hN,hFit,hVal⟩:=hG.dual B hFin hr
  obtain ⟨K,hK,hKV,hKBound⟩:=hM15 n hn (commonMovingHeatLevel Q B.hs) W (input ρ g)
    hG.input_meas (hG.square B hFin) (hG.near B) N hN hFit
  have hVeq:Components.value K=ᵐ[round n] fun x=>∫t,integrateHeat (r*t) (weighted ρ) (Y t) x∂logTime T:=
    hKV.trans ((hG.physical B hFin W).mono fun _ h=>h.2)
  obtain ⟨hSob,hEnergy⟩:=normalized_graph hK hVeq s
  refine ⟨s⁻¹ • Components.differential K,hSob,?_⟩
  change (s*(∫x,(s⁻¹ • (fun x=>∫t,integrateHeat (r*t) (weighted ρ) (Y t) x∂logTime T)) x^2+
      ‖(s⁻¹ • Components.differential K) x‖^2∂round n))≤_
  rw [hEnergy]
  have hEq:s*(s⁻¹)^2=s⁻¹:=by field_simp [B.hs.ne']
  rw [←mul_assoc,hEq]
  have hRR:=mul_le_mul_of_nonneg_left hKBound (inv_nonneg.mpr B.hs.le)
  rw [hVal] at hRR
  refine hRR.trans ?_
  have hE:s⁻¹*(D*(traceConstant C*s*r^(49/100:ℝ)*(sourceCost Q T Y).toReal))=
      D*traceConstant C*r^(49/100:ℝ)*(sourceCost Q T Y).toReal:=by field_simp [B.hs.ne']
  rw [hE]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith :D*traceConstant C≤1+D*traceConstant C)
      (Real.rpow_nonneg hr.1.le _)) ENNReal.toReal_nonneg
end YauGap.Recovery
