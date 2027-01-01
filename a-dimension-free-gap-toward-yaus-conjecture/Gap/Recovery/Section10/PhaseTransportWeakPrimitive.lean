module
public import Gap.Recovery.Section10.PhaseTransportWeakTrace
public import Gap.Recovery.WeakBivectorDerivative

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving TensorProduct
open scoped ContDiff Topology InnerProductSpace ENNReal TensorProduct
variable {n:ℕ}

theorem phase_killingCurrent_memLp (hn:0<n){R:Amb n→Amb n}(hR:MemLp R 2 (round n)):
    MemLp (killingCurrent R) 2 (round n):=by
  apply hR.norm.mono'
  · unfold killingCurrent
    let E:=Amb n ⊗[ℝ] Amb n
    let u:Amb n→Amb n×Amb n:=fun x=>(x,R x)
    have hu:AEStronglyMeasurable u (round n):=
      (continuous_id : Continuous (id : Amb n→Amb n)).aestronglyMeasurable.prodMk hR.aestronglyMeasurable
    let v:Amb n×Amb n→E:=fun z=>sphereBivector n z.1 z.2
    have hv:Continuous v:=sphereBivector_continuous (n:=n) continuous_fst continuous_snd
    have hm:AEStronglyMeasurable (v ∘ u) (round n):=hv.comp_aestronglyMeasurable hu
    exact hm
  · filter_upwards [round_support n] with x hx
    change ‖sphereBivector n x (R x)‖≤‖R x‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sphereBivector_norm_sq_le_unit hn hx (R x))

theorem phase_transport_weak_primitive (hn:2≤n){a l D B:ℝ}
    (ha:0<a)(hal:a≤l)(hl:l≤1)(hD:0≤D)(hB:0≤B)
    {R:Amb n→Amb n}(hR:MemLp R 2 (round n))
    (hDual:∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→
      (∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n R Y)^2≤D*(∫x,l⁻¹*‖Y x‖^2+hsSq (covD Y x)∂round n))
    {W:Amb n→ℝ}(hW:Integrable W (round n))(hW₀:0≤ᵐ[round n] W)
    (hJ:∀ᵐx∂round n,positiveHeatPrimitive n l W x≤ENNReal.ofReal B):
    (∫x,W x*‖∫t in a..l,fixedSpaceHeat n t (killingCurrent R) x‖^2∂round n)≤
      B/(1-Real.exp (-1))*(20*D):=by
  have hn₀:0<n:=by omega
  have hl₀:0<l:=ha.trans_le hal
  obtain ⟨U,hU,hRep,hE⟩:=phase_fixedSpace_annulus_energy hn₀ ha hal (phase_killingCurrent_memLp hn₀ hR)
  let E:=∫x,l⁻¹*‖U x‖^2+fixedSpaceGradientEnergy U x∂round n
  let Q:=∫x,⟪killingCurrent R x,U x⟫_ℝ∂round n
  have hE₀:0≤E:=integral_nonneg fun x=>add_nonneg (mul_nonneg (inv_nonneg.mpr hl₀.le) (sq_nonneg _)) ((by unfold fixedSpaceGradientEnergy; positivity : 0≤fixedSpaceGradientEnergy U x))
  have ht:=phase_killingCurrent_dual_weak hn hl₀ hD hDual hU
  have hI:Integrable (fun x=>(l⁻¹+4)*‖U x‖^2+2*fixedSpaceGradientEnergy U x) (round n):=
    round_integrable_of_continuous (((hU.continuous.norm.pow 2).const_mul _).add
      ((fixedSpaceGradientEnergy_continuous hU).const_mul _))
  have hI':Integrable (fun x=>5*(l⁻¹*‖U x‖^2+fixedSpaceGradientEnergy U x)) (round n):=
    (round_integrable_of_continuous (((hU.continuous.norm.pow 2).const_mul _).add
      (fixedSpaceGradientEnergy_continuous hU))).const_mul _
  have hInv:1≤l⁻¹:=by rw [←one_div,le_div_iff₀ hl₀,one_mul];exact hl
  have hh:Q^2≤D*(5*E):=by
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [←integral_const_mul]
    apply integral_mono hI hI'
    intro x
    have hG:=(by unfold fixedSpaceGradientEnergy; positivity : 0≤fixedSpaceGradientEnergy U x)
    nlinarith only [hG,mul_nonneg (by linarith :0≤l⁻¹-1) (sq_nonneg (‖U x‖))]
  change E≤2*Q at hE
  have hSq:=pow_le_pow_left₀ hE₀ hE 2
  have hBound:E≤20*D:=by
    rcases hE₀.eq_or_lt with h₀|h₀
    · rw [←h₀];positivity
    · apply le_of_not_gt
      intro hBad
      nlinarith only [hSq,hh,mul_pos h₀ (sub_pos.mpr hBad)]
  have hTrace:=phase_weak_positive_trace_fixedSpace hn₀ hW hW₀ hU hl₀ hB hJ
  have he:(∫ x,W x*‖∫t in a..l,fixedSpaceHeat n t (killingCurrent R) x‖^2∂round n)=
      ∫x,W x*‖U x‖^2∂round n:=by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [hRep x hx]
  rw [he]
  exact hTrace.trans (mul_le_mul_of_nonneg_left hBound (div_nonneg hB (by have h:=Real.exp_lt_one_iff.mpr (by norm_num :(-1:ℝ)<0);linarith)))
end YauGap.Recovery
