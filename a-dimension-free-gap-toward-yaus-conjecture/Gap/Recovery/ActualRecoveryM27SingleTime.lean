module

public import Gap.Recovery.ActualRecoveryM27RemainderReceiver
public import Gap.Geometry.CommonWeakLowerRankLoads

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

set_option maxHeartbeats 1200000 in
/-- Physical single-time M:27 receiver for any genuine supported weak
source, with the small-r gain explicit in both lower-rank costs.
The curl bound is left as its actual Riesz norm, to be supplied by the
literal localized eta charge proof, not an unexplained assumption. -/
theorem actual_recovery_M27_supported_remainder
    (hn₂ : 2≤n) (Q : CommonPhysicalSources hn p pair s ι)
    {c C t T r : ℝ} (B : Transport.Range Q c C T)
    (ht : t∈Ioc 0 T) (hr : r∈Ioc 0 1) (hl₁ : r*t≤1)
    {g : Amb n→ℝ} {dg : Amb n→Amb n}
    (hg : Measurable g) (hd : Measurable dg)
    (hG : VolumeHOne g dg) (hF : MemLp (fun x=>ρ x*g x) 2 (round n))
    {D : ℝ} (hD : ∀ x,‖x‖=Real.sqrt n→|ρ x*g x|≤D)
    (hS : ∀ x,‖x‖=Real.sqrt n→x∉centralBand c C s Q.scale t→g x=0)
    (hZ : ∀ᵐ x ∂weighted ρ,Q.weight x=0→g x=0)
    (hI : Integrable (fun x=>g x^2/Q.weight x) (weighted ρ))
    (hdS : ∀ᵐ x ∂weighted ρ,x∉centralBand c C s Q.scale t→dg x=0)
    (hdZ : ∀ᵐ x ∂weighted ρ,Q.weight x=0→dg x=0)
    (hdI : Integrable (currentFisher A dg Q.weight) (weighted ρ)) :
    let hl := mul_pos hr.1 ht.1
    let P := normalChargeTensor ρ A g
    let U := closedRecoveryPrimitive hn hl.le hF
    let Z x := roundH2Hess U x+P x-tensorRotationHeat hn (r*t).toNNReal P x
    let F := roundWeakCurl hn (weakNormalChargeTensor hn pair hG) hl hl₁
    (∫ x,hsSq (Z x) ∂round n)≤126*(
      2*(Components.traceConstant C*s*r^(49/100:ℝ))*(∫ x,currentFisher A dg Q.weight x ∂weighted ρ)+
      9*(Components.traceConstant C*s*r^(49/100:ℝ))*Components.cost Q g+‖F‖^2) := by
  intro hl P U Z F
  let M := Components.traceConstant C*s*r^(49/100:ℝ)
  let E := ∫ x,currentFisher A dg Q.weight x ∂weighted ρ
  let G := Components.cost Q g
  obtain ⟨R,hR,-,-,hRp⟩ := common_weak_current_load B ht hr hd.aestronglyMeasurable hdS hdZ hdI
  obtain ⟨K,hK,-,hKp⟩ := common_weak_curvature_load B hn₂ ht hr hg.aestronglyMeasurable hS hZ hI
  have hK₀ : 0≤M := by
    unfold M
    exact mul_nonneg (mul_nonneg (Components.traceConstant_nonneg (B.hc.trans_le B.hcc).le) B.hs.le)
      (Real.rpow_nonneg hr.1.le _)
  have hE : 0≤E := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) ((Q.weight_bounded B.hs.le).1 x)
  have hG₀ := Components.cost_nonneg Q B.hs.le g
  have hR₂ : ‖R‖^2≤2*M*E := by
    change ‖R‖≤Real.sqrt (M*E)*Real.sqrt 2 at hR
    have hh := pow_le_pow_left₀ (norm_nonneg _) hR 2
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hK₀ hE),Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hh
    linarith only [hh]
  have hK₂ : ‖K‖^2≤9*M*G := by
    change ‖K‖≤3*Real.sqrt (M*G) at hK
    have hh := pow_le_pow_left₀ (norm_nonneg _) hK 2
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hK₀ hG₀)] at hh
    linarith only [hh]
  have hMain := actual_recovery_M27_remainder_receiver hn pair hg hG hF hl hl₁ hD R K hRp hKp
  change (∫ x,hsSq (Z x) ∂round n)≤126*(‖R‖^2+‖K‖^2+‖F‖^2) at hMain
  exact hMain.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hR₂ hK₂) le_rfl) (by norm_num))

end YauGap.Recovery
