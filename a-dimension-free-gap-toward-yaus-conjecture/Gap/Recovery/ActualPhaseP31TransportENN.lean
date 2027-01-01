module
public import Gap.Recovery.ActualPhaseP31TransportMultiplier
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport TensorProduct
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct Interval
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s δ M D : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {X : CommonPhysicalSources hn p pair s ι}

theorem actual_P31_nonnegative_cost_lift {Ω:Type*}[MeasurableSpace Ω]
    {μ ν:Measure Ω}{f g:Ω→ℝ}{a b d s:ℝ}
    (ha:0≤a)(hb:0≤b)(hd:0≤d)(hs:0≤s)
    (hf:Integrable f μ)(hg:Integrable g ν)
    (hF:0≤ᵐ[μ]f)(hG:0≤ᵐ[ν]g)
    (h: (∫x,f x∂μ)≤a*(∫x,g x∂ν)+b*(s*d)) :
    (∫⁻x,ENNReal.ofReal (f x)∂μ)≤
      ENNReal.ofReal a*(∫⁻x,ENNReal.ofReal (g x)∂ν)+
        ENNReal.ofReal b*(ENNReal.ofReal s*ENNReal.ofReal d) :=by
  rw [←ofReal_integral_eq_lintegral_ofReal hf hF,←ofReal_integral_eq_lintegral_ofReal hg hG]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg_of_ae hG)) (mul_nonneg hb (mul_nonneg hs hd)),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,ENNReal.ofReal_mul hs]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_P31_transported_multiplier_ENN
    (hs:0<s)(hδ:0<δ)(hM:0≤M)(hD:0≤D) [IsFiniteMeasure (weighted ρ)]
    (G : Lp ℝ 2 (weighted ρ))
    (hG:∀ᵐx∂weighted ρ,|G x|≤M)
    (hGW:∀ᵐx∂weighted ρ,(G x)^2≤M*X.weight x)
    {U:Amb n→Amb n ⊗[ℝ] Amb n}(hU:ContDiff ℝ ∞ U)
    (hE:(∫x,fixedSpaceGradientEnergy U x∂round n)≤20*D) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
    (∫⁻x,ENNReal.ofReal (s*‖roundH2Gradient F x‖^2*‖s⁻¹ • U x‖^2)∂round n)≤
      ENNReal.ofReal (M/δ)*(∫⁻x,‖s⁻¹ • U x‖ₑ^2 ∂X.law)+
      ENNReal.ofReal (80*M^2)*(ENNReal.ofReal s⁻¹*ENNReal.ofReal D) :=by
  intro F
  let μ:=round n
  let V : Amb n→Amb n ⊗[ℝ] Amb n:=fun x=>s⁻¹ • U x
  have hVc:Continuous V:=hU.continuous.const_smul s⁻¹
  have hV:Continuous (fun x=>‖V x‖^2):=hVc.norm.pow 2
  obtain ⟨BB,hBB⟩:=norm_ae_bounded_round (round_support n) hV.continuousOn
  have hLeft:Integrable (fun x=>‖roundH2Gradient F x‖^2*‖V x‖^2) μ:=
    ((Lp.memLp (roundH2Gradient F)).integrable_norm_pow (by norm_num)).mul_bdd hV.aestronglyMeasurable hBB
  let _ : IsFiniteMeasure X.law:=law_finite X hs.le
  have hRight:Integrable (fun x=>‖V x‖^2) X.law:=
    Integrable.of_bound hV.aestronglyMeasurable BB
      (((withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le_smul p.weighted_le)).ae_le hBB)
  have hMlt:=actual_P31_transported_multiplier_row (X:=X) hs hδ hM hD G hG hGW hU hE
  let f x:=s*(‖roundH2Gradient F x‖^2*‖V x‖^2)
  let g x:=‖V x‖^2
  have h : (∫x,f x∂μ)≤(M/δ)*(∫x,g x∂X.law)+80*M^2*(s⁻¹*D):=by
    unfold f g
    rw [integral_const_mul,show s⁻¹*D=D/s by ring]
    exact hMlt
  have hB:=actual_P31_nonnegative_cost_lift (a:=M/δ) (b:=80*M^2) (d:=D) (s:=s⁻¹)
    (div_nonneg hM hδ.le) (by positivity) hD (inv_nonneg.mpr hs.le)
    (hLeft.const_mul s) hRight (ae_of_all _ fun _=>mul_nonneg hs.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (ae_of_all _ fun _=>sq_nonneg _) h
  convert hB using 2
  · funext x
    change ENNReal.ofReal (s*‖roundH2Gradient F x‖^2*‖V x‖^2)=ENNReal.ofReal (f x)
    congr 1
    unfold f
    ring
  · congr 1
    apply lintegral_congr
    intro x
    change ‖V x‖ₑ^2=ENNReal.ofReal (g x)
    unfold g
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
end YauGap.Recovery
