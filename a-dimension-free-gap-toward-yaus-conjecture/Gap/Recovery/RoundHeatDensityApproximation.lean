module

public import Gap.Recovery.RoundDensityReciprocal
public import Gap.Recovery.RoundHeatVolumeApproximation
public import Gap.Angular.WeakHOneProduct
public import Gap.Angular.WeakSobolevProduct
public import Gap.Core.Transport.Add

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem continuous_field_ltwo {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {T : Amb n → V →L[ℝ] W} (hT : Continuous T)
    {F : ℕ → Amb n → V} {f : Amb n → V} (hF : ∀ j,MemLp (F j) 2 (round n)) (hf : MemLp f 2 (round n))
    (hL : Tendsto (fun j => ∫ x, ‖F j x-f x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x,‖T x (F j x)-T x (f x)‖^2 ∂round n) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) hT.continuousOn
  let L := lpFiber T hT.aestronglyMeasurable B hB
  let U (j : ℕ) := (hF j).toLp (F j)
  let u := hf.toLp f
  have hU : Tendsto U atTop (𝓝 u) := tendsto_toLp_of_norm_sq_difference hF hf hL
  have hRep (j : ℕ) : L (U j) =ᵐ[round n] fun x => T x (F j x) := by
    filter_upwards [lpFiber_ae T hT.aestronglyMeasurable B hB (U j),(hF j).coeFn_toLp] with x hx h
    exact hx.trans (congrArg (T x) h)
  have hu : L u =ᵐ[round n] fun x => T x (f x) := by
    filter_upwards [lpFiber_ae T hT.aestronglyMeasurable B hB u,hf.coeFn_toLp] with x hx h
    exact hx.trans (congrArg (T x) h)
  exact roundLp_sq_error_of_limit (L.continuous.tendsto u |>.comp hU) hRep hu

theorem round_smooth_multiplier_approx {F : ℕ → Amb n → ℝ} {f η : Amb n → ℝ}
    {df : Amb n → Amb n} (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hη : ContDiff ℝ ∞ η)
    (hf : MemLp f 2 (round n)) (hd : MemLp df 2 (round n))
    (hV : Tendsto (fun j => ∫ x, (F j x-f x)^2 ∂round n) atTop (𝓝 0))
    (hD : Tendsto (fun j => ∫ x, ‖gradS (F j) x-df x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ((F j*η) x-(f*η) x)^2 ∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, ‖gradS (F j*η) x-(η x • df x+f x • gradS η x)‖^2 ∂round n) atTop (𝓝 0) := by
  let μ := round n
  let T := fun x => η x • ContinuousLinearMap.id ℝ ℝ
  let S := fun x => η x • ContinuousLinearMap.id ℝ (Amb n)
  let V := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (Amb n) (ContinuousLinearMap.id ℝ ℝ)
  let R := fun x => V (gradS η x)
  have hTc : Continuous T := hη.continuous.smul continuous_const
  have hSc : Continuous S := hη.continuous.smul continuous_const
  have hRc : Continuous R := V.continuous.comp (contDiff_gradS hη).continuous
  have hTeq (x : Amb n) (a : ℝ) : T x a = a*η x := by
    change η x*a = a*η x
    exact mul_comm _ _
  have hSeq (x : Amb n) (v : Amb n) : S x v = η x • v := rfl
  have hR (x : Amb n) (a : ℝ) : R x a = a • gradS η x := rfl
  have hFl (j : ℕ) : MemLp (F j) 2 μ := memLp_roundSupport (round_support n) (hF j).continuous
  have hG (j : ℕ) : MemLp (gradS (F j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous
  have hm : Tendsto (fun j => ∫ x, ‖F j x-f x‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hV
  constructor
  · simpa only [hTeq,Real.norm_eq_abs,sq_abs,Pi.mul_apply] using continuous_field_ltwo hTc hFl hf hm
  · have hL := continuous_field_ltwo hSc hG hd hD
    have hR' := continuous_field_ltwo hRc hFl hf hm
    have hSl : MemLp (fun x => η x • df x) 2 μ := by
      obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hη.continuous.continuousOn
      exact memLp_round_bdd_smul hη.continuous.aestronglyMeasurable hd
        (hC.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
    have hRl : MemLp (fun x => f x • gradS η x) 2 μ := by
      obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) (contDiff_gradS hη).continuous.continuousOn
      apply hf.of_le_mul (hf.aestronglyMeasurable.smul (contDiff_gradS hη).continuous.aestronglyMeasurable)
      filter_upwards [hC] with x hx
      change ‖f x • gradS η x‖ ≤ C*‖f x‖
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hAS (j : ℕ) : MemLp (fun x => η x • gradS (F j) x) 2 μ :=
      memLp_roundSupport (round_support n) (hη.continuous.smul (contDiff_gradS (hF j)).continuous)
    have hAR (j : ℕ) : MemLp (fun x => F j x • gradS η x) 2 μ :=
      memLp_roundSupport (round_support n) ((hF j).continuous.smul (contDiff_gradS hη).continuous)
    have hOut := Transport.add_approx hAS hAR hSl hRl
      (by simpa only [hSeq] using hL)
      (by simpa only [hR] using hR')
    simpa only [Pi.add_apply,gradS_product_apply (hF _) hη] using hOut

/-- Conjugation by the physical density gives smooth charge
representatives and converges in both volume H¹ coordinates. -/
theorem round_density_heat_volumeHOne (hn : 0 < n) {ρ f : Amb n → ℝ}
    {df : Amb n → Amb n} (p : RoundDensityBounds ρ) (hρ : ContDiff ℝ ∞ ρ) (h : VolumeHOne f df) :
    let t := fun j : ℕ => ((j : ℝ)+1)⁻¹
    let F := fun j => heatApply (kernel n) (t j) (ρ*f) * densityReciprocal p
    (∀ j, 0 < t j ∧ ContDiff ℝ ∞ (F j)) ∧
      Tendsto (fun j => ∫ x, (F j x-f x)^2 ∂round n) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, ‖gradS (F j) x-df x‖^2 ∂round n) atTop (𝓝 0) := by
  intro t F
  let R := densityReciprocal p
  have hR := densityReciprocal_smooth p hρ
  let D := fun x => ρ x • df x+f x • gradS ρ x
  have hp : VolumeHOne (ρ*f) D := by
    simpa only [mul_comm ρ f] using volumeHOne_mul_smooth h hρ
  obtain ⟨hS,hM,hD⟩ := round_heat_approx_volumeHOne hn hp
  have hs (j : ℕ) : ContDiff ℝ ∞ (heatApply (kernel n) (t j) (ρ*f)) := (hS j).2
  have hProd := round_smooth_multiplier_approx hs hR hp.1 hp.2.1 hM hD
  have he (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      R x * ρ x = 1 :=
    (congrArg (· * ρ x) (densityReciprocal_eq p hx)).trans
      (inv_mul_cancel₀ ((p.lower_pos.trans_le (p.lower_le x hx)).ne'))
  have hV : ((ρ*f)*R) =ᵐ[round n] f := by
    filter_upwards [round_support n] with x hx
    change (ρ x*f x)*R x = f x
    calc
      (ρ x*f x)*R x = (R x*ρ x)*f x := by ring
      _ = _ := by rw [he x hx,one_mul]
  have hG : (fun x => R x • D x+(ρ*f) x • gradS R x) =ᵐ[round n] df := by
    filter_upwards [round_support n] with x hx
    change R x • (ρ x • df x+f x • gradS ρ x)+(ρ x*f x) • gradS R x = df x
    rw [smul_add,smul_smul,he x hx,one_smul,smul_comm (R x) (f x),mul_comm (ρ x),
      ← smul_smul,add_assoc,← smul_add,densityReciprocal_grad_cancel hn p hρ hx,smul_zero,add_zero]
  refine ⟨fun j => ⟨(hS j).1,(hs j).mul hR⟩, ?_,?_⟩
  · exact hProd.1.congr fun j => integral_congr_ae (hV.mono fun x hx => by rw [hx])
  · exact hProd.2.congr fun j => integral_congr_ae (hG.mono fun x hx => by
      change R x • D x+(ρ*f) x • gradS R x = df x at hx
      change ‖gradS (F j) x-(R x • D x+(ρ*f) x • gradS R x)‖^2 = ‖gradS (F j) x-df x‖^2
      rw [hx])

end YauGap.Recovery
