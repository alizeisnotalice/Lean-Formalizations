module

public import Gap.Recovery.WeakChargeLocalFieldEnergy
public import Gap.Recovery.WeakBivectorJet

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Heat Moving Selection Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem roundH2_difference_smooth_gradient (hf : ContDiff ℝ ∞ (f : Amb n → ℝ))
    (c : ℝ) (U : RoundDomain n) :
    roundH2Gradient (smoothRoundH2 (round n) (round_support n) f hf-c • U) =ᵐ[round n]
      fun x => gradS f x-c • roundH2Gradient U x := by
  let F := smoothRoundH2 (round n) (round_support n) f hf
  have h₁ := Lp.coeFn_sub (roundH2Gradient F) (c • roundH2Gradient U)
  have h₂ := Lp.coeFn_smul c (roundH2Gradient U)
  have h₃ : roundH2Gradient F =ᵐ[round n] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  filter_upwards [h₁,h₂,h₃] with x hx₁ hx₂ hx₃
  change roundH2Gradient (F-c • U) x = _
  rw [map_sub,map_smul,hx₁,Pi.sub_apply,hx₂,Pi.smul_apply,hx₃]

theorem roundH2_difference_smooth_hess (hf : ContDiff ℝ ∞ (f : Amb n → ℝ))
    (c : ℝ) (U : RoundDomain n) :
    roundH2Hess (smoothRoundH2 (round n) (round_support n) f hf-c • U) =ᵐ[round n]
      fun x => hessS f x-c • roundH2Hess U x := by
  let F := smoothRoundH2 (round n) (round_support n) f hf
  have h₁ := Lp.coeFn_sub (roundH2Hess F) (c • roundH2Hess U)
  have h₂ := Lp.coeFn_smul c (roundH2Hess U)
  have h₃ : roundH2Hess F =ᵐ[round n] hessS f := roundH2Hess_smooth_ae hf
  filter_upwards [h₁,h₂,h₃] with x hx₁ hx₂ hx₃
  change roundH2Hess (F-c • U) x = _
  rw [map_sub,map_smul,hx₁,Pi.sub_apply,hx₂,Pi.smul_apply,hx₃]

/-- The actual weak local subtraction on a measurable patch controls
the full fixed-bivector Hilbert derivative on that same patch. -/
theorem weak_local_field_volume (hn : 2 ≤ n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {f b g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hg : Measurable g)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
    {B : ℝ} (hB : ∀ x,‖x‖ = Real.sqrt n → |ρ x*g x| ≤ B)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1)
    {X : Set (Amb n)} (hAgree : ∀ᵐ x ∂(round n).restrict X,b x = g x) :
    let hn₀ : 0 < n := by omega
    let U := closedRecoveryPrimitive hn₀ ht.le hg₂
    let W := smoothRoundH2 (round n) (round_support n) f hf-s⁻¹ • U
    let Z := correctedTensor ρ A s f b
    let S := tensorRotationHeat hn₀ t.toNNReal (normalChargeTensor ρ A g)
    let R := fun x => roundH2Hess U x+normalChargeTensor ρ A g x-S x
    let φ := fun x => Real.sqrt t • sphereBivector n x (roundH2Gradient W x)
    let D := fun x i => Real.sqrt t • fixedBivectorJet x (roundH2Gradient W x) (roundH2Hess W x)
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)
    (s/t)*(∫ x in X,‖φ x‖^2 ∂round n)+s*(∫ x in X,∑ i,‖D x i‖^2 ∂round n) ≤
      8*(s*(∫ x in X,‖gradS f x‖^2 ∂round n)+s⁻¹*(∫ x,‖roundH2Gradient U x‖^2 ∂round n))+
        (6*t/s)*((∫ x in X,hsSq (Z x) ∂round n)+(∫ x,hsSq (R x) ∂round n)+(∫ x,hsSq (S x) ∂round n)) := by
  intro hn₀ U W Z S R φ D
  let μ := round n
  let ν := μ.restrict X
  have hνle : ν ≤ μ := Measure.restrict_le_self
  have hν : ν ≪ μ := Measure.absolutelyContinuous_of_le hνle
  let J := tensorCoordinatesCLM n
  have hV := roundH2_fixedBivector_jet hn₀ W (Real.sqrt t)
  have hφ : Integrable (fun x => ‖φ x‖^2) μ :=
    hV.1.integrable_norm_pow (p := 2) (by norm_num)
  have hD i : Integrable (fun x => ‖D x i‖^2) μ :=
    (hV.2.1 i).integrable_norm_pow (p := 2) (by norm_num)
  have hSum : Integrable (fun x => ∑ i,‖D x i‖^2) μ := integrable_finsetSum _ fun i _ => hD i
  obtain ⟨hS,hR,_⟩ := closedRecoveryTensorGeometry hn₀ h hg hB hg₂ ht
  have hZ : MemLp Z 2 μ := memLp_roundSupport (round_support n)
    (((contDiff_roundHess hf).continuous.const_smul s).add (continuous_normalChargeTensor h hb.continuous))
  have hZI : Integrable (fun x => hsSq (Z x)) μ := (J.comp_memLp' hZ).integrable_norm_pow (p := 2) (by norm_num)
  have hRI : Integrable (fun x => hsSq (R x)) μ := (J.comp_memLp' hR).integrable_norm_pow (p := 2) (by norm_num)
  have hSI : Integrable (fun x => hsSq (S x)) μ := (J.comp_memLp' hS).integrable_norm_pow (p := 2) (by norm_num)
  have hG : Integrable (fun x => ‖gradS f x‖^2) μ :=
    (Smoothing.round_param n).integrable ((contDiff_gradS hf).continuous.norm.pow 2)
  have hGU : Integrable (fun x => ‖roundH2Gradient U x‖^2) μ :=
    (Lp.memLp (roundH2Gradient U)).integrable_norm_pow (p := 2) (by norm_num)
  have hi₁ : Integrable (fun x => ‖gradS f x‖^2+(s⁻¹)^2*‖roundH2Gradient U x‖^2) ν :=
    (hG.add (hGU.const_mul _)).restrict
  have hi₂ : Integrable (fun x => hsSq (Z x)+hsSq (R x)+hsSq (S x)) ν :=
    ((hZI.add hRI).add hSI).restrict
  have hBound : (∫ x,(s/t)*‖φ x‖^2+s*(∑ i,‖D x i‖^2) ∂ν) ≤
      ∫ x,(8*s)*(‖gradS f x‖^2+(s⁻¹)^2*‖roundH2Gradient U x‖^2)+
        (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) ∂ν := by
    refine integral_mono_ae (((hφ.const_mul _).add (hSum.const_mul _)).restrict)
      ((hi₁.const_mul _).add (hi₂.const_mul _)) ?_
    filter_upwards [hν.ae_le (round_support n),hAgree,
      hν.ae_le (roundH2_difference_smooth_gradient hf s⁻¹ U),
      hν.ae_le (roundH2_difference_smooth_hess hf s⁻¹ U)] with x hx hLoc hGx hHx
    have hd := weak_charge_local_field_energy_pointwise hn (ρ := ρ) (A := A) (f := f) (U := U)
      hs ht ht₁ hx hLoc (S x)
    change (s/t)*‖Real.sqrt t • sphereBivector n x (roundH2Gradient W x)‖^2+
      s*(∑ i,‖Real.sqrt t • fixedBivectorJet x (roundH2Gradient W x) (roundH2Hess W x)
        (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)‖^2) ≤ _
    rw [hGx,hHx]
    dsimp only at hd
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using hd
  rw [integral_add (hφ.restrict.const_mul _) (hSum.restrict.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hG.restrict (hGU.restrict.const_mul _),integral_const_mul] at hBound
  have hZIν : Integrable (fun x => hsSq (Z x)) ν := hZI.restrict
  have hRIν : Integrable (fun x => hsSq (R x)) ν := hRI.restrict
  have hSIν : Integrable (fun x => hsSq (S x)) ν := hSI.restrict
  have hI₁ : Integrable (fun x => hsSq (Z x)+hsSq (R x)) ν := hZIν.add hRIν
  have hI₂ : (∫ x,hsSq (Z x)+hsSq (R x)+hsSq (S x) ∂ν) =
      (∫ x,hsSq (Z x) ∂ν)+(∫ x,hsSq (R x) ∂ν)+(∫ x,hsSq (S x) ∂ν) := by
    calc
      _ = (∫ x,hsSq (Z x)+hsSq (R x) ∂ν)+(∫ x,hsSq (S x) ∂ν) := integral_add hI₁ hSIν
      _ = _ := congrArg (fun a => a+(∫ x,hsSq (S x) ∂ν)) (integral_add hZIν hRIν)
  rw [hI₂] at hBound
  have hUG := integral_mono_measure hνle
    (ae_of_all _ fun _ => sq_nonneg _) hGU
  have hR' := integral_mono_measure hνle
    (ae_of_all _ fun x => sq_nonneg (‖Geometry.tensorCoordinates (R x)‖)) hRI
  have hS' := integral_mono_measure hνle
    (ae_of_all _ fun x => sq_nonneg (‖Geometry.tensorCoordinates (S x)‖)) hSI
  refine hBound.trans ?_
  apply add_le_add
  · have h₁ := mul_le_mul_of_nonneg_right hUG (show 0 ≤ 8*s*(s⁻¹)^2 by positivity)
    have hMul : 8*s*(s⁻¹)^2 = 8*s⁻¹ := by field_simp
    rw [hMul] at h₁
    have h₂ : (8*s)*((∫ x,‖gradS f x‖^2 ∂ν)+(s⁻¹)^2*(∫ x,‖roundH2Gradient U x‖^2 ∂ν)) =
        (8*s)*(∫ x,‖gradS f x‖^2 ∂ν)+(8*s⁻¹)*(∫ x,‖roundH2Gradient U x‖^2 ∂ν) := by
      rw [mul_add,← mul_assoc,hMul]
    rw [h₂]
    linarith only [h₁]
  · exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hR') hS') (by positivity)

end YauGap.Recovery
