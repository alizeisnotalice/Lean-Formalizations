module

public import Gap.Geometry.TensorGradientTrace
public import Gap.Geometry.TensorHeatJensen

/-! # Uniform propagation of the rough heat covariant gradient -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem covDTensor_add_smul {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (a b : ℝ) (x u : Amb n) :
    covDTensor (fun y => a • V y + b • W y) x u =
      a • covDTensor V x u + b • covDTensor W x u := by
  have hV' : ContDiff ℝ ∞ (a • V) := hV.const_smul a
  have hW' : ContDiff ℝ ∞ (b • W) := hW.const_smul b
  change covDTensor (a • V + b • W) x u = _
  rw [covDTensor_add_field hV' hW',covDTensor_smul_field,covDTensor_smul_field]

private theorem hsSq_smul_mix_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : End n) : hsSq (a • U + (-b) • V) ≤ (a+b)*(a*hsSq U+b*hsSq V) := by
  let J := tensorCoordinates (n := n)
  have hNorm : ‖a • J U + (-b) • J V‖ ≤ a*‖J U‖+b*‖J V‖ := by
    have h := norm_add_le (a • J U) ((-b) • J V)
    rwa [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg ha,abs_of_nonneg hb] at h
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hAlg : (a*‖J U‖+b*‖J V‖)^2 ≤ (a+b)*(a*‖J U‖^2+b*‖J V‖^2) := by
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖J U‖-‖J V‖))]
  unfold hsSq
  change ‖J (a • U+(-b) • V)‖^2 ≤ _
  rw [map_add,map_smul,map_smul]
  exact hSq.trans hAlg

private theorem tensorGradientSq_smul_mix_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    tensorGradientSq (fun y => a • V y + (-b) • W y) x ≤
      (a+b)*(a*tensorGradientSq V x+b*tensorGradientSq W x) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold tensorGradientSq
  simp only
  simp_rw [covDTensor_add_smul hV hW a (-b)]
  calc
    _ ≤ ∑ i, (a+b)*(a*hsSq (covDTensor V x (e i)) + b*hsSq (covDTensor W x (e i))) :=
      Finset.sum_le_sum (fun i _ => hsSq_smul_mix_le ha hb _ _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      rfl


private theorem scalarRotationHeat_mul_const (hn : 0 < n) (t : NNReal)
    (a : ℝ) (f : Amb n → ℝ) (x : Amb n) :
    scalarRotationHeat hn t (fun y => a*f y) x = a*scalarRotationHeat hn t f x := by
  unfold scalarRotationHeat
  exact integral_const_mul _ _

private theorem scalarRotationHeat_mono_round (hn : 0 < n) (t : NNReal)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → f y ≤ g y) :
    scalarRotationHeat hn t f x ≤ scalarRotationHeat hn t g x := by
  have h (F : Amb n → ℝ) (hF : Continuous F) :
      Integrable (fun g : TensorRotationGroup n => F ((g : End n) x)) (tensorHeatLaw n hn t) :=
    (hF.comp (continuous_subtypeVal.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_mono_ae (h f hf) (h g hg) (ae_of_all _ fun g => he _ (by rwa [Unitary.norm_map]))

/-- The true rough heat propagates its covariant gradient with at most an
absolute exponential factor. -/
theorem roundRoughHeat_gradient_propagation (hn : 2 ≤ n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorGradientSq (roundRoughHeat (by omega : 0 < n) t V) x ≤
      Real.exp (12*(t : ℝ)) * scalarRotationHeat (by omega : 0 < n) t (tensorGradientSq V) x := by
  have hn0 : 0 < n := by omega
  let m : ℝ := (n : ℝ)+1
  let q := Real.exp (2*m*(t : ℝ)/(n : ℝ))
  let p := roundTensorTrace V
  let P := scalarRotationHeat hn0 t p
  let A := tensorRotationHeat hn0 t V
  let F := fun y => m⁻¹ • P y
  let B := fun y => F y • proj y
  let E := scalarRotationHeat hn0 t (tensorGradientSq V) x
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 1 ≤ q := (Real.one_le_exp_iff).mpr (by positivity)
  have hP : ContDiff ℝ ∞ P := scalarRotationHeat_contDiff hn0 t (contDiff_roundTensorTrace hV)
  have hF : ContDiff ℝ ∞ F := hP.const_smul _
  have hA : ContDiff ℝ ∞ A := tensorRotationHeat_contDiff hn0 t hV
  have hB : ContDiff ℝ ∞ B := hF.smul contDiff_proj
  have hGeom : roundRoughHeat hn0 t V = fun y => q • A y + (-(q-1)) • B y := by
    funext y
    change q • A y + ((1-q)*m⁻¹*P y) • proj y = q • A y + (-(q-1)) • ((m⁻¹ * P y) • proj y)
    rw [smul_smul,neg_sub]
    congr 2
    ring
  have hA' : tensorGradientSq A x ≤ E := tensorRotationHeat_gradientSq hn0 t hV x
  have hB' : tensorGradientSq B x ≤ E := by
    have hf : F = m⁻¹ • P := rfl
    have hScale : tensorGradientSq B x = m⁻¹*‖gradS P x‖^2 := by
      change tensorGradientSq (fun y => F y • proj y) x = _
      rw [tensorGradientSq_scalar_metric hn0 hF hx,hf,gradS_const_smul,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs]
      change m * ((m⁻¹)^2 * ‖gradS P x‖^2) = _
      field_simp
    rw [hScale]
    have h := gradS_scalarRotationHeat_normSq hn0 t (contDiff_roundTensorTrace hV) x
    have hm₂ : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
    refine (mul_le_mul_of_nonneg_left h hm₂).trans ?_
    change m⁻¹ * scalarRotationHeat hn0 t (fun y => ‖gradS p y‖^2) x ≤ _
    rw [← scalarRotationHeat_mul_const]
    have hC : Continuous (fun y => m⁻¹*‖gradS p y‖^2) := by
      exact ((contDiff_gradS (contDiff_roundTensorTrace hV)).continuous.norm.pow 2).const_mul _
    refine scalarRotationHeat_mono_round hn0 t hC (tensorGradientSq_contDiff hV).continuous hx ?_
    intro y hy
    have hh := grad_trace_sq_le_tensorGradientSq hn0 hV hTan hy
    exact (inv_mul_le_iff₀ hm).mpr hh
  have hNonneg : 0 ≤ E := (Finset.sum_nonneg (f := fun i : Fin (n+2) =>
    hsSq (covDTensor A x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))) (fun _ _ => sq_nonneg _)).trans hA'
  rw [hGeom]
  refine (tensorGradientSq_smul_mix_le (zero_le_one.trans hq) (sub_nonneg.mpr hq) hA hB x).trans ?_
  have hSum : q*tensorGradientSq A x + (q-1)*tensorGradientSq B x ≤ (q+(q-1))*E := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hA' (zero_le_one.trans hq))
      (mul_le_mul_of_nonneg_left hB' (sub_nonneg.mpr hq))
  have hq₂ : (q+(q-1))^2 ≤ q^4 := by
    have h0 : 0 ≤ q+(q-1) := by linarith
    have hh : q+(q-1) ≤ q^2 := by nlinarith [sq_nonneg (q-1)]
    convert pow_le_pow_left₀ h0 hh 2 using 1
    ring
  have hq₄ : q^4 ≤ Real.exp (12*(t : ℝ)) := by
    have hCast : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hNr : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hA₀ : 2*m/(n : ℝ) ≤ 3 := (div_le_iff₀ hNr).mpr (by dsimp [m]; linarith)
    have ht : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
    have hh := mul_le_mul_of_nonneg_right hA₀ ht
    change Real.exp (2*m*(t : ℝ)/(n : ℝ))^4 ≤ _
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    simp only [Nat.cast_ofNat]
    rw [show (2*m*(t : ℝ)/(n : ℝ)) = (2*m/(n : ℝ))*(t : ℝ) by ring]
    linarith
  calc
    _ ≤ (q+(q-1))*((q+(q-1))*E) :=
      mul_le_mul_of_nonneg_left hSum (by linarith)
    _ = (q+(q-1))^2*E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hq₂.trans hq₄) hNonneg

end YauGap.Geometry
