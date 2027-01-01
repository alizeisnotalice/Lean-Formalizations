module

public import Gap.Geometry.CommonScaleFisherM10
public import Gap.Geometry.CommonCentralPhysicalJet

/-! # The literal central charge and its first jet on the common scale -/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1250000 in
theorem actual_common_scale_physical_jet (B : Transport.Range S c C T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc c C, f r = 0) :
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      (∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, x ∉ centralBand c C s S.scale t → g t x = 0 ∧ d t x = 0) ∧
      ∀ t ∈ Ioc 0 T,
        (g t =ᵐ[weighted ρ] (fun x => S.weight x*commonScaleFactor S f t x)) ∧
        (d t =ᵐ[weighted ρ] (fun x => commonScaleFactor S f t x • Transport.commonGradient S x+
          S.weight x • commonScaleFactorGrad S f t x)) := by
  let τ := weighted ρ
  let μ := round n
  let U := commonScaleFactor S f
  let DU := commonScaleFactorGrad S f
  obtain ⟨hUm,hDUm⟩ := commonScaleFactor_borel S B.hs hf
  obtain ⟨hW₀,hWm,hWB⟩ := S.weight_bounded B.hs.le
  have hD := (Transport.commonGradient_measurable S).aemeasurable
  let W₀ := hWm.aemeasurable.mk S.weight
  let D₀ := hD.mk (Transport.commonGradient S)
  let g t x := W₀ x*U t x
  let d t x := U t x • D₀ x+W₀ x • DU t x
  have hg : Measurable (Function.uncurry g) := (hWm.aemeasurable.measurable_mk.comp measurable_snd).mul hUm
  have hd : Measurable (Function.uncurry d) := (hUm.smul (hD.measurable_mk.comp measurable_snd)).add
    ((hWm.aemeasurable.measurable_mk.comp measurable_snd).smul hDUm)
  have hWg : S.weight =ᵐ[τ] W₀ := hWm.aemeasurable.ae_eq_mk
  have hDg : Transport.commonGradient S =ᵐ[τ] D₀ := hD.ae_eq_mk
  refine ⟨g,d,hg,hd,?_,?_,?_⟩
  · intro t ht
    have htU : t ∈ Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
    have hAC : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    let CW := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
    have hCW : 0 ≤ CW := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le
      (pow_nonneg (S.component i).M_nonneg _)
    have hWb : ∀ᵐ x ∂μ, |S.weight x| ≤ CW := hAC (hWB.mono fun x hx => by rwa [abs_of_nonneg (hW₀ x)])
    have hUV : VolumeHOne (U t) (DU t) := actual_common_scale_factor_HOne S B.hs htU hf hfC
    have hUVb : ∀ᵐ x ∂μ, |U t x| ≤ 1 := ae_of_all _ fun _ => hF _
    refine volumeHOne_congr_ae (volumeHOne_mul_bounded (actual_common_weight_HOne S B.hs.le)
      hUV hCW zero_le_one hWb hUVb) (hAC (hWg.mono fun x hx => ?_)) (hAC ?_)
    · change S.weight x*U t x = _
      rw [hx]
    · filter_upwards [hWg,hDg] with x hw hD
      change U t x • Transport.commonGradient S x+S.weight x • DU t x = _
      rw [hw,hD]
  · intro t ht x hx
    obtain ⟨hU,hDU⟩ := common_scale_factor_zero B ht hSupp hx
    change W₀ x*U t x = 0 ∧ U t x • D₀ x+W₀ x • DU t x = 0
    change U t x = 0 at hU
    change DU t x = 0 at hDU
    rw [hU,hDU,mul_zero,zero_smul,smul_zero,add_zero]
    exact ⟨rfl,rfl⟩
  · intro t ht
    refine ⟨hWg.mono (fun x hx => ?_),?_⟩
    · change W₀ x*U t x = S.weight x*U t x
      rw [hx]
    · filter_upwards [hWg,hDg] with x hw hD
      change U t x • D₀ x+W₀ x • DU t x = U t x • Transport.commonGradient S x+S.weight x • DU t x
      rw [hw,hD]

end YauGap.Geometry
