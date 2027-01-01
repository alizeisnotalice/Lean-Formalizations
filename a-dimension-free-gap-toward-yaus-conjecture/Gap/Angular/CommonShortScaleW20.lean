module

public import Gap.Angular.CommonScaleAngleFraction
public import Gap.Angular.ShortFractionW20
public import Gap.Angular.CommonShortAngleCutoff

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The original central cutoff is a physical mask on the actual moving band. -/
theorem common_scale_mask_at (Q : CommonPhysicalSources hn p pair s ι) {c C T t : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hF : ∀ z, f z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc c C, f z = 0) :
    MaskAt (centralBand c C s Q.scale t) 1 (commonScaleFactor Q f t) := by
  have he (x : Amb n) : commonScaleFactor Q f t x = f (Q.scale t x/s) := rfl
  refine ⟨zero_le_one,slice_measurable (commonScaleFactor_borel Q B.hs hf).1 t,?_,?_,?_⟩
  · intro x _
    rw [he]
    exact (hF _).1
  · intro x _
    rw [he]
    exact (hF _).2
  · intro x _ hx
    exact (common_scale_factor_zero B ht hSupp hx).1

def commonScaleChargeJet (Q : CommonPhysicalSources hn p pair s ι) (f : ℝ → ℝ) (t : ℝ) (x : Amb n) : Amb n :=
  commonScaleFactor Q f t x • Transport.commonGradient Q x+Q.weight x • commonScaleFactorGrad Q f t x

/-- The zero-time defect, two short-time angular duals, mixed gradients
and curvature use the same physical pair of endpoint charges. -/
theorem common_short_scale_W20 (Q : CommonPhysicalSources hn p pair s ι)
    {c C T t L : ℝ} (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T) (hL : L ∈ Ioc 0 t)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law)
    {f : ℝ → ℝ} (m : MaskAt (centralBand c C s Q.scale t) 1 (commonScaleFactor Q f t))
    {F₃ F₁ : ℝ}
    (hG : VolumeHOne (Q.weight*commonScaleFactor Q f t) (commonScaleChargeJet Q f t))
    (hV : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s t (Q.scale t) x)) (commonRetainedJet Q t))
    (hF : let κ := rotationTimeMixture hn 0 L
      F₃ = angularRankThreePair κ (angularCurlSource pair (volumeHOneAngularJet hG))
        (angularCurlSource pair (volumeHOneAngularJet hV)) ∧
      F₁ = angularVectorPair κ (angularCurrentSource pair (volumeHOneAngularJet hG))
        (angularCurrentSource pair (volumeHOneAngularJet hV))) :
    let G := W*commonScaleFactor Q f t
    let H := commonRetainedWeight Q W t
    let JG := ∫ x,⟪commonScaleChargeJet Q f t x,A x (stressHeatPrimitiveGradient (weighted ρ) H t L x)⟫_ℝ ∂weighted ρ
    let JH := ∫ x,⟪commonRetainedJet Q t x,A x (stressHeatPrimitiveGradient (weighted ρ) G t L x)⟫_ℝ ∂weighted ρ
    let K := ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G H
    RoundNormal.angularI n hn ρ A L (G ∘ radial n) (H ∘ radial n) =
      RoundNormal.angularI n hn ρ A 0 (G ∘ radial n) (H ∘ radial n)+(1/2)*F₃+F₁-JG-JH+K := by
  intro G H JG JH K
  have hWQ : Q.weight =ᵐ[round n] W :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hWL.symm
  have hGV : Q.weight*commonScaleFactor Q f t =ᵐ[round n] G := hWQ.mul (ae_eq_refl _)
  have hHV : Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s t (Q.scale t) x) =ᵐ[round n] H := by
    filter_upwards [hWQ] with x hx
    change Q.weight x*(1-sharpHighMovingCutoff s t (Q.scale t) x) =
      (1-sharpHighMovingCutoff s t (Q.scale t) x)*W x
    rw [hx,mul_comm]
  exact signed_short_fraction_angular_W20_of_ae hn p pair hG hV (hW.mul m.charge)
    (common_cutoff_charges Q B.hs ht.1 hW hLaw).2.1 hGV hHV (ae_eq_refl _) (ae_eq_refl _)
    ht.1 hL.1 hL.2 hF

end YauGap.Geometry
