module

public import Gap.Angular.SignedParetoW20
public import Gap.Angular.WeakHOneProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ G H G' H' : Amb n → ℝ} {A : Amb n → End n} {dG dH dG' dH' : Amb n → Amb n}

theorem volumeHOneAngularJet_congr
    (hG : VolumeHOne G dG) (hG' : VolumeHOne G' dG')
    (hV : G =ᵐ[round n] G') (hD : dG =ᵐ[round n] dG') :
    volumeHOneAngularJet hG = volumeHOneAngularJet hG' := by
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · exact hG.1.coeFn_toLp.trans (hV.trans hG'.1.coeFn_toLp.symm)
  · exact hG.2.1.coeFn_toLp.trans (hD.trans hG'.2.1.coeFn_toLp.symm)

/-- Moving angular identities may use Borel representatives of the
same two original weak jets and the unchanged W16 paired quantities. -/
theorem signed_pareto_angular_W20_of_ae (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (hG : VolumeHOne G dG) (hH : VolumeHOne H dH) (hG'c : Charge G') (hH'c : Charge H')
    (hGV : G =ᵐ[round n] G') (hHV : H =ᵐ[round n] H')
    (hGD : dG =ᵐ[round n] dG') (hHD : dH =ᵐ[round n] dH')
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {F₃ F₁ : ℝ → ℝ}
    (hF : ∀ z ∈ Ioi (1:ℝ),
      let μ := rotationTimeMixture hn 0 (min (z*t) L)
      F₃ z = angularRankThreePair μ (angularCurlSource h (volumeHOneAngularJet hG))
        (angularCurlSource h (volumeHOneAngularJet hH)) ∧
      F₁ z = angularVectorPair μ (angularCurrentSource h (volumeHOneAngularJet hG))
        (angularCurrentSource h (volumeHOneAngularJet hH))) :
    let J₃ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z
    let J₁ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z
    let JG := ∫ x,⟪dG' x,A x (stressHeatPrimitiveGradient (weighted ρ) H' t L x)⟫_ℝ ∂weighted ρ
    let JH := ∫ x,⟪dH' x,A x (stressHeatPrimitiveGradient (weighted ρ) G' t L x)⟫_ℝ ∂weighted ρ
    let K := ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G' H'
    (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*t) L) (G' ∘ radial n) (H' ∘ radial n)) =
      RoundNormal.angularI n hn ρ A 0 (G' ∘ radial n) (H' ∘ radial n)+(1/2)*J₃+J₁-JG-JH+K := by
  let hG' := volumeHOne_congr_ae hG hGV hGD
  let hH' := volumeHOne_congr_ae hH hHV hHD
  have hg := volumeHOneAngularJet_congr hG hG' hGV hGD
  have hh := volumeHOneAngularJet_congr hH hH' hHV hHD
  apply signed_pareto_angular_W20 hn p h hG' hH' hG'c hH'c ht hL
  intro z hz
  have hf := hF z hz
  rwa [hg,hh] at hf

end YauGap.Geometry
