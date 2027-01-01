module

public import Gap.Angular.SignedParetoW20Congr

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ G H G' H' : Amb n → ℝ} {A : Amb n → End n} {dG dH dG' dH' : Amb n → Amb n}

/-- The signed physical W20 identity at any fixed time fraction. The
ordinary primitive agrees with the capped Pareto primitive on this interval. -/
theorem signed_short_fraction_angular_W20_of_ae (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (hG : VolumeHOne G dG) (hH : VolumeHOne H dH)
    (hGc : Charge G') (hHc : Charge H')
    (hGV : G =ᵐ[round n] G') (hHV : H =ᵐ[round n] H')
    (hGD : dG =ᵐ[round n] dG') (hHD : dH =ᵐ[round n] dH')
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (hLt : L ≤ t) {F₃ F₁ : ℝ}
    (hF : let κ := rotationTimeMixture hn 0 L
      F₃ = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hG))
        (angularCurlSource h (volumeHOneAngularJet hH)) ∧
      F₁ = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hG))
        (angularCurrentSource h (volumeHOneAngularJet hH))) :
    let JG := ∫ x,⟪dG' x,A x (stressHeatPrimitiveGradient (weighted ρ) H' t L x)⟫_ℝ ∂weighted ρ
    let JH := ∫ x,⟪dH' x,A x (stressHeatPrimitiveGradient (weighted ρ) G' t L x)⟫_ℝ ∂weighted ρ
    let K := ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G' H'
    RoundNormal.angularI n hn ρ A L (G' ∘ radial n) (H' ∘ radial n) =
      RoundNormal.angularI n hn ρ A 0 (G' ∘ radial n) (H' ∘ radial n)+(1/2)*F₃+F₁-JG-JH+K := by
  intro JG JH K
  have hMin (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : min (z*t) L = L :=
    min_eq_right (hLt.trans (le_mul_of_one_le_left ht.le hz.le))
  have hFz (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) :
      let κ := rotationTimeMixture hn 0 (min (z*t) L)
      F₃ = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hG))
        (angularCurlSource h (volumeHOneAngularJet hH)) ∧
      F₁ = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hG))
        (angularCurrentSource h (volumeHOneAngularJet hH)) := by
    dsimp only
    rw [hMin z hz]
    exact hF
  have hl := signed_pareto_angular_W20_of_ae hn p h hG hH hGc hHc hGV hHV hGD hHD
    (t := t) (L := L) ht hL (F₃ := fun _ ↦ F₃) (F₁ := fun _ ↦ F₁) hFz
  have hConst (x : ℝ) : (∫ z in Ioi (1:ℝ),(96/z^97)*x) = x := by
    rw [integral_mul_const,movingPareto_density_mass,one_mul]
  have hEq : (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*t) L)
    (G' ∘ radial n) (H' ∘ radial n)) = RoundNormal.angularI n hn ρ A L (G' ∘ radial n) (H' ∘ radial n) := by
    calc
      _ = (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A L (G' ∘ radial n) (H' ∘ radial n)) :=
        setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by rw [hMin z hz]
      _ = _ := hConst _
  change (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*t) L)
    (G' ∘ radial n) (H' ∘ radial n)) = RoundNormal.angularI n hn ρ A 0 (G' ∘ radial n) (H' ∘ radial n)+
      (1/2)*(∫ z in Ioi (1:ℝ),(96/z^97)*F₃)+(∫ z in Ioi (1:ℝ),(96/z^97)*F₁)-JG-JH+K at hl
  rw [hEq,hConst,hConst] at hl
  exact hl

end YauGap.Geometry
