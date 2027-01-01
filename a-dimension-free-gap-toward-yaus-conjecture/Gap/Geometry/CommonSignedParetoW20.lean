module

public import Gap.Geometry.CommonMixedW20
public import Gap.Geometry.CommonAngularCutoffPoint
public import Gap.Angular.SignedParetoW20Congr
public import Gap.Angular.ActualCommonCentralSupport
public import Gap.Angular.ActualCommonMellinAverage

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonRetainedWeight (X : CommonPhysicalSources hn p pair s ι) (W : Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  (1-sharpHighMovingCutoff s t (X.scale t) x)*W x

def commonRetainedJet (X : CommonPhysicalSources hn p pair s ι) (t : ℝ) (x : Amb n) :=
  let χ := sharpHighMovingCutoff s t (X.scale t)
  (1-χ x) • Transport.commonGradient X x+X.weight x • (-gradS χ x)

set_option maxHeartbeats 2200000 in
/-- The exact signed Pareto W20 formula for the genuine common
cumulative cutoff and the genuine retained endpoint. -/
theorem common_signed_pareto_w20 (X : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range X c C T) {W : Amb n → ℝ}
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight) (hLaw : raw (ρ*W) = X.law)
    {h : ℝ → ℝ} (m : CommonMask X c C T 1 (commonProfileMask X h))
    {r : ℝ} (hr : Real.exp r ≤ T) {F₃ F₁ : ℝ → ℝ} :
    let t := Real.exp r
    let L := cutoffTime t
    let V := X.weight
    let U x := 1-sharpHighMovingCutoff s t (X.scale t) x
    let G := W*commonProfileMask X h t
    let H := commonRetainedWeight X W t
    (∃ hG : VolumeHOne (V*commonProfileMask X h t) (commonProfileJet X h t),
      ∃ hH : VolumeHOne (V*U) (commonRetainedJet X t),
      ∀ z : ℝ,
        let μ := rotationTimeMixture hn 0 (singleMellinCap r z)
        F₃ z = angularRankThreePair μ (angularCurlSource pair (volumeHOneAngularJet hG))
          (angularCurlSource pair (volumeHOneAngularJet hH)) ∧
        F₁ z = angularVectorPair μ (angularCurrentSource pair (volumeHOneAngularJet hG))
          (angularCurrentSource pair (volumeHOneAngularJet hH))) →
    let J₃ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z
    let J₁ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z
    let K := ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G H
    (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*t) L) (G ∘ radial n) (H ∘ radial n)) =
      RoundNormal.angularI n hn ρ A 0 (G ∘ radial n) (H ∘ radial n)+(1/2)*J₃+J₁-
        commonFirstMixed X h t-commonSecondMixed X h W t+K := by
  intro t L V U G H hData J₃ J₁ K
  obtain ⟨hG,hH,hF⟩ := hData
  have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
  have hL : 0 < L := Real.rpow_pos_of_pos ht.1 _
  have hWV : V =ᵐ[round n] W :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hWL.symm
  have hGV : V*commonProfileMask X h t =ᵐ[round n] G :=
    hWV.mul (ae_eq_refl _)
  have hHV : V*U =ᵐ[round n] H := hWV.mono fun x hx => by
    simp only [Pi.mul_apply,hx, H, U,commonRetainedWeight,mul_comm]
  have hGc : Charge G := hW.mul (m.mask t ht).charge
  have hHc : Charge H := (common_cutoff_charges X B.hs ht.1 hW hLaw).2.1
  have hPair (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) :
      let μ := rotationTimeMixture hn 0 (min (z*t) L)
      F₃ z = angularRankThreePair μ (angularCurlSource pair (volumeHOneAngularJet hG))
          (angularCurlSource pair (volumeHOneAngularJet hH)) ∧
        F₁ z = angularVectorPair μ (angularCurrentSource pair (volumeHOneAngularJet hG))
          (angularCurrentSource pair (volumeHOneAngularJet hH)) := by
    have hz₀ : 0 ≤ z := (zero_lt_one.trans hz).le
    have heq : singleMellinCap r z = min (z*t) L := by
      unfold singleMellinCap
      rw [max_eq_right hz₀]
      rfl
    have he := hF z
    rwa [heq] at he
  have he := signed_pareto_angular_W20_of_ae hn p pair hG hH hGc hHc hGV hHV
    (ae_eq_refl _) (ae_eq_refl _) ht.1 hL hPair
  have hJH : (∫ x,⟪commonRetainedJet X t x,
      A x (stressHeatPrimitiveGradient (weighted ρ) G t L x)⟫_ℝ ∂weighted ρ) =
      commonSecondMixed X h W t := rfl
  have hRet : H =ᵐ[weighted ρ] X.weight-commonOmittedWeight X t := by
    filter_upwards [hWL] with x hx
    change (1-sharpHighMovingCutoff s t (X.scale t) x)*W x =
      X.weight x-X.weight x*sharpHighMovingCutoff s t (X.scale t) x
    rw [hx]
    ring
  have hJG : (∫ x,⟪commonProfileJet X h t x,
      A x (stressHeatPrimitiveGradient (weighted ρ) H t L x)⟫_ℝ ∂weighted ρ) =
      commonFirstMixed X h t := by
    unfold commonFirstMixed
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [stressHeatPrimitiveGradient_congr hRet t L x]
    rfl
  rw [← hJG,← hJH]
  exact he

end YauGap.Geometry
