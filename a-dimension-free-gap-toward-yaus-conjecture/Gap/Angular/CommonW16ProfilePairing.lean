module

public import Gap.Angular.ActualCommonW16
public import Gap.Angular.SignedParetoW20Congr
public import Gap.Geometry.CommonSignedParetoW20

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

/-- The exact W20 interface using the common physical profile and the
same weak volume jets that enter the W16 bounds. -/
theorem common_W16_profile_pairing (Q : CommonPhysicalSources hn p h s ι)
    {f : ℝ → ℝ} {r : ℝ} {g : Amb n → ℝ} {d : Amb n → Amb n} {F₃ F₁ : ℝ → ℝ}
    (hG : VolumeHOne g d)
    (hg : g =ᵐ[weighted ρ] Q.weight*commonProfileMask Q f (Real.exp r))
    (hd : d =ᵐ[weighted ρ] commonProfileJet Q f (Real.exp r))
    (hV : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x))
      (commonRetainedJet Q (Real.exp r)))
    (hF : ∀ z,
      let κ := rotationTimeMixture hn 0 (singleMellinCap r z)
      F₃ z = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hG))
        (angularCurlSource h (volumeHOneAngularJet hV)) ∧
      F₁ z = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hG))
        (angularCurrentSource h (volumeHOneAngularJet hV))) :
    ∃ hJ : VolumeHOne (Q.weight*commonProfileMask Q f (Real.exp r)) (commonProfileJet Q f (Real.exp r)),
      ∃ hV' : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x))
        (commonRetainedJet Q (Real.exp r)),
      ∀ z,
        let κ := rotationTimeMixture hn 0 (singleMellinCap r z)
        F₃ z = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hJ))
          (angularCurlSource h (volumeHOneAngularJet hV')) ∧
        F₁ z = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hJ))
          (angularCurrentSource h (volumeHOneAngularJet hV')) := by
  have ha := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hJ := volumeHOne_congr_ae hG (ha hg) (ha hd)
  refine ⟨hJ,hV,?_⟩
  intro z
  have he := volumeHOneAngularJet_congr hG hJ (ha hg) (ha hd)
  simpa only [he] using hF z

end YauGap.Geometry
