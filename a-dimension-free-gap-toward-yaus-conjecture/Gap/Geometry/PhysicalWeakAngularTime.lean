module

public import Gap.Geometry.WeakAngularTimeIdentity
public import Gap.Geometry.WeakRotationPairBorel

/-! # Integrated W20 written directly with physical weak scalar and derivative representatives -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def physicalAngularBoundary (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (l : ℝ) (G W : Amb n → ℝ) : ℝ :=
  physicalRotationHeatPair angularScalarAction hn l (ρ*G) (ρ*W)-
    physicalRotationHeatPair angularTensorAction hn l
      (fun x => tensorCoordinates (normalChargeTensor ρ A G x))
      (fun x => tensorCoordinates (normalChargeTensor ρ A W x))

def physicalAngularTimeForm (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (a b : ℝ) (G W : Amb n → ℝ) (dG dW : Amb n → Amb n) : ℝ :=
  let RG x := ρ x • A x (dG x)
  let RW x := ρ x • A x (dW x)
  let μK := physicalRotationTimePair angularRankThreeAction hn a b
  let μR := physicalRotationTimePair angularVectorAction hn a b
  let μS := physicalRotationTimePair angularScalarAction hn a b
  let μT := physicalRotationTimePair angularTensorAction hn a b
  (1/2 : ℝ)*μK (angularWeakCurl ρ G A dG) (angularWeakCurl ρ W A dW)+μR RG RW-
    μR RG (angularWeakGradient ρ W dW)-μR RW (angularWeakGradient ρ G dG)+
    (((n : ℝ)+1)/n)*(μT (fun x => tensorCoordinates (normalChargeTensor ρ A G x))
      (fun x => tensorCoordinates (normalChargeTensor ρ A W x))-μS (ρ*G) (ρ*W)/((n : ℝ)+1))

theorem weakAngularBoundary_eq_physical (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Amb n → ℝ} {dG dW : Amb n → Amb n}
    (hG : VolumeHOne G dG) (hW : VolumeHOne W dW) (l : ℝ) :
    weakAngularBoundary h (tensorHeatLaw n hn (Real.toNNReal l)) (volumeHOneAngularJet hG) (volumeHOneAngularJet hW) =
      physicalAngularBoundary hn ρ A l G W := by
  obtain ⟨hGs,_,hGt,_,_⟩ := volumeHOneAngularJet_representatives h hG
  obtain ⟨hWs,_,hWt,_,_⟩ := volumeHOneAngularJet_representatives h hW
  unfold weakAngularBoundary angularScalarPair angularTensorPair physicalAngularBoundary physicalRotationHeatPair
  rw [weakRotationVolumePair_eq _ _ _ _ hGs hWs,weakRotationVolumePair_eq _ _ _ _ hGt hWt]

theorem weakAngularTimeForm_eq_physical (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Amb n → ℝ} {dG dW : Amb n → Amb n}
    (hG : VolumeHOne G dG) (hW : VolumeHOne W dW) (a b : ℝ) :
    weakAngularTimeForm h (rotationTimeMixture hn a b) (volumeHOneAngularJet hG) (volumeHOneAngularJet hW) =
      physicalAngularTimeForm hn ρ A a b G W dG dW := by
  obtain ⟨hGs,hGd,hGt,hGr,hGc⟩ := volumeHOneAngularJet_representatives h hG
  obtain ⟨hWs,hWd,hWt,hWr,hWc⟩ := volumeHOneAngularJet_representatives h hW
  unfold weakAngularTimeForm angularScalarPair angularVectorPair angularTensorPair angularRankThreePair
    physicalAngularTimeForm physicalRotationTimePair
  rw [weakRotationVolumePair_eq _ _ _ _ hGc hWc,weakRotationVolumePair_eq _ _ _ _ hGr hWr,
    weakRotationVolumePair_eq _ _ _ _ hGr hWd,weakRotationVolumePair_eq _ _ _ _ hWr hGd,
    weakRotationVolumePair_eq _ _ _ _ hGt hWt,weakRotationVolumePair_eq _ _ _ _ hGs hWs]

theorem physical_angular_heat_time_identity (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Amb n → ℝ} {dG dW : Amb n → Amb n}
    (hG : VolumeHOne G dG) (hW : VolumeHOne W dW) {t : ℝ} (ht : 0 ≤ t) :
    physicalAngularBoundary hn ρ A t G W-physicalAngularBoundary hn ρ A 0 G W =
      physicalAngularTimeForm hn ρ A 0 t G W dG dW := by
  have hW20 := weak_angular_heat_time_identity hn h hG hW ht
  change weakAngularBoundary h (tensorHeatLaw n hn (Real.toNNReal t)) (volumeHOneAngularJet hG)
      (volumeHOneAngularJet hW) -
    weakAngularBoundary h (tensorHeatLaw n hn 0) (volumeHOneAngularJet hG) (volumeHOneAngularJet hW) =
    weakAngularTimeForm h (rotationTimeMixture hn 0 t) (volumeHOneAngularJet hG) (volumeHOneAngularJet hW) at hW20
  rw [weakAngularBoundary_eq_physical hn h hG hW t,← Real.toNNReal_zero,
    weakAngularBoundary_eq_physical hn h hG hW 0,weakAngularTimeForm_eq_physical hn h hG hW 0 t] at hW20
  exact hW20

end YauGap.Geometry
