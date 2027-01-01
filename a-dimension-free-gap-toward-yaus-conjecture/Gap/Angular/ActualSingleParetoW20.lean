module

public import Gap.Angular.SignedParetoW20Congr
public import Gap.Angular.ActualSingleFullW16
public import Gap.Moving.ActualCutoffAngleSource

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

set_option maxHeartbeats 1100000 in
/-- W20 joined to the actual weak W16 jets, on the Borel main and
retained high-cutoff charges used by the moving estimates. -/
theorem actual_single_signed_pareto_W20 {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T)
    {K : ℝ} {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    (hProfile : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s))
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ x,⟪A x (roundH2Gradient B.u x),roundH2Gradient B.u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {r : ℝ} (hr : Real.exp r ≤ T) {F₃ F₁ : ℝ → ℝ → ℝ} :
    let t := Real.exp r
    let L := cutoffTime t
    let V := obstacleWeight b (weightedH2Value B.p B.u)
    let dW := obstacleWeightedGrad b B.p B.u
    let h x := actualCentralProfile c C (scalePrimitive B.scale t x/s)
    let dProfile x := actualProfileGradient c C s B.scale t x
    let χ := sharpHighMovingCutoff s t (B.scale t)
    let U x := 1-χ x
    let dU x := -gradS χ x
    let G := W*F t
    let H := fun x => U x*W x
    let dG x := F t x • dW x+W x • dProfile x
    let dH x := U x • dW x+W x • dU x
    (∃ hG : VolumeHOne (V*h) (fun x => h x • dW x+V x • dProfile x),
      ∃ hH : VolumeHOne (V*U) (fun x => U x • dW x+V x • dU x),
      ∀ z : ℝ,
        let μ := rotationTimeMixture hn 0 (singleMellinCap r z)
        F₃ z r = angularRankThreePair μ (angularCurlSource pair (volumeHOneAngularJet hG))
          (angularCurlSource pair (volumeHOneAngularJet hH)) ∧
        F₁ z r = angularVectorPair μ (angularCurrentSource pair (volumeHOneAngularJet hG))
          (angularCurrentSource pair (volumeHOneAngularJet hH))) →
    let J₃ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z r
    let J₁ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z r
    let JG := ∫ x,⟪dG x,A x (stressHeatPrimitiveGradient (weighted ρ) H t L x)⟫_ℝ ∂weighted ρ
    let JH := ∫ x,⟪dH x,A x (stressHeatPrimitiveGradient (weighted ρ) G t L x)⟫_ℝ ∂weighted ρ
    let C := ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G H
    (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*t) L) (G ∘ radial n) (H ∘ radial n)) =
      RoundNormal.angularI n hn ρ A 0 (G ∘ radial n) (H ∘ radial n)+(1/2)*J₃+J₁-JG-JH+C := by
  intro t L V dW h dProfile χ U dU G H dG dH hData
  obtain ⟨hG,hH,hF⟩ := hData
  have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
  have hL : 0 < L := Real.rpow_pos_of_pos ht.1 _
  have hWV : V =ᵐ[round n] W :=
    (Measure.absolutelyContinuous_of_le_smul B.p.le_weighted).ae_le hWL.symm
  have hh : h =ᵐ[round n] F t := (round_support n).mono fun x hx => (hProfile t ht x hx).symm
  have hGV : V*h =ᵐ[round n] G := hWV.mul hh
  have hHV : V*U =ᵐ[round n] H := hWV.mono fun x hx => by simp only [Pi.mul_apply,hx,H,mul_comm]
  have hGD : (fun x => h x • dW x+V x • dProfile x) =ᵐ[round n] dG := by
    filter_upwards [hWV,hh] with x hx hy
    show h x • dW x+V x • dProfile x = _
    rw [hx,hy]
  have hHD : (fun x => U x • dW x+V x • dU x) =ᵐ[round n] dH := by
    filter_upwards [hWV] with x hx
    show U x • dW x+V x • dU x = _
    rw [hx]
  have hGc : Charge G := hW.mul (m.bd t ht).charge
  have hHc : Charge H := (actual_cutoff_angle_source B ht hW hWL hqK hE).2.1
  apply signed_pareto_angular_W20_of_ae hn B.p pair hG hH hGc hHc hGV hHV hGD hHD ht.1 hL
  intro z hz
  have hz₀ : 0 ≤ z := (zero_lt_one.trans hz).le
  have heq : singleMellinCap r z = min (z*t) L := by
    unfold singleMellinCap
    rw [max_eq_right hz₀]
    rfl
  have he := hF z
  rwa [heq] at he

end YauGap.Geometry
