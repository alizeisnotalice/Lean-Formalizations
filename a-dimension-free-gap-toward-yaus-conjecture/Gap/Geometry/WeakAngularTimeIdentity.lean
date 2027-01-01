module

public import Gap.Geometry.WeakAngularTimeSmooth

/-! # Integrated W20 for the actual weak volume Sobolev sources -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint YauGap.Moving
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def volumeHOneAngularJet {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d) :
    AngularVolumeJet n :=
  (hg.1.toLp g,hg.2.1.toLp d)

theorem volumeHOneAngularJet_representatives (h : SmoothPair ρ A)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d) :
    let j := volumeHOneAngularJet hg
    (angularScalarSource h j =ᵐ[round n] ρ*g) ∧
    (angularGradientSource h j =ᵐ[round n] angularWeakGradient ρ g d) ∧
    (angularTensorSource h j =ᵐ[round n] fun x => tensorCoordinates (normalChargeTensor ρ A g x)) ∧
    (angularCurrentSource h j =ᵐ[round n] fun x => ρ x • A x (d x)) ∧
    (angularCurlSource h j =ᵐ[round n] angularWeakCurl ρ g A d) :=
  angularVolumeJet_representatives h hg.1.coeFn_toLp hg.2.1.coeFn_toLp

theorem volumeHOneAngularJet_approximate {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d) :
    ∃ (gSeq : ℕ → Amb n → ℝ) (hSeq : ∀ j, ContDiff ℝ ∞ (gSeq j)),
      Tendsto (fun j => smoothAngularVolumeJet (gSeq j) (hSeq j)) atTop (𝓝 (volumeHOneAngularJet hg)) := by
  obtain ⟨hg₀,hd₀,G,hG,hGV,hGD⟩ := hg
  refine ⟨G,hG,?_⟩
  have hV := tendsto_toLp_of_norm_sq_difference
    (fun j => memLp_roundSupport (round_support n) (hG j).continuous) hg₀
    (by simpa only [Real.norm_eq_abs,sq_abs] using hGV)
  have hD := tendsto_toLp_of_norm_sq_difference
    (fun j => memLp_roundSupport (round_support n) (contDiff_gradS (hG j)).continuous) hd₀ hGD
  exact hV.prodMk_nhds hD

/-- Both arguments are arbitrary weak physical charges, and the heat
integrals use the exact finite mixture of the actual rotation law. -/
theorem weak_angular_heat_time_identity (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Amb n → ℝ} {dG dW : Amb n → Amb n}
    (hG : VolumeHOne G dG) (hW : VolumeHOne W dW) {t : ℝ} (ht : 0 ≤ t) :
    let u := volumeHOneAngularJet hG
    let v := volumeHOneAngularJet hW
    weakAngularBoundary h (tensorHeatLaw n hn (Real.toNNReal t)) u v-
      weakAngularBoundary h (tensorHeatLaw n hn 0) u v =
    weakAngularTimeForm h (rotationTimeMixture hn 0 t) u v := by
  intro u v
  obtain ⟨U,hU,hULim⟩ := volumeHOneAngularJet_approximate hG
  obtain ⟨V,hV,hVLim⟩ := volumeHOneAngularJet_approximate hW
  let P j := (smoothAngularVolumeJet (U j) (hU j),smoothAngularVolumeJet (V j) (hV j))
  have hP : Tendsto P atTop (𝓝 (u,v)) := hULim.prodMk_nhds hVLim
  let L := Function.uncurry (weakAngularBoundary h (tensorHeatLaw n hn (Real.toNNReal t)))-
    Function.uncurry (weakAngularBoundary h (tensorHeatLaw n hn 0))
  let R := Function.uncurry (weakAngularTimeForm h (rotationTimeMixture hn 0 t))
  have hLc : Continuous L := (weakAngularBoundary_continuous h _).sub (weakAngularBoundary_continuous h _)
  have hRc : Continuous R := weakAngularTimeForm_continuous h _
  have hLLim := (hLc.continuousAt (x := (u,v))).tendsto.comp hP
  have hRLim := (hRc.continuousAt (x := (u,v))).tendsto.comp hP
  have hEq (j : ℕ) : L (P j) = R (P j) := weakAngularTime_smooth hn h (hU j) (hV j) ht
  exact tendsto_nhds_unique (hLLim.congr hEq) hRLim

end YauGap.Geometry
