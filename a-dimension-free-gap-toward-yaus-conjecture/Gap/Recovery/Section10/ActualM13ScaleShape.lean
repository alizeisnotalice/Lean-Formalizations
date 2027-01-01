module

public import Gap.Recovery.Section10.ActualM13DualShape
public import Gap.Angular.CommonW16Normalize
public import Gap.Geometry.CommonScaleCurlUniformM10
public import Gap.Geometry.CommonScalePhysicalJet
public import Gap.Geometry.CommonLinearCurrentTime

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 2800000 in
/-- The actual two weak heat pairings of M13 for the common scale
cutoff and the retained unrestricted end. -/
theorem actual_common_scale_angle_fraction_shape.{u}
    {c ci Ci C : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0) {Lf : ℝ} (hLf : 0 ≤ Lf) (hfD : ∀ r, |deriv f r| ≤ Lf) :
    ∃ (d₃ d : ℝ→ℝ→ℝ→ℝ) (D₁ : ℝ), (∀ ε b M,0≤d₃ ε b M) ∧ (∀ ε b M,0<d ε b M) ∧ 0<D₁ ∧
      ∀ {ι : Type u} (I : Finset ι) (ε B₀ M₀ : ι → ℝ)
      (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
      (hb : ∀ i ∈ I, 0 < B₀ i) (hM : ∀ i ∈ I, 0 ≤ M₀ i),
      let D₃ i:=d₃ (ε i) (B₀ i) (M₀ i)
      let D i:=d (ε i) (B₀ i) (M₀ i)
      ∀ {n : ℕ} (hn : 0 < n) (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s T : ℝ}
      (Q : CommonPhysicalSources hn p h s ι) (B : Transport.Range Q c C T) (hI : Q.indices = I),
      (∀ i ∈ Q.indices, Q.c i ≤ 1) →
      (∀ i ∈ Q.indices, (Q.component i).ε = ε i ∧ (Q.component i).b = B₀ i ∧ (Q.component i).M = M₀ i) →
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q ≠ 0) →
      (∀ i ∈ Q.indices, ∀ᵐ x ∂weighted ρ,
        |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ Q.indices, weightedH2Value p (Q.component i).q = weightedH2X p h.1.continuous s (y i)) →
      T ≤ 1 → 4*T ≤ Q.U → (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      let H := commonScaleFactor Q f
      let dH := commonScaleFactorGrad Q f
      let M t := ∫ x in centralBand c C s Q.scale t,commonCutoffRootCost Q (dH t) x ∂weighted ρ
      Integrable M (logTime T) →
      let ν := volume.restrict (Iic (Real.log T))
      let E := ∫ t,M t ∂logTime T
      ∀ (η : ℝ), η ∈ Ioc 0 1 →
      ∃ F₃ F₁ : ℝ → ℝ, Measurable F₃ ∧ Measurable F₁ ∧
        (∀ (r : ℝ) (_hr : Real.exp r ≤ T),
          ∃ hG : VolumeHOne (Q.weight*H (Real.exp r))
            (fun x ↦ H (Real.exp r) x • Transport.commonGradient Q x+Q.weight x • dH (Real.exp r) x),
          ∃ hV : VolumeHOne (Q.weight*(fun x ↦ 1-sharpHighMovingCutoff s (Real.exp r) (Q.scale (Real.exp r)) x))
            (commonRetainedJet Q (Real.exp r)),
          let κ := rotationTimeMixture hn 0 (η*Real.exp r)
          F₃ r = angularRankThreePair κ (angularCurlSource h (volumeHOneAngularJet hG))
            (angularCurlSource h (volumeHOneAngularJet hV)) ∧
          F₁ r = angularVectorPair κ (angularCurrentSource h (volumeHOneAngularJet hG))
            (angularCurrentSource h (volumeHOneAngularJet hV))) ∧
        let G r := |F₃ r|+|F₁ r|
        Integrable G ν ∧ (∫ r,G r ∂ν) ≤ commonW16ProfileBound Q c C T D₃ D D₁ y E := by
  obtain ⟨d₃,hd₃,hCurl⟩ := actual_common_scale_curl_with_shape_coefficients.{u} hc hci hii hCi hf hfC hF hSupp hLf hfD
  obtain ⟨d,D₁,hd,hD₁,hFraction⟩ := actual_common_angle_fraction_dual_shape.{u} c C
  refine ⟨d₃,d,D₁,hd₃,hd,hD₁,?_⟩
  intro ι I ε B₀ M₀ hε hε₁ hb hM D₃ D n hn hn₂ ρ A p h s T Q B hI hCoeff hShape hq₀ hXq y hY hT₁ hTime hShort H dH M hMI ν E η hη
  have hSupp' (r : ℝ) (hr : r ∉ Icc c C) : f r = 0 :=
    hSupp r fun hr' ↦ hr ⟨hci.le.trans hr'.1,hr'.2.trans hCi.le⟩
  obtain ⟨g,d,hgm,hdm,hG,hSuppG,hRep⟩ := actual_common_scale_physical_jet B hf hfC hF hSupp'
  let J t := ∫ x,currentFisher A (d t) Q.weight x ∂weighted ρ
  have hgS (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → g t x = 0 :=
    ae_of_all _ fun x hx ↦ (hSuppG t ht x hx).1
  have hdS (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s Q.scale t → d t x = 0 :=
    ae_of_all _ fun x hx ↦ (hSuppG t ht x hx).2
  have hZcost := hCurl I ε B₀ M₀ hε hε₁ hb hM hn₂ hn Q B hT₁ hI hCoeff hShape hq₀ hXq y hY (h := 1)
    (by norm_num) g d hG hgm hdm (fun t ht ↦ (hRep t ht).1) (fun t ht ↦ (hRep t ht).2) hMI
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) : VolumeHOne (H t) (dH t) := by
    have htU : t ∈ Ioc 0 Q.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
    exact actual_common_scale_factor_HOne Q B.hs htU hf hfC
  have hJcost := common_linear_cutoff_current_time B H dH d hH
    (fun t _ ↦ ae_of_all _ fun x ↦ hF _) hdm hdS (fun t ht ↦ (hRep t ht).2) hMI
  have hJD (t : ℝ) (ht : t ∈ Ioc 0 T) :
      RankOne.DualBound t (fun x ↦ ρ x • A x (d t x)) (Real.sqrt (Components.traceConstant C*s*J t)) := by
    simpa only [one_mul,Real.one_rpow,mul_one,J] using hJcost.2.2 t ht 1 (by norm_num)
  let K₃ := 2*commonBandLength c C*(1+C)*
    (∑ i ∈ Q.indices,Real.sqrt (Q.c i)*Real.sqrt (D₃ i)*Real.sqrt (commonComponentGlobalCurlBudget Q T y i))^2+
    8*Components.traceConstant C*s*E
  obtain ⟨F₃,F₁,hF₃,hF₁,hFPair,hGI,hGB⟩ :=
    hFraction I ε B₀ M₀ hε hε₁ hb hM hn hn₂ Q B hI hCoeff hShape hq₀ hXq y hY hT₁ hTime hShort
      g d hG hgm hdm hgS hdS K₃
      (by simpa only [K₃,E,M,dH,Real.one_rpow,mul_one] using hZcost) hJcost.1 hJD η hη
  have hSet : {r : ℝ | Real.exp r ≤ T} = Iic (Real.log T) := by
    ext r
    exact (Real.le_log_iff_exp_le B.hT).symm
  refine ⟨F₃,F₁,hF₃,hF₁,?_,?_,?_⟩
  · intro r hr
    have ht : Real.exp r ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
    obtain ⟨hV,hP⟩ := hFPair r hr
    have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    have hG' := volumeHOne_congr_ae (hG _ ht) (hAC (hRep _ ht).1) (hAC (hRep _ ht).2)
    have hE := volumeHOneAngularJet_congr (hG _ ht) hG' (hAC (hRep _ ht).1) (hAC (hRep _ ht).2)
    refine ⟨hG',hV,?_⟩
    dsimp only
    rw [← hE]
    exact hP
  · simpa only [hSet] using hGI
  · have hCoef : 0 ≤ 2*Components.traceConstant C*s := by
      have := Components.traceConstant_nonneg (hc.le.trans B.hcc)
      have := B.hs
      positivity
    have hK₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJcost.2.1 hCoef)
    have hL₁ (L : ℝ) : D₁*Real.sqrt (2*Components.traceConstant C*s*(∫ t,J t ∂logTime T))*Real.sqrt L ≤
        D₁*Real.sqrt (2*Components.traceConstant C*s*(2*commonBandLength c C*
          (∑ i ∈ Q.indices,Q.c i*(∫ x,componentFisherBase (Q.component i) x ∂weighted ρ))+2*E))*Real.sqrt L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₁ hD₁.le) (Real.sqrt_nonneg L)
    have he := hGB.trans (add_le_add_right (hL₁ _) _)
    simpa only [K₃,hSet,ν,commonW16ProfileBound] using he

end YauGap.Geometry
