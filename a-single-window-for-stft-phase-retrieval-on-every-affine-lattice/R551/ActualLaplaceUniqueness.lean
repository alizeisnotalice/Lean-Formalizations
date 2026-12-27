module
public import R551.ActualAnalyticPhase
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set Metric MeasureTheory
open scoped RealInnerProductSpace

theorem zero_weight_laplace {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    fourierLaplace f ξ 0=angularFourier f ξ := by
  unfold fourierLaplace
  congr 1
  funext t
  simp [tiltedSignal]

theorem phase_from_open_laplace {d : ℕ} {f g : Space d → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {σ c : ℝ} (hσ : 0<σ) (hc : 0<c) (hcσ : c≤σ)
    (hfM : exponentialMoment σ f) (hgM : exponentialMoment σ g)
    (hne : ∃ a : Space d, 0<‖a‖ ∧ ‖a‖<c)
    (he : ∀ ξ a, 0<‖a‖ → ‖a‖<c →
      ‖fourierLaplace f ξ a‖=‖fourierLaplace g ξ a‖) :
    actualPhaseEquivalent f g := by
  have ht (h : Space d → ℂ) : tiltedSignal h 0 = h := by
    funext t
    simp [tiltedSignal]
  have hfi : Integrable f := by
    rw [←ht f]
    exact tiltedSignal_integrable hf hfM (a:=0) (by simpa using hσ.le)
  have hgi : Integrable g := by
    rw [←ht g]
    exact tiltedSignal_integrable hg hgM (a:=0) (by simpa using hσ.le)
  have lineEvent (ξ a u v : Space d) (ha : 0<‖a‖) (ha' : ‖a‖<c) :
      ∀ᶠ z in 𝓝 (0:ℂ), 0<‖lineWeight ξ a u v z‖ ∧ ‖lineWeight ξ a u v z‖<c := by
    have ht := (lineWeight_continuous ξ a u v).norm.tendsto (0:ℂ)
    have ht' : Tendsto (fun z => ‖lineWeight ξ a u v z‖) (𝓝 0) (𝓝 ‖a‖) := by
      simpa [lineWeight] using ht
    exact (ht'.eventually (eventually_gt_nhds ha)).and (ht'.eventually (eventually_lt_nhds ha'))
  by_cases hgood : ∃ ξ a, 0<‖a‖ ∧ ‖a‖<c ∧ fourierLaplace g ξ a≠0
  · obtain ⟨ξ,a,ha,ha',hg0⟩ := hgood
    let q := fourierLaplace f ξ a / fourierLaplace g ξ a
    have hq : ‖q‖=1 := by rw [norm_div,he ξ a ha ha',div_self (norm_ne_zero_iff.mpr hg0)]
    refine ⟨q,hq,angularFourier_phase_ae hfi hgi q (fun lam => ?_)⟩
    let u := lam-ξ
    let v := -a
    let U := laplaceLineDomain a u v σ
    have hU := laplaceLineDomain_open a u v σ
    have hcU := (laplaceLineDomain_convex a u v σ).isPreconnected
    have h0 : (0:ℂ)∈U := by simpa [U,laplaceLineDomain] using ha'.trans_le hcσ
    have h1 : (1:ℂ)∈U := by simp [U,laplaceLineDomain,v,hσ]
    have hF := lineLaplace_differentiableOn ξ a u v hf hfM
    have hG := lineLaplace_differentiableOn ξ a u v hg hgM
    have hmod : ∀ᶠ z in 𝓝 (0:ℂ), ‖lineLaplace f ξ a u v z‖=‖lineLaplace g ξ a u v z‖ := by
      filter_upwards [lineEvent ξ a u v ha ha'] with z hz
      rw [lineLaplace_eq,lineLaplace_eq]
      exact he _ _ hz.1 hz.2
    have hg' : lineLaplace g ξ a u v 0≠0 := by simpa only [lineLaplace_at_zero] using hg0
    have hh := (analytic_phase_match_at hU hcU h0 hF hG hg' hmod).2 1 h1
    simpa [lineLaplace_at_zero,lineLaplace_at_one,u,v,zero_weight_laplace,q] using hh
  · push Not at hgood
    obtain ⟨a,ha,ha'⟩ := hne
    have hzG (ξ b : Space d) (hb : 0<‖b‖) (hb' : ‖b‖<c) : fourierLaplace g ξ b = 0 :=
      hgood ξ b hb hb'
    have hzF (ξ b : Space d) (hb : 0<‖b‖) (hb' : ‖b‖<c) : fourierLaplace f ξ b = 0 := by
      apply norm_eq_zero.mp
      rw [he ξ b hb hb',hzG ξ b hb hb',norm_zero]
    have zero_real {h : Space d→ℂ} (hh : AEStronglyMeasurable h volume)
        (hM : exponentialMoment σ h)
        (h0 : ∀ ξ b, 0<‖b‖ → ‖b‖<c → fourierLaplace h ξ b=0) (lam : Space d) :
        angularFourier h lam=0 := by
      let U := laplaceLineDomain a 0 (-a) σ
      have hU := laplaceLineDomain_open a 0 (-a) σ
      have hcU := (laplaceLineDomain_convex a 0 (-a) σ).isPreconnected
      have hm0 : (0:ℂ)∈U := by simpa [U,laplaceLineDomain] using ha'.trans_le hcσ
      have hm1 : (1:ℂ)∈U := by simp [U,laplaceLineDomain,hσ]
      have hF := lineLaplace_differentiableOn lam a 0 (-a) hh hM
      have hloc : lineLaplace h lam a 0 (-a) =ᶠ[𝓝 0] (0:ℂ→ℂ) := by
        filter_upwards [lineEvent lam a 0 (-a) ha ha'] with z hz
        rw [lineLaplace_eq]
        exact h0 _ _ hz.1 hz.2
      have heq := (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const hcU hm0 hloc hm1
      change lineLaplace h lam a 0 (-a) 1 = (0:ℂ) at heq
      simpa [lineLaplace_at_one,zero_weight_laplace] using heq
    exact ⟨1,norm_one,angularFourier_phase_ae hfi hgi 1
      (fun lam => by rw [zero_real hf hfM hzF lam,zero_real hg hgM hzG lam,mul_zero])⟩

end R551
