module

public import Gap.Geometry.CommonWeakCurlLoad

/-! # The Borel time trajectory of the actual common weak curl -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem normalTensorSobolevPair_integral_measurable {X : Type*} [MeasurableSpace X]
    (pair : SmoothPair ρ A) {g : X → Amb n → ℝ} {d : X → Amb n → Amb n}
    (hg : Measurable (Function.uncurry g)) (hd : Measurable (Function.uncurry d))
    {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) :
    Measurable (fun t => ∫ x, normalTensorSobolevPair ρ (g t) A (d t) F x ∂round n) := by
  have hB := contDiff_proj.sub pair.2.1
  have hC₀ : Continuous (fun x => ⟪F x,roundCurlRankThree (complement A) x⟫_ℝ) :=
    hF.continuous.inner (roundCurlRankThree_contDiff hB).continuous
  have hC := hC₀.measurable.comp (measurable_snd : Measurable (Prod.snd : X × Amb n → Amb n))
  have hW : Measurable (fun z : X × Amb n => wedgeTestVector (complement A z.2) (F z.2)) :=
    (wedgeTestVector_continuous hB.continuous hF.continuous).measurable.comp measurable_snd
  have hρ := pair.1.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : X × Amb n → Amb n))
  have hG := (contDiff_gradS pair.1).continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : X × Amb n → Amb n))
  have hm : Measurable (fun q : X × Amb n => normalTensorSobolevPair ρ (g q.1) A (d q.1) F q.2) :=
    ((hg.mul hρ).mul hC).add (((hρ.smul hd).add (hg.smul hG)).inner hW)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def commonWeakCurlTrajectory (hn : 0 < n) (pair : SmoothPair ρ A) (T h : ℝ)
    (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1) {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n}
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)) (r : ℝ) :
    rankThreeSobolevSpace n (h*Real.exp r) :=
  if hr : Real.exp r ≤ T then
    roundWeakCurl hn (weakNormalChargeTensor hn pair (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩))
      (mul_pos hh.1 (Real.exp_pos _))
      ((mul_le_of_le_one_left (Real.exp_pos _).le hh.2).trans (hr.trans hT₁))
  else 0

theorem common_weak_curl_trajectory_borel (hn : 0 < n) (pair : SmoothPair ρ A)
    (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1) {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n}
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hg : Measurable (Function.uncurry g)) (hd : Measurable (Function.uncurry d))
    (W : SmoothRankThreeFields n) :
    Measurable (fun r => ⟪commonWeakCurlTrajectory hn pair T h hT₁ hh hG r,
      rankThreeSobolevJet n (h*Real.exp r) W⟫_ℝ) := by
  let F (t : ℝ) := ∫ x, normalTensorSobolevPair ρ (g t) A (d t) W.val x ∂round n
  have hm : Measurable F := normalTensorSobolevPair_integral_measurable pair hg hd (smoothRankThree W)
  have hP (r : ℝ) : ⟪commonWeakCurlTrajectory hn pair T h hT₁ hh hG r,rankThreeSobolevJet n (h*Real.exp r) W⟫_ℝ =
      if Real.exp r ≤ T then F (Real.exp r) else 0 := by
    by_cases hr : Real.exp r ≤ T
    · rw [commonWeakCurlTrajectory,dite_eq_left hr,ite_eq_left hr]
      exact weakNormalCurl_pair hn pair (hG (Real.exp r) ⟨Real.exp_pos _,hr⟩) _ _ W
    · simp only [commonWeakCurlTrajectory,dite_eq_right hr,inner_zero_left,ite_eq_right hr]
  simp_rw [hP]
  exact (hm.comp Real.measurable_exp).ite (measurableSet_le Real.measurable_exp measurable_const) measurable_const

theorem common_weak_curl_trajectory_support (B : Transport.Range S c C T)
    (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1) {g : ℝ → Amb n → ℝ} {d : ℝ → Amb n → Amb n}
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hgS : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → g t x = 0)
    (hdS : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d t x = 0)
    (r : ℝ) (hr : Real.exp r ≤ T) :
    RankThreeDistributionSupported (commonWeakCurlTrajectory hn pair T h hT₁ hh hG r)
      {x | ‖x‖ = Real.sqrt n ∧
        |(commonMovingHeatLevel S B.hs).level (Real.exp r) x| ≤ Components.radius c C} := by
  have ht : Real.exp r ∈ Ioc 0 T := ⟨Real.exp_pos _,hr⟩
  rw [commonWeakCurlTrajectory,dite_eq_left hr]
  intro F hF
  apply weakNormalCurl_support hn p pair (hG _ ht) (hgS _ ht) (hdS _ ht) _ _ F
  intro x hx
  exact hF x ⟨hx.1,Components.support_radius B hx.2⟩

end YauGap.Geometry
