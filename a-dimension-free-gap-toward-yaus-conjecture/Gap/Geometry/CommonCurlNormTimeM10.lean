module

public import Gap.Geometry.CommonCurlAssemble

/-! # Time integration of the actual common weak curl norm -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1300000 in
theorem actual_common_curl_norm_time (B : Transport.Range S c C T) (hT₁ : T ≤ 1) (hh : h ∈ Ioc 0 1)
    (H g : ℝ → Amb n → ℝ) (dH d : ℝ → Amb n → Amb n)
    (hH : ∀ t ∈ Ioc 0 T, VolumeHOne (H t) (dH t))
    (hH₁ : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂round n, |H t x| ≤ 1)
    (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t))
    (hgm : Measurable (Function.uncurry g)) (hdm : Measurable (Function.uncurry d))
    (he : ∀ t ∈ Ioc 0 T, g t =ᵐ[round n] fun x => S.weight x*H t x)
    (he' : ∀ t ∈ Ioc 0 T, d t =ᵐ[round n] fun x => H t x • Transport.commonGradient S x+S.weight x • dH t x)
    (hOut : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → dH t x = 0)
    (J : ι → ℝ → ℝ) (D : ι → ℝ)
    (hJ : ∀ i ∈ S.indices, Integrable (J i) (logTime T)) (hJ₀ : ∀ i ∈ S.indices, 0 ≤ᵐ[logTime T] J i)
    (hD : ∀ i ∈ S.indices, 0 ≤ D i)
    (hComp : ∀ t ∈ Ioc 0 T, ∀ i ∈ S.indices, ∀ F : SmoothRankThreeFields n,
      |∫ x,H t x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          Real.sqrt (D i)*Real.sqrt (J i t)*‖rankThreeSobolevJet n t F‖) :
    let M t := ∫ x in centralBand c C s S.scale t, commonCutoffRootCost S (dH t) x ∂weighted ρ
    Integrable M (logTime T) →
    let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
    let Q t := ‖F (Real.log t)‖^2
    Integrable Q (logTime T) ∧
      (∫ t,Q t ∂logTime T) ≤
        2*(∑ i ∈ S.indices,S.c i*Real.sqrt (D i)*Real.sqrt (∫ t,J i t ∂logTime T))^2+
        8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  intro M hMI F Q
  let ν := logTime T
  let k := 4*Components.traceConstant C*s*h^(49/100 : ℝ)
  let N t := ∑ i ∈ S.indices,(S.c i*Real.sqrt (D i))*Real.sqrt (J i t)
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Components.traceConstant_nonneg (B.hc.trans_le B.hcc).le)) B.hs.le)
    (Real.rpow_nonneg hh.1.le _)
  obtain ⟨hNLp,hN⟩ := finite_root_budget S.indices ν J (fun i => S.c i*Real.sqrt (D i))
    (fun i hi => mul_nonneg (S.positive i hi).le (Real.sqrt_nonneg _)) hJ hJ₀
  have hMi (t : ℝ) : 0 ≤ M t := integral_nonneg_of_ae (ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx => mul_nonneg ((S.weight_bounded B.hs.le).1 x)
      ((pair.2.2.2 x hx).2.1.2.2.1 _)))
  have hQm : Measurable Q := common_weak_curl_cost_measurable hn pair hT₁ hh hG hgm hdm
  have hQ₀ : ∀ t, 0 ≤ Q t := fun _ => sq_nonneg _
  have hBound : ∀ᵐ t ∂ν, Q t ≤ 2*(N t)^2+(2*k)*M t := by
    filter_upwards [Comparison.ae_time T] with t ht
    let u := Real.exp (Real.log t)
    have hu₀ : u = t := Real.exp_log ht.1
    have hu : u ∈ Ioc 0 T := hu₀.symm ▸ ht
    have hhu : h*u ≤ 1 := (mul_le_of_le_one_left hu.1.le hh.2).trans (hu.2.trans hT₁)
    have hP := actual_common_curl_norm B hu hh hhu (hH u hu) (hH₁ u hu) (hG u hu)
      (he u hu) (he' u hu) (hOut u hu) (fun i => Real.sqrt (D i)*Real.sqrt (J i u))
      (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hComp u hu)
    have hPu : ‖F (Real.log t)‖ ≤ N u+Real.sqrt (k*M u) := by
      have hLeft : F (Real.log t) = roundWeakCurl hn (weakNormalChargeTensor hn pair (hG u hu))
          (mul_pos hh.1 hu.1) hhu := by
        unfold F commonWeakCurlTrajectory
        rw [dite_eq_left hu.2]
      rw [hLeft]
      simpa only [N,k,mul_assoc] using hP
    change ‖F (Real.log t)‖^2 ≤ _
    rw [hu₀] at hPu
    refine (pow_le_pow_left₀ (norm_nonneg _) hPu 2).trans ?_
    have hS := Real.sq_sqrt (mul_nonneg hk (hMi t))
    nlinarith only [hS,sq_nonneg (N t-Real.sqrt (k*M t))]
  have hNI : Integrable (fun t => N t^2) ν := hNLp.integrable_sq
  have hDom := (hNI.const_mul 2).add (hMI.const_mul (2*k))
  have hQI : Integrable Q ν := hDom.mono' hQm.aestronglyMeasurable
    (hBound.mono fun t ht => (Real.norm_of_nonneg (hQ₀ t)).trans_le ht)
  refine ⟨hQI,(integral_mono_ae hQI hDom hBound).trans ?_⟩
  have hEq : (∫ t,2*N t^2+(2*k)*M t ∂ν) = (2*(∫ t,N t^2 ∂ν))+(2*k)*(∫ t,M t ∂ν) :=
    (integral_add (hNI.const_mul 2) (hMI.const_mul (2*k))).trans (by simp only [integral_const_mul])
  change (∫ t,2*N t^2+(2*k)*M t ∂ν) ≤ _
  rw [hEq]
  calc
    _ ≤ 2*(∑ i ∈ S.indices,S.c i*Real.sqrt (D i)*Real.sqrt (∫ t,J i t ∂ν))^2+(2*k)*(∫ t,M t ∂ν) :=
      add_le_add (mul_le_mul_of_nonneg_left hN (by norm_num)) le_rfl
    _ = _ := by unfold k ν; ring

end YauGap.Geometry
