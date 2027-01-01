module

public import Gap.Endpoint.CommonResolventHeatCutoff
public import Gap.Angular.SobolevIdentityCap

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private theorem smooth_shifted_cap_jet {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {K B : ℝ} {y : Amb n} (h : |f y| < K) :
    let z x := B+sobolevIdentityCap K (f x)
    gradS z y = gradS f y ∧ lapS z y = lapS f y := by
  let z x := B+sobolevIdentityCap K (f x)
  let g := (fun _ : Amb n => B) + f
  have he : z =ᶠ[𝓝 y] g :=
    (hf.continuous.abs.continuousAt.eventually (gt_mem_nhds h)).mono fun x hx => by
      change B+sobolevIdentityCap K (f x) = B+f x
      rw [(sobolevIdentityCap_agree hx.le).1]
  have heG : gradS z =ᶠ[𝓝 y] gradS g := by
    filter_upwards [he.gradient] with x hx
    change proj x (gradient z x) = proj x (gradient g x)
    rw [hx]
  have hG : gradS g = gradS f := by
    unfold g
    rw [gradS_add contDiff_const hf]
    have hConst : gradS (fun _ : Amb n => B) = 0 := by
      funext x
      simp [gradS,gradient,fderiv_const_apply]
    rw [hConst,zero_add]
  refine ⟨(EventuallyEq.eq_of_nhds heG).trans (congrFun hG y),?_⟩
  change lapS z y = lapS f y
  unfold lapS divS covD
  rw [heG.fderiv_eq,hG]

/-- The final amplitude variable in the nested cutoff uses its original
physical Laplacian equation and the original bounded majorant region.
A smooth shifted cap keeps the global test bounded while preserving
its exact derivative on that region. -/
theorem common_local_amplitude_heat_budget
    (Q : CommonPhysicalSources hn p h s ι)
    {c C T t K cutoffBudget level : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hK : 0 ≤ K) (hCutoff : 0 ≤ cutoffBudget) (hLevel : 0 < level)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hEquation : ∀ᵐ y ∂round n, s*lapS f y = -(ρ y*g y))
    {ζ : Amb n → ℝ} {dζ : Amb n → Amb n} {Lζ : Amb n → ℝ}
    (hζ : BoundedWeakRound ζ dζ Lζ 1) (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y)
    (hSupport : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
    (hBound : ∀ᵐ y ∂round n, ζ y ≠ 0 → |f y|+|g y| ≤ K)
    (hCut : ∀ x, ‖x‖ = Real.sqrt n →
      positiveHeatPrimitive n t (fun y => 2*|Lζ y|+14*‖dζ y‖^2) x ≤ ENNReal.ofReal cutoffBudget) :
    let D := 2*(K+3)
    ∀ x, ‖x‖ = Real.sqrt n →
      positiveHeatPrimitive n t (fun y => (ζ y)^2*‖gradS f y‖^2) x ≤
        ENNReal.ofReal (D^2+(4*D*K/level)*massConstant C+D^2*cutoffBudget) := by
  let φ := sobolevIdentityCap (K+1)
  have hφ := sobolevIdentityCap_smooth (K+1)
  let M := K+3
  have hM : 0 ≤ M := by unfold M; positivity
  have hM' (y : ℝ) : |φ y| ≤ M := by
    by_cases hy : |y| ≤ M
    · unfold φ sobolevIdentityCap
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
        abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      have hleft := sub_le_self (1:ℝ) (Real.smoothTransition.nonneg (y-(K+1+1)))
      have hright := sub_le_self (1:ℝ) (Real.smoothTransition.nonneg (-y-(K+1+1)))
      exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr
        (Real.smoothTransition.le_one _))) hright).trans (mul_le_of_le_one_right (abs_nonneg _) hleft)).trans hy
    · have hz : φ y = 0 := by
        by_cases hleft : y < -M
        · have hZ : 1 ≤ -y-(K+1+1) := by unfold M at hleft; linarith only [hleft]
          simp [φ,sobolevIdentityCap,Real.smoothTransition.one_of_one_le hZ]
        · have hR : M < y := by
            by_contra! hR
            exact hy (abs_le.mpr ⟨le_of_not_gt hleft,hR⟩)
          have hZ : 1 ≤ y-(K+1+1) := by unfold M at hR; linarith only [hR]
          simp [φ,sobolevIdentityCap,Real.smoothTransition.one_of_one_le hZ]
      simpa only [hz,abs_zero] using hM
  let D := 2*M
  have hD : 0 ≤ D := by unfold D; positivity
  let z y := M+φ (f y)
  let dz := gradS z
  let Lz := lapS z
  have hz : ContDiff ℝ ∞ z := contDiff_const.add (hφ.comp hf)
  have hzb (y : Amb n) : z y ∈ Icc 0 D := by
    have hr := abs_le.mp (hM' (f y))
    change -M ≤ φ (f y) ∧ φ (f y) ≤ M at hr
    exact ⟨by unfold z; linarith only [hr.1],by unfold D z; linarith only [hr.2]⟩
  have hRound : BoundedWeakRound z dz Lz D := BoundedWeakRound.smooth (hn := hn) hz
    (Eventually.of_forall fun y => by rw [abs_of_nonneg (hzb y).1]; exact (hzb y).2)
  have hLocal : ∀ᵐ y ∂round n, ζ y ≠ 0 → dz y = gradS f y ∧ Lz y = lapS f y :=
    hBound.mono fun y hy hζy => smooth_shifted_cap_jet hf
      (((le_add_of_nonneg_right (abs_nonneg _)).trans (hy hζy)).trans_lt (by linarith only : K < K+1))
  have hLap : ∀ᵐ y ∂round n, ζ y ≠ 0 → s*(-Lz y) ≤ K*ρ y := by
    filter_upwards [hLocal,hBound,hEquation,round_support n] with y hJy hBy hEq hSy hζy
    have h₀ : g y ≤ K := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hBy hζy))
    have hρ := (h.2.2.2 y hSy).1
    rw [(hJy hζy).2, mul_neg,hEq,neg_neg]
    exact (mul_le_mul_of_nonneg_left h₀ hρ.le).trans_eq (mul_comm _ _)
  dsimp only
  intro x hx
  let Y y := (ζ y)^2*‖dz y‖^2+2*(ζ y)^2*z y*|Lz y|
  let W y := (ζ y)^2*‖gradS f y‖^2
  have hRect := common_weak_profile_heat_budget Q B ht hD hK hCutoff hLevel hζ hRound hζ₀
    (Eventually.of_forall fun y => (hzb y).1) hSupport hLap hx (hCut x hx)
  have hζ₂ : ∀ᵐ y ∂round n, ‖(ζ y)^2‖ ≤ 1 := hζ.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hW : Integrable W (round n) := by
    have hfM : MemLp (gradS f) 2 (round n) :=
      memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous
    exact (hfM.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul (hζ.jet.1.aestronglyMeasurable.pow 2) hζ₂
  have hY : Integrable Y (round n) := by
    have hZL : Integrable (fun y => z y*|Lz y|) (round n) :=
      hRound.integrable.abs.bdd_mul hRound.jet.1.aestronglyMeasurable
        (hRound.abs_bound.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)
    apply (((hRound.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (hζ.jet.1.aestronglyMeasurable.pow 2) hζ₂).add
      ((hZL.bdd_mul (hζ.jet.1.aestronglyMeasurable.pow 2) hζ₂).const_mul 2)).congr
    exact Eventually.of_forall fun y => by simp only [Pi.add_apply,Pi.pow_apply,Y]; ring
  have hDom : W ≤ᵐ[round n] Y := hLocal.mono fun y hy => by
    by_cases hζy : ζ y = 0
    · simp [W,Y,hζy]
    · simp only [W,Y,(hy hζy).1]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (hzb y).1) (abs_nonneg _))
  exact (positiveHeatPrimitive_mono_source hn hx hW hY hDom).trans hRect

end YauGap.Endpoint
