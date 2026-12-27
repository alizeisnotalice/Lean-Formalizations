module

public import R136.BVStrongApproximation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import R136.BVCoordinateFubini
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! ## R136.SoftTruncation -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 800000

def clipSlope (l δ t:ℝ):ℝ:=max 0 (min 1 ((l-δ-t)/δ))
def softMin (l δ t:ℝ):ℝ:=l-2*δ+∫ s in (l-2*δ)..t,clipSlope l δ s

lemma clipSlope_continuous (l δ:ℝ):Continuous (clipSlope l δ):=by
  unfold clipSlope
  fun_prop
lemma clipSlope_nonneg (l δ t:ℝ):0≤ clipSlope l δ t:=le_max_left _ _
lemma clipSlope_le_one (l δ t:ℝ):clipSlope l δ t≤1:=max_le (by norm_num) (min_le_left _ _)
lemma clipSlope_below {l δ t:ℝ} (hδ:0<δ) (ht:t≤ l-2*δ):
    clipSlope l δ t=1 := by
  unfold clipSlope
  rw [min_eq_left ((le_div_iff₀ hδ).mpr (by linarith)),max_eq_right (by norm_num)]
lemma clipSlope_above {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤ t):
    clipSlope l δ t=0 := by
  unfold clipSlope
  have H:(l-δ-t)/δ≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_left ((min_le_right _ _).trans H)]

lemma softMin_hasDerivAt (l δ t:ℝ):HasDerivAt (softMin l δ) (clipSlope l δ t) t := by
  unfold softMin
  have H:=intervalIntegral.integral_hasDerivAt_right (a:=l-2*δ) (b:=t)
    ((clipSlope_continuous l δ).intervalIntegrable _ _)
    ((clipSlope_continuous l δ).stronglyMeasurableAtFilter _ _) (clipSlope_continuous l δ).continuousAt
  exact H.const_add _

lemma softMin_contDiff (l δ:ℝ):ContDiff ℝ 1 (softMin l δ):=by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t=>(softMin_hasDerivAt l δ t).differentiableAt,by
    have h:(deriv (softMin l δ))=clipSlope l δ:=funext (fun t=>(softMin_hasDerivAt l δ t).deriv)
    rw [h]
    exact clipSlope_continuous l δ⟩

lemma softMin_deriv_bound (l δ t:ℝ):|deriv (softMin l δ) t|≤1 := by
  rw [(softMin_hasDerivAt l δ t).deriv,abs_of_nonneg (clipSlope_nonneg _ _ _)]
  exact clipSlope_le_one _ _ _

lemma softMin_deriv_zero {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤ t):
    deriv (softMin l δ) t=0:= (softMin_hasDerivAt l δ t).deriv.trans (clipSlope_above hδ ht)

lemma softMin_lipschitz (l δ:ℝ):LipschitzWith 1 (softMin l δ):=by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t=>(softMin_hasDerivAt l δ t).differentiableAt)
  intro t
  exact_mod_cast (softMin_deriv_bound l δ t)

lemma softMin_eq_below {l δ t:ℝ} (hδ:0<δ) (ht:t≤ l-2*δ):
    softMin l δ t=t := by
  unfold softMin
  have hI:∫ s in (l-2*δ)..t,clipSlope l δ s=∫ _s in (l-2*δ)..t,1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact clipSlope_below hδ hs.2
  rw [hI,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

lemma softMin_eq_above {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤ t):
    softMin l δ t=softMin l δ (l-δ) := by
  unfold softMin
  have hI:∫ s in (l-δ)..t,clipSlope l δ s=0 := by
    have E:∫ s in (l-δ)..t,clipSlope l δ s=∫ _s in (l-δ)..t,0 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact clipSlope_above hδ hs.1
    rw [E,intervalIntegral.integral_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((clipSlope_continuous l δ).intervalIntegrable (l-2*δ) (l-δ))
    ((clipSlope_continuous l δ).intervalIntegrable (l-δ) t),hI,add_zero]

lemma softMin_middle_bounds {l δ t:ℝ} (hδ:0<δ) (ht1:l-2*δ≤ t) (ht2:t≤ l-δ):
    l-2*δ≤ softMin l δ t ∧ softMin l δ t≤ t := by
  unfold softMin
  have h1:0≤∫ s in (l-2*δ)..t,clipSlope l δ s:=
    intervalIntegral.integral_nonneg ht1 (fun _ _=>clipSlope_nonneg _ _ _)
  have h2:∫ s in (l-2*δ)..t,clipSlope l δ s≤∫ _s in (l-2*δ)..t,1:=by
    apply intervalIntegral.integral_mono_on ht1 ((clipSlope_continuous l δ).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro s hs
    exact clipSlope_le_one _ _ _
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h2
  exact ⟨by linarith,by linarith⟩

theorem softMin_uniform_error {l δ:ℝ} (hδ:0<δ) (t:ℝ):
    |softMin l δ t-min t l|≤2*δ := by
  by_cases h1:t≤ l-2*δ
  · rw [softMin_eq_below hδ h1,min_eq_left (by linarith),sub_self,abs_zero]
    linarith
  · by_cases h2:t≤ l-δ
    · obtain ⟨hl,hu⟩:=softMin_middle_bounds hδ (le_of_not_ge h1) h2
      rw [min_eq_left (by linarith),abs_le]
      constructor <;> linarith
    · rw [softMin_eq_above hδ (le_of_not_ge h2)]
      obtain ⟨hl,hu⟩:=softMin_middle_bounds hδ (by linarith: l-2*δ≤ l-δ) le_rfl
      rw [abs_le]
      constructor
      · have H:min t l≤ l:=min_le_right _ _
        linarith
      · have H:l-δ ≤ min t l:=le_min (by linarith) (by linarith)
        linarith

end
end R136

end

/-! ## R136.BVDistributionLimit -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma test_derivative_bounded {d:ℕ} (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    ∃ B:ℝ,0≤ B ∧ ∀ x,‖fderiv ℝ φ x v‖≤ B := by
  have hc:Continuous (fun x=>fderiv ℝ φ x v):=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B,hB⟩:=(hK.fderiv_apply ℝ v).exists_bound_of_continuous hc
  exact ⟨max 0 B,le_max_left _ _,fun x=>(hB x).trans (le_max_right _ _)⟩

lemma distribution_test_product_integrable {d:ℕ} {f:BVSpace d→ℝ}
    (hf:Integrable f volume) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>f x*fderiv ℝ φ x v) volume := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  have hc:Continuous (fun x=>fderiv ℝ φ x v):=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖f x*fderiv ℝ φ x v‖ ≤ ‖f x‖*B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem distribution_test_continuous_L1 {d:ℕ} {f:BVSpace d→ℝ} {fseq:ℕ→BVSpace d→ℝ}
    (hf:Integrable f volume) (hseq:∀ n,Integrable (fseq n) volume)
    (hL1:Tendsto (fun n=>∫ x,‖fseq n x-f x‖ ∂volume) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace d):
    Tendsto (fun n=>∫ x,fseq n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫ x,f x*fderiv ℝ φ x v ∂volume)) := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>B*(∫ x,‖fseq n x-f x‖ ∂volume))
  · intro n
    rw [←integral_sub (distribution_test_product_integrable (hseq n) φ hφ hK v)
      (distribution_test_product_integrable hf φ hφ hK v)]
    simp_rw [←sub_mul]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        (((hseq n).sub hf).norm.const_mul B)
      apply Eventually.of_forall
      intro x
      change ‖(fseq n x-f x)*fderiv ℝ φ x v‖≤ B*‖fseq n x-f x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · simpa using (tendsto_const_nhds (x:=B)).mul hL1

/-- If the distributional test actions of a true L1-convergent sequence are
bounded in magnitude by a vanishing scalar times a test-dependent constant,
the limiting function has exactly zero distributional gradient on D. -/
theorem distribution_zero_of_vanishing_test_actions {d:ℕ} {D:Set (BVSpace d)}
    {f:BVSpace d→ℝ} {fseq:ℕ→BVSpace d→ℝ}
    (hf:Integrable f volume) (hseq:∀ n,Integrable (fseq n) volume)
    (hL1:Tendsto (fun n=>∫ x,‖fseq n x-f x‖ ∂volume) atTop (𝓝 0))
    (ε:ℕ→ℝ) (hε:Tendsto ε atTop (𝓝 0))
    (hbound:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
      ∀ v:BVSpace d,∃ B:ℝ,0≤ B ∧ ∀ n,‖∫ x,fseq n x*fderiv ℝ φ x v ∂volume‖≤ B*ε n):
    zeroDistributionOn D f := by
  intro φ hφ hK hD v
  obtain ⟨B,hB,hb⟩:=hbound φ hφ hK hD v
  have H:=distribution_test_continuous_L1 hf hseq hL1 φ hφ hK v
  have H0:Tendsto (fun n=>∫ x,fseq n x*fderiv ℝ φ x v ∂volume) atTop (𝓝 0):=
    squeeze_zero_norm hb (by simpa using (tendsto_const_nhds (x:=B)).mul hε)
  exact tendsto_nhds_unique H H0

end
end R136

end

/-! ## R136.SmoothTestIBP -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1000000

lemma mollification_contDiff {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (mollification u n) :=
  (shrinkingBump d n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu
    ((shrinkingBump d n).contDiff_normed (μ:=volume))

lemma continuous_mul_compact_integrable {d:ℕ} {f g:BVSpace d→ℝ}
    (hf:Continuous f) (hg:Continuous g) (hK:HasCompactSupport g):
    Integrable (fun x=>f x*g x) volume := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  exact hK.mul_left

lemma smooth_test_ibp {d:ℕ} {f φ:BVSpace d→ℝ} (hf:ContDiff ℝ 1 f)
    (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,f x*fderiv ℝ φ x v) = -(∫ x,fderiv ℝ f x v*φ x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
  · exact continuous_mul_compact_integrable ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) hφ.continuous hK
  · exact continuous_mul_compact_integrable hf.continuous ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)
  · exact continuous_mul_compact_integrable hf.continuous hφ.continuous hK
  · intro x hx; exact hf.differentiable (by norm_num) x
  · intro x hx; exact hφ.differentiable (by norm_num) x

lemma local_test_product_integrable {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>f x*fderiv ℝ φ x v) volume := by
  simpa only [smul_eq_mul,mul_comm] using hf.integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)

lemma local_test_continuous_L1 {d:ℕ} {f:BVSpace d→ℝ} {fs:ℕ→BVSpace d→ℝ}
    (hf:LocallyIntegrable f volume) (hfs:∀ n,LocallyIntegrable (fs n) volume)
    (hL1:∀ n,Integrable (fun x=>fs n x-f x) volume)
    (hT:Tendsto (fun n=>∫ x,‖fs n x-f x‖ ∂volume) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,fs n x*fderiv ℝ φ x v) atTop (𝓝 (∫ x,f x*fderiv ℝ φ x v)) := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>B*(∫ x,‖fs n x-f x‖ ∂volume))
  · intro n
    rw [←integral_sub (local_test_product_integrable (hfs n) φ (hφ.of_le (by norm_num)) hK v)
      (local_test_product_integrable hf φ (hφ.of_le (by norm_num)) hK v)]
    simp_rw [←sub_mul]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        ((hL1 n).norm.const_mul B)
      apply Eventually.of_forall
      intro x
      change ‖(fs n x-f x)*fderiv ℝ φ x v‖≤ B*‖fs n x-f x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · simpa using (tendsto_const_nhds (x:=B)).mul hT
end
end R136

end

/-! ## R136.TruncationKernel -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma normedBump_shift_integral {d:ℕ} (n:ℕ) (y:BVSpace d):
    (∫⁻ x,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=1 := by
  let φ:=shrinkingBump d n
  have hm:Measurable (φ.normed (volume:Measure (BVSpace d))):=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable
  rw [(measurePreserving_sub_right volume y).lintegral_comp hm.ennreal_ofReal,
    ←ofReal_integral_eq_lintegral_ofReal ((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed (μ:=volume)))
    (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one]

def truncKernel {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ) (n:ℕ) (y:BVSpace d):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
    ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))

lemma truncKernel_measurable {d:ℕ} {u φ:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (hφ:Continuous φ) (l δ:ℝ) (n:ℕ):
    Measurable (truncKernel u φ l δ n) := by
  have h:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n z.2))*
      ENNReal.ofReal |φ z.2| *ENNReal.ofReal ((shrinkingBump d n).normed volume (z.2-z.1))) := by
    exact (((clipSlope_continuous l δ).comp (mollification_contDiff hu n).continuous).measurable.comp measurable_snd).ennreal_ofReal.mul
      ((hφ.measurable.comp measurable_snd).abs.ennreal_ofReal) |>.mul
      ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
  exact h.lintegral_prod_right

lemma truncKernel_bound {d:ℕ} (u φ:BVSpace d→ℝ) {B:ℝ} (hb:∀ x,|φ x| ≤ B)
    (l δ:ℝ) (n:ℕ) (y:BVSpace d):truncKernel u φ l δ n y ≤ ENNReal.ofReal B:=by
  unfold truncKernel
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)) :=by
      apply lintegral_mono
      intro x
      apply mul_le_mul_left
      calc
        _ ≤ ENNReal.ofReal 1*ENNReal.ofReal B:=mul_le_mul' (ENNReal.ofReal_le_ofReal (clipSlope_le_one _ _ _)) (ENNReal.ofReal_le_ofReal (hb x))
        _=_:=by simp
    _=_:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normedBump_shift_integral,mul_one]

lemma truncKernel_eventually_zero_good {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (φ:BVSpace d→ℝ) {l δ L:ℝ} (hδ:0<δ) (hL:l ≤ L)
    (y:BVSpace d) (hy:strongApproxValue u y L):
    ∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
  filter_upwards [mollification_uniform_at_strongApproxValue hu y L hy hδ] with n hn
  unfold truncKernel
  have heq:(fun x:BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
      ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=0 :=by
    funext x
    by_cases hx:dist x y ≤ (shrinkingBump d n).rOut
    · have H:=hn x hx
      have ht:l-δ ≤ mollification u n x:=by
        have H': -δ< mollification u n x-L:=(abs_lt.mp H).1
        linarith
      simp [clipSlope_above hδ ht]
    · have hker:(shrinkingBump d n).normed volume (x-y)=0 :=by
        by_contra H
        have H':x-y∈Function.support ((shrinkingBump d n).normed volume):=H
        rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm] at H'
        exact hx H'.le
      simp [hker]
  rw [heq]
  exact lintegral_zero_fun

lemma truncKernel_eventually_zero_outside {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ)
    (y:BVSpace d) (hy:y∉tsupport φ):
    ∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
  obtain ⟨ε,hε,hsub⟩:=Metric.isOpen_iff.mp (isClosed_tsupport φ).isOpen_compl y hy
  filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hε)] with n hn
  unfold truncKernel
  have heq:(fun x:BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
      ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=0 :=by
    funext x
    by_cases hx:dist x y ≤ (shrinkingBump d n).rOut
    · have H:x∉tsupport φ:=hsub (by exact hx.trans_lt hn)
      simp [image_eq_zero_of_notMem_tsupport H]
    · have hker:(shrinkingBump d n).normed volume (x-y)=0 :=by
        by_contra H
        have H':x-y∈Function.support ((shrinkingBump d n).normed volume):=H
        rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm] at H'
        exact hx H'.le
      simp [hker]
  rw [heq]
  exact lintegral_zero_fun

lemma truncKernel_good_integral_zero {d:ℕ} [Nonempty (Fin d)] {u φ:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (hφ:Continuous φ) {B l δ:ℝ} (hb:∀ x,|φ x| ≤ B)
    (hδ:0<δ) (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) (hs:tsupport φ⊆D)
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L):
    Tendsto (fun n=>∫⁻ y in (D\A)ᶜ,truncKernel u φ l δ n y ∂μ) atTop (𝓝 0) :=by
  have H:=tendsto_lintegral_of_dominated_convergence (μ:=μ.restrict (D\A)ᶜ)
    (fun _=>ENNReal.ofReal B) (fun n=>truncKernel_measurable hu hφ l δ n)
    (fun n=>Eventually.of_forall (truncKernel_bound u φ hb l δ n))
    (by rw [lintegral_const]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne) (f:=fun _=>0) ?_
  · simpa using H
  · filter_upwards [ae_restrict_mem (hD.diff hA).compl] with y hy
    have E:∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
      by_cases h:y∈D
      · have h':y∈A:= by
          by_contra hn
          exact hy ⟨h,hn⟩
        obtain ⟨L,hL,hap⟩:=hgood y h'
        exact truncKernel_eventually_zero_good hu φ hδ hL y hap
      · exact truncKernel_eventually_zero_outside u φ l δ y (fun ht=>h (hs ht))
    exact tendsto_const_nhds.congr' (E.mono fun _ hn=>hn.symm)

end
end R136

end

/-! ## R136.TruncationApproximation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1300000

lemma lipOne_abs_sub {F:ℝ→ℝ} (hF:LipschitzWith 1 F) (s t:ℝ):
    |F s-F t| ≤ |s-t|:=by
  simpa [Real.dist_eq] using hF.dist_le_mul s t

lemma lipOne_localIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {F:ℝ→ℝ} (hF:LipschitzWith 1 F):LocallyIntegrable (fun x=>F (u x)) volume:=by
  have hn:LocallyIntegrable (fun x=>|u x|) volume:=fun x=>by simpa [Real.norm_eq_abs] using (hu x).norm
  have H:LocallyIntegrable (fun x=>|u x|+|F 0|) volume:=hn.add (locallyIntegrable_const _)
  apply H.mono (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc
    _=|(F (u x)-F 0)+F 0|:=by ring_nf
    _ ≤ |F (u x)-F 0|+|F 0|:=abs_add_le _ _
    _ ≤ _:=by simpa using add_le_add_left (lipOne_abs_sub hF (u x) 0) |F 0|

lemma lipOne_mollification_error_integrable {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {F:ℝ→ℝ}
    (hF:LipschitzWith 1 F) (n:ℕ):Integrable (fun x=>F (mollification u n x)-F (u x)) volume :=by
  refine ⟨((hF.continuous.comp (mollification_contDiff hu n).continuous).aestronglyMeasurable.sub
    (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)),?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ((lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (lipOne_abs_sub hF _ _)).trans
    (bv_mollification_L1_error hu G n)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.finite)

theorem lipOne_mollification_test_tendsto {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {F:ℝ→ℝ} (hF:LipschitzWith 1 F)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,F (mollification u n x)*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,F (u x)*fderiv ℝ φ x v)) :=by
  apply local_test_continuous_L1 (lipOne_localIntegrable hu hF)
    (fun n=>(hF.continuous.comp (mollification_contDiff hu n).continuous).locallyIntegrable)
    (lipOne_mollification_error_integrable hu G hF) _ φ hφ hK v
  have heq(n:ℕ): (∫ x,‖F (mollification u n x)-F (u x)‖) =
      (∫⁻ x,ENNReal.ofReal |F (mollification u n x)-F (u x)|).toReal :=by
    rw [integral_norm_eq_lintegral_enorm (lipOne_mollification_error_integrable hu G hF n).aestronglyMeasurable]
    simp [Real.eNorm_eq_ofReal_abs]
  change Tendsto (fun n=>∫ x,‖F (mollification u n x)-F (u x)‖) atTop (𝓝 0)
  simp_rw [heq]
  have H:Tendsto (fun n=>∫⁻ x,ENNReal.ofReal |F (mollification u n x)-F (u x)|) atTop (𝓝 0) :=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun n=>ENNReal.ofReal (shrinkingBump d n).rOut*G.mass univ) _ (fun _=>zero_le) _
    · have H:ContinuousAt (fun a:ℝ≥0∞=>a*G.mass univ) 0:=(ENNReal.continuous_mul_const G.finite.ne).continuousAt
      have H0:Tendsto (fun n=>ENNReal.ofReal (shrinkingBump d n).rOut) atTop (𝓝 0):=by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (shrinkingBump_radius_tends d)
      simpa only [zero_mul,Function.comp_def] using H.tendsto.comp H0
    · intro n
      exact (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (lipOne_abs_sub hF _ _)).trans (bv_mollification_L1_error hu G n)
  simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H

end
end R136

end

/-! ## R136.TruncationAction -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_deriv_kernel_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x v:BVSpace d):
    ENNReal.ofReal |fderiv ℝ (mollification u n) x v|  ≤  ENNReal.ofReal ‖v‖*smoothKernel G n x:=by
  have H:=mollification_directional_bound hu G n x v (subset_univ _)
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hφ:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x-y)) G.mass :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Eventually.of_forall hB)
  have hE:ENNReal.ofReal (∫ y,φ.normed volume (x-y) ∂G.mass)=smoothKernel G n x:=
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by rw [ENNReal.ofReal_mul (norm_nonneg _),hE])

lemma softMin_mollification_fderiv {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (l δ:ℝ) (x v:BVSpace d):
    fderiv ℝ (fun x=>softMin l δ (mollification u n x)) x v=
      clipSlope l δ (mollification u n x)*fderiv ℝ (mollification u n) x v :=by
  have H:HasFDerivAt (softMin l δ ∘ mollification u n)
    (clipSlope l δ (mollification u n x) • fderiv ℝ (mollification u n) x) x:=
    (softMin_hasDerivAt l δ (mollification u n x)).comp_hasFDerivAt x
      (((mollification_contDiff hu n).differentiable (by norm_num) x).hasFDerivAt)
  change fderiv ℝ (softMin l δ ∘ mollification u n) x v=_
  rw [H.fderiv]
  rfl

lemma softMin_mollification_action_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (l δ:ℝ) (n:ℕ) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    ENNReal.ofReal |∫ x,softMin l δ (mollification u n x)*fderiv ℝ φ x v|  ≤ 
      ENNReal.ofReal ‖v‖*(∫⁻ y,truncKernel u φ l δ n y ∂G.mass) :=by
  let f:=fun x=>softMin l δ (mollification u n x)
  have hf:ContDiff ℝ 1 f:=(softMin_contDiff l δ).comp ((mollification_contDiff hu n).of_le (by norm_num))
  change ENNReal.ofReal |∫ x,f x*fderiv ℝ φ x v|  ≤  _
  rw [smooth_test_ibp hf hφ hK v,abs_neg,←Real.norm_eq_abs]
  have hI:Integrable (fun x=>fderiv ℝ f x v*φ x) volume:=
    continuous_mul_compact_integrable ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) hφ.continuous hK
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hp(x:BVSpace d):ENNReal.ofReal ‖fderiv ℝ f x v*φ x‖  ≤ 
      ENNReal.ofReal ‖v‖*(ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *smoothKernel G n x) :=by
    rw [norm_mul,Real.norm_eq_abs,(show fderiv ℝ f x v=clipSlope l δ (mollification u n x)*fderiv ℝ (mollification u n) x v from
      softMin_mollification_fderiv hu n l δ x v),abs_mul,abs_of_nonneg (clipSlope_nonneg _ _ _),Real.norm_eq_abs,
      ENNReal.ofReal_mul (mul_nonneg (clipSlope_nonneg _ _ _) (abs_nonneg _)),ENNReal.ofReal_mul (clipSlope_nonneg _ _ _)]
    calc
      _ ≤ ENNReal.ofReal (clipSlope l δ (mollification u n x))*(ENNReal.ofReal ‖v‖*smoothKernel G n x)*ENNReal.ofReal |φ x|:=
        mul_le_mul_left (mul_le_mul_right (mollification_deriv_kernel_bound hu G n x v) _) _
      _=_:=by ac_rfl
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  unfold smoothKernel truncKernel
  simp_rw [←lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne]
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply lintegral_lintegral_swap
  exact (((((clipSlope_continuous l δ).comp (mollification_contDiff hu n).continuous).measurable.comp measurable_fst).ennreal_ofReal.mul
      ((hφ.continuous.measurable.comp measurable_fst).abs.ennreal_ofReal)).mul
      ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)).aemeasurable

end
end R136

end

/-! ## R136.BVMollificationEnergy -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1400000

lemma mollification_norm_fderiv_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x:BVSpace d):
    ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖≤ smoothKernel G n x:=by
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hI:Integrable (fun y=>φ.normed volume (x-y)) G.mass:=by
    have hC:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=φ.continuous_normed.comp (by fun_prop)
    have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
      (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hC
    exact (integrable_const B).mono' hC.aestronglyMeasurable (Eventually.of_forall hB)
  have H:‖fderiv ℝ (mollification u n) x‖ ≤ ∫ y,φ.normed volume (x-y) ∂G.mass:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _=>φ.nonneg_normed (μ:=volume) _))
    intro v
    rw [Real.norm_eq_abs,mul_comm]
    exact mollification_directional_bound hu G n x v (subset_univ _)
  apply (ENNReal.ofReal_le_ofReal H).trans_eq
  exact ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))

lemma smoothKernel_global_mass {d:ℕ} {u:BVSpace d→ℝ}
    (G:PolarGradient univ u) (n:ℕ):(∫⁻ x,smoothKernel G n x)=G.mass univ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  unfold smoothKernel
  rw [lintegral_lintegral_swap]
  · simp_rw [normedBump_shift_integral,lintegral_const,one_mul]
  · exact ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal).aemeasurable

theorem mollification_total_energy {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖)≤ G.mass univ:=
  (lintegral_mono (mollification_norm_fderiv_bound hu G n)).trans_eq (smoothKernel_global_mass G n)

end
end R136

end

/-! ## R136.BVCoordinateLine -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def coordinateLine {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):BVSpace (n+1):=
  (coordSplit i).symm (t,z)

lemma coordinateLine_same {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    coordinateLine i z t i=t:=by
  change (i.insertNth (α:=fun _=>ℝ) t z) i=t
  exact i.insertNth_apply_same (α:=fun _=>ℝ) t z

lemma coordinateLine_other {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ) (j:Fin n):
    coordinateLine i z t (i.succAbove j)=z j:=by
  change (i.insertNth (α:=fun _=>ℝ) t z) (i.succAbove j)=z j
  exact i.insertNth_apply_succAbove (α:=fun _=>ℝ) t z j

lemma coordinateLine_affine {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    coordinateLine i z t=coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ):=by
  ext j
  refine Fin.succAboveCases i ?_ (fun k=>?_) j
  · simp [coordinateLine_same,PiLp.single_apply]
  · simp [coordinateLine_other,PiLp.single_apply,Fin.succAbove_ne i _]

lemma coordinateLine_deriv {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    HasDerivAt (coordinateLine i z) (EuclideanSpace.single i 1:BVSpace (n+1)) t:=by
  rw [show coordinateLine i z=(fun t=>coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ)) from funext (coordinateLine_affine i z)]
  simpa using (((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add (coordinateLine i z 0))

lemma coordinateLine_test_deriv {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) (t:ℝ):
    HasDerivAt (fun s=>φ (coordinateLine i z s)) (fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1)) t:=
  ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (coordinateLine_deriv i z t))

lemma coordinateLine_test_FTC {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) {a b:ℝ} (hab:a≤ b):
    (∫ t in Ioo a b,fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1))=
      φ (coordinateLine i z b)-φ (coordinateLine i z a):=by
  have hC:Continuous (fun t=>fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1)):=by
    have hline:Continuous (coordinateLine i z):=by
      rw [show coordinateLine i z=(fun t=>coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ)) from funext (coordinateLine_affine i z)]
      fun_prop
    exact ((hφ.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>coordinateLine_test_deriv i z hφ t)
    (hC.intervalIntegrable a b)

end
end R136

end

/-! ## R136.BVLayerRamp -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1000000

def layerTent (s:ℝ):ℝ:=max 0 (1-|s-1|)
def layerRamp (s:ℝ):ℝ:=∫ t in (0:ℝ)..s,layerTent t
lemma layerTent_continuous:Continuous layerTent:=by unfold layerTent;fun_prop
lemma layerTent_nonneg (s:ℝ):0≤ layerTent s:=le_max_left _ _
lemma layerTent_le_one (s:ℝ):layerTent s≤1:=max_le zero_le_one (by linarith [abs_nonneg (s-1)])
lemma layerTent_zero_left {s:ℝ} (h:s≤0):layerTent s=0:=by
  unfold layerTent
  rw [abs_of_nonpos (by linarith: s-1≤0),max_eq_left (by linarith)]
lemma layerTent_zero_right {s:ℝ} (h:2≤ s):layerTent s=0:=by
  unfold layerTent
  rw [abs_of_nonneg (by linarith:0≤ s-1),max_eq_left (by linarith)]
lemma layerTent_left {s:ℝ} (h0:0≤ s) (h1:s≤1):layerTent s=s:=by
  unfold layerTent
  rw [abs_of_nonpos (by linarith:s-1≤0)]
  rw [show (1:ℝ)-( -(s-1))=s by ring,max_eq_right h0]
lemma layerTent_right {s:ℝ} (h1:1≤ s) (h2:s≤2):layerTent s=2-s:=by
  unfold layerTent
  rw [abs_of_nonneg (by linarith:0≤ s-1)]
  rw [show (1:ℝ)-(s-1)=2-s by ring,max_eq_right (by linarith)]
lemma layerRamp_hasDerivAt (s:ℝ):HasDerivAt layerRamp (layerTent s) s:=
  intervalIntegral.integral_hasDerivAt_right ((layerTent_continuous.intervalIntegrable _ _))
    (layerTent_continuous.stronglyMeasurableAtFilter _ _) layerTent_continuous.continuousAt
lemma layerRamp_contDiff:ContDiff ℝ 1 layerRamp:=by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s=>(layerRamp_hasDerivAt s).differentiableAt,by
    rw [show deriv layerRamp=layerTent from funext fun s=>(layerRamp_hasDerivAt s).deriv]
    exact layerTent_continuous⟩
lemma layerRamp_mono:Monotone layerRamp:=by
  apply monotone_of_deriv_nonneg
  · exact layerRamp_contDiff.differentiable (by norm_num)
  · intro s
    rw [(layerRamp_hasDerivAt s).deriv]
    exact layerTent_nonneg s
lemma layerRamp_zero_left {s:ℝ} (h:s≤0):layerRamp s=0:=by
  unfold layerRamp
  rw [show (∫ t in (0:ℝ)..s,layerTent t)=∫ _ in (0:ℝ)..s,0 from by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_ge h] at ht
    exact layerTent_zero_left ht.2,intervalIntegral.integral_zero]
lemma layerRamp_two:layerRamp 2=1:=by
  unfold layerRamp
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=1)
    (layerTent_continuous.intervalIntegrable 0 1) (layerTent_continuous.intervalIntegrable 1 2)]
  have h1:(∫ t in (0:ℝ)..1,layerTent t)=∫ t in (0:ℝ)..1,t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num: (0:ℝ)≤1)] at ht
    exact layerTent_left ht.1 ht.2
  have h2:(∫ t in (1:ℝ)..2,layerTent t)=∫ t in (1:ℝ)..2,2-t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num: (1:ℝ)≤2)] at ht
    exact layerTent_right ht.1 ht.2
  have h2':(∫ t in (1:ℝ)..2,2-t)=(∫ _t in (1:ℝ)..2,(2:ℝ))-(∫ t in (1:ℝ)..2,t):=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable (1:ℝ) 2) (continuous_id.intervalIntegrable (1:ℝ) 2)
  rw [h1,h2,h2',integral_id,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
lemma layerRamp_one_right {s:ℝ} (h:2≤ s):layerRamp s=1:=by
  have H:(∫ t in (2:ℝ)..s,layerTent t)=0:=by
    rw [show (∫ t in (2:ℝ)..s,layerTent t)=∫ _ in (2:ℝ)..s,0 from by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact layerTent_zero_right ht.1,intervalIntegral.integral_zero]
  have H':layerRamp s=layerRamp 2+∫ t in (2:ℝ)..s,layerTent t:=by
    unfold layerRamp
    exact (intervalIntegral.integral_add_adjacent_intervals (layerTent_continuous.intervalIntegrable 0 2)
      (layerTent_continuous.intervalIntegrable 2 s)).symm
  rw [H',layerRamp_two,H,add_zero]
lemma layerRamp_bounds (s:ℝ):0≤ layerRamp s ∧ layerRamp s≤1:=by
  by_cases h:s≤0
  · rw [layerRamp_zero_left h];norm_num
  · by_cases h':2≤ s
    · rw [layerRamp_one_right h'];norm_num
    · exact ⟨by simpa [layerRamp_zero_left (le_rfl: (0:ℝ)≤0)] using layerRamp_mono (le_of_not_ge h),
        by simpa [layerRamp_two] using layerRamp_mono (le_of_not_ge h')⟩

end
end R136

end

/-! ## R136.BVLayerEnergy -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def layerScale (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma layerScale_pos (n:ℕ):0< layerScale n:=by unfold layerScale;positivity
lemma layerScale_tends: Tendsto layerScale atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat

def layerApprox {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ) (x:BVSpace d):ℝ:=
  layerRamp ((mollification u n x-t)/layerScale n)
def layerEnergyIntegrand {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ) (x:BVSpace d):ℝ≥0∞:=
  ENNReal.ofReal (layerTent ((mollification u n x-t)/layerScale n)/layerScale n) *
    ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖
def layerEnergy {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ):ℝ≥0∞:=
  ∫⁻ x,layerEnergyIntegrand u n t x

lemma layerApprox_smooth {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ) (t:ℝ):
    ContDiff ℝ 1 (layerApprox u n t):=by
  unfold layerApprox
  exact layerRamp_contDiff.comp (((mollification_contDiff hu n).of_le (by norm_num)).sub contDiff_const |>.div_const _)

lemma layerApprox_deriv_energy {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ) (t:ℝ) (x:BVSpace d):
    ENNReal.ofReal ‖fderiv ℝ (layerApprox u n t) x‖=layerEnergyIntegrand u n t x:=by
  let s:=layerScale n
  let f:=fun x:BVSpace d=>(mollification u n x-t)/s
  have hf:HasFDerivAt f (s⁻¹ • fderiv ℝ (mollification u n) x) x:=by
    change HasFDerivAt (fun x=>(mollification u n x-t)/s) _ x
    have H:=(((mollification_contDiff hu n).differentiable (by norm_num) x).hasFDerivAt.sub_const t).const_smul s⁻¹
    have he : (fun x => (mollification u n x-t)/s) = s⁻¹ • (fun x => mollification u n x-t) := by
      funext y; simp only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [he]; exact H
  have H:HasFDerivAt (layerRamp ∘ f) (layerTent (f x) • (s⁻¹ • fderiv ℝ (mollification u n) x)) x:=
    (layerRamp_hasDerivAt (f x)).comp_hasFDerivAt x hf
  change ENNReal.ofReal ‖fderiv ℝ (layerRamp ∘ f) x‖=_
  rw [H.fderiv,smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg (layerTent_nonneg _) (inv_nonneg.mpr (layerScale_pos n).le)),
    ENNReal.ofReal_mul (mul_nonneg (layerTent_nonneg _) (inv_nonneg.mpr (layerScale_pos n).le))]
  rfl

lemma layerEnergyIntegrand_measurable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    Measurable (fun z:ℝ×BVSpace d=>layerEnergyIntegrand u n z.1 z.2):=by
  unfold layerEnergyIntegrand
  exact (((layerTent_continuous.measurable.comp ((((mollification_contDiff hu n).continuous.measurable.comp measurable_snd).sub measurable_fst).div_const _)).div_const _).ennreal_ofReal).mul
    ((((mollification_contDiff hu n).continuous_fderiv (by norm_num)).norm.measurable.comp measurable_snd).ennreal_ofReal)

lemma layerEnergy_measurable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):Measurable (layerEnergy u n):=
  (layerEnergyIntegrand_measurable hu n).lintegral_prod_right

lemma layerTent_scaled_bound (a:ℝ) {s:ℝ} (hs:0< s):
    (∫⁻ t:ℝ,ENNReal.ofReal (layerTent ((a-t)/s)/s)) ≤ 2:=by
  have H(t:ℝ):ENNReal.ofReal (layerTent ((a-t)/s)/s) ≤
      (Icc (a-2*s) a).indicator (fun _=>ENNReal.ofReal (1/s)) t:=by
    by_cases ht:t∈Icc (a-2*s) a
    · rw [indicator_of_mem ht]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (layerTent_le_one _) hs.le)
    · rw [indicator_of_notMem ht]
      have hz:layerTent ((a-t)/s)=0:=by
        rcases lt_or_ge a t with h|h
        · exact layerTent_zero_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
        · have hh:t< a-2*s:=lt_of_not_ge (fun hh=>ht ⟨hh,h⟩)
          exact layerTent_zero_right ((le_div_iff₀ hs).mpr (by linarith))
      rw [hz,zero_div,ENNReal.ofReal_zero]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
  rw [show a-(a-2*s)=2*s by ring,←ENNReal.ofReal_mul (div_nonneg zero_le_one hs.le)]
  rw [show (1/s)*(2*s)=2 by field_simp [hs.ne']]
  norm_num

lemma layerEnergy_integral_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ t:ℝ,layerEnergy u n t) ≤ 2*G.mass univ:=by
  unfold layerEnergy
  rw [lintegral_lintegral_swap (layerEnergyIntegrand_measurable hu n).aemeasurable]
  calc
    _ ≤ ∫⁻ x,2*ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖:=by
      apply lintegral_mono
      intro x
      change (∫⁻ t:ℝ,ENNReal.ofReal (layerTent ((mollification u n x-t)/layerScale n)/layerScale n)*
        ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖)≤_
      rw [lintegral_mul_const _ (by unfold layerTent;fun_prop)]
      exact mul_le_mul_left (layerTent_scaled_bound (mollification u n x) (layerScale_pos n)) _
    _ = 2*(∫⁻ x,ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖):=by
      rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _:=mul_le_mul_right (mollification_total_energy hu G n) _

lemma layerEnergy_finite {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (t:ℝ):layerEnergy u n t<⊤:=by
  unfold layerEnergy
  have H:∀ x,layerEnergyIntegrand u n t x≤ ENNReal.ofReal (1/layerScale n)*
      ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖:=by
    intro x
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (layerTent_le_one _) (layerScale_pos n).le)) _
  refine (lintegral_mono H).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((mollification_total_energy hu G n).trans_lt G.finite)

end
end R136

end

/-! ## R136.SmoothTestL2 -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def BVTestSpace (d:ℕ):Submodule ℝ (BVSpace d→ℝ) where
  carrier:={φ|ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧ HasCompactSupport φ}
  zero_mem':=⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem':=fun h k=>⟨h.1.add k.1,h.2.add k.2⟩
  smul_mem':=by
    intro c φ h
    change ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun x=>c*φ x) ∧ HasCompactSupport (fun x=>c*φ x)
    exact ⟨contDiff_const.mul h.1,(show HasCompactSupport ((fun _:BVSpace d=>c)*φ) from h.2.mul_left)⟩

lemma BVTestSpace_memLp {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (φ:BVTestSpace d):
    MemLp (φ:BVSpace d→ℝ) 2 μ:=by
  obtain ⟨C,hC⟩:=φ.2.2.exists_bound_of_continuous φ.2.1.continuous
  exact MemLp.of_bound φ.2.1.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

def BVTestL2 {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:BVTestSpace d→ₗ[ℝ] Lp ℝ 2 μ where
  toFun φ:=(BVTestSpace_memLp μ φ).toLp (φ:BVSpace d→ℝ)
  map_add' φ ψ:=by
    change (BVTestSpace_memLp μ (φ+ψ)).toLp ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ))=_
    exact MemLp.toLp_add (BVTestSpace_memLp μ φ) (BVTestSpace_memLp μ ψ)
  map_smul' c φ:=by
    change (BVTestSpace_memLp μ (c•φ)).toLp (↑(c•φ):BVSpace d→ℝ)=c • (BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (BVTestSpace_memLp μ (c•φ)),
      Lp.coeFn_smul (c:ℝ) (((BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)):Lp ℝ 2 μ),MemLp.coeFn_toLp (BVTestSpace_memLp μ φ)] with x h1 h2 h3
    rw [h1,h2]
    change c*φ.1 x=c*(((BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)):Lp ℝ 2 μ) x
    rw [h3]

def BVTestAction {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume) (v:BVSpace d):BVTestSpace d→ₗ[ℝ] ℝ where
  toFun φ:= -(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x v)
  map_add' φ ψ:=by
    have hφ:ContDiff ℝ 1 (φ:BVSpace d→ℝ):=φ.2.1.of_le (by norm_num)
    have hψ:ContDiff ℝ 1 (ψ:BVSpace d→ℝ):=ψ.2.1.of_le (by norm_num)
    change -(∫ x,u x*fderiv ℝ ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ)) x v)=_
    have HD(x:BVSpace d):fderiv ℝ ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ)) x v=
        fderiv ℝ (φ:BVSpace d→ℝ) x v+fderiv ℝ (ψ:BVSpace d→ℝ) x v:=by
      rw [fderiv_add (hφ.differentiable (by norm_num) x) (hψ.differentiable (by norm_num) x),_root_.add_apply]
    simp_rw [HD,mul_add]
    rw [integral_add (local_test_product_integrable hu φ hφ φ.2.2 v)
      (local_test_product_integrable hu ψ hψ ψ.2.2 v)]
    ring

  map_smul' c φ:=by
    change -(∫ x,u x*fderiv ℝ (c • (φ:BVSpace d→ℝ)) x v)=c*-(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x v)
    have HD(x:BVSpace d):fderiv ℝ (c•(φ:BVSpace d→ℝ)) x v=c*fderiv ℝ (φ:BVSpace d→ℝ) x v:=by
      rw [fderiv_const_smul (φ.2.1.differentiable (by norm_num) x) c,_root_.smul_apply,smul_eq_mul]
    simp_rw [HD,mul_left_comm (u _) c,integral_const_mul,mul_neg]

/-- The exact distribution action, when bounded by the actual L² norm for
a finite reference measure, is represented by a genuine real L² density.
The proof descends to the range and uses Hahn–Banach and Hilbert Riesz. -/
theorem BVTestAction_representation {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume) (v:BVSpace d) {C:ℝ} (hC:0≤ C)
    (hBound:∀ φ:BVTestSpace d,‖BVTestAction u hu v φ‖≤ C*‖BVTestL2 μ φ‖):
    ∃ F:Lp ℝ 2 μ,∀ φ:BVTestSpace d,BVTestAction u hu v φ=∫ x,φ.1 x*F x ∂μ:=by
  let T:=BVTestL2 μ
  let A:=BVTestAction u hu v
  have hk:LinearMap.ker T≤ LinearMap.ker A:=by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hb:=hBound φ
    change ‖A φ‖≤ C*‖T φ‖ at hb
    rw [hφ,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let Q:LinearMap.range T→ₗ[ℝ] ℝ:=((LinearMap.ker T).liftQ A hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ(φ:BVTestSpace d):Q ⟨T φ,LinearMap.mem_range_self _ _⟩=A φ:=by simp [Q]
  have hQB(ψ:LinearMap.range T):‖Q ψ‖ ≤ C*‖ψ‖:=by
    obtain ⟨φ,hφ⟩:=ψ.2
    have he:ψ= ⟨T φ,LinearMap.mem_range_self _ _⟩:=Subtype.ext hφ.symm
    rw [he,hQ]
    exact hBound φ
  obtain ⟨E,hE,hEn⟩:=exists_extension_norm_eq (LinearMap.range T) (Q.mkContinuous C hQB)
  let F:= (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm E
  refine ⟨F,?_⟩
  intro φ
  have he:E (T φ)=A φ:=by
    rw [←hQ φ]
    exact hE ⟨T φ,LinearMap.mem_range_self _ _⟩
  rw [←he,←InnerProductSpace.toDual_symm_apply (𝕜:=ℝ),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (BVTestSpace_memLp μ φ)] with x hx
  change @inner ℝ ℝ _ (F x) ((BVTestL2 μ φ) x)=φ.1 x*F x
  change @inner ℝ ℝ _ (F x) (((BVTestSpace_memLp μ φ).toLp ↑φ) x)=φ.1 x*F x
  rw [hx]
  rfl

end
end R136

end

/-! ## R136.BVSupTestExtension -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000

def compactToBounded {X:Type*} [TopologicalSpace X] (f:C_c(X,ℝ)):X→ᵇℝ:=by
  let B:=Classical.choose (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  have hB:∀ x,‖f x‖≤ B:=Classical.choose_spec (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  exact BoundedContinuousFunction.mkOfBound ⟨f,f.continuous⟩ (2*B)
    (BoundedContinuousFunction.dist_le_two_norm' hB)

@[simp] lemma compactToBounded_apply {X:Type*} [TopologicalSpace X] (f:C_c(X,ℝ)) (x:X):
    compactToBounded f x=f x:=rfl

def compactToBoundedLinear {X:Type*} [TopologicalSpace X]:C_c(X,ℝ)→ₗ[ℝ] (X→ᵇℝ) where
  toFun:=compactToBounded
  map_add' f g:=by ext x;rfl
  map_smul' c f:=by ext x;rfl

def BVTestCc {d:ℕ}:BVTestSpace d→ₗ[ℝ] C_c(BVSpace d,ℝ) where
  toFun f:=⟨⟨f,f.2.1.continuous⟩,f.2.2⟩
  map_add' f g:=by ext x;rfl
  map_smul' c f:=by ext x;rfl

theorem linear_action_extend_from_range {V W:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T:V→ₗ[ℝ] W) (A:V→ₗ[ℝ] ℝ) {C:ℝ} (hC:0≤ C) (hB:∀ φ:V,‖A φ‖≤ C*‖T φ‖):
    ∃ E:W→L[ℝ] ℝ,‖E‖≤ C ∧ ∀ φ:V,E (T φ)=A φ:=by
  have hk:LinearMap.ker T≤ LinearMap.ker A:=by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hb:=hB φ
    rw [hφ,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let Q:LinearMap.range T→ₗ[ℝ] ℝ:=((LinearMap.ker T).liftQ A hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ(φ:V):Q ⟨T φ,LinearMap.mem_range_self _ _⟩=A φ:=by simp [Q]
  have hQB(ψ:LinearMap.range T):‖Q ψ‖≤ C*‖ψ‖:=by
    obtain ⟨φ,hφ⟩:=ψ.2
    have he:ψ=⟨T φ,LinearMap.mem_range_self _ _⟩:=Subtype.ext hφ.symm
    rw [he,hQ]
    exact hB φ
  obtain ⟨E,hE,hEn⟩:=exists_extension_norm_eq (LinearMap.range T) (Q.mkContinuous C hQB)
  refine ⟨E,hEn.trans_le (Q.mkContinuous_norm_le hC hQB),?_⟩
  intro φ
  rw [←hQ φ]
  exact hE ⟨T φ,LinearMap.mem_range_self _ _⟩

theorem BVTestAction_sup_extension {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (v:BVSpace d) {C:ℝ} (hC:0≤ C)
    (hBound:∀ φ:BVTestSpace d,∀ B:ℝ,0≤ B→(∀ x,|φ.1 x|≤ B)→‖BVTestAction u hu v φ‖≤ C*B):
    ∃ L:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ,
      (∀ f:C_c(BVSpace d,ℝ),∀ B:ℝ,0≤ B→(∀ x,|f x|≤ B)→|L f|≤ C*B) ∧
      ∀ φ:BVTestSpace d,L (BVTestCc φ)=BVTestAction u hu v φ:=by
  let T:BVTestSpace d→ₗ[ℝ] (BVSpace d→ᵇℝ):=compactToBoundedLinear.comp BVTestCc
  let A:=BVTestAction u hu v
  have hB(φ:BVTestSpace d):‖A φ‖≤ C*‖T φ‖:=by
    apply hBound φ _ (norm_nonneg _)
    intro x
    change ‖(T φ) x‖≤‖T φ‖
    exact (T φ).norm_coe_le_norm x
  obtain ⟨E,hEbound,hE⟩:=linear_action_extend_from_range T A hC hB
  let L:=E.toLinearMap.comp compactToBoundedLinear
  refine ⟨L,?_,?_⟩
  · intro f B hB hb
    change ‖E (compactToBounded f)‖ ≤ C*B
    have hfb:‖compactToBounded f‖≤ B:=(BoundedContinuousFunction.norm_le hB).mpr
      (fun x=>by simpa only [compactToBounded_apply,Real.norm_eq_abs] using hb x)
    exact (E.le_opNorm _).trans (mul_le_mul hEbound hfb (norm_nonneg _) hC)
  · intro φ
    change E (T φ)=A φ
    exact hE φ

end
end R136

end

/-! ## R136.SignedCcPositive -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {X:Type*} [TopologicalSpace X]

def CcSupBound (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) (C:ℝ):Prop:=
  ∀ f:C_c(X,ℝ),∀ B:ℝ,0≤ B→(∀ x,|f x|≤ B)→|L f|≤ C*B

def CcPositiveAux (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) (f:C_c(X,ℝ)):ℝ:=
  sSup (L '' Icc 0 f)

lemma CcPositiveAux_nonempty (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {f:C_c(X,ℝ)} (hf:0≤ f):
    (L '' Icc 0 f).Nonempty:=⟨L 0,Set.mem_image_of_mem L ⟨le_rfl,hf⟩⟩

lemma CcPositiveAux_bdd (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)):BddAbove (L '' Icc 0 f):=by
  obtain ⟨B,hB⟩:=f.hasCompactSupport.exists_bound_of_continuous f.continuous
  refine ⟨C*max B 0,?_⟩
  rintro y ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (hL g _ (le_max_right _ _) (fun x=>by
    have h0:0 ≤ g x:=hg.1 x
    have hgf:g x≤ f x:=hg.2 x
    rw [abs_of_nonneg h0]
    exact hgf.trans ((le_abs_self _).trans ((hB x).trans (le_max_left _ _)))))

lemma CcPositiveAux_ge (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hg:0≤ g) (hgf:g≤ f):L g≤ CcPositiveAux L f:=
  le_csSup (CcPositiveAux_bdd L hL f) ⟨g,⟨hg,hgf⟩,rfl⟩

lemma CcPositiveAux_nonneg (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f):0≤ CcPositiveAux L f:=by
  simpa only [map_zero] using CcPositiveAux_ge L hL (g:=0) le_rfl hf

lemma CcPositiveAux_bound (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f) {B:ℝ} (hB:0≤ B) (hb:∀ x,f x≤ B):
    CcPositiveAux L f≤ C*B:=by
  apply csSup_le (CcPositiveAux_nonempty L hf)
  rintro y ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (hL g B hB (fun x=>by rw [abs_of_nonneg (hg.1 x)];exact (hg.2 x).trans (hb x)))

lemma CcPositiveAux_mono (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hf:0≤ f) (hfg:f≤ g):CcPositiveAux L f≤ CcPositiveAux L g:=by
  apply csSup_le (CcPositiveAux_nonempty L hf)
  rintro y ⟨h,hh,rfl⟩
  exact CcPositiveAux_ge L hL hh.1 (hh.2.trans hfg)

lemma CcPositiveAux_zero (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C):
    CcPositiveAux L 0=0:=by
  have H:=CcPositiveAux_bound L hL (f:=0) le_rfl (B:=0) le_rfl (fun x=>le_rfl)
  rw [mul_zero] at H
  exact le_antisymm H (CcPositiveAux_nonneg L hL le_rfl)

lemma CcPositiveAux_add (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hf:0≤ f) (hg:0≤ g):
    CcPositiveAux L (f+g)=CcPositiveAux L f+CcPositiveAux L g:=by
  have hfg:0≤ f+g:=fun x=>add_nonneg (hf x) (hg x)
  apply le_antisymm
  · apply csSup_le (CcPositiveAux_nonempty L hfg)
    rintro y ⟨h,hh,rfl⟩
    let h1:=h⊓f
    let h2:=h-h1
    have h10:0≤ h1:=le_inf hh.1 hf
    have h1f:h1≤ f:=inf_le_right
    have h20:0≤ h2:=by
      intro x
      change 0≤ h x-min (h x) (f x)
      exact sub_nonneg.mpr (min_le_left _ _)
    have h2g:h2≤ g:=by
      intro x
      change h x-min (h x) (f x)≤ g x
      rcases le_total (h x) (f x) with hx|hx
      · rw [min_eq_left hx,_root_.sub_self];exact hg x
      · rw [min_eq_right hx]
        have H:=hh.2 x
        change h x≤ f x+g x at H
        linarith
    have hEq:h=h1+h2:=by unfold h2;abel
    rw [hEq,map_add]
    exact add_le_add (CcPositiveAux_ge L hL h10 h1f) (CcPositiveAux_ge L hL h20 h2g)
  · have Hf:∀ a∈L '' Icc 0 f,a+CcPositiveAux L g≤ CcPositiveAux L (f+g):=by
      rintro a ⟨h,hh,rfl⟩
      have Hg:CcPositiveAux L g≤ CcPositiveAux L (f+g)-L h:=by
        apply csSup_le (CcPositiveAux_nonempty L hg)
        rintro b ⟨k,hk,rfl⟩
        have hk0:0≤ h+k:=fun x=>add_nonneg (hh.1 x) (hk.1 x)
        have hkfg:h+k≤ f+g:=fun x=>add_le_add (hh.2 x) (hk.2 x)
        have H:=CcPositiveAux_ge L hL hk0 hkfg
        rw [map_add] at H
        linarith
      linarith
    have HH:CcPositiveAux L f≤ CcPositiveAux L (f+g)-CcPositiveAux L g:=by
      apply csSup_le (CcPositiveAux_nonempty L hf)
      intro a ha
      have H:=Hf a ha
      linarith
    linarith

lemma CcPositiveAux_smul (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f) {c:ℝ} (hc:0≤ c):CcPositiveAux L (c • f)=c*CcPositiveAux L f:=by
  rcases hc.eq_or_lt with h|h
  · rw [←h,zero_smul,zero_mul,CcPositiveAux_zero L hL]
  have hcf:0≤ c•f:=fun x=>mul_nonneg hc (hf x)
  apply le_antisymm
  · apply csSup_le (CcPositiveAux_nonempty L hcf)
    rintro y ⟨g,hg,rfl⟩
    have hg0:0≤ c⁻¹•g:=fun x=>mul_nonneg (inv_nonneg.mpr hc) (hg.1 x)
    have hgf:c⁻¹•g≤ f:=by
      intro x
      change c⁻¹*g x≤ f x
      rw [inv_mul_le_iff₀ h]
      have hG : g x ≤ (c • f) x := hg.2 x
      simpa only [CompactlySupportedContinuousMap.smul_apply,smul_eq_mul] using hG
    have H:=CcPositiveAux_ge L hL hg0 hgf
    rw [map_smul,smul_eq_mul] at H
    exact (inv_mul_le_iff₀ h).mp H
  · have H:CcPositiveAux L f ≤ (CcPositiveAux L (c•f))/c:=by
      apply csSup_le (CcPositiveAux_nonempty L hf)
      rintro y ⟨g,hg,rfl⟩
      apply (le_div_iff₀ h).mpr
      have h1:0≤ c•g:=fun x=>mul_nonneg hc (hg.1 x)
      have h2:c•g≤ c•f:=fun x=>mul_le_mul_of_nonneg_left (hg.2 x) hc
      have HH:=CcPositiveAux_ge L hL h1 h2
      rwa [map_smul,smul_eq_mul,mul_comm c] at HH
    simpa only [mul_comm c] using (le_div_iff₀ h).mp H

def CcPosPart (f:C_c(X,ℝ)):C_c(X,ℝ):=f⊔0
def CcNegPart (f:C_c(X,ℝ)):C_c(X,ℝ):=(-f)⊔0
lemma CcPosPart_nonneg (f:C_c(X,ℝ)):0≤ CcPosPart f:=le_sup_right
lemma CcNegPart_nonneg (f:C_c(X,ℝ)):0≤ CcNegPart f:=le_sup_right
lemma CcPart_sub (f:C_c(X,ℝ)):CcPosPart f-CcNegPart f=f:=by
  ext x
  change max (f x) 0-max (-f x) 0=f x
  rcases le_total (f x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith:0≤ -f x)];ring
  · rw [max_eq_left h,max_eq_right (by linarith: -f x ≤ 0)];ring

/-- The genuine Jordan positive functional, constructed by pointwise
Riesz decomposition on compactly supported continuous real functions. -/
def CcPositivePart (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C):C_c(X,ℝ)→ₗ[ℝ] ℝ where
  toFun f:=CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f)
  map_add' f g:=by
    have H:(CcPosPart (f+g)+CcNegPart f)+CcNegPart g=
        (CcNegPart (f+g)+CcPosPart f)+CcPosPart g:=by
      -- compare pointwise, avoiding any Archimedean constraint on functions
      ext x
      have E1:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub f)
      have E2:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub g)
      have E3:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub (f+g))
      dsimp at E1 E2 E3
      change CcPosPart (f+g) x+CcNegPart f x+CcNegPart g x=
        CcNegPart (f+g) x+CcPosPart f x+CcPosPart g x
      linarith
    have H1:=congrArg (CcPositiveAux L) H
    simp_rw [CcPositiveAux_add L hL (show 0≤ CcPosPart (f+g)+CcNegPart f from fun x=>add_nonneg (CcPosPart_nonneg _ x) (CcNegPart_nonneg _ x)) (CcNegPart_nonneg _),
      CcPositiveAux_add L hL (show 0≤ CcNegPart (f+g)+CcPosPart f from fun x=>add_nonneg (CcNegPart_nonneg _ x) (CcPosPart_nonneg _ x)) (CcPosPart_nonneg _),
      CcPositiveAux_add L hL (CcPosPart_nonneg _) (CcNegPart_nonneg _),CcPositiveAux_add L hL (CcNegPart_nonneg _) (CcPosPart_nonneg _)] at H1
    change CcPositiveAux L (CcPosPart (f+g))-CcPositiveAux L (CcNegPart (f+g))=
      (CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))+(CcPositiveAux L (CcPosPart g)-CcPositiveAux L (CcNegPart g))
    linarith
  map_smul' c f:=by
    rcases le_total 0 c with hc|hc
    · have hp:CcPosPart (c•f)=c•CcPosPart f:=by
        ext x
        change max (c*f x) 0=c*max (f x) 0
        rw [mul_max_of_nonneg _ _ hc,mul_zero]
      have hn:CcNegPart (c•f)=c•CcNegPart f:=by
        ext x
        change max (-(c*f x)) 0=c*max (-f x) 0
        rw [mul_max_of_nonneg _ _ hc,mul_zero,mul_neg]
      change CcPositiveAux L (CcPosPart (c•f))-CcPositiveAux L (CcNegPart (c•f))=c*(CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))
      rw [hp,hn,CcPositiveAux_smul L hL (CcPosPart_nonneg _) hc,CcPositiveAux_smul L hL (CcNegPart_nonneg _) hc]
      ring
    · have hc':0≤ -c:=neg_nonneg.mpr hc
      have hp:CcPosPart (c•f)=(-c)•CcNegPart f:=by
        ext x
        change max (c*f x) 0=(-c)*max (-f x) 0
        rw [mul_max_of_nonneg _ _ hc',mul_zero,neg_mul_neg]
      have hn:CcNegPart (c•f)=(-c)•CcPosPart f:=by
        ext x
        change max (-(c*f x)) 0=(-c)*max (f x) 0
        rw [mul_max_of_nonneg _ _ hc',mul_zero,neg_mul]
      change CcPositiveAux L (CcPosPart (c•f))-CcPositiveAux L (CcNegPart (c•f))=c*(CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))
      rw [hp,hn,CcPositiveAux_smul L hL (CcNegPart_nonneg _) hc',CcPositiveAux_smul L hL (CcPosPart_nonneg _) hc']
      ring

lemma CcPositivePart_eq_aux (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f):CcPositivePart L hL f=CcPositiveAux L f:=by
  have hp:CcPosPart f=f:=sup_eq_left.mpr hf
  have hn:CcNegPart f=0:=by
    apply sup_eq_right.mpr
    intro x
    exact neg_nonpos.mpr (hf x)
  change CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f)=_
  rw [hp,hn,CcPositiveAux_zero L hL,sub_zero]

lemma CcPositivePart_pos (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)) (hf:0≤ f):0≤ CcPositivePart L hL f:=by
  rw [CcPositivePart_eq_aux L hL hf]
  exact CcPositiveAux_nonneg L hL hf

lemma CcNegativePart_pos (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)) (hf:0≤ f):0≤(CcPositivePart L hL-L) f:=by
  change 0≤ CcPositivePart L hL f-L f
  rw [CcPositivePart_eq_aux L hL hf]
  exact sub_nonneg.mpr (CcPositiveAux_ge L hL hf le_rfl)

end
end R136

end

/-! ## R136.ActualTruncation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

lemma softMin_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) {l δ:ℝ} (hδ:0<δ)
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,|φ x| ≤ B) (v:BVSpace d):
    ENNReal.ofReal |∫ x,softMin l δ (u x)*fderiv ℝ φ x v| ≤
      ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)) :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have Hn:=lipOne_mollification_test_tendsto hu G (softMin_lipschitz l δ) φ hφ hK v
  have Hleft:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hn.abs
  have Hgood:=truncKernel_good_integral_zero hu hφ.continuous hb hδ G.mass hD hA hs hgood
  have Hright:Tendsto (fun n=>ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)+
      ∫⁻ y in (D\A)ᶜ,truncKernel u φ l δ n y ∂G.mass)) atTop
      (𝓝 (ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)))):=by
    have H:=(tendsto_const_nhds (x:=ENNReal.ofReal B*G.mass (D\A))).add Hgood
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal ‖v‖) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
  apply le_of_tendsto_of_tendsto' Hleft Hright
  intro n
  refine (softMin_mollification_action_bound hu G l δ n φ (hφ.of_le (by norm_num)) hK v).trans ?_
  apply mul_le_mul_right
  rw [←lintegral_add_compl _ (hD.diff hA)]
  apply add_le_add_left
  exact (lintegral_mono (truncKernel_bound u φ hb l δ n)).trans_eq (by simp)

lemma hardMin_lipschitz (l:ℝ):LipschitzWith 1 (fun t:ℝ=>min t l):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right l h)),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total l s with hls|hsl
    · rw [min_eq_right hls,min_eq_right (hls.trans h)];linarith
    · rw [min_eq_left hsl]
      have H:=min_le_left t l
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right l h)),abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total l t with hlt|htl
    · rw [min_eq_right hlt,min_eq_right (hlt.trans h)];linarith
    · rw [min_eq_left htl]
      have H:=min_le_left s l
      linarith

lemma softMin_test_tendsto_hardMin {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (l:ℝ) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n:ℕ=>∫ x,softMin l (1/((n:ℝ)+1)) (u x)*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,min (u x) l*fderiv ℝ φ x v)) :=by
  have hI:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n:ℕ=>(2*(1/((n:ℝ)+1)))*(∫ x,‖fderiv ℝ φ x v‖))
  · intro n
    rw [←integral_sub (local_test_product_integrable (lipOne_localIntegrable hu (softMin_lipschitz l (1/((n:ℝ)+1)))) φ hφ hK v)
      (local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz l)) φ hφ hK v)]
    simp_rw [←sub_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hI.norm.const_mul _)
    apply Eventually.of_forall
    intro x
    change ‖(softMin l (1/((n:ℝ)+1)) (u x)-min (u x) l)*fderiv ℝ φ x v‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (softMin_uniform_error (by positivity) _) (abs_nonneg _)
  · have H:Tendsto (fun n:ℕ=>(2:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using H.mul_const (∫ x,‖fderiv ℝ φ x v‖)

/-- Distributional truncation estimate on a good set of actual strong
approximate continuity. Uses mollification, exact real gradient measures,
compact-test IBP and dominated convergence, without assuming coarea. -/
theorem hardMin_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) {l:ℝ}
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,|φ x| ≤ B) (v:BVSpace d):
    ENNReal.ofReal |∫ x,min (u x) l*fderiv ℝ φ x v| ≤
      ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)) :=by
  apply le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (softMin_test_tendsto_hardMin hu l φ (hφ.of_le (by norm_num)) hK v).abs) tendsto_const_nhds
  intro n
  exact softMin_action_bound hu G hD hA (by positivity:0<1/((n:ℝ)+1)) hgood φ hφ hK hs hb v

end
end R136

end

/-! ## R136.TruncationSequence -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma test_action_indicator_same {d:ℕ} (f φ:BVSpace d→ℝ) (v:BVSpace d)
    {D:Set (BVSpace d)} (hs:tsupport φ⊆D):
    (∫ x,(D.indicator f) x*fderiv ℝ φ x v)=(∫ x,f x*fderiv ℝ φ x v) :=by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change D.indicator f x*fderiv ℝ φ x v=f x*fderiv ℝ φ x v
  by_cases hx:x∈D
  · simp [hx]
  · rw [indicator_of_notMem hx,fderiv_of_notMem_tsupport ℝ (fun ht=>hx (hs ht))]
    simp

lemma hardMin_integrable_indicator {d:ℕ} {u:BVSpace d→ℝ} {D:Set (BVSpace d)}
    (hD:MeasurableSet D) (hDt:volume D<⊤) (hu:IntegrableOn u D volume) (l:ℝ):
    Integrable (D.indicator (fun x=>min (u x) l)) volume:=by
  rw [integrable_indicator_iff hD]
  letI:IsFiniteMeasure (volume.restrict D):=⟨by simpa using hDt⟩
  have H:Integrable (fun x=>|u x|+|min 0 l|) (volume.restrict D):=hu.norm.add (integrable_const _)
  apply H.mono' ((hardMin_lipschitz l).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  calc
    ‖min (u x) l‖=|(min (u x) l-min 0 l)+min 0 l|:=by rw [Real.norm_eq_abs,sub_add_cancel]
    _ ≤ |min (u x) l-min 0 l|+|min 0 l|:=abs_add_le _ _
    _ ≤ _:=by simpa using add_le_add_left (lipOne_abs_sub (hardMin_lipschitz l) (u x) 0) |min 0 l|

lemma hardMin_indicator_L1_tendsto {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hDt:volume D<⊤)
    (hu:IntegrableOn u D volume) (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0)) (l:ℝ):
    Tendsto (fun n=>∫ x,‖D.indicator (fun x=>min (us n x) l) x-D.indicator (fun x=>min (u x) l) x‖) atTop (𝓝 0):=by
  apply squeeze_zero (fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ hT
  intro n
  have heq:(fun x=>‖D.indicator (fun x=>min (us n x) l) x-D.indicator (fun x=>min (u x) l) x‖)=
      D.indicator (fun x=>‖min (us n x) l-min (u x) l‖) :=by
    funext x;by_cases hx:x∈D <;> simp [hx]
  rw [heq,integral_indicator hD]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((hus n).sub hu).norm
  apply Eventually.of_forall
  intro x
  exact lipOne_abs_sub (hardMin_lipschitz l) (us n x) (u x)

/-- Actual truncation stability from the manuscript §2, without assuming a
truncation inequality. Inputs are globally locally integrable with genuine
finite global distribution gradients; the convergence is only local on D. -/
theorem truncation_under_local_L1_convergence {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} (x:BVSpace d) {R:ℝ} (hR:0< R)
    (husloc:∀ n,LocallyIntegrable (us n) volume) (G:∀ n,PolarGradient univ (us n))
    (hu:IntegrableOn u (ball x R) volume) (hus:∀ n,IntegrableOn (us n) (ball x R) volume)
    (hT:Tendsto (fun n=>∫ y in ball x R,‖us n y-u y‖) atTop (𝓝 0))
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (l:ℝ)
    (hgood:∀ᶠ n:ℕ in atTop,∀ y∈A n,∃ L:ℝ,l  ≤  L ∧ strongApproxValue (us n) y L)
    (hbad:Tendsto (fun n=>(G n).mass (ball x R\A n)) atTop (𝓝 0)):
    ∃ c:ℝ,(fun y=>min (u y) l)=ᵐ[volume.restrict (ball x R)]fun _=>c :=by
  let D:=ball x R
  let f:=D.indicator (fun y=>min (u y) l)
  let fs:=fun n=>D.indicator (fun y=>min (us n y) l)
  have fI:Integrable f volume:=hardMin_integrable_indicator measurableSet_ball measure_ball_lt_top hu l
  have fsI(n:ℕ):Integrable (fs n) volume:=hardMin_integrable_indicator measurableSet_ball measure_ball_lt_top (hus n) l
  have fT:Tendsto (fun n=>∫ y,‖fs n y-f y‖) atTop (𝓝 0):=
    hardMin_indicator_L1_tendsto measurableSet_ball measure_ball_lt_top hu hus hT l
  have hz:zeroDistributionOn D f:=by
    intro φ hφ hK hs v
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
    have hB':∀ y,|φ y|  ≤  B:=fun y=>by simpa [Real.norm_eq_abs] using hB y
    have Hleft:=distribution_test_continuous_L1 fI fsI fT φ hφ hK v
    have Hzero:Tendsto (fun n=>ENNReal.ofReal |∫ y,fs n y*fderiv ℝ φ y v|) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h:=fun n=>ENNReal.ofReal ‖v‖*(ENNReal.ofReal B*(G n).mass (D\A n))) _ (Eventually.of_forall fun _=>zero_le) _
      · have H:=(ENNReal.continuous_const_mul (a:=ENNReal.ofReal B) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hbad
        simpa [Function.comp_def] using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal ‖v‖) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
      · filter_upwards [hgood] with n hn
        change ENNReal.ofReal |∫ y,D.indicator (fun y=>min (us n y) l) y*fderiv ℝ φ y v|  ≤  _
        rw [test_action_indicator_same _ _ _ hs]
        exact hardMin_action_bound (husloc n) (G n) measurableSet_ball (hA n) hn φ hφ hK hs hB' v
    have H:=tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hleft.abs) Hzero
    exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp H) (abs_nonneg _))
  obtain ⟨c,hc⟩:=zeroDistribution_const_ball fI.locallyIntegrable x hR hz
  refine ⟨c,?_⟩
  filter_upwards [hc,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=x) (ε:=R))] with y hcy hy
  simpa [f,D,hy] using hcy

end
end R136

end

/-! ## R136.BVLocalTranslation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma smoothKernel_ball_integral {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (n:ℕ) (c:BVSpace d) {r R:ℝ} (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in ball c r,smoothKernel G n x)  ≤  G.mass (ball c R):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=shrinkingBump d n
  unfold smoothKernel
  have hm:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (φ.normed volume (z.1-z.2))):=
    (((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have H(y:BVSpace d):(∫⁻ x in ball c r,ENNReal.ofReal (φ.normed volume (x-y)))  ≤  (ball c R).indicator (fun _=>1) y:=by
    by_cases hy:y∈ball c R
    · rw [indicator_of_mem hy]
      exact (lintegral_mono' (Measure.restrict_le_self) (le_refl _)).trans_eq (normedBump_shift_integral n y)
    · rw [indicator_of_notMem hy]
      apply le_of_eq
      have Hz:∀ᵐ x ∂volume.restrict (ball c r),ENNReal.ofReal (φ.normed volume (x-y))=0 :=by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=c) (ε:=r))] with x hx
        have hker:φ.normed volume (x-y)=0 :=by
          by_contra hn
          have H':x-y∈Function.support (φ.normed volume):=hn
          rw [φ.support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H'
          apply hy
          exact (dist_triangle y x c).trans_lt (by linarith [show dist x c< r from hx,show r+φ.rOut  ≤  R from hR])
        simp [hker]
      exact (lintegral_congr_ae Hz).trans lintegral_zero
  exact (lintegral_mono H).trans_eq (by rw [lintegral_indicator measurableSet_ball];simp)

/-- Starting points and their translates both remain in the same ball. -/
def translationDomain {d:ℕ} (c v:BVSpace d) (r:ℝ):Set (BVSpace d):=
  ball c r ∩ (fun x=>x+v) ⁻¹' (ball c r)

lemma translationDomain_measurable {d:ℕ} (c v:BVSpace d) (r:ℝ):MeasurableSet (translationDomain c v r):=
  measurableSet_ball.inter (measurableSet_ball.preimage (measurable_id.add measurable_const))

lemma translationDomain_segment {d:ℕ} (c v:BVSpace d) (r:ℝ) {x:BVSpace d} (hx:x∈translationDomain c v r)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1): x+t•v∈ball c r:=by
  have H: (1-t)•x+t•(x+v)∈ball c r:= (convex_ball c r) hx.1 hx.2 (by linarith [ht.2]) ht.1 (by ring)
  rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul] at H
  exact H

lemma smooth_translation_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c v:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut  ≤  R):
    (∫⁻ x in translationDomain c v r,ENNReal.ofReal |mollification u n (x+v)-mollification u n x|)  ≤ 
      ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
  let D:=translationDomain c v r
  calc
    _ ≤ ∫⁻ x in D,∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=
      lintegral_mono fun x=>smooth_pointwise_translation hu G n x v
    _=∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x in D,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v):=by
      apply lintegral_lintegral_swap
      exact (measurable_const.mul ((smoothKernel_measurable G n).comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))).aemeasurable
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_right
      have hM:Measurable (smoothKernel G n):=smoothKernel_measurable G n
      have hD:MeasurableSet D:=translationDomain_measurable c v r
      have hsub:D⊆(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r:=
        fun _ hx=>translationDomain_segment c v r hx ⟨ht.1.le,ht.2⟩
      calc
        _ ≤ ∫⁻ x in (fun x:BVSpace d=>x+t•v) ⁻¹' ball c r,smoothKernel G n (x+t•v):=
          lintegral_mono' (Measure.restrict_mono hsub (le_refl _)) (le_refl _)
        _=∫⁻ x in ball c r,smoothKernel G n x:=by
          have hP:MeasurableSet ((fun x:BVSpace d=>x+t•v) ⁻¹' ball c r):=measurableSet_ball.preimage (measurable_id.add measurable_const)
          rw [←lintegral_indicator hP,←lintegral_indicator measurableSet_ball]
          have eq:(fun x:BVSpace d=>((fun x:BVSpace d=>x+t•v) ⁻¹' ball c r).indicator
            (fun x=>smoothKernel G n (x+t•v)) x)=fun x=>((ball c r).indicator (smoothKernel G n)) (x+t•v):=by
            funext x
            by_cases hx:x+t•v∈ball c r
            · rw [indicator_of_mem (show x∈(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r from hx),indicator_of_mem hx]
            · rw [indicator_of_notMem (show x∉(fun x:BVSpace d=>x+t•v) ⁻¹' ball c r from hx),indicator_of_notMem hx]
          rw [eq]
          exact (measurePreserving_add_right volume (t•v)).lintegral_comp (hM.indicator measurableSet_ball)
        _ ≤ _:=smoothKernel_ball_integral G n c hR
    _=_:=by rw [setLIntegral_const,Real.volume_Ioc];simp

/-- Local translation bound with outer radius R (open ball). -/
theorem bv_translation_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c v:BVSpace d) {r R:ℝ} (hR:r< R):
    (∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ ENNReal.ofReal ‖v‖*G.mass (ball c R) :=by
  let F:ℕ→BVSpace d→ℝ≥0∞:=fun n x=>ENNReal.ofReal |mollification u n (x+v)-mollification u n x|
  have hm(n:ℕ):Measurable (F n):=by
    exact (((mollification_continuous hu n).comp (continuous_id.add continuous_const)).sub
      (mollification_continuous hu n)).abs.measurable.ennreal_ofReal
  have ha:=mollification_ae_tends hu
  have ha':∀ᵐ x ∂volume,Tendsto (fun n=>mollification u n (x+v)) atTop (𝓝 (u (x+v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha
  have hlim:∀ᵐ x ∂volume,liminf (fun n=>F n x) atTop=ENNReal.ofReal |u (x+v)-u x| :=by
    filter_upwards [ha,ha'] with x hx hx'
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx'.sub hx).abs).liminf_eq
  have hlim':(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[volume.restrict (translationDomain c v r)]fun x=>ENNReal.ofReal |u (x+v)-u x| :=ae_restrict_of_ae hlim
  have hSmall:∀ᶠ n:ℕ in atTop,r+(shrinkingBump d n).rOut  ≤  R:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds (by linarith:0< R-r))] with n hn
    linarith
  calc
    _ = ∫⁻ x in translationDomain c v r,liminf (fun n=>F n x) atTop :=lintegral_congr_ae hlim'.symm
    _  ≤  liminf (fun n=>∫⁻ x in translationDomain c v r,F n x) atTop :=lintegral_liminf_le hm
    _  ≤  _:=liminf_le_of_le (h:=fun b hb=>by
      obtain ⟨n,hn,hs⟩:=(hb.and hSmall).exists
      exact hn.trans (smooth_translation_local hu G n c v hs))

end
end R136

end

/-! ## R136.BVPoincarePair -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma ball_pair_integral {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r R:ℝ} (hr:0< r) (hR:r< R):
    (∫⁻ x in ball c r,∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|) ≤
      volume (ball (0:BVSpace d) (2*r)) * (ENNReal.ofReal (2*r)*G.mass (ball c R)):=by
  let B:=ball c r
  let E:=fun z:BVSpace d×BVSpace d=>ENNReal.ofReal |u (z.1+z.2)-u z.1|
  have hq:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1+z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  have hE:AEMeasurable E (volume.prod volume):=
    ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hq).sub
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hB:MeasurableSet B:=measurableSet_ball
  let K:Set (BVSpace d×BVSpace d):={z|z.1∈B ∧ z.1+z.2∈B}
  have hK:MeasurableSet K:=(hB.preimage measurable_fst).inter (hB.preimage (measurable_fst.add measurable_snd))
  have hfun:AEMeasurable (K.indicator E) (volume.prod volume):=hE.indicator hK
  have eq1(x:BVSpace d):(∫⁻ y in B,ENNReal.ofReal |u y-u x|)=
      (∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,ENNReal.ofReal |u (x+v)-u x|):=by
    have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
    rw [←lintegral_indicator hB,←lintegral_indicator hP]
    let f:=B.indicator (fun y:BVSpace d=>ENNReal.ofReal |u y-u x|)
    have hm:AEMeasurable f volume:=((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal).indicator hB
    have hf:(fun v:BVSpace d=>((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v)=f ∘ (fun v=>x+v):=by
      funext v
      change ((fun v:BVSpace d=>x+v) ⁻¹' B).indicator (fun v=>ENNReal.ofReal |u (x+v)-u x|) v=B.indicator (fun y=>ENNReal.ofReal |u y-u x|) (x+v)
      by_cases hv:x+v∈B
      · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem hv]
      · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem hv]
    rw [hf]
    exact ((measurePreserving_add_left volume x).lintegral_comp_emb (MeasurableEquiv.addLeft x).measurableEmbedding f).symm
  calc
    _=∫⁻ x in B,∫⁻ v in (fun v:BVSpace d=>x+v) ⁻¹' B,E (x,v):=by
      apply lintegral_congr
      exact eq1
    _=∫⁻ x,∫⁻ v,K.indicator E (x,v):=by
      rw [←lintegral_indicator hB]
      apply lintegral_congr
      intro x
      have hP:MeasurableSet ((fun v:BVSpace d=>x+v) ⁻¹' B):=hB.preimage (measurable_const.add measurable_id)
      by_cases hx:x∈B
      · rw [indicator_of_mem hx,←lintegral_indicator hP]
        apply lintegral_congr
        intro v
        by_cases hv:x+v∈B
        · rw [indicator_of_mem (show v∈(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_mem (show (x,v)∈K from ⟨hx,hv⟩)]
        · rw [indicator_of_notMem (show v∉(fun v:BVSpace d=>x+v) ⁻¹' B from hv),indicator_of_notMem (show (x,v)∉K from fun h=>hv h.2)]
      · rw [indicator_of_notMem hx]
        have H:(fun v:BVSpace d=>K.indicator E (x,v))=fun _=>0:=by
          funext v;rw [indicator_of_notMem (show (x,v)∉K from fun h=>hx h.1)]
        rw [H,lintegral_zero]
    _=∫⁻ v,∫⁻ x,K.indicator E (x,v):=lintegral_lintegral_swap hfun
    _=∫⁻ v,∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|:=by
      apply lintegral_congr
      intro v
      rw [←lintegral_indicator (translationDomain_measurable c v r)]
      apply lintegral_congr
      intro x
      by_cases hx:x∈translationDomain c v r
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,v)∈K from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,v)∉K from hx)]
    _≤∫⁻ v,(ball (0:BVSpace d) (2*r)).indicator (fun _=>ENNReal.ofReal (2*r)*G.mass (ball c R)) v:=by
      apply lintegral_mono
      intro v
      by_cases hv:v∈ball (0:BVSpace d) (2*r)
      · rw [indicator_of_mem hv]
        refine (bv_translation_local hu G c v hR).trans ?_
        apply mul_le_mul_left
        have H:‖v‖<2*r:=by simpa [mem_ball,dist_zero_right] using hv
        exact ENNReal.ofReal_le_ofReal H.le
      · rw [indicator_of_notMem hv]
        have hEmpty:translationDomain c v r=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          apply hv
          rw [mem_ball,dist_zero_right]
          have hx1:dist x c< r:=hx.1
          have hx2:dist (x+v) c< r:=hx.2
          have H:=dist_triangle (x+v) c x
          rw [show dist (x+v) x=‖v‖ by rw [dist_eq_norm];congr 1;abel,dist_comm c x] at H
          linarith
        change (∫⁻ x in translationDomain c v r,ENNReal.ofReal |u (x+v)-u x|) ≤ 0
        rw [hEmpty,Measure.restrict_empty,lintegral_zero_measure]
    _=_:=by rw [lintegral_indicator measurableSet_ball,setLIntegral_const,mul_comm]

end
end R136

end

/-! ## R136.BVPoincare -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def realBallMean {d:ℕ} (u:BVSpace d→ℝ) (c:BVSpace d) (r:ℝ):ℝ:=
  (volume (ball c r)).toReal⁻¹*(∫ x in ball c r,u x)

lemma localIntegrable_ball {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (c:BVSpace d) (r:ℝ):
    IntegrableOn u (ball c r) volume :=
  (hu.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

lemma mean_deviation_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r:ℝ} (hr:0< r):
    ENNReal.ofReal |u x-realBallMean u c r| ≤ (volume (ball c r))⁻¹*(∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=by
  let μ:=volume.restrict (ball c r)
  let v:ℝ≥0∞:=volume (ball c r)
  have hv0:v≠0:=(measure_ball_pos volume c hr).ne'
  have hvt:v≠⊤:=measure_ball_lt_top.ne
  have hv:0< v.toReal:=ENNReal.toReal_pos hv0 hvt
  letI:IsFiniteMeasure μ:=⟨by simpa [μ,v] using (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r))⟩
  have hI:Integrable u μ:=localIntegrable_ball hu c r
  have hE:Integrable (fun y=>u y-u x) μ:=hI.sub (integrable_const _)
  have heq:realBallMean u c r-u x=v.toReal⁻¹*(∫ y,u y-u x ∂μ):=by
    rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul]
    simp only [μ,Measure.real_def,Measure.restrict_apply_univ]
    unfold realBallMean
    change v.toReal⁻¹*(∫ y,u y ∂μ)-u x=v.toReal⁻¹*((∫ y,u y ∂μ)-v.toReal*u x)
    field_simp [hv.ne']
  rw [abs_sub_comm,heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le),ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hvt]
  apply mul_le_mul_right
  rw [←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  simp only [Real.norm_eq_abs,μ]

/-- Genuine ball BV Poincaré estimate: the mean on the inner open ball is
used and the variation is measured on any strictly larger open ball. -/
theorem bv_poincare_ball {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (c:BVSpace d)
    {r R:ℝ} (hr:0< r) (hR:r< R):
    (∫⁻ x in ball c r,ENNReal.ofReal |u x-realBallMean u c r|) ≤
      (2:ℝ≥0∞)^d*ENNReal.ofReal (2*r)*G.mass (ball c R):=by
  let V:=volume (ball c r)
  have hV0:V≠0:=(measure_ball_pos volume c hr).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hV:volume (ball (0:BVSpace d) (2*r))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [volume_ball_scale (0:BVSpace d) (by positivity:0<2*r),volume_ball_scale c hr,mul_pow,
      ENNReal.ofReal_mul (by positivity:0≤ (2:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤ (2:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
  calc
    _≤ ∫⁻ x in ball c r,V⁻¹*(∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=lintegral_mono (mean_deviation_bound hu c · hr)
    _=V⁻¹*(∫⁻ x in ball c r,∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV0)
    _≤ V⁻¹*((2:ℝ≥0∞)^d*V*(ENNReal.ofReal (2*r)*G.mass (ball c R))):=by
      apply mul_le_mul_right
      rw [←hV]
      exact ball_pair_integral hu G c hr hR
    _=_:=by
      calc
        _=(V⁻¹*V)*((2:ℝ≥0∞)^d*ENNReal.ofReal (2*r)*G.mass (ball c R)):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hV0 hVt,one_mul]

end
end R136

end

/-! ## R136.BVLocalApproximation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

/-- Approximate on a strictly smaller ball using only variation in the outer
ball; no global variation bound is needed for the estimate. -/
theorem bv_mollification_local_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut < R):
    (∫⁻ x in ball c r,ENNReal.ofReal |mollification u n x-u x|) ≤
      ENNReal.ofReal (shrinkingBump d n).rOut*G.mass (ball c R) :=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1-z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) (volume.prod volume) := by
    exact (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hsub).sub
        (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hprod':AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) ((volume.restrict (ball c r)).prod volume):=by
    rw [Measure.restrict_prod_eq_prod_univ (μ:=volume) (ν:=volume) (ball c r)]
    exact hprod.mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫⁻ x in ball c r,∫⁻ y,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_mono fun x=>mollification_error_bound_ae hu n x
    _=∫⁻ y,∫⁻ x in ball c r,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_lintegral_swap hprod'
    _ ≤ ∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass (ball c R)):=by
      apply lintegral_mono
      intro y
      change (∫⁻ x in ball c r,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|) ≤ ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass (ball c R))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      by_cases hy:y∈Function.support k
      · have hy':‖y‖<φ.rOut:=by
          change y∈Function.support (φ.normed volume) at hy
          rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
          exact hy
        apply mul_le_mul_right
        have hB:ball c r⊆translationDomain c (-y) (r+φ.rOut):=by
          intro x hx
          refine ⟨?_,?_⟩
          · exact (show dist x c< r from hx).trans (lt_add_of_pos_right _ φ.rOut_pos)
          · change dist (x+ -y) c< r+φ.rOut
            have H:=dist_triangle (x+ -y) x c
            rw [show dist (x+ -y) x=‖y‖ by rw [dist_eq_norm,add_sub_cancel_left,norm_neg]] at H
            exact H.trans_lt (by linarith [show dist x c< r from hx])
        calc
          _ ≤ ∫⁻ x in translationDomain c (-y) (r+φ.rOut),ENNReal.ofReal |u (x-y)-u x|:=
            lintegral_mono' (Measure.restrict_mono hB (le_refl _)) (le_refl _)
          _ ≤ ENNReal.ofReal ‖y‖*G.mass (ball c R):=by
            simpa only [sub_eq_add_neg,norm_neg] using bv_translation_local hu G c (-y) hR
          _ ≤ _:=mul_le_mul_left (ENNReal.ofReal_le_ofReal hy'.le) _
      · have hky:k y=0:=by
          by_contra h
          exact hy h
        simp [hky]
    _ = _ := by
      rw [lintegral_mul_const _ hm.ennreal_ofReal,←ofReal_integral_eq_lintegral_ofReal hkI
        (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one,one_mul]

end
end R136

end

/-! ## R136.BVSmoothedCompact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_eq_cutoff {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) (n:ℕ) {r s:ℝ} (hx:x∈closedBall c r) (hs:r+(shrinkingBump d n).rOut< s):
    mollification u n x=mollification ((ball c s).indicator u) n x :=by
  simp only [mollification,convolution_def]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change u y*(shrinkingBump d n).normed volume (x-y)=(ball c s).indicator u y*(shrinkingBump d n).normed volume (x-y)
  by_cases hy:y∈ball c s
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hz:(shrinkingBump d n).normed volume (x-y)=0:=by
      by_contra h
      have H:x-y∈Function.support ((shrinkingBump d n).normed volume):=h
      rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H
      apply hy
      exact (dist_triangle y x c).trans_lt (by linarith [show dist x c ≤ r from hx])
    simp [hz]

lemma normalized_bump_bounds (d n:ℕ):∃ K L:ℝ,0 ≤ K ∧ 0 ≤ L ∧
    (∀ y:BVSpace d,‖(shrinkingBump d n).normed volume y‖ ≤ K) ∧
    (∀ x y:BVSpace d,‖(shrinkingBump d n).normed volume x-(shrinkingBump d n).normed volume y‖ ≤ L*dist x y):=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hc:ContDiff ℝ 1 k:=φ.contDiff_normed (μ:=volume)
  have hK:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  obtain ⟨K,hk⟩:=hK.exists_bound_of_continuous hc.continuous
  obtain ⟨L,hl⟩:=(hK.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by norm_num))
  let L':ℝ≥0:=⟨max L 0,le_max_right _ _⟩
  have hLip:LipschitzWith L' k:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by norm_num))
    intro x
    exact_mod_cast (hl x).trans (le_max_left _ _)
  refine ⟨max K 0,L',le_max_right _ _,L'.coe_nonneg,fun y=>(hk y).trans (le_max_left _ _),?_⟩
  intro x y
  simpa [Real.dist_eq,Real.norm_eq_abs] using hLip.dist_le_mul x y

lemma integral_mollification_bound {d:ℕ} {g:BVSpace d→ℝ} (hg:Integrable g volume)
    (n:ℕ) {K:ℝ} (hK:∀ y:BVSpace d,‖(shrinkingBump d n).normed volume y‖ ≤ K) (x:BVSpace d):
    ‖mollification g n x‖ ≤ K*(∫ y,‖g y‖) :=by
  let k:BVSpace d→ℝ:=(shrinkingBump d n).normed volume
  simp only [mollification,convolution_def]
  change ‖∫ y,g y*k (x-y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.const_mul K)
  apply Eventually.of_forall
  intro y
  change ‖g y*k (x-y)‖ ≤ K*‖g y‖
  rw [norm_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)

lemma integral_mollification_lip {d:ℕ} {g:BVSpace d→ℝ} (hg:Integrable g volume)
    (n:ℕ) {L:ℝ} (hL:∀ x y:BVSpace d,‖(shrinkingBump d n).normed volume x-(shrinkingBump d n).normed volume y‖ ≤ L*dist x y) (x z:BVSpace d):
    ‖mollification g n x-mollification g n z‖ ≤ L*(∫ y,‖g y‖)*dist x z :=by
  let φ:=shrinkingBump d n
  let k:BVSpace d→ℝ:=φ.normed volume
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hI(w:BVSpace d):Integrable (fun y=>g y*k (w-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) hg.locallyIntegrable hkC w
  simp only [mollification,convolution_def]
  change ‖(∫ y,g y*k (x-y))-(∫ y,g y*k (z-y))‖ ≤ _
  rw [←integral_sub (hI x) (hI z)]
  simp_rw [←mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_comm L, mul_assoc,←integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.mul_const _)
  apply Eventually.of_forall
  intro y
  change ‖g y*(k (x-y)-k (z-y))‖ ≤ ‖g y‖*(L*dist x z)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hL (x-y) (z-y)).trans_eq (by rw [dist_sub_right])

/-- Uniform value and Lipschitz bounds on an inner closed ball at a fixed
positive smoothing radius, from an outer L¹ bound only. -/
theorem local_mollification_uniform_bounds {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (c:BVSpace d) (n:ℕ) {r s M:ℝ}
    (hs:r+(shrinkingBump d n).rOut< s) (hM:0 ≤ M)
    (hBound:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M):
    ∃ K L:ℝ,0 ≤ K ∧ 0 ≤ L ∧
      (∀ j x, x∈closedBall c r→‖mollification (us j) n x‖ ≤ K) ∧
      (∀ j x z,x∈closedBall c r→z∈closedBall c r→‖mollification (us j) n x-mollification (us j) n z‖ ≤ L*dist x z):=by
  obtain ⟨K,L,hK,hL,hKB,hLB⟩:=normalized_bump_bounds d n
  have hI(j:ℕ):Integrable ((ball c s).indicator (us j)) volume:=
    (integrable_indicator_iff measurableSet_ball).mpr (localIntegrable_ball (hu j) c s)
  have hN(j:ℕ):(∫ y,‖((ball c s).indicator (us j)) y‖) ≤ M:=by
    rw [show (fun y=>‖((ball c s).indicator (us j)) y‖)=(ball c s).indicator (fun y=>‖us j y‖) by
      funext y;by_cases hy:y∈ball c s <;> simp [hy],integral_indicator measurableSet_ball]
    exact hBound j
  refine ⟨K*M,L*M,mul_nonneg hK hM,mul_nonneg hL hM,?_,?_⟩
  · intro j x hx
    rw [mollification_eq_cutoff (hu j) c x n hx hs]
    exact (integral_mollification_bound (hI j) n hKB x).trans (mul_le_mul_of_nonneg_left (hN j) hK)
  · intro j x z hx hz
    rw [mollification_eq_cutoff (hu j) c x n hx hs,mollification_eq_cutoff (hu j) c z n hz hs]
    exact (integral_mollification_lip (hI j) n hLB x z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN j) hL) (dist_nonneg))

end
end R136

end

/-! ## R136.BVFiniteSmoothedNet -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform approximation at a fixed mollification scale by finitely many
members of the same smoothed family on the inner closed ball. -/
theorem molllification_finite_net {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (c:BVSpace d) (n:ℕ) {r s M:ℝ}
    (hs:r+(shrinkingBump d n).rOut< s) (hM:0 ≤ M)
    (hBound:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M) {ε:ℝ} (hε:0<ε):
    ∃ J:Set ℕ,J.Finite ∧ ∀ j,∃ k∈J,∀ x∈closedBall c r,‖mollification (us j) n x-mollification (us k) n x‖  ≤  ε:=by
  obtain ⟨K,L,hK,hL,hKB,hLB⟩:=local_mollification_uniform_bounds us hu c n hs hM hBound
  let B:=closedBall c r
  letI:CompactSpace B:=(isCompact_iff_compactSpace.mp (isCompact_closedBall c r))
  let F:ℕ→(BoundedContinuousFunction B ℝ):=fun j=>BoundedContinuousFunction.mkOfCompact
    ⟨(fun x:B=>mollification (us j) n x),((mollification_contDiff (hu j) n).continuous.comp continuous_subtype_val)⟩
  have hVal(j:ℕ) (x:B):F j x=mollification (us j) n x:=rfl
  have hValBound(f:BoundedContinuousFunction B ℝ) (x:B) (hf:f∈range F):f x∈Icc (-K) K:=by
    obtain ⟨j,rfl⟩:=hf
    rw [hVal]
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hKB j x x.property)
  have hEqui:Equicontinuous (fun f:range F=>fun x:B=>f.val x):=by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro δ hδ
    refine ⟨δ/(L+1),by positivity,?_⟩
    intro y hy f
    obtain ⟨j,hj⟩:=f.property
    have H:dist (F j x) (F j y)  ≤  L*dist x y:=by
      rw [hVal,hVal,Real.dist_eq,←Real.norm_eq_abs]
      exact hLB j x y x.property y.property
    change dist (f.val x) (f.val y)< δ
    rw [←hj]
    refine H.trans_lt ?_
    rw [dist_comm] at hy
    have HH:dist x y*(L+1)< δ:=(lt_div_iff₀ (by positivity:L+1>0)).mp hy
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  have hC:=BoundedContinuousFunction.arzela_ascoli (Icc (-K) K) isCompact_Icc (range F) hValBound hEqui
  have hTot:TotallyBounded (range F):=hC.totallyBounded.subset subset_closure
  obtain ⟨T,hT,hTf,hCover⟩:=Metric.finite_approx_of_totallyBounded hTot ε hε
  choose pick hpick using fun t:T=>hT t.property
  let J:=range pick
  letI:Finite T:=hTf.to_subtype
  have hJ:J.Finite:=Set.finite_range pick
  refine ⟨J,hJ,?_⟩
  intro j
  obtain ⟨g,hg,hjg⟩:=mem_iUnion₂.mp (hCover (mem_range_self j))
  let k:=pick ⟨g,hg⟩
  refine ⟨k,mem_range_self (f:=pick) (⟨g,hg⟩:T),?_⟩
  intro x hx
  have H:dist (F j) (F k)< ε:=by rw [hpick ⟨g,hg⟩];exact hjg
  have H':dist (F j ⟨x,hx⟩) (F k ⟨x,hx⟩) ≤ dist (F j) (F k):=
    BoundedContinuousFunction.dist_coe_le_dist (f:=F j) (g:=F k) (⟨x,hx⟩:B)
  exact (by simpa [hVal,Real.dist_eq,Real.norm_eq_abs] using H'.trans H.le)

end
end R136

end

/-! ## R136.BVCompactness -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

lemma l1_dist_integral {d:ℕ} {μ:Measure (BVSpace d)} {f g:BVSpace d→ℝ}
    (hf:Integrable f μ) (hg:Integrable g μ):
    dist (hf.toL1 f) (hg.toL1 g)=∫ x,‖f x-g x‖ ∂μ :=by
  apply (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (integral_nonneg fun _=>norm_nonneg _)).mp
  rw [←edist_dist,Integrable.edist_toL1_toL1]
  change (∫⁻ x,edist (f x) (g x) ∂μ)=ENNReal.ofReal (∫ x,‖(f-g) x‖ ∂μ)
  rw [ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)]
  simp only [edist_eq_enorm_sub,Pi.sub_apply]

/-- Genuine local BV compactness on strictly inner balls. The gradients are
actual global certificates, but the uniform variation/L¹ bounds are local.
The limit is an actual integrable function on the inner ball. -/
theorem bv_local_compactness {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (G:∀ j,PolarGradient univ (us j))
    (c:BVSpace d) {r s R M N:ℝ} (hrs:r< s) (hsR:s ≤ R) (hM:0 ≤ M) (hN:0 ≤ N)
    (hL1:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M)
    (hVar:∀ j,(G j).mass (ball c R) ≤ ENNReal.ofReal N):
    ∃ (u:BVSpace d→ℝ) (ι:ℕ→ℕ), StrictMono ι ∧ IntegrableOn u (ball c r) volume ∧
      Tendsto (fun j=>∫ x in ball c r,‖us (ι j) x-u x‖) atTop (𝓝 0) :=by
  let μ:=volume.restrict (ball c r)
  let hI:∀ j,Integrable (us j) μ:=fun j=>localIntegrable_ball (hu j) c r
  let F:ℕ→(BVSpace d→₁[μ]ℝ):=fun j=>(hI j).toL1 (us j)
  have hTot:TotallyBounded (range F):=by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    let V:ℝ:=(volume (ball c r)).toReal
    have hV:0 ≤ V:=ENNReal.toReal_nonneg
    have hVt:volume (ball c r)≠⊤:=measure_ball_lt_top.ne
    let η:=ε/(4*(V+1))
    have hη:0<η:=by dsimp [η];positivity
    have hε4:0< ε/4:=by positivity
    have hδ:0< min (s-r) (ε/(4*(N+1))):=lt_min (by linarith) (by positivity)
    obtain ⟨n,hn⟩:=((shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)).exists
    have hn1:r+(shrinkingBump d n).rOut< s:=by linarith [show (shrinkingBump d n).rOut< s-r from hn.trans_le (min_le_left _ _)]
    have hn2:(shrinkingBump d n).rOut*N< ε/4:=by
      have H: (shrinkingBump d n).rOut< ε/(4*(N+1)):=hn.trans_le (min_le_right _ _)
      have H':(shrinkingBump d n).rOut*(4*(N+1))< ε:=(lt_div_iff₀ (by positivity:0<4*(N+1))).mp H
      nlinarith [(shrinkingBump d n).rOut_pos]
    have hApprox(j:ℕ):(∫ x in ball c r,‖mollification (us j) n x-us j x‖)< ε/4:=by
      have hI':Integrable (fun x=>mollification (us j) n x-us j x) μ:=
        (localIntegrable_ball (mollification_contDiff (hu j) n).continuous.locallyIntegrable c r).sub (hI j)
      apply (ENNReal.ofReal_lt_ofReal_iff hε4).mp
      rw [ofReal_integral_norm_eq_lintegral_enorm hI']
      simp only [Real.eNorm_eq_ofReal_abs]
      refine (bv_mollification_local_error (hu j) (G j) n c (hn1.trans_le hsR)).trans_lt ?_
      exact ((mul_le_mul_right (hVar j) _).trans_eq (by rw [←ENNReal.ofReal_mul (shrinkingBump d n).rOut_pos.le])).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε4).mpr hn2)
    obtain ⟨J,hJ,hJnet⟩:=molllification_finite_net us hu c n hn1 hM hL1 hη
    refine ⟨F '' J,hJ.image F,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨k,hk,hjk⟩:=hJnet j
    refine mem_iUnion₂.mpr ⟨F k,⟨k,hk,rfl⟩,?_⟩
    rw [mem_ball]
    change dist ((hI j).toL1 (us j)) ((hI k).toL1 (us k))< ε
    rw [l1_dist_integral]
    have hjI:Integrable (mollification (us j) n) μ:=
      localIntegrable_ball (mollification_contDiff (hu j) n).continuous.locallyIntegrable c r
    have hkI:Integrable (mollification (us k) n) μ:=
      localIntegrable_ball (mollification_contDiff (hu k) n).continuous.locallyIntegrable c r
    have hmid: (∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ)  ≤  η*V:=by
      have H:∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ  ≤  ∫ _x,η ∂μ:=by
        letI:IsFiniteMeasure μ:=⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r))⟩
        apply integral_mono_ae (hjI.sub hkI).norm (integrable_const _)
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=c) (ε:=r))] with x hx
        exact hjk x (ball_subset_closedBall hx)
      simpa [integral_const,μ,V,Measure.real_def,mul_comm] using H
    have hjError:Integrable (fun x=>‖us j x-mollification (us j) n x‖) μ:=(hI j).sub hjI |>.norm
    have hkError:Integrable (fun x=>‖mollification (us k) n x-us k x‖) μ:=hkI.sub (hI k) |>.norm
    have hintegral:(∫ x,‖us j x-us k x‖ ∂μ)  ≤ 
        (∫ x,‖us j x-mollification (us j) n x‖ ∂μ)+(∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ)+
        (∫ x,‖mollification (us k) n x-us k x‖ ∂μ) :=by
      have hmidI:Integrable (fun x=>‖mollification (us j) n x-mollification (us k) n x‖) μ:=(hjI.sub hkI).norm
      rw [←integral_add hjError hmidI]
      change (∫ x,‖us j x-us k x‖ ∂μ) ≤ (∫ x,((fun x=>‖us j x-mollification (us j) n x‖)+(fun x=>‖mollification (us j) n x-mollification (us k) n x‖)) x ∂μ)+(∫ x,‖mollification (us k) n x-us k x‖ ∂μ)
      rw [←integral_add (hjError.add hmidI) hkError]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((hjError.add (hjI.sub hkI).norm).add hkError)
      apply Eventually.of_forall
      intro x
      change ‖us j x-us k x‖ ≤ ‖us j x-mollification (us j) n x‖+‖mollification (us j) n x-mollification (us k) n x‖+‖mollification (us k) n x-us k x‖
      exact (norm_sub_le_norm_sub_add_norm_sub _ (mollification (us k) n x) _).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (mollification (us j) n x) _) _)
    have h1:(∫ x,‖us j x-mollification (us j) n x‖ ∂μ)< ε/4:=by simpa [μ,norm_sub_rev] using hApprox j
    have h2:(∫ x,‖mollification (us k) n x-us k x‖ ∂μ)< ε/4:=hApprox k
    have hmid':η*V< ε/4:=by
      dsimp [η]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity:0<4*(V+1))).mpr
      nlinarith
    linarith
  have hCompact:IsCompact (closure (range F)):=isCompact_iff_totallyBounded_isComplete.mpr ⟨hTot.closure,isClosed_closure.isComplete⟩
  obtain ⟨f,hf,ι,hι,hconv⟩:=hCompact.tendsto_subseq (fun j=>subset_closure (mem_range_self j))
  let u:BVSpace d→ℝ:=f
  have hu':Integrable u μ:=L1.integrable_coeFn f
  refine ⟨u,ι,hι,hu',?_⟩
  have H:Tendsto (fun j=>dist (F (ι j)) f) atTop (𝓝 0):=by simpa using hconv.dist (tendsto_const_nhds (x:=f))
  have eq(j:ℕ):dist (F (ι j)) f=(∫ x in ball c r,‖us (ι j) x-u x‖):=by
    change dist ((hI (ι j)).toL1 (us (ι j))) f=_
    rw [←Integrable.toL1_coeFn f hu',l1_dist_integral]
  simp_rw [eq] at H
  exact H

end
end R136

end

/-! ## R136.BVPolarLimit -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma test_local_L1_tendsto {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hu:IntegrableOn u D volume)
    (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (v:BVSpace d):
    Tendsto (fun n=>∫ x,us n x*fderiv ℝ φ x v) atTop (𝓝 (∫ x,u x*fderiv ℝ φ x v)):=by
  let f:=D.indicator u
  let fs:=fun n=>D.indicator (us n)
  have hI:Integrable f volume:=(integrable_indicator_iff hD).mpr hu
  have hIs(n:ℕ):Integrable (fs n) volume:=(integrable_indicator_iff hD).mpr (hus n)
  have hEq(n:ℕ):(∫ x,‖fs n x-f x‖)=(∫ x in D,‖us n x-u x‖):=by
    rw [←integral_indicator hD]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈D <;> simp [fs,f,hx]
  have hT':Tendsto (fun n=>∫ x,‖fs n x-f x‖) atTop (𝓝 0):=by simpa only [hEq] using hT
  have H:=distribution_test_continuous_L1 hI hIs hT' φ hφ hK v
  simp only [f,fs,test_action_indicator_same _ _ _ hs] at H
  exact H

lemma polar_error_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (e:BVSpace d)
    (D:Set (BVSpace d)):Integrable (fun x=>‖G.polar x-e‖) (G.mass.restrict D):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  exact ((polarGradient_integrable G).sub (integrable_const e)).norm.integrableOn

lemma polar_test_restrict {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) {D:Set (BVSpace d)}
    (hD:MeasurableSet D) (φ:BVSpace d→ℝ) (hs:tsupport φ⊆D) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)=(∫ x in D,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass):=by
  rw [←integral_indicator hD]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈D
  · simp [hx]
  · have H:φ x=0:=image_eq_zero_of_notMem_tsupport (fun ht=>hx (hs ht))
    simp [hx,H]

lemma polar_test_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>φ x*@inner ℝ _ _ (G.polar x) v) G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun x=>B*‖v‖) G.mass:=integrable_const _
  apply hI.mono' (hφ.aestronglyMeasurable.mul (G.polar_measurable.aestronglyMeasurable.inner aestronglyMeasurable_const))
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*@inner ℝ _ _ (G.polar x) v‖ ≤ B*‖v‖
  rw [norm_mul,Real.norm_eq_abs (@inner ℝ _ _ (G.polar x) v)]
  have H:=abs_real_inner_le_norm (G.polar x) v
  rw [hx,one_mul] at H
  exact mul_le_mul (hB x) H (abs_nonneg _) ((norm_nonneg _).trans (hB x))

/-- Error between the actual distributional action and a scalar positive
measure with a fixed constant normal, tested on any supported smooth test. -/
lemma polar_test_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) {D:Set (BVSpace d)} (hD:MeasurableSet D)
    (e v:BVSpace d) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,‖φ x‖ ≤ B):
    |-(∫ x,u x*fderiv ℝ φ x v)-(@inner ℝ _ _ e v)*(∫ x in D,φ x ∂G.mass)|  ≤ 
      B*‖v‖*(∫ x in D,‖G.polar x-e‖ ∂G.mass) :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [G.ibp φ hφ hK (subset_univ _) v,polar_test_restrict G hD φ hs v]
  have hI:Integrable (fun x=>φ x*@inner ℝ _ _ (G.polar x) v) (G.mass.restrict D):=
    (polar_test_integrable G φ hφ.continuous hK v).integrableOn
  have hφI:Integrable φ (G.mass.restrict D):=by
    apply (integrable_const B).mono' hφ.continuous.aestronglyMeasurable
    exact Eventually.of_forall hb
  rw [←integral_const_mul,←integral_sub hI (hφI.const_mul _)]
  have HE:(fun x:BVSpace d=>φ x*@inner ℝ _ _ (G.polar x) v-@inner ℝ _ _ e v*φ x)=
      fun x=>φ x*@inner ℝ _ _ (G.polar x-e) v:=by
    funext x;rw [inner_sub_left];ring
  rw [HE,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((polar_error_integrable G e D).const_mul _)
  apply Eventually.of_forall
  intro x
  change ‖φ x*@inner ℝ _ _ (G.polar x-e) v‖ ≤ B*‖v‖*‖G.polar x-e‖
  rw [norm_mul,Real.norm_eq_abs (@inner ℝ _ _ (G.polar x-e) v)]
  calc
    _ ≤ B*(‖G.polar x-e‖*‖v‖):=mul_le_mul (hb x) (abs_real_inner_le_norm _ _) (abs_nonneg _) ((norm_nonneg _).trans (hb x))
    _=_:=by ring

end
end R136

end

