module
public import R532.Gliding.ShortTimeFiniteOutputLower
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem shortSmooth_approx_ae {h:ℝ→ℂ}(hh:MemLp h 2 volume):
    ∃u:ℕ→GlideSchwartz,∀ᵐ x∂volume,Tendsto (fun n=>u n x) atTop (𝓝 (h x)):=by
  have H(n:ℕ):∃u:ℝ→ℂ,HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧ eLpNorm (h-u) 2 volume≤ENNReal.ofReal (1/((n:ℝ)+1)):=
    hh.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (show 0<1/((n:ℝ)+1) by positivity)
  choose u hC hS hE using H
  have Hlim:Tendsto (fun n:ℕ=>eLpNorm (u n-h) 2 volume) atTop (𝓝 0):=by
    have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop.mpr (fun b=>by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith)
    have hT:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa only [one_div,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hN)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _=>zero_le) (fun n=>by rw [eLpNorm_sub_comm];exact hE n)
  obtain ⟨n,_,hN⟩:=(tendstoInMeasure_of_tendsto_eLpNorm (p:=2) (by norm_num) Hlim).exists_seq_tendsto_ae
  exact ⟨fun k=>(hC (n k)).toSchwartzMap (hS (n k)),hN⟩

/-- Smooth radial saturation: no nonsmooth absolute-value cutoffs in the test. -/
def shortDualSaturate (B:ℝ)(z:ℂ):ℂ:=((B/Real.sqrt (B^2+Complex.normSq z):ℝ):ℂ)*z

theorem shortDualSaturate_smooth {B:ℝ}(hB:0<B):ContDiff ℝ ∞ (shortDualSaturate B):=by
  have H:ContDiff ℝ ∞ (fun z:ℂ=>B^2+Complex.normSq z):=by
    simp only [Complex.normSq_apply]
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hp:∀z:ℂ,0<B^2+Complex.normSq z:=fun z=>add_pos_of_pos_of_nonneg (sq_pos_of_pos hB) (Complex.normSq_nonneg z)
  have hS:ContDiff ℝ ∞ (fun z:ℂ=>Real.sqrt (B^2+Complex.normSq z)):=H.sqrt (fun z=>(hp z).ne')
  have hD:ContDiff ℝ ∞ (fun z:ℂ=>B/Real.sqrt (B^2+Complex.normSq z)):=contDiff_const.div hS (fun z=>(Real.sqrt_pos.mpr (hp z)).ne')
  exact (Complex.ofRealCLM.contDiff.comp hD).mul contDiff_id

theorem shortDualSaturate_norm {B:ℝ}(hB:0<B)(z:ℂ):
    ‖shortDualSaturate B z‖≤B ∧ ‖shortDualSaturate B z‖≤‖z‖:=by
  have hSq:0<B^2+‖z‖^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos hB) (sq_nonneg _)
  have hD:0<Real.sqrt (B^2+‖z‖^2):=Real.sqrt_pos.mpr hSq
  unfold shortDualSaturate
  rw [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hB.le hD.le)]
  have h1:‖z‖≤Real.sqrt (B^2+‖z‖^2):=by
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg B]
  have h2:B≤Real.sqrt (B^2+‖z‖^2):=by
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg ‖z‖]
  exact ⟨(mul_le_mul_of_nonneg_left h1 (div_nonneg hB.le hD.le)).trans_eq (div_mul_cancel₀ _ hD.ne'),
    mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hD).mpr h2)⟩

theorem shortDualSaturate_zero (B:ℝ):shortDualSaturate B 0=0:=by simp [shortDualSaturate]

theorem shortDualSaturate_scale_lower {B:ℝ}(hB:0<B){z:ℂ}(hz:‖z‖≤B):
    1/2≤B/Real.sqrt (B^2+Complex.normSq z):=by
  rw [Complex.normSq_eq_norm_sq]
  have hD:0<Real.sqrt (B^2+‖z‖^2):=Real.sqrt_pos.mpr (by positivity)
  apply (le_div_iff₀ hD).mpr
  have H:Real.sqrt (B^2+‖z‖^2)≤2*B:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hz 2,sq_nonneg B]
  linarith

theorem shortDual_bounded_approx {h:ℝ→ℂ}(hh:MemLp h 2 volume){B R:ℝ}(hB:0<B)(hR:0<R)
    (hSupp:∀x:ℝ,R< |x|→h x=0):
    ∃u:ℕ→GlideSchwartz,(∀n x,‖u n x‖≤B) ∧
      ∀ᵐ x∂volume,Tendsto (fun n=>u n x) atTop (𝓝 (shortDualSaturate B (h x))):=by
  obtain ⟨v,hv⟩:=shortSmooth_approx_ae hh
  let w:=fun (n:ℕ)(x:ℝ)=>(glideCutoff (x/R):ℂ)*shortDualSaturate B (v n x)
  have hw(n:ℕ):ContDiff ℝ ∞ (w n):=
    (Complex.ofRealCLM.contDiff.comp (glideCutoff_smooth.comp (contDiff_id.div_const _))).mul ((shortDualSaturate_smooth hB).comp (v n).smooth')
  have hSupp'(n:ℕ):HasCompactSupport (w n):=by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro x hx
    by_contra h
    have h':2*R≤ |x|:=by
      by_cases h':x< -2*R
      · rw [abs_of_neg (by linarith)];linarith
      · have H:x>2*R:=lt_of_not_ge (fun H=>h ⟨le_of_not_gt h',H⟩)
        exact H.le.trans (le_abs_self _)
    have H:glideCutoff (x/R)=0:=glideCutoff_zero (by rw [abs_div,abs_of_pos hR];exact (le_div_iff₀ hR).mpr (by linarith))
    exact hx (by simp [w,H])
  let u:=fun n=>(hSupp' n).toSchwartzMap (hw n)
  refine ⟨u,?_,?_⟩
  · intro n x
    change ‖w n x‖≤B
    rw [show w n x=(glideCutoff (x/R):ℂ)*shortDualSaturate B (v n x) from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (glideCutoff_bounds _).1]
    exact (mul_le_mul (glideCutoff_bounds _).2 (shortDualSaturate_norm hB _).1 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · filter_upwards [hv] with x hx
    have H:=((shortDualSaturate_smooth hB).continuous.continuousAt.tendsto.comp hx).const_mul (glideCutoff (x/R):ℂ)
    change Tendsto (fun n=>u n x) atTop (𝓝 (shortDualSaturate B (h x)))
    have H':(glideCutoff (x/R):ℂ)*shortDualSaturate B (h x)=shortDualSaturate B (h x):=by
      by_cases h:|x| ≤R
      · rw [glideCutoff_one (by rw [abs_div,abs_of_pos hR];exact (div_le_one hR).mpr h),Complex.ofReal_one,one_mul]
      · rw [hSupp x (lt_of_not_ge h),shortDualSaturate_zero,mul_zero]
    rw [H'] at H
    exact H

end
end R532
