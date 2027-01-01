module

public import Gap.Angular.ActualCommonWeightHOne
public import Gap.Angular.CommonPrimitiveBorel
public import Gap.Endpoint.CommonLogDisplacement

/-! # The true common moving scale as a weak first-order volume field -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_normalized_scale_HOne (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Ioc 0 S.U) :
    VolumeHOne (fun x => S.scale t x/s) (fun x => s⁻¹ • gradS (S.scale t) x) := by
  apply volumeHOne_of_uniform_jet_approx
  intro δ hδ
  obtain ⟨f,hf,hx⟩ := S.smooth_approx hs ht.1 ht.2 (mul_pos hs hδ)
  have hf' : ContDiff ℝ ∞ (s⁻¹ • f) := by
    change ContDiff ℝ ∞ (fun x => s⁻¹ • f x)
    exact hf.const_smul s⁻¹
  refine ⟨s⁻¹ • f,hf',fun x hxR => ⟨?_,?_⟩⟩
  · change |S.scale t x/s-s⁻¹*f x| ≤ δ
    rw [show S.scale t x/s-s⁻¹*f x = s⁻¹*(S.scale t x-f x) by ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hx x hxR).1 (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel_left₀ hs.ne' δ)
  · rw [gradS_smul _ hf,Pi.smul_apply,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hx x hxR).2.1 (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel_left₀ hs.ne' δ)

def commonScaleFactor (S : CommonPhysicalSources hn p pair s ι) (f : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  f (S.scale t x/s)

def commonScaleFactorGrad (S : CommonPhysicalSources hn p pair s ι) (f : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  if t ∈ Ioc 0 S.U then deriv f (S.scale t x/s) • (s⁻¹ • gradS (S.scale t) x) else 0

theorem commonScaleFactor_borel (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (Function.uncurry (commonScaleFactor S f)) ∧
      Measurable (Function.uncurry (commonScaleFactorGrad S f)) := by
  have hv := (S.scale_joint_measurable hs.le).div_const s
  have hfd : Continuous (deriv f) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  refine ⟨hf.continuous.measurable.comp hv,?_⟩
  have hd := ((hfd.measurable.comp hv).smul ((common_scale_gradient_borel S hs).const_smul s⁻¹))
  convert hd using 1
  funext q
  rcases q with ⟨t,x⟩
  change (if t ∈ Ioc 0 S.U then deriv f (S.scale t x/s) • s⁻¹ • gradS (S.scale t) x else 0) =
    deriv f (S.scale t x/s) • s⁻¹ • (if t ∈ Ioc 0 S.U then gradS (S.scale t) x else 0)
  by_cases ht : t ∈ Ioc 0 S.U
  · simp only [if_pos ht]
  · simp only [if_neg ht,smul_zero]

theorem actual_common_scale_factor_HOne (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Ioc 0 S.U) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) :
    VolumeHOne (commonScaleFactor S f t) (commonScaleFactorGrad S f t) := by
  have hEq : commonScaleFactorGrad S f t = fun x => deriv f (S.scale t x/s) • s⁻¹ • gradS (S.scale t) x := by
    funext x
    exact if_pos ht
  rw [hEq]
  exact volumeHOne_comp_smooth_compact (actual_common_normalized_scale_HOne S hs ht) hf hfC

end YauGap.Geometry
