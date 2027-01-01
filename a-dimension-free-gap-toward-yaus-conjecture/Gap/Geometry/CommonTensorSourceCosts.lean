module

public import Gap.Geometry.LocalCurrentCost
public import Gap.Geometry.LocalCurvatureDual
public import Gap.Geometry.LocalizedSourceSupport
public import Gap.Core.Components.M16
public import Gap.Core.Components.LogTime

/-! # The two lower-rank M.18 costs on the physical common bands -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff InnerProductSpace Topology
namespace YauGap.Geometry

variable {n : ℕ} {ρ g : Amb n → ℝ} {A : Amb n → End n} {s c C T t h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)

include B in
theorem common_band_charge_source_support (ht : t ∈ Ioc 0 T) (hg : ContDiff ℝ ∞ g)
    (hSupp : ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g x = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : x ∉ centralBand c C s S.scale t) :
    gradS g x = 0 ∧ chargeGradientSource ρ A g x = 0 ∧
      tensorCurvatureSource (normalChargeTensor ρ A g) x = 0 ∧
      roundCurlRankThree (normalChargeTensor ρ A g) x = 0 := by
  have hv := (S.spatial B.hs ht.1 (by linarith only [ht.1,(B.time ht).1]) hx).2.2.1.continuous
  let O := (centralBand c C s S.scale t)ᶜ
  have hClosed : IsClosed (centralBand c C s S.scale t) :=
    (isClosed_le continuous_const hv).inter (isClosed_le hv continuous_const)
  exact ⟨gradS_zero_near_round_zero hn hg hClosed.isOpen_compl (O := O) (fun y hy hyR => hSupp y hyR hy) hx hxB,
    localized_charge_sources_vanish hn pair hg hClosed.isOpen_compl (O := O) (fun y hy hyR => hSupp y hyR hy) hx hxB⟩

def commonChargeFisher (S : CommonPhysicalSources hn p pair s ι) (g : Amb n → ℝ) : ℝ :=
  ∫ x, localChargeFisher A g S.weight x ∂weighted ρ

theorem commonChargeFisher_nonneg (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s) :
    0 ≤ commonChargeFisher S g := by
  apply integral_nonneg_of_ae
  filter_upwards [pair.2.2.1.2.1] with x hx
  exact div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) ((S.weight_bounded hs).1 x)

include B in
theorem common_current_source_cost (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1)
    (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ g x)
    (hSrc : Components.Source S c C t g)
    (hI : Integrable (localChargeFisher A g S.weight) (weighted ρ)) :
    RankOne.DualBound (h*t) (chargeGradientSource ρ A g)
      (Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*commonChargeFisher S g)) := by
  obtain ⟨W,hw⟩ := Components.density_exists S B.hs.le
  have hC := B.hc.trans_le B.hcc
  have hIeq : localChargeFisher A g S.weight =ᵐ[weighted ρ] localChargeFisher A g W :=
    hw.eq.mono fun x hx => congrArg (fun a => localChargeFisher A g (fun _ => a) x) hx.symm
  have hF : commonChargeFisher S g = ∫ x, localChargeFisher A g W x ∂weighted ρ :=
    integral_congr_ae hIeq
  rw [hF]
  have hB := Transport.band_measurable S B.hs.le c C t
  refine local_current_source_dual hn pair hB hw.meas hw.pos hg ?_ ?_ (hI.congr hIeq)
    hw.int.integrableOn (D := 24*C*Real.exp 1935000) (by positivity) B.hs ht.1 hh.1 hh.2
    (Components.restricted_density B ht hw)
  · filter_upwards [pair.2.2.1.2.1] with x hx hOut
    have hG := (common_band_charge_source_support B ht hg hSrc.supp hx hOut).1
    rw [hG,map_zero]
  · apply ae_restrict_of_ae
    filter_upwards [pair.2.2.1.2.1,hSrc.zero,hw.eq] with x hx hZ hEq hW
    rw [localized_round_nonnegative_zero_gradient hn hg hg₀ hx (hZ (hEq.symm.trans hW)),map_zero]

include B in
theorem common_curvature_source_cost (hn₂ : 2 ≤ n) (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1)
    (hSrc : Components.Source S c C t g) :
    TensorDualBound (h*t) (tensorCurvatureSource (normalChargeTensor ρ A g))
      (3*Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*Components.cost S g)) := by
  obtain ⟨W,hw⟩ := Components.density_exists S B.hs.le
  rw [hw.cost_eq]
  have hI := Transport.band_measurable S B.hs.le c C t
  have hC := B.hc.trans_le B.hcc
  exact local_curvature_source_dual hn₂ pair hI hw.meas hSrc.meas (ae_of_all _ hw.pos)
    (pair.2.2.1.2.1.mono hSrc.supp)
    (ae_restrict_of_ae ((hSrc.zero.and hw.eq).mono fun x hx hz => hx.1 (hx.2.symm.trans hz)))
    (hSrc.budget.congr (hw.eq.mono fun x hx => congrArg (fun a => g x^2/a) hx.symm))
    hw.int.integrableOn (D := 24*C*Real.exp 1935000) (by positivity) B.hs ht.1 hh.1 hh.2
    (Components.restricted_density B ht hw)

end YauGap.Geometry
