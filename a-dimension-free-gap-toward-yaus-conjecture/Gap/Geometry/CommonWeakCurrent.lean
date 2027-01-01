module

public import Gap.Geometry.WeakLocalCurrentCost
public import Gap.Core.Transport.Cutoff
public import Gap.Core.Components.M16
public import Gap.Core.Components.LogTime
public import Gap.Selection.RankOneWeakSource

/-! # The actual weak current of a localized common quartic charge -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T t h : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def currentFisher (A : Amb n → End n) (d : Amb n → Amb n) (W : Amb n → ℝ) (x : Amb n) :=
  ⟪A x (d x),d x⟫_ℝ/W x

theorem common_cutDerivative_zero (S : CommonPhysicalSources hn p pair s ι)
    (ψ : ℝ → Amb n → ℝ) (dψ : ℝ → Amb n → Amb n) {x : Amb n} (hx : S.weight x = 0) :
    Transport.cutDerivative S ψ dψ t x = 0 := by
  unfold Transport.cutDerivative
  rw [Transport.commonGradient_zero S hx,hx,smul_zero,zero_smul,zero_add]

theorem common_cutDerivative_central (S : CommonPhysicalSources hn p pair s ι)
    (ψ : ℝ → Amb n → ℝ) (dψ : ℝ → Amb n → Amb n)
    (hSupport : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → ψ t x = 0 ∧ dψ t x = 0) :
    ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → Transport.cutDerivative S ψ dψ t x = 0 := by
  filter_upwards [hSupport] with x hx hOut
  simp [Transport.cutDerivative,(hx hOut).1,(hx hOut).2]

set_option maxHeartbeats 700000 in
theorem common_weak_current_dual {S : CommonPhysicalSources hn p pair s ι} (B : Transport.Range S c C T)
    (ht : t ∈ Ioc 0 T) (hh : h ∈ Ioc 0 1) {d : Amb n → Amb n}
    (hd : AEStronglyMeasurable d (weighted ρ))
    (hSupp : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d x = 0)
    (hZero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d x = 0)
    (hBudget : Integrable (currentFisher A d S.weight) (weighted ρ)) :
    RankOne.DualBound (h*t) (fun x => ρ x • A x (d x))
      (Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*
        (∫ x, currentFisher A d S.weight x ∂weighted ρ))) := by
  obtain ⟨W,hw⟩ := Components.density_exists S B.hs.le
  let D := hd.mk d
  have hED : d =ᵐ[weighted ρ] D := hd.ae_eq_mk
  have hD : Measurable D := hd.stronglyMeasurable_mk.measurable
  have hEq : currentFisher A d S.weight =ᵐ[weighted ρ] currentFisher A D W := by
    filter_upwards [hED,hw.eq] with x hx hW
    rw [currentFisher,currentFisher,hx,hW]
  have hC := B.hc.trans_le B.hcc
  have hM := Transport.band_measurable S B.hs.le c C t
  have hBorel := local_weak_current_source_dual hn pair hM hw.meas hw.pos hD
    (D := 24*C*Real.exp 1935000)
    (by filter_upwards [hED,hSupp] with x hx hs hOut; rw [← hx,hs hOut,map_zero])
    (by
      apply ae_restrict_of_ae
      filter_upwards [hED,hZero,hw.eq] with x hx hz hw hW
      rw [← hx,hz (hw.symm.trans hW),map_zero])
    (hBudget.congr hEq) hw.int.integrableOn (by positivity) B.hs ht.1 hh.1 hh.2
    (Components.restricted_density B ht hw)
  intro Y hY hTan
  have hPair : roundVectorPair n (fun x => ρ x • A x (d x)) Y =
      roundVectorPair n (fun x => ρ x • A x (D x)) Y := by
    unfold roundVectorPair
    simp_rw [real_inner_smul_left]
    rw [← weighted_integral_eq_mul pair,← weighted_integral_eq_mul pair]
    exact integral_congr_ae (hED.mono fun x hx => congrArg (fun z => ⟪A x z,Y x⟫_ℝ) hx)
  rw [hPair,integral_congr_ae hEq]
  exact hBorel Y hY hTan

end YauGap.Geometry
