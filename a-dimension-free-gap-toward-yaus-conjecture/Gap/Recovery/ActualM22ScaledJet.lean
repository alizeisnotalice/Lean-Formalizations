module
public import Gap.Recovery.ActualPhaseP31CommonProfile
public import Gap.Geometry.CommonScalarM18Time
public import Gap.Moving.KernelSpatialTransport

public import Gap.Recovery.ActualPhaseP31CommonJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ} {hn:0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1200000 in
theorem exists_actual_M22_bounded_product_jet (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ x,|f x|≤1) (hsupp : ∀ x∉Icc c C,f x=0)
    (hU : ∀ t∈Ioc 0 T, ∀ᵐ x∂round n, S.weight x*(commonScaleFactor S f t x)^2≤2) :
    Nonempty (ActualP31CommonJet B f) := by
  obtain ⟨g,d,hg,hd,hG,hSup,hEq,hDEq,hZero⟩ := actual_common_square_physical_jet B hf hfC hF hsupp
  let w t x := min 2 (max 0 (g t x))
  have hm : Measurable (Function.uncurry w) := measurable_const.min (measurable_const.max hg)
  have hB (t : ℝ) (x : Amb n) : w t x∈Icc 0 2 := ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hEW (t : ℝ) (ht : t∈Ioc 0 T) : g t=ᵐ[round n] w t := by
    filter_upwards [hU t ht,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (hEq t ht)] with x hW hG
    have hW0 := (S.weight_bounded B.hs.le).1 x
    have hα : (commonScaleFactor S f t x)^2≤1 := by
      simpa only [commonScaleFactor,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (S.scale t x/s)) 2
    have h0 : 0≤g t x := by rw [hG];positivity
    have h2 : g t x≤2 := by rw [hG];exact hW
    dsimp [w]
    rw [max_eq_right h0,min_eq_right h2]
  have hEqW (t : ℝ) (ht : t∈Ioc 0 T) : w t=ᵐ[weighted ρ] fun x=>S.weight x*(commonScaleFactor S f t x)^2 :=
    by
      have h : g t=ᵐ[weighted ρ] w t := (Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (hEW t ht)
      exact h.symm.trans (hEq t ht)
  refine ⟨⟨w,d,hm,hd,hB,(fun t ht=>volumeHOne_congr_ae (hG t ht) (hEW t ht) EventuallyEq.rfl),?_,hEqW,hDEq,?_⟩⟩
  · intro t ht x hx
    obtain ⟨h,h'⟩:=hSup t ht x hx
    exact ⟨by simp [w,h],h'⟩
  · intro t ht
    let hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [hAC.ae_le (hEqW t ht),hAC.ae_le (hDEq t ht),hAC.ae_le (hZero t ht)] with x hx hdx hz
    intro he
    have hMul : S.weight x*(commonScaleFactor S f t x)^2=0 := hx.symm.trans he
    rcases mul_eq_zero.mp hMul with h0|h0
    · exact (hz h0).2
    · have hα : commonScaleFactor S f t x=0 := (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp h0
      rw [hdx,hα]
      simp

end YauGap.Recovery
