module
public import Gap.Core.Comparison.CommonBound

/-! # Integrated error uniformly down to vanishing heat fraction -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {t D C c T r η : ℝ} {F : ℝ → Amb n → ℝ}

structure CommonMask (c C T D : ℝ) (F : ℝ → Amb n → ℝ) : Prop where
  hs : 0 < s
  hc : 0 < c
  hcc : c ≤ C
  hT : 0 < T
  hTU : 2*T ≤ S.U
  small : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1
  meas : Measurable (Function.uncurry F)
  mask : ∀ t ∈ Ioc 0 T, MaskAt (centralBand c C s S.scale t) D (F t)

def comparisonCost (η D c C : ℝ) :=
  mixedFactor η (restrictedCoeff D C)*residence c C

theorem ae_time (T : ℝ) : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem common_total_row (m : CommonMask S c C T D F) (hη : 0 < η) (hr : r ∈ Ioc 0 1)
    (hw : Charge w) (he : raw w = S.law) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, error hn η (r*t) A (w*F t) x ∂logTime T) ≤
      ENNReal.ofReal (comparisonCost η D c C*s*r^gainExponent) := by
  have hK : 0 ≤ mixedFactor η (restrictedCoeff D C)*s*r^gainExponent := by
    have := m.hc.trans_le m.hcc
    have := (m.mask T ⟨m.hT,le_rfl⟩).hd
    have := m.hs
    have := hr.1
    unfold mixedFactor restrictedCoeff
    positivity
  have hh := common_residence S m.hs m.hc m.hcc m.hT m.hTU hx
  have hb := mul_le_mul_right hh (ENNReal.ofReal (mixedFactor η (restrictedCoeff D C)*s*r^gainExponent))
  rw [← ENNReal.ofReal_mul hK,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
  rw [show comparisonCost η D c C*s*r^gainExponent =
    (mixedFactor η (restrictedCoeff D C)*s*r^gainExponent)*residence c C by unfold comparisonCost; ring]
  apply le_trans _ hb
  apply lintegral_mono_ae
  filter_upwards [ae_time T] with t ht
  have htu := (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2)).trans m.hTU
  have hpos := m.hc.trans_le m.hcc
  have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
    (by positivity : 0 ≤ C*Real.exp 1920000*(2^52 : ℝ))).trans m.small
  rw [← ENNReal.ofReal_mul hK]
  exact common_mask_fraction S m.hs m.hc m.hcc ht.1 htu hsmall hη hr hw he (m.mask _ ht) hx

end YauGap.Comparison
