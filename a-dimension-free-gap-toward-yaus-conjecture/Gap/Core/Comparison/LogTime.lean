module
public import Gap.Core.Comparison.CommonOccupation
public import Gap.Endpoint.ActivationOverlap

/-! # Conversion of logarithmic bands to the physical measure dt/t -/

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

theorem logTime_map {T : ℝ} (hT : 0 < T) :
    logTime T = (volume.restrict (Iic (Real.log T))).map Real.exp := by
  ext1 E hE
  rw [logTime_eq_log_coordinate E hE,Measure.map_apply Real.continuous_exp.measurable hE,
    Measure.restrict_apply (hE.preimage Real.continuous_exp.measurable)]
  congr 1
  ext a
  exact and_congr_right fun _ => (Real.le_log_iff_exp_le hT).symm

theorem logTime_formula {T : ℝ} (hT : 0 < T) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t, F t ∂logTime T) = ∫⁻ a in Iic (Real.log T), F (Real.exp a) := by
  rw [logTime_map hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map]

def distBand (c C s : ℝ) (v : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (v t x))

theorem common_residence (hs : 0 < s) {c C T : ℝ}
    (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(rate*(distBand c C s S.scale t x)^2))) ∂logTime T) ≤
      ENNReal.ofReal (residence c C) := by
  rw [logTime_formula hT]
  have he := common_occupation S hs hc hcc hT hTU (r := rate)
    (by unfold rate bandHeatExponent; positivity) (le_refl 0) hx
  simp only [sub_zero,add_zero,mul_one] at he
  have hd (t : ℝ) : max 0 (distBand c C s S.scale t x) = distBand c C s S.scale t x :=
    max_eq_right (le_max_left _ _)
  unfold distBand at hd
  simp_rw [hd] at he
  exact he

end YauGap.Comparison
