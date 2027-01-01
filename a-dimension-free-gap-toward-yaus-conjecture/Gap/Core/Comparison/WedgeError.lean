module
public import Gap.Core.Comparison.Profile

/-! # Integrated exterior angles for any Borel tangent line with its full derivative mass -/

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

variable {D c C η T r t : ℝ} {F : ℝ → Amb n → ℝ}

theorem common_wedge_point (m : CommonMask S c C T D F) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (he : raw (ρ*W) = S.law) (ht : t ∈ Ioc 0 T)
    {x a : Amb n} (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) :
    wedgeDensity n (r*t) ρ A (W*F t) x a ≤ 2*directionCost hn (r*t) ρ A (W*F t) x a +
      ‖a‖^2*profile S.scale s c C r D t x := by
  obtain ⟨Q,d,hq,hc⟩ := common_cap S m hr hW he ht hx
  rw [← hc,← wedgeCost_eq hn hx ha]
  exact borel_wedge_bound p (hW.mul (m.mask _ ht).charge) hn (mul_pos hr.1 ht.1) h hx ha hq

theorem common_volume_error (m : CommonMask S c C T D F) (hr : r ∈ Ioc 0 1)
    {Y : Amb n → Amb n} (hY : Measurable Y) :
    (∫⁻ t, ∫⁻ x, ENNReal.ofReal (‖Y x‖^2*profile S.scale s c C r D t x)
        ∂round n ∂logTime T) ≤
      ENNReal.ofReal (errorProfile (restrictedCoeff D C) s r*residence c C)*
        (∫⁻ x, ENNReal.ofReal (‖Y x‖^2) ∂round n) := by
  have hm : Measurable (Function.uncurry (fun t x =>
      ENNReal.ofReal (‖Y x‖^2*profile S.scale s c C r D t x))) :=
    ((((hY.comp measurable_snd).norm.pow_const (2:ℕ)).mul
      (profile_measurable S m.hs c C r D))).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [round_support n] with x hx
  simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖Y x‖)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm]
  exact mul_le_mul_left (profile_cost S m hr hx) _

end YauGap.Comparison
