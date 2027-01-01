module
public import Gap.Core.Comparison.Spatial
public import Gap.Recovery.ActualPhaseP31CommonJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ W : Amb n→ℝ} {A : Amb n→End n} {s c C T D : ℝ} {hn:0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι} {f : ℝ→Amb n→ℝ}

/-- The actual pointwise comparison on an arbitrary time-dependent
tangent line uses its original unrestricted full squared volume mass.
The error is paid pointwise by Cs‖Y_t‖²; no false fixed-target time
overlap is used on the moving derivative. -/
theorem actual_P31_moving_wedge_compare (m : CommonMask S c C T D f)
    {r : ℝ} (hr : r∈Ioc 0 1) (hW : Charge W) (hLaw : raw (ρ*W)=S.law)
    {Y : ℝ→Amb n→Amb n} (hY : Measurable (Function.uncurry Y))
    (hTan : ∀ᵐ t∂logTime T,∀ᵐ x∂round n,⟪Y t x,x⟫_ℝ=0) :
    spatial (round n) T (fun t x=>wedgeDensity n (r*t) ρ A (W*f t) x (Y t x))≤
    2*spatial (round n) T (fun t x=>directionCost hn (r*t) ρ A (W*f t) x (Y t x))+
      ENNReal.ofReal (3072*restrictedCoeff D C*s)*
        (∫⁻ t,∫⁻ x,ENNReal.ofReal (‖Y t x‖^2) ∂round n ∂logTime T) := by
  have hD := (m.mask T ⟨m.hT,le_rfl⟩).hd
  let E t x:=‖Y t x‖^2*profile S.scale s c C r D t x
  have hE : Measurable (Function.uncurry E) := (hY.norm.pow_const (2:ℕ)).mul
    (profile_measurable S m.hs c C r D)
  have h := spatial_bound hE (L:=fun t x=>wedgeDensity n (r*t) ρ A (W*f t) x (Y t x))
    (R:=fun t x=>directionCost hn (r*t) ρ A (W*f t) x (Y t x)) (Ω:=round n) (T:=T) (by
      filter_upwards [Comparison.ae_time T,hTan] with t ht hTan
      filter_upwards [round_support n,hTan] with x hx hy
      exact common_wedge_point S m hr hW hLaw ht hx hy)
  refine h.trans (add_le_add le_rfl ?_)
  unfold spatial E
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  change (∫⁻ x,ENNReal.ofReal (‖Y t x‖^2*profile S.scale s c C r D t x)∂round n)≤ENNReal.ofReal (3072*restrictedCoeff D C*s)*(∫⁻ x,ENNReal.ofReal (‖Y t x‖^2)∂round n)
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have hP := (profile_bounds m.hs (m.hc.trans_le m.hcc) hr hD S.scale c t x).2
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hP (sq_nonneg _))).trans_eq ?_
  have hC:=m.hc.trans_le m.hcc
  have hS:=m.hs
  have hN : 0≤3072*restrictedCoeff D C*s := by unfold restrictedCoeff;positivity
  rw [mul_comm,ENNReal.ofReal_mul hN]

end YauGap.Recovery
