module
public import Gap.Recovery.ActualPhaseP31CommonCostReadout
public import Gap.Recovery.ActualPhaseP31M18Receiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ} {hn:0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}

variable {S : CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

def actualP31CommonSourceLp {B : Transport.Range S c C T} {f : ℝ→ℝ}
    (W : ActualP31CommonJet B f) (t : ℝ) (ht : t∈Ioc 0 T) :
    MemLp (fun x=>ρ x*W.val t x) 2 (round n) :=
  memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable (W.weak t ht).1
    (norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn).choose_spec

def actualP31CommonPrimitive {B : Transport.Range S c C T} {f : ℝ→ℝ}
    (W : ActualP31CommonJet B f) (h t : ℝ) (hh : 0<h) (ht : t∈Ioc 0 T) : RoundDomain n :=
  s⁻¹ • closedRecoveryPrimitive hn (mul_nonneg hh.le ht.1.le) (actualP31CommonSourceLp W t ht)

set_option maxHeartbeats 1800000 in
theorem actual_P31_common_tensor_at (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (W : ActualP31CommonJet B f) {h : ℝ} (hh : h∈Ioc 0 1)
    (hT : T≤1) (Z : CommonOrderSquareTensorData (T:=T) (h:=h) S f)
    {t : ℝ} (ht : t∈Ioc 0 T) :
    let v:=actualP31CommonPrimitive W h t hh.1 ht
    let U:=tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A (W.val t))
    (∫ x,‖Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*W.val t x) • complement A x-U x)‖^2∂round n)≤
      ‖Z.tensor t‖^2 := by
  intro v U
  let μ:=round n
  let g:=W.val t
  let d:=W.grad t
  let hF:=actualP31CommonSourceLp W t ht
  let u:=closedRecoveryPrimitive hn (mul_nonneg hh.1.le ht.1.le) hF
  have hM : ∀ x,‖x‖=Real.sqrt n→|ρ x*g x|≤2*p.upper := by
    intro x hx
    rw [abs_mul,abs_of_nonneg (pair.2.2.2 x hx).1.le,abs_of_nonneg (W.bounded t x).1]
    have hP : 0≤p.upper := (p.lower_pos.trans_le (p.lower_le x hx)).le.trans (p.le_upper x hx)
    exact (mul_le_mul (p.le_upper x hx) (W.bounded t x).2 (W.bounded t x).1 hP).trans_eq (mul_comm _ _)
  have hTest (R : SmoothSymTangentTensorFields n) :
      ⟪Z.tensor t,smoothSymTangentToLp R⟫_ℝ=∫ x,(ρ x*g x)*localTensorScalarTest hn (h*t) A R x∂μ := by
    rw [(Z.instantaneous t ht).2 R]
    apply integral_congr_ae
    have h := (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le ((Z.density_eq t ht).trans (W.val_eq t ht).symm)
    filter_upwards [h] with x hx
    rw [hx]
  have hR := actual_recovery_M18_remainder_receiver hn pair (Measurable.of_uncurry_left W.measurable_val)
    (W.weak t ht) hF (mul_pos hh.1 ht.1) (show h*t≤1 from
      (mul_le_of_le_one_left ht.1.le hh.2).trans (ht.2.trans hT)) hM (Z.tensor t) hTest
  have hH : ∀ᵐ x∂μ,s • roundH2Hess v x=roundH2Hess u x := by
    have hLP : roundH2Hess v=s⁻¹ • roundH2Hess u := map_smul _ _ _
    filter_upwards [Lp.coeFn_smul (s⁻¹) (roundH2Hess u)] with x hx
    rw [hLP, hx,Pi.smul_apply,smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
  refine (le_of_eq ?_).trans hR
  apply integral_congr_ae
  filter_upwards [hH] with x hx
  rw [hx]
  rfl

end YauGap.Recovery
