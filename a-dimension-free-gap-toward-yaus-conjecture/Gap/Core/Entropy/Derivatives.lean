module
public import Gap.Core.Entropy.Orbit

/-! # Entropy and Fisher differentiation at every positive time -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

def J (f : Amb n → ℝ) (t : ℝ) := fisherPair (U f t) (U (lapS f) t)
def loss (f : Amb n → ℝ) (t : ℝ) := heatLoss (U f t) (U (lapS f) t)

theorem entropy_deriv (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z)
    (ht : 0 < t) : HasDerivAt (fun r => entropy (round n) (U f r)) (-J f t) t := by
  let V := U (lapS f)
  let E := fun r z => U f r z * Real.log (U f r z)
  let D := fun r z => Real.log (U f r z)*V r z + V r z
  have hU := U_joint hn hf
  have hV := U_joint hn (contDiff_lapS hf)
  have hL := U_log_joint hn hf hp
  have hE : Joint E := ContinuousOn.mul hU hL
  have hD : Joint D := ContinuousOn.add (ContinuousOn.mul hL hV) hV
  have hd : ∀ r > 0, ∀ x ∈ shell n, HasDerivAt (fun s => E s x) (D r x) r := by
    intro r hr z hz
    have ha := U_deriv hn hf hr hz
    have hb := U_pos hn hf.continuous hp hr.le hz
    convert ha.mul (ha.log hb.ne') using 1
    · unfold D V
      field_simp
  let m := ∫ x, f x ∂round n
  have he : (∫ z, D t z ∂round n) = -J f t := by
    unfold D V J fisherPair
    rw [integral_add ((show Joint (fun r z => Real.log (U f r z)*U (lapS f) r z) from
       ContinuousOn.mul hL hV).integrable ht.le) (hV.integrable ht.le),
       U_mass hn (contDiff_lapS hf).continuous ht.le,integral_round_lapS_zero hn hf,add_zero,neg_neg]
  rw [← he]
  apply ((hE.derivative_integral hD hd ht).sub_const (m * Real.log m)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  unfold entropy
  rw [U_mass hn hf.continuous (mem_Ioi.mp hr).le]

theorem J_joint (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z) :
    Joint (fun t z => Real.log (U f t z)*U (lapS f) t z) :=
  ContinuousOn.mul (U_log_joint hn hf hp) (U_joint hn (contDiff_lapS hf))

theorem J_continuous (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z) :
    ContinuousOn (J f) (Ici 0) := (J_joint hn hf hp).continuous_integral.neg

theorem J_deriv (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z)
    (ht : 0 < t) : HasDerivAt (J f) (-loss f t) t := by
  let V := U (lapS f)
  let Z := U (lapS (lapS f))
  let D := fun r z => V r z ^ 2 / U f r z + Z r z * Real.log (U f r z)
  have hV := U_joint hn (contDiff_lapS hf)
  have hZ := U_joint hn (contDiff_lapS (contDiff_lapS hf))
  have hD : Joint D :=
    ContinuousOn.add (ContinuousOn.div (ContinuousOn.pow hV 2) (U_joint hn hf)
      (fun _ hq => (U_pos hn hf.continuous hp hq.1 hq.2).ne'))
      (ContinuousOn.mul hZ (U_log_joint hn hf hp))
  have he : loss f t = ∫ z, D t z ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with z hz
    unfold D V Z
    rw [U_lap hn (contDiff_lapS hf) ht.le hz]
  rw [he]
  apply HasDerivAt.neg
  apply (J_joint hn hf hp).derivative_integral hD _ ht
  intro r hr z hz
  have ha := U_deriv hn hf hr hz
  have hb := U_pos hn hf.continuous hp hr.le hz
  have hc := U_deriv hn (contDiff_lapS hf) hr hz
  convert (ha.log hb.ne').mul hc using 1
  · unfold D V Z
    ring

theorem J_le_loss (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (hp : ∀ z ∈ shell n, 0 < f z)
    (ht : 0 ≤ t) : 2*J f t ≤ loss f t :=
  restricted_dissipation hn (U_smooth hn hf ht) (fun _ hz => U_pos hn hf.continuous hp ht hz)
    (U_smooth hn (contDiff_lapS hf) ht) (fun _ hz => U_lap hn hf ht hz)

end YauGap.Entropy
