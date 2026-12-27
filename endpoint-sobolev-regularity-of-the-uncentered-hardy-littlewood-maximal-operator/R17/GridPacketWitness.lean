module

public import R17.PotentialKernelBounds
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import R17.BallBandGradient
public import R17.MarkovGradient
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import R17.AverageDerivative
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! ## R17.PotentialMoment -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def nearRadial (y:X d) (R q:ℝ) : X d→ℝ≥0∞ :=
  ({x:X d|0<‖x-y‖∧‖x-y‖< R}:Set (X d)).indicator (fun x=>ENNReal.ofReal (‖x-y‖^q))

def farRadial (y:X d) (R q:ℝ) : X d→ℝ≥0∞ :=
  ({x:X d|R<‖x-y‖}:Set (X d)).indicator (fun x=>ENNReal.ofReal (‖x-y‖^q))

lemma nearRadial_measurable (y:X d) (R q:ℝ) : Measurable (nearRadial y R q) :=
  (((measurable_id.sub measurable_const).norm.pow_const q).ennreal_ofReal).indicator
    ((measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))

lemma farRadial_measurable (y:X d) (R q:ℝ) : Measurable (farRadial y R q) :=
  (((measurable_id.sub measurable_const).norm.pow_const q).ennreal_ofReal).indicator
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm)

lemma nearRadial_integral (y:X d) {R q:ℝ} (hR:0< R) (hq:0< q+(d:ℝ)) :
    (∫⁻ x,nearRadial y R q x ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  unfold nearRadial
  rw [lintegral_indicator (show MeasurableSet {x:X d|0<‖x-y‖∧‖x-y‖< R} from
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))]
  exact radial_power_inside_translate hR hq y

lemma farRadial_integral (y:X d) {R q:ℝ} (hR:0< R) (hq:q+(d:ℝ)<0) :
    (∫⁻ x,farRadial y R q x ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  unfold farRadial
  rw [lintegral_indicator (show MeasurableSet {x:X d|R<‖x-y‖} from
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm)]
  exact radial_power_outside_translate hR hq y

lemma potentialKernel_self (ψ:X d→ℝ) (x:X d) : potentialKernel ψ x x=0 := by
  simp [potentialKernel]

lemma potential_size_nonneg (d:ℕ) {B R:ℝ} (hB:0≤ B) (hR:0< R):
    0≤ potentialSizeConstant d B R := by unfold potentialSizeConstant;positivity
lemma potential_diff_nonneg (d:ℕ) {B L R:ℝ} (hB:0≤ B) (hL:0≤ L) (hR:0< R):
    0≤ potentialDiffConstant d B L R := by
  unfold potentialDiffConstant
  exact add_nonneg (potential_size_nonneg d hB hR) (by positivity)

lemma potentialKernel_size_moment_point {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤ B)
    {p:ℝ} (hp:0< p) {x y:X d} (hx:‖x‖≤ R) {T:ℝ} (hy:‖x-y‖< T) :
    ENNReal.ofReal (‖potentialKernel ψ x y‖^p)≤
      ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
        nearRadial y T ((1-(d:ℝ))*p) x := by
  by_cases he:x=y
  · subst y
    simp [potentialKernel_self,Real.zero_rpow hp.ne']
  · have hr:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
    unfold nearRadial
    rw [indicator_of_mem (show x∈{x:X d|0<‖x-y‖∧‖x-y‖< T} from ⟨hr,hy⟩)]
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (potential_size_nonneg d hB hR) _)]
    apply ENNReal.ofReal_le_ofReal
    have H:=Real.rpow_le_rpow (norm_nonneg _)
      (potentialKernel_size hψ hB hR hS hbound hx he) hp.le
    rwa [Real.mul_rpow (potential_size_nonneg d hB hR) (Real.rpow_nonneg (norm_nonneg _) _),
      ←Real.rpow_mul (norm_nonneg _)] at H

/-- Actual source kernel uniform p*-moment on the geometric receiver
closed ball of radius R; points y belong to that same ball. -/
theorem potentialKernel_size_moment {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤ B)
    (hd:1≤ d) {y:X d} (hy:‖y‖≤ R) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y‖^p) ∂volume)≤
      ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
        ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal ((3*R)^(p/2)/(p/2))) := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y‖^p) ∂volume)≤_
  have hp:0< p:=(by norm_num : (0:ℝ)<1).trans (potentialExponent_gt_one hd)
  have hq: (1-(d:ℝ))*p+(d:ℝ)=p/2:=(potentialExponent_identities hd).1
  have Hpoint:∀x∈closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y‖^p)≤
      ENNReal.ofReal ((potentialSizeConstant d B R)^p)*nearRadial y (3*R) ((1-(d:ℝ))*p) x:=by
    intro x hx
    have hnorm:‖x‖≤ R:=by simpa using hx
    exact potentialKernel_size_moment_point hψ hB hR hS hbound hp hnorm
      (by have H:=norm_sub_le x y; linarith)
  have H1:=lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr
    (Eventually.of_forall Hpoint)):∀ᵐ x ∂(volume:Measure (X d)).restrict (closedBall 0 R),
      ENNReal.ofReal (‖potentialKernel ψ x y‖^p)≤
        ENNReal.ofReal ((potentialSizeConstant d B R)^p)*nearRadial y (3*R) ((1-(d:ℝ))*p) x)
  refine H1.trans ?_
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal ((potentialSizeConstant d B R)^p)*nearRadial y (3*R) ((1-(d:ℝ))*p) x ∂volume :=
      lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
    _ = _ := by
      rw [lintegral_const_mul _ (nearRadial_measurable _ _ _),
        nearRadial_integral _ (by positivity:0<3*R) (by rw [hq];positivity),hq]

/-- Elementary power receiver for the near region; it deliberately
uses the generous factor 2 instead of the optimized convexity factor. -/
lemma power_norm_sub_le {a b:X d} {p:ℝ} (hp:0< p):
    ‖a-b‖^p≤(2*‖a‖)^p+(2*‖b‖)^p := by
  by_cases h:‖a‖≤‖b‖
  · have H:‖a-b‖≤2*‖b‖:=(norm_sub_le a b).trans (by linarith)
    exact (Real.rpow_le_rpow (norm_nonneg _) H hp.le).trans (le_add_of_nonneg_left (by positivity))
  · have H:‖a-b‖≤2*‖a‖:=(norm_sub_le a b).trans (by linarith)
    exact (Real.rpow_le_rpow (norm_nonneg _) H hp.le).trans (le_add_of_nonneg_right (by positivity))

end
end R17

end

/-! ## R17.PotentialModulus -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialMomentConstant (d:ℕ) (B L R:ℝ) : ℝ≥0∞ :=
  let p:=potentialExponent d
  ((ENNReal.ofReal (2^p))*ENNReal.ofReal ((potentialSizeConstant d B R)^p) *2*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1))*ENNReal.ofReal (4^(p/2)/(p/2)))+
  ENNReal.ofReal ((potentialDiffConstant d B L R)^p)*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1))*ENNReal.ofReal (2^(-p/2)/(p/2))

lemma potentialMomentConstant_finite (d:ℕ) [Nonempty (Fin d)] (B L R:ℝ):
    potentialMomentConstant d B L R<⊤ := by
  unfold potentialMomentConstant
  dsimp only
  exact ENNReal.add_lt_top.mpr ⟨
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (by norm_num))
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)) ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)) ENNReal.ofReal_lt_top⟩

lemma potential_near_diff_bound {ψ:X d→ℝ} {B R:ℝ} (hψ:Measurable ψ)
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {p:ℝ} (hp:0< p) {x y y':X d}
    (hx:‖x‖≤ R) (hh:0<‖y-y'‖) (hnear:‖x-y‖≤2*‖y-y'‖) :
    ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)≤
      (ENNReal.ofReal (2^p)*ENNReal.ofReal ((potentialSizeConstant d B R)^p))*
      nearRadial y (4*‖y-y'‖) ((1-(d:ℝ))*p) x+
      (ENNReal.ofReal (2^p)*ENNReal.ofReal ((potentialSizeConstant d B R)^p))*
      nearRadial y' (4*‖y-y'‖) ((1-(d:ℝ))*p) x := by
  have htri:‖x-y'‖≤‖x-y‖+‖y-y'‖:=by
    have H:=norm_add_le (x-y) (y-y')
    rwa [show x-y+(y-y')=x-y' by abel] at H
  have h1:=potentialKernel_size_moment_point hψ hB hR hS hbound hp hx (y:=y)
    (T:=4*‖y-y'‖) (by linarith)
  have h2:=potentialKernel_size_moment_point hψ hB hR hS hbound hp hx (y:=y')
    (T:=4*‖y-y'‖) (by linarith)
  have H:=power_norm_sub_le (a:=potentialKernel ψ x y) (b:=potentialKernel ψ x y') hp
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    Real.mul_rpow (by norm_num:0≤(2:ℝ)) (norm_nonneg _),
    Real.mul_rpow (by norm_num:0≤(2:ℝ)) (norm_nonneg _),
    ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^p),ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^p)]
  simpa only [mul_assoc] using add_le_add (mul_le_mul_right h1 (ENNReal.ofReal (2^p)))
    (mul_le_mul_right h2 (ENNReal.ofReal (2^p)))

lemma potential_far_diff_bound {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {p:ℝ} (hp:0< p) {x y y':X d}
    (hx:‖x‖≤ R) (hfar:2*‖y-y'‖<‖x-y‖) :
    ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)≤
      (ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*ENNReal.ofReal (‖y-y'‖^p))*
      farRadial y (2*‖y-y'‖) (-(d:ℝ)*p) x := by
  unfold farRadial
  rw [indicator_of_mem (show x∈{x:X d|2*‖y-y'‖<‖x-y‖} from hfar)]
  have H:=Real.rpow_le_rpow (norm_nonneg _)
    (potentialKernel_difference hψ hB hR hS hbound hx hfar) hp.le
  have hC:=potential_diff_nonneg d hB L.coe_nonneg hR
  rw [Real.mul_rpow (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hC (norm_nonneg _),←Real.rpow_mul (norm_nonneg _)] at H
  refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]

/-- Actual source kernel Hölder-1/2 modulus in L^{p*}, expressed
as the p*-th moment, valid for every pair of source points.
Both near singularities and the entire exterior tail are included. -/
theorem potentialKernel_difference_moment {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) (hd:1≤ d) (y y':X d) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p) ∂volume)
      ≤ potentialMomentConstant d B (L:ℝ) R*ENNReal.ofReal (‖y-y'‖^(p/2)) := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p) ∂volume)≤_
  have hp:0< p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  by_cases he:y=y'
  · subst y'
    simp [Real.zero_rpow hp.ne']
  have hh:0<‖y-y'‖:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let h:=‖y-y'‖
  let P:=ENNReal.ofReal ((2:ℝ)^p)*ENNReal.ofReal ((potentialSizeConstant d B R)^p)
  let D:=ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*ENNReal.ofReal (h^p)
  let N:=fun x:X d=>P*nearRadial y (4*h) ((1-(d:ℝ))*p) x
  let N':=fun x:X d=>P*nearRadial y' (4*h) ((1-(d:ℝ))*p) x
  let F:=fun x:X d=>D*farRadial y (2*h) (-(d:ℝ)*p) x
  have hN:Measurable N:=measurable_const.mul (nearRadial_measurable _ _ _)
  have hN':Measurable N':=measurable_const.mul (nearRadial_measurable _ _ _)
  have hF:Measurable F:=measurable_const.mul (farRadial_measurable _ _ _)
  have hpoint:∀x∈closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)
      ≤ N x+N' x+F x := by
    intro x hx
    have hnorm:‖x‖≤ R:=by simpa using hx
    by_cases hnear:‖x-y‖≤2*h
    · exact (potential_near_diff_bound hψ.continuous.measurable hB hR hS hbound hp hnorm hh hnear).trans
        (le_add_of_nonneg_right (zero_le))
    · exact (potential_far_diff_bound hψ hB hR hS hbound hp hnorm (lt_of_not_ge hnear)).trans
        (le_add_of_nonneg_left (zero_le))
  have H:=lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr
    (Eventually.of_forall hpoint)):∀ᵐ x ∂(volume:Measure (X d)).restrict (closedBall 0 R),
      ENNReal.ofReal (‖potentialKernel ψ x y-potentialKernel ψ x y'‖^p)≤ N x+N' x+F x)
  refine H.trans ((lintegral_mono' Measure.restrict_le_self
    (fun _=>le_rfl)).trans ?_)
  have hNN : Measurable (fun x => N x + N' x) := by fun_prop
  rw [lintegral_add_left hNN,lintegral_add_left hN]
  unfold N N' F
  rw [lintegral_const_mul _ (nearRadial_measurable _ _ _),lintegral_const_mul _ (nearRadial_measurable _ _ _),
    lintegral_const_mul _ (farRadial_measurable _ _ _)]
  have hq : (1-(d:ℝ))*p+(d:ℝ)=p/2:=(potentialExponent_identities hd).1
  have hq' : -(d:ℝ)*p+(d:ℝ)= -p/2:=(potentialExponent_identities hd).2
  rw [nearRadial_integral _ (by dsimp [h];positivity:0<4*h) (by rw [hq];positivity),
    nearRadial_integral _ (by dsimp [h];positivity:0<4*h) (by rw [hq];positivity),
    farRadial_integral _ (by dsimp [h];positivity:0<2*h) (by rw [hq'];linarith),hq,hq']
  have hh0:0< h:=hh
  have HH1 : ENNReal.ofReal ((4*h)^(p/2)/(p/2))=
      ENNReal.ofReal (4^(p/2)/(p/2))*ENNReal.ofReal (h^(p/2)) := by
    rw [Real.mul_rpow (by norm_num:0≤(4:ℝ)) hh0.le,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have HH2 : ENNReal.ofReal (h^p)*ENNReal.ofReal (-(2*h)^(-p/2)/(-p/2))=
      ENNReal.ofReal (2^(-p/2)/(p/2))*ENNReal.ofReal (h^(p/2)) := by
    rw [show -p/2= -(p/2) by ring,neg_div_neg_eq,Real.mul_rpow (by norm_num:0≤(2:ℝ)) hh0.le,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    have he : h^p*h^(-(p/2))=h^(p/2) := by
      rw [←Real.rpow_add hh0]
      congr 1
      ring
    rw [show h^p*(2^(-(p/2))*h^(-(p/2))/(p/2))=
      2^(-(p/2))/(p/2)*(h^p*h^(-(p/2))) by ring,he]
  rw [HH1]
  unfold D
  rw [show ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*ENNReal.ofReal (h^p)*
      ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal (-(2*h)^(-p/2)/(-p/2)))=
    ENNReal.ofReal ((potentialDiffConstant d B (L:ℝ) R)^p)*((d:ℝ≥0∞)*volume (ball (0:X d) 1))*
      (ENNReal.ofReal (h^p)*ENNReal.ofReal (-(2*h)^(-p/2)/(-p/2))) by ac_rfl,HH2]
  unfold potentialMomentConstant P
  change _≤_ *ENNReal.ofReal (h^(p/2))
  exact le_of_eq (by ring)

end
end R17

end

/-! ## R17.MomentReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Holder with the constant function gives an exact weighted p-moment
bound for any finite measure. No normalization (including zero mass)
is assumed. -/
theorem finite_measure_moment_holder (ν:Measure Y) {f:Y→ℝ≥0∞}
    (hf:AEMeasurable f ν) {p:ℝ} (hp:1< p) :
    (∫⁻ y,f y ∂ν)^p≤ν univ^(p-1)*(∫⁻y,(f y)^p ∂ν) := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans hp
  have hq:0≤1-1/p :=sub_nonneg.mpr ((div_le_one hp0).2 hp.le)
  have H:=ENNReal.lintegral_mul_norm_pow_le (μ:=ν)
    (hf.pow_const p) (show AEMeasurable (fun _ : Y=>(1:ℝ≥0∞)) ν from aemeasurable_const)
    (p:=1/p) (q:=1-1/p) (by positivity) hq (by ring)
  simp only [ENNReal.one_rpow, mul_one,lintegral_const,one_mul] at H
  simp_rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  have H' := ENNReal.rpow_le_rpow H hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (1/p)*p=1 by field_simp,show (1-1/p)*p=p-1 by field_simp <;> ring,ENNReal.rpow_one,mul_comm] at H'
  exact H'

/-- Mixed kernel estimate by actual Holder and Tonelli. The bound
depends on the true total measure to power p, uniformly for every
measurable kernel with controlled sourcewise p moments. -/
theorem kernel_moment_receiver (μ:Measure Z) [SFinite μ] (ν:Measure Y) [IsFiniteMeasure ν]
    {F:Z×Y→ℝ≥0∞} (hF:Measurable F) {p:ℝ} (hp:1< p)
    (C:ℝ≥0∞) (hC:∀ᵐ y∂ν,(∫⁻ z,(F (z,y))^p ∂μ)≤ C) :
    (∫⁻ z,(∫⁻ y,F (z,y) ∂ν)^p ∂μ)≤ C*(ν univ)^p := by
  have H:∀z,(∫⁻ y,F (z,y) ∂ν)^p≤ν univ^(p-1)*(∫⁻ y,(F (z,y))^p ∂ν) :=
    fun z=>finite_measure_moment_holder ν (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable hp
  have hM:Measurable (fun z=>∫⁻ y,(F (z,y))^p ∂ν):=
    (hF.pow_const _).lintegral_prod_right'
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul _ hM,lintegral_lintegral_swap ((hF.pow_const p).aemeasurable)]
  have hbound := (lintegral_mono_ae hC).trans_eq (lintegral_const C)
  refine (mul_le_mul_right hbound _).trans_eq ?_
  have hMass : ν univ^(p-1)*ν univ=ν univ^p := by
    calc
      _ = ν univ^(p-1)*ν univ^(1:ℝ) := by rw [ENNReal.rpow_one]
      _ = ν univ^((p-1)+1) := (ENNReal.rpow_add_of_nonneg (p-1) 1 (by linarith) (by norm_num)).symm
      _ = _ := by rw [sub_add_cancel]
  calc
    _ = C*(ν univ^(p-1)*ν univ):=by ac_rfl
    _ = _ := by rw [hMass]

end
end R17

end

/-! ## R17.BandScaling -/

@[expose] public section

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Pointwise
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Physical dilation of the actual input; no abstract scale-invariance
hypothesis. -/
def dilateInput (s:ℝ) (g:X d→ℝ) (x:X d):ℝ:=g (s • x)

theorem unitAvg_dilate (s:ℝ) (g:X d→ℝ) (c:X d) (r:ℝ) :
    unitAvg (dilateInput s g) c r=unitAvg g (s • c) (s*r) := by
  unfold unitAvg dilateInput R136.ballAvg
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change g (s • (c+r • x))=g (s • c+(s*r) • x)
  rw [smul_add,smul_smul]

/-- Exact dilation of the genuine continuum-centre radius-band operator. -/
theorem signedBand_dilate (s:ℝ) (g:X d→ℝ) (J:Set ℝ) (α:ℝ) (x:X d) :
    signedBand J α (dilateInput s g) x=
      signedBand ((fun r=>s*r) '' J) α g (s • x) := by
  unfold signedBand
  congr 1
  ext a
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨(s*p.1,p.2),⟨⟨p.1,hp.1,rfl⟩,hp.2⟩,?_⟩
    unfold bandValue
    rw [unitAvg_dilate,smul_sub,smul_smul]
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨r,hr,hpr⟩:=hp.1
    refine ⟨(r,p.2),⟨hr,hp.2⟩,?_⟩
    unfold bandValue
    rw [unitAvg_dilate,smul_sub,smul_smul]
    change s*r=p.1 at hpr
    change unitAvg g (s • x-(s*r) • p.2) (s*r)=_
    rw [hpr]

/-- True directional derivative of the dilated input at every original
differentiability point. -/
theorem fderiv_dilate_at {g:X d→ℝ} (s:ℝ) (x:X d)
    (hg:DifferentiableAt ℝ g (s • x)) :
    fderiv ℝ (dilateInput s g) x=s • fderiv ℝ g (s • x) := by
  have H:=hg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  have hEq : (fderiv ℝ g (s • x)).comp (s • ContinuousLinearMap.id ℝ (X d)) =
      s • fderiv ℝ g (s • x) := by
    ext v
    simp
  exact H.fderiv.trans hEq

theorem unit_band_differentiable_dilation {g:X d→ℝ} {s:ℝ} (hs:s≠0)
    (x:X d) :
    DifferentiableAt ℝ (dilateInput s g) x↔DifferentiableAt ℝ g (s • x) := by
  constructor
  · intro hd
    have he:s⁻¹ • s • x=x:=by simp [smul_smul,hs]
    have H':DifferentiableAt ℝ (fun y=>dilateInput s g (s⁻¹ • y)) (s • x):=by
      rw [←he] at hd
      exact hd.comp (s • x) ((hasFDerivAt_id (s • x)).const_smul s⁻¹).differentiableAt
    have hh:(fun y=>dilateInput s g (s⁻¹ • y))=g:=by funext y;simp [dilateInput,smul_smul,hs]
    rw [hh] at H'
    exact H'
  · intro hg
    exact hg.comp x ((hasFDerivAt_id x).const_smul s).differentiableAt

theorem fderiv_dilate {g:X d→ℝ} {s:ℝ} (hs:s≠0) (x:X d):
    fderiv ℝ (dilateInput s g) x=s • fderiv ℝ g (s • x) := by
  by_cases h:DifferentiableAt ℝ g (s • x)
  · exact fderiv_dilate_at s x h
  · rw [fderiv_zero_of_not_differentiableAt h,
        fderiv_zero_of_not_differentiableAt (mt (unit_band_differentiable_dilation hs x).mp h),smul_zero]

/-- Exact Haar Jacobian for real signed directional densities. -/
theorem integral_dilateDensity (f:X d→ℝ) {s:ℝ} (hs:0< s):
    (∫ x,s*f (s • x) ∂volume)=(s*(s^d)⁻¹)*(∫x,f x ∂volume) := by
  rw [integral_const_mul]
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (X d)) f s (hR:=hs.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at H
  rw [H]
  ring

theorem abs_integral_dilateDensity (f:X d→ℝ) {s:ℝ} (hs:0< s):
    (∫ x,|s*f (s • x)| ∂volume)=(s*(s^d)⁻¹)*(∫x,|f x| ∂volume) := by
  simp_rw [abs_mul,abs_of_pos hs]
  exact integral_dilateDensity (fun x=>|f x|) hs

end
end R17

end

/-! ## R17.SweepPairing -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma integrable_bounded_kernel_product {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ:Measure A} {ν:Measure B} [SFinite μ] [SFinite ν]
    {f:A→ℝ} {g:B→ℝ} {K:A×B→ℝ} {C:ℝ}
    (hf:Integrable f μ) (hg:Integrable g ν) (hfm:Measurable f) (hgm:Measurable g)
    (hK:Measurable K) (hC:0≤ C) (hKb:∀ p,‖K p‖≤ C):
    Integrable (fun p:A×B=>f p.1*g p.2*K p) (μ.prod ν) := by
  have hI : Integrable (fun p:A×B=>‖f p.1‖*‖g p.2‖*C) (μ.prod ν) :=
    (hf.norm.mul_prod hg.norm).mul_const C
  apply hI.mono'
  · exact (((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).mul hK).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

variable {d:ℕ}

/-- Actual Fubini identity for one averaged spatial-directional term.
It permits arbitrary bounded measurable averaging density, and actual
integrable measurable test densities. -/
theorem centerKernel_pair_swap {f H κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hfm:Measurable f)
    (hH:Integrable H volume) (hHm:Measurable H)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B)
    (u:ℝ) (c:X d):
    (∫ y,H y*centerKernel f κ u (y+c) ∂volume) =
      ∫ z,f z*(∫ y,H y*κ (y+c+u • z) ∂volume) ∂volume := by
  have hK : Measurable (fun p:X d×X d=>κ (p.1+c+u • p.2)) :=
    hκ.comp (by fun_prop)
  have hi:=integrable_bounded_kernel_product hH hf hHm hfm hK hB
    (fun p=>hKb (p.1+c+u • p.2))
  unfold centerKernel
  have he1 : (fun y=>H y*(∫ z,f z*κ (y+c+u • z) ∂volume)) =
      (fun y=>∫ z,H y*f z*κ (y+c+u • z) ∂volume) := by
    funext y
    rw [←integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro z;ring
  have he2 : (fun z=>f z*(∫ y,H y*κ (y+c+u • z) ∂volume)) =
      (fun z=>∫ y,H y*f z*κ (y+c+u • z) ∂volume) := by
    funext z
    rw [←integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro y;ring
  rw [he1,he2]
  exact integral_integral_swap hi

/-- Literal full time/centre/spatial Fubini identity for the swept kernel.
The actual kernel is paired with H and the two integrations are exchanged
using an explicit integrable majorant. -/
theorem sweptKernel_pair_swap {f H κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hfm:Measurable f)
    (hH:Integrable H volume) (hHm:Measurable H)
    (hκ:Measurable κ) (hB:0≤ B) (hKb:∀y,‖κ y‖≤ B)
    (ε:ℝ) (v:X d) (t:ℝ):
    (∫ y,H y*sweptKernel f κ ε v y t ∂volume) =
      ∫ l in Ioc 0 t, ∫ z,f z*
        (∫ y,H y*κ (y+l • v+(ε*l) • z) ∂volume) ∂volume := by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let K:X d×ℝ→ℝ:=fun p=>centerKernel f κ (ε*p.2) (p.1+p.2 • v)
  let C:ℝ:=B*(∫ z,‖f z‖ ∂volume)
  have hK:Measurable K := (centerKernel_measurable_param hfm hκ).comp
    (show Measurable (fun p:X d×ℝ=>(ε*p.2,p.1+p.2 • v)) by fun_prop)
  have hC:0≤ C:=mul_nonneg hB (integral_nonneg fun _=>norm_nonneg _)
  have hKb' : ∀p,‖K p‖≤ C:=by
    intro p
    rw [Real.norm_eq_abs]
    exact centerKernel_abs_le hf hκ hB hKb _ _
  have h1:Integrable (fun (_:ℝ)=> (1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=volume) (ν:=μ)
    hH h1 hHm measurable_const hK hC hKb'
  have hi' : Integrable (fun p:X d×ℝ=>H p.1*K p) (volume.prod μ) := by
    simpa only [mul_one] using hi
  have he : (fun y=>H y*sweptKernel f κ ε v y t) =
      (fun y=>∫ l,H y*K (y,l) ∂μ) := by
    funext y
    exact (integral_const_mul _ _).symm
  rw [he,integral_integral_swap hi']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro l
  exact centerKernel_pair_swap hf hfm hH hHm hκ hB hKb (ε*l) (l • v)

end
end R17

end

/-! ## R17.PotentialRepresentation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

def affineScale (x:X d) (t:ℝ) (z:X d):X d:=x+t • (z-x)

lemma affineScale_inverse (x z:X d) {t:ℝ} (ht:t≠0):
    x+t⁻¹ • (affineScale x t z-x)=z:=by
  simp [affineScale,smul_smul,ht]

lemma affineScale_integral (f:X d→ℝ) (x:X d) {t:ℝ} (ht:0< t) :
    (∫ z,f (affineScale x t z) ∂volume)=(t^d)⁻¹*(∫ y,f y ∂volume) := by
  let J:=fun z:X d=>f (x+t • z)
  change (∫ z,J (z+ -x) ∂volume)=_
  rw [(measurePreserving_add_right (volume:Measure (X d)) (-x)).integral_comp
    (measurableEmbedding_addRight _) J]
  unfold J
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (X d)) (fun z=>f (x+z)) t (hR:=ht.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at H
  rw [H]
  have H':=(measurePreserving_add_right (volume:Measure (X d)) x).integral_comp
    (measurableEmbedding_addRight _) f
  simp_rw [add_comm x] 
  rw [H']

lemma affineScale_integrable_iff (f:X d→ℝ) (x:X d) {t:ℝ} (ht:t≠0) :
    Integrable (fun z=>f (affineScale x t z)) volume ↔ Integrable f volume := by
  let J:=fun z:X d=>f (x+t • z)
  change Integrable (J ∘ fun z:X d=>z+ -x) volume↔_
  rw [(measurePreserving_add_right (volume:Measure (X d)) (-x)).integrable_comp_emb
    (measurableEmbedding_addRight _) (g:=J)]
  unfold J
  rw [integrable_comp_smul_iff volume (fun z=>f (x+z)) ht]
  simp_rw [add_comm x]
  change Integrable (f ∘ fun z:X d=>z+x) volume↔_
  exact (measurePreserving_add_right (volume:Measure (X d)) x).integrable_comp_emb
    (measurableEmbedding_addRight _) (g:=f)

def segmentPair (g ψ:X d→ℝ) (x:X d) (t:ℝ) (z:X d):ℝ :=
    ψ z*fderiv ℝ g (affineScale x t z) (x-z)

def scaledPair (g ψ:X d→ℝ) (x:X d) (t:ℝ) (y:X d):ℝ :=
    t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))*fderiv ℝ g y (x-y)

lemma scaledPair_at_affine (g ψ:X d→ℝ) (x z:X d) {t:ℝ} (ht:0< t):
    scaledPair g ψ x t (affineScale x t z)=(t^d)⁻¹*segmentPair g ψ x t z := by
  unfold scaledPair segmentPair
  rw [affineScale_inverse x z ht.ne']
  have H: x-affineScale x t z=t • (x-z):=by
    unfold affineScale
    rw [sub_add_eq_sub_sub,sub_self,zero_sub,←smul_neg,neg_sub]
  rw [H,map_smul,smul_eq_mul]
  have hpow : t^(-(d:ℝ)-1)*t=(t^d)⁻¹ := by
    calc
      _=t^(-(d:ℝ)-1)*t^(1:ℝ):=by rw [Real.rpow_one]
      _=t^(-(d:ℝ)):=by rw [←Real.rpow_add ht]; congr 1; ring
      _=_:=by rw [Real.rpow_neg ht.le,Real.rpow_natCast]
  calc
    _=(t^(-(d:ℝ)-1)*t)*(ψ z*fderiv ℝ g (affineScale x t z) (x-z)):=by ring
    _=_:=by rw [hpow]

lemma scaledPair_integral (g ψ:X d→ℝ) (x:X d) {t:ℝ} (ht:0< t) :
    (∫ y,scaledPair g ψ x t y ∂volume)=∫ z,segmentPair g ψ x t z ∂volume := by
  have H:=affineScale_integral (scaledPair g ψ x t) x ht
  simp_rw [scaledPair_at_affine g ψ x _ ht] at H
  rw [integral_const_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht.ne')) H).symm

lemma scaledPair_integral_norm (g ψ:X d→ℝ) (x:X d) {t:ℝ} (ht:0< t) :
    (∫ y,‖scaledPair g ψ x t y‖ ∂volume)=∫ z,‖segmentPair g ψ x t z‖ ∂volume := by
  have H:=affineScale_integral (fun y=>‖scaledPair g ψ x t y‖) x ht
  simp_rw [scaledPair_at_affine g ψ x _ ht,norm_mul,
    Real.norm_of_nonneg (by positivity:0≤(t^d)⁻¹)] at H
  rw [integral_const_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht.ne')) H).symm

lemma segmentPair_integrable {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (x:X d):
    Integrable (fun p:ℝ×X d=>segmentPair g ψ x p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  obtain ⟨C,hC,hDb⟩:=contDiff_derivative_bounded hg hgc
  let b:=fun z:X d=>ψ z*‖x-z‖
  have hb:Integrable b volume:=(hψ.mul (continuous_const.sub continuous_id).norm).integrable_of_hasCompactSupport
      (hψc.mul_right (f':=fun z:X d=>‖x-z‖))
  have hi:Integrable (fun (_:ℝ)=>(1:ℝ)) (volume.restrict (Ioc 0 1)):=integrableOn_const measure_Ioc_lt_top.ne
  have hM:Measurable (fun p:ℝ×X d=>segmentPair g ψ x p.1 p.2) := by
    unfold segmentPair affineScale
    apply Continuous.measurable
    exact (hψ.comp continuous_snd).mul
      (((hg.continuous_fderiv (by norm_num)).comp
        (show Continuous (fun p:ℝ×X d=>x+p.1 • (p.2-x)) by fun_prop)).clm_apply
          (continuous_const.sub continuous_snd))
  apply (hi.mul_prod hb).norm.const_mul C |>.mono' hM.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  change ‖segmentPair g ψ x p.1 p.2‖≤ C*‖(1:ℝ)*b p.2‖
  unfold segmentPair b
  rw [one_mul,norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  have H:=((fderiv ℝ g (affineScale x p.1 p.2)).le_opNorm (x-p.2)).trans
    (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)

lemma scaledPair_integrable {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (x:X d):
    Integrable (fun p:ℝ×X d=>scaledPair g ψ x p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  have hG:=segmentPair_integrable hg hgc hψ hψc x
  have hM : Measurable (fun p:ℝ×X d=>scaledPair g ψ x p.1 p.2):=by
    unfold scaledPair
    exact ((measurable_fst.pow_const _).mul (hψ.measurable.comp
      (measurable_const.add (measurable_fst.inv.smul (measurable_snd.sub measurable_const))))).mul
      ((((hg.continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply
        (continuous_const.sub continuous_snd)).measurable)
  refine (integrable_prod_iff hM.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hG.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with t ht1 ht2
    apply (affineScale_integrable_iff (scaledPair g ψ x t) x ht2.1.ne').mp
    simp_rw [scaledPair_at_affine g ψ x _ ht2.1]
    exact ht1.const_mul _
  · apply hG.integral_norm_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (scaledPair_integral_norm g ψ x ht.1).symm

lemma segment_FTC {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (x z:X d):
    (∫ t in Ioc (0:ℝ) 1,fderiv ℝ g (affineScale x t z) (x-z) ∂volume)=g x-g z := by
  let H:ℝ→ℝ:=fun t=>g (affineScale x t z)
  let H':ℝ→ℝ:=fun t=>fderiv ℝ g (affineScale x t z) (z-x)
  have hd:∀t,HasDerivAt H (H' t) t := by
    intro t
    have h1:HasDerivAt (fun v:ℝ=>affineScale x v z) (z-x) t := by
      unfold affineScale
      simpa using (((hasDerivAt_id t).smul_const (z-x)).const_add x)
    exact (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ h1
  have hcont:Continuous H':=( (hg.continuous_fderiv (by norm_num)).comp
    (show Continuous (fun t:ℝ=>affineScale x t z) by unfold affineScale;fun_prop)).clm_apply continuous_const
  have hf:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hf
  have hval : H 1-H 0=g z-g x:=by simp [H,affineScale]
  rw [hval] at hf
  have he : (fun t:ℝ=>fderiv ℝ g (affineScale x t z) (x-z))=fun t=> -H' t := by
    funext t
    unfold H'
    rw [←map_neg,neg_sub]
  rw [he,integral_neg,hf]
  ring

/-- Source §5.3 genuine fixed-bump representation. Its Fubini swap is
justified by integrable transformed products (Haar affine change for
each t>0) rather than by the singular formula itself. -/
theorem potential_representation {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ)
    (hnorm:∫ z,ψ z ∂volume=1) (x:X d):
    g x-(∫ z,ψ z*g z ∂volume)=
      ∫ y,fderiv ℝ g y (potentialKernel ψ x y) ∂volume := by
  have hG:=segmentPair_integrable hg hgc hψ hψc x
  have hH:=scaledPair_integrable hg hgc hψ hψc x
  have hψi:Integrable ψ volume:=hψ.integrable_of_hasCompactSupport hψc
  have hψgi:Integrable (fun z=>ψ z*g z) volume:=(hψ.mul hg.continuous).integrable_of_hasCompactSupport (hψc.mul_right (f':=g))
  have H1:
      (∫ z,ψ z*(g x-g z) ∂volume)=g x-∫ z,ψ z*g z ∂volume:=by
    simp_rw [mul_sub]
    rw [integral_sub (hψi.mul_const _) hψgi,integral_mul_const,hnorm,one_mul]
  have H2:(∫ t in Ioc (0:ℝ) 1,∫ z,segmentPair g ψ x t z ∂volume ∂volume)=
      g x-∫ z,ψ z*g z ∂volume := by
    rw [integral_integral_swap hG,←H1]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    change (∫t in Ioc (0:ℝ) 1,ψ z*fderiv ℝ g (affineScale x t z) (x-z) ∂volume)=ψ z*(g x-g z)
    rw [integral_const_mul,segment_FTC hg x z]
  have H3:(∫ t in Ioc (0:ℝ) 1,∫ y,scaledPair g ψ x t y ∂volume ∂volume)=
      ∫ t in Ioc (0:ℝ) 1,∫ z,segmentPair g ψ x t z ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact scaledPair_integral g ψ x ht.1
  rw [←H2,←H3,integral_integral_swap hH]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (∫t in Ioc (0:ℝ) 1,t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))*fderiv ℝ g y (x-y) ∂volume)=fderiv ℝ g y (potentialIntegral ψ x y • (x-y))
  unfold potentialIntegral
  rw [integral_mul_const,map_smul,smul_eq_mul]

end
end R17

end

/-! ## R17.WeightedPotential -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
variable (ν:Measure Y) (μ:Measure Z) [SFinite μ] [SFinite ν]

lemma densityAbs_finite {β:Y→ℝ} (hβ:Integrable β ν) :
    (∫⁻ y,ENNReal.ofReal |β y| ∂ν)<⊤ := by
  simpa only [←Real.norm_eq_abs,ofReal_norm] using
    (hasFiniteIntegral_iff_enorm.1 hβ.hasFiniteIntegral)

lemma densityAbs_mass {β:Y→ℝ} (hβ:Integrable β ν) :
    (ν.withDensity (fun y=>ENNReal.ofReal |β y|)) univ=ENNReal.ofReal (∫ y,|β y| ∂ν) := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hβ.abs (Eventually.of_forall fun _=>abs_nonneg _)]

lemma densityAbs_ae_support {β:Y→ℝ} {S:Set Y} (hS:MeasurableSet S)
    (hs:Function.support β⊆S) :
    ∀ᵐ y ∂(ν.withDensity (fun y=>ENNReal.ofReal |β y|)),y∈S := by
  rw [ae_iff]
  change ν.withDensity (fun y=>ENNReal.ofReal |β y|) Sᶜ=0
  rw [withDensity_apply _ hS.compl]
  calc
    _ = ∫⁻_y:Y in Sᶜ,(0:ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS.compl] with y hy
      have hz:β y=0:=by by_contra hne;exact hy (hs hne)
      simp [hz]
    _ = 0 := lintegral_zero

/-- Literal signed density kernel pairing. The finite positive variation
measure is constructed from the actual density, and the quantitative
moment receiver is proved by true Holder–Tonelli. -/
theorem signed_density_moment {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {p:ℝ} (hp:1< p) {C:ℝ≥0∞}
    (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal (|K (z,y)|^p) ∂μ)≤ C) :
    (∫⁻ z,ENNReal.ofReal (|∫ y,K (z,y)*β y ∂ν|^p) ∂μ)≤
      C*(ENNReal.ofReal (∫ y,|β y| ∂ν))^p := by
  let η:=ν.withDensity (fun y=>ENNReal.ofReal |β y|)
  letI : IsFiniteMeasure η:=isFiniteMeasure_withDensity (densityAbs_finite ν hβ).ne
  let F:Z×Y→ℝ≥0∞:=fun q=>ENNReal.ofReal |K q|
  have hF:Measurable F:=hK.abs.ennreal_ofReal
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans hp
  have hC':∀ᵐ y∂η,(∫⁻ z,(F (z,y))^p ∂μ)≤ C:=by
    filter_upwards [densityAbs_ae_support ν hS hs] with y hy
    simpa only [F,←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] using hC y hy
  have H:=kernel_moment_receiver μ η hF hp C hC'
  rw [densityAbs_mass ν hβ] at H
  refine (lintegral_mono (fun z=>?_)).trans H
  rw [←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  apply ENNReal.rpow_le_rpow _ hp0.le
  have Ha:=enorm_integral_le_lintegral_enorm (fun y=>K (z,y)*β y) (μ:=ν)
  simp only [←Real.norm_eq_abs,ofReal_norm] at ⊢
  refine Ha.trans_eq ?_
  unfold η F
  have hKz:Measurable (fun y:Y=>ENNReal.ofReal |K (z,y)|):=(hK.comp (measurable_const.prodMk measurable_id)).abs.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul ν hm.abs.ennreal_ofReal hKz]
  apply lintegral_congr
  intro y
  rw [←ofReal_norm,Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _),mul_comm]
  rfl

/-- Real zero-mass subtraction inside an actual kernel pairing. The
integrability is verified independently before using cancellation. -/
theorem signed_density_moment_cancel {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    (h0:∫ y,β y ∂ν=0) {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {p:ℝ} (hp:1< p) {C:ℝ≥0∞} (z₀:Y)
    (hI:∀ᵐ z∂μ,Integrable (fun y=>K (z,y)*β y) ν)
    (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal (|K (z,y)-K (z,z₀)|^p) ∂μ)≤ C) :
    (∫⁻ z,ENNReal.ofReal (|∫ y,K (z,y)*β y ∂ν|^p) ∂μ)≤
      C*(ENNReal.ofReal (∫ y,|β y| ∂ν))^p := by
  let T:Z×Y→ℝ:=fun q=>K q-K (q.1,z₀)
  have hT:Measurable T:=hK.sub (hK.comp (measurable_fst.prodMk measurable_const))
  have H:=signed_density_moment ν μ hT hm hβ hS hs hp hC
  refine (le_of_eq (lintegral_congr_ae ?_)).trans H
  filter_upwards [hI] with z hz
  have he:(∫ y,T (z,y)*β y ∂ν)=∫ y,K (z,y)*β y ∂ν:=by
    unfold T
    simp_rw [sub_mul]
    rw [integral_sub hz (hβ.const_mul _),integral_const_mul,h0,mul_zero,sub_zero]
  rw [he]

end
end R17

end

/-! ## R17.DensityL1Receiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
variable (ν:Measure Y) (μ:Measure Z) [SFinite μ] [SFinite ν]

/-- The literal p=1 Tonelli receiver for actual signed densities. Unlike
the p>1 moment receiver, this incurs no power or interpolation loss. -/
theorem signed_density_L1 {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {C:ℝ≥0∞} (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal |K (z,y)| ∂μ)≤ C):
    (∫⁻ z,ENNReal.ofReal |∫ y,K (z,y)*β y ∂ν| ∂μ)≤
      C*ENNReal.ofReal (∫ y,|β y| ∂ν) := by
  let η:=ν.withDensity (fun y=>ENNReal.ofReal |β y|)
  letI:IsFiniteMeasure η:=isFiniteMeasure_withDensity (densityAbs_finite ν hβ).ne
  let F:Z×Y→ℝ≥0∞:=fun q=>ENNReal.ofReal |K q|
  have hF:Measurable F:=hK.abs.ennreal_ofReal
  have H:∀z,ENNReal.ofReal |∫y,K (z,y)*β y ∂ν|≤∫⁻ y,F (z,y) ∂η:=by
    intro z
    have Ha:=enorm_integral_le_lintegral_enorm (fun y=>K (z,y)*β y) (μ:=ν)
    simp only [←Real.norm_eq_abs,ofReal_norm] at ⊢
    refine Ha.trans_eq ?_
    unfold η F
    have hKz:Measurable (fun y:Y=>ENNReal.ofReal |K (z,y)|):=(hK.comp (measurable_const.prodMk measurable_id)).abs.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul ν hm.abs.ennreal_ofReal hKz]
    apply lintegral_congr
    intro y
    rw [←ofReal_norm,Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _),mul_comm]
    rfl
  refine (lintegral_mono H).trans ?_
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have Hb:∀ᵐ y∂η,(∫⁻ z,F (z,y) ∂μ)≤ C:=by
    filter_upwards [densityAbs_ae_support ν hS hs] with y hy
    exact hC y hy
  refine (lintegral_mono_ae Hb).trans_eq ?_
  rw [lintegral_const,densityAbs_mass ν hβ]

/-- Genuine zero-integral density cancellation before the p=1 Tonelli
receiver. The section integrability is explicit, not assumed as a
replacement for the conclusion. -/
theorem signed_density_L1_cancel {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    (h0:∫ y,β y ∂ν=0) {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {C:ℝ≥0∞} (z₀:Y)
    (hI:∀ᵐ z∂μ,Integrable (fun y=>K (z,y)*β y) ν)
    (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal |K (z,y)-K (z,z₀)| ∂μ)≤ C):
    (∫⁻ z,ENNReal.ofReal |∫ y,K (z,y)*β y ∂ν| ∂μ)≤
      C*ENNReal.ofReal (∫ y,|β y| ∂ν) := by
  let T:Z×Y→ℝ:=fun q=>K q-K (q.1,z₀)
  have hT:Measurable T:=hK.sub (hK.comp (measurable_fst.prodMk measurable_const))
  have H:=signed_density_L1 ν μ hT hm hβ hS hs hC
  refine (le_of_eq (lintegral_congr_ae ?_)).trans H
  filter_upwards [hI] with z hz
  have he:(∫ y,T (z,y)*β y ∂ν)=∫ y,K (z,y)*β y ∂ν:=by
    unfold T
    simp_rw [sub_mul]
    rw [integral_sub hz (hβ.const_mul _),integral_const_mul,h0,mul_zero,sub_zero]
  rw [he]

end
end R17

end

/-! ## R17.ConeDirections -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

variable {d:ℕ} (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)

def coeff0 (v:X d):ℝ := (@inner ℝ _ _ (e i0) (v))-1/2
def coeffPlus (v:X d) (i:Fin d):ℝ :=
  1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) (v))/2
def coeffMinus (v:X d) (i:Fin d):ℝ :=
  1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) (v))/2

lemma orthonormal_sum_erase {d:ℕ} (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (v:X d) :
    (@inner ℝ _ _ (e i0) (v)) • e i0 + (∑ i ∈ univ.erase i0,(@inner ℝ _ _ (e i) (v)) • e i) = v := by
  rw [add_comm,sum_erase_add _ _ (mem_univ i0),e.sum_repr']

/-- Actual Euclidean cone decomposition from paper §3 (all finite d≥2).
No sign hypothesis is needed for the algebraic reconstruction. -/
theorem direction_decomposition (hd:2≤ d) (v:X d) :
    coeff0 e i0 v • e i0+
      ∑ i ∈ univ.erase i0,
        (coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)) = v := by
  have hd1 : (d:ℝ)-1≠0 := by
    have h : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
    linarith
  have hterm (i:Fin d) :
      coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)=
      (1/(2*((d:ℝ)-1))) • e i0+(@inner ℝ _ _ (e i) (v)) • e i := by
    let A:ℝ:=coeffPlus e v i
    let B:ℝ:=coeffMinus e v i
    have ha : A+B=1/(2*((d:ℝ)-1)) := by
      change (1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2)+
        (1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2)=_
      field_simp [hd1] <;> ring
    have hb : A-B=(@inner ℝ _ _ (e i) v) := by
      change (1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2)-
        (1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2)=_
      ring
    change A • (e i0+e i)+B • (e i0-e i)=_
    rw [←ha,←hb,add_smul,sub_smul,smul_add,smul_sub]
    abel
  simp_rw [hterm]
  rw [sum_add_distrib,sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have hc : ((univ.erase i0).card:ℝ) = (d:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ,Fintype.card_fin,Nat.cast_sub]
    · norm_num
    · omega
  rw [hc]
  have hhalf : ((d:ℝ)-1)*(1/(2*((d:ℝ)-1)))=1/2 := by field_simp <;> ring
  rw [hhalf,←add_assoc,←add_smul]
  simp only [coeff0,sub_add_cancel]
  exact orthonormal_sum_erase e i0 v

/-- Nonnegative coefficients in the prescribed small cone, including the
constant in the actual source (‖v−n‖ ≤3/(32d)). -/
theorem direction_coefficients_nonneg (hd:2≤ d) {v:X d}
    (hclose:‖v-e i0‖≤3/(32*(d:ℝ))) :
    0≤ coeff0 e i0 v ∧ ∀ i≠i0,0≤ coeffPlus e v i ∧ 0≤ coeffMinus e v i := by
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdp : 0<(d:ℝ):=by linarith
  have hdm : 0<(d:ℝ)-1:=by linarith
  have H (i:Fin d) : |(@inner ℝ _ _ (e i) (v-e i0))|≤3/(32*(d:ℝ)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.norm_eq_one i,one_mul]
    exact hclose
  have hn : (@inner ℝ _ _ (e i0) (e i0))=1 := by rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one];norm_num
  have h0:=H i0
  rw [inner_sub_right,hn] at h0
  have hnum : 3/(32*(d:ℝ))≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<32*(d:ℝ))).mpr
    linarith
  constructor
  · change 0≤(@inner ℝ _ _ (e i0) v)-1/2
    linarith only [(abs_le.mp h0).1,hnum]
  intro i hi
  have hzi : (@inner ℝ _ _ (e i) (e i0))=0 := e.orthonormal.inner_eq_zero hi
  have h1:=H i
  rw [inner_sub_right,hzi,sub_zero] at h1
  have hc : 3/(32*(d:ℝ)) /2≤1/(4*((d:ℝ)-1)) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  constructor
  · change 0≤1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2
    linarith only [(abs_le.mp h1).1,hc]
  · change 0≤1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2
    linarith only [(abs_le.mp h1).2,hc]

end
end R17

end

/-! ## R17.CenterBump -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

/-- Actual radial tent perturbation density. Its normalization is proved
below; no smoothness or probability is postulated. It is sufficient for
the L¹ translation method because it is compactly supported Lipschitz. -/
def rawBump (ρ:ℝ) (z:X d):ℝ:=max 0 (ρ-‖z‖)

def normalizedBump (ρ:ℝ) (z:X d):ℝ :=
  (∫ w:X d,rawBump ρ w ∂volume)⁻¹*rawBump ρ z

lemma rawBump_lipschitz (ρ:ℝ) :
    LipschitzWith 1 (rawBump (d:=d) ρ) := by
  have h : LipschitzWith 1 (fun z:X d=>ρ-‖z‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show ρ-‖x‖-(ρ-‖y‖)=-(‖x‖-‖y‖) by ring,abs_neg]
    simpa [NNReal.coe_one,one_mul,dist_eq_norm] using abs_norm_sub_norm_le x y
  exact h.const_max 0

lemma rawBump_support {ρ:ℝ} :
    Function.support (rawBump (d:=d) ρ)=ball (0:X d) ρ := by
  ext x
  rw [Function.mem_support,mem_ball,dist_zero_right]
  constructor
  · intro h
    by_contra! hp
    exact h (max_eq_left (by linarith))
  · intro h
    exact ne_of_gt ((sub_pos.mpr h).trans_le (le_max_right _ _))

lemma rawBump_compact (ρ:ℝ) : HasCompactSupport (rawBump (d:=d) ρ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) ρ)
  rw [rawBump_support]
  exact ball_subset_closedBall

lemma rawBump_integrable (ρ:ℝ):
    Integrable (rawBump (d:=d) ρ) volume :=
  (rawBump_lipschitz ρ).continuous.integrable_of_hasCompactSupport (rawBump_compact ρ)

lemma rawBump_integral_pos {ρ:ℝ} (hρ:0<ρ):
    0<(∫ z,rawBump (d:=d) ρ z ∂volume) := by
  have hnon : 0≤ rawBump (d:=d) ρ:=fun z=>le_max_left _ _
  rw [integral_pos_iff_support_of_nonneg hnon (rawBump_integrable ρ),rawBump_support]
  exact measure_ball_pos volume 0 hρ

theorem normalizedBump_properties {ρ:ℝ} (hρ:0<ρ) :
    (∀z:X d,0≤ normalizedBump ρ z) ∧
    Integrable (normalizedBump (d:=d) ρ) volume ∧
    (∫ z,normalizedBump (d:=d) ρ z ∂volume)=1 ∧
    HasCompactSupport (normalizedBump (d:=d) ρ) ∧
    (Function.support (normalizedBump (d:=d) ρ)⊆ball 0 ρ) ∧
    ∃K:ℝ≥0,LipschitzWith K (normalizedBump (d:=d) ρ) := by
  let c:ℝ:=(∫ z,rawBump (d:=d) ρ z ∂volume)⁻¹
  have hc:0< c:=inv_pos.mpr (rawBump_integral_pos hρ)
  have hEq : normalizedBump (d:=d) ρ=(fun z=>c*rawBump ρ z):=rfl
  rw [hEq]
  refine ⟨fun z=>mul_nonneg hc.le (le_max_left _ _),
    (rawBump_integrable ρ).const_mul c,?_,?_,?_,?_⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ (rawBump_integral_pos (d:=d) hρ).ne'
  · exact (rawBump_compact ρ).mul_left
  · rw [←rawBump_support]
    intro z hz
    simp only [Function.mem_support,mul_ne_zero_iff] at hz
    exact hz.2
  · refine ⟨⟨c,hc.le⟩,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hc]
    have H:|rawBump ρ x-rawBump ρ y|≤ dist x y:=by
      simpa [Real.dist_eq] using (rawBump_lipschitz ρ).dist_le_mul x y
    exact mul_le_mul_of_nonneg_left H hc.le

end
end R17

end

/-! ## R17.CenterBumpLaw -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

def bumpLaw (d:ℕ) (ρ:ℝ):Measure (X d) :=
  volume.withDensity (fun z=>ENNReal.ofReal (normalizedBump ρ z))

theorem bumpLaw_probability {ρ:ℝ} (hρ:0<ρ) :
    IsProbabilityMeasure (bumpLaw d ρ) := by
  have hp:=normalizedBump_properties (d:=d) hρ
  constructor
  rw [bumpLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hp.2.1 (Eventually.of_forall hp.1),hp.2.2.1]
  norm_num

theorem bumpLaw_ae_ball {ρ:ℝ} (hρ:0<ρ):
    ∀ᵐ z ∂bumpLaw d ρ,z∈ball (0:X d) ρ := by
  have hp:=normalizedBump_properties (d:=d) hρ
  rw [ae_iff]
  change bumpLaw d ρ (ball (0:X d) ρ)ᶜ=0
  rw [bumpLaw,withDensity_apply _ measurableSet_ball.compl]
  obtain ⟨K,hLip⟩:=hp.2.2.2.2.2
  apply (lintegral_eq_zero_iff hLip.continuous.measurable.ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have h0 : normalizedBump ρ z=0 := by
    by_contra H
    exact hz (hp.2.2.2.2.1 H)
  simp [h0]

/-- Probability-law integration is the actual ordinary normalized
Lebesgue-density pairing, including on nonsmooth values. -/
theorem bumpLaw_integral {ρ:ℝ} (hρ:0<ρ) (F:X d→ℝ):
    (∫ z,F z ∂bumpLaw d ρ)=∫ z,normalizedBump ρ z*F z ∂volume := by
  have hp:=normalizedBump_properties (d:=d) hρ
  obtain ⟨K,hLip⟩:=hp.2.2.2.2.2
  let f:X d→ℝ≥0:=fun z=>(normalizedBump ρ z).toNNReal
  have hm : Measurable f:=hLip.continuous.measurable.real_toNNReal
  have he : (fun z:X d=>ENNReal.ofReal (normalizedBump ρ z))=(fun z=>(f z:ℝ≥0∞)):=rfl
  rw [bumpLaw,he,integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change ((f z:ℝ) * F z)=_
  simp [f,Real.coe_toNNReal, hp.1 z]

variable [Nonempty (Fin d)]

/-- Concrete centre smoothing: the actual compact radial probability density
is available within the positive aperture; the entire averaged moving
centre derivative is controlled by the actual band difference. -/
theorem band_move_bump {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε ρ:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w:X d} (hb:‖b‖≤α) (hρ:0<ρ) (hρα:ρ≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r):
    (∫ z,normalizedBump ρ z*
      intervalIntegral (fun l:ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume ∂volume) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  let ν:=bumpLaw d ρ
  letI:IsProbabilityMeasure ν:=bumpLaw_probability hρ
  have hz : ∀ᵐ z ∂ν,‖z‖≤α:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) hρ] with z hz
    have h:‖z‖<ρ:=by simpa using hz
    exact h.le.trans hρα
  have H:=band_move_probability hg hS hJ hr hrJ ht he hle (w:=w) hb hm ν hz
  unfold ν at H
  rw [bumpLaw_integral hρ] at H
  exact H

end
end R17

end

/-! ## R17.ScaledBumpCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Literal physically dilated compact density, evaluated at the
difference of the actual source/target coordinates. -/
def dilatedKernel (ψ:X d→ℝ) (s:ℝ) (x y:X d):ℝ:=
  (s^d)⁻¹*ψ (s⁻¹ • (x-y))

lemma dilatedKernel_measurable {ψ:X d→ℝ} (hψ:Measurable ψ) (s:ℝ):
    Measurable (fun q:X d×X d=>dilatedKernel ψ s q.1 q.2):=by
  unfold dilatedKernel
  have hm : Measurable (fun q : X d × X d => s⁻¹ • (q.1-q.2)) := by fun_prop
  exact measurable_const.mul (hψ.comp hm)

lemma scaled_translate_integral (F:X d→ℝ) {s:ℝ} (hs:0< s) (y:X d):
    (∫x,(s^d)⁻¹*F (s⁻¹ • (x-y)) ∂volume)=∫x,F x ∂volume:=by
  rw [integral_const_mul]
  let J:=fun x:X d=>F (s⁻¹ • x)
  change (s^d)⁻¹*(∫x,J (x+ -y) ∂volume)=_
  rw [(measurePreserving_add_right (volume:Measure (X d)) (-y)).integral_comp
    (measurableEmbedding_addRight _) J]
  unfold J
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (X d)) F s⁻¹ (hR:=inv_nonneg.mpr hs.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv] at H
  rw [H,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

lemma scaled_translate_integrable (F:X d→ℝ) (hF:Integrable F volume) {s:ℝ} (hs:0< s) (y:X d):
    Integrable (fun x=>(s^d)⁻¹*F (s⁻¹ • (x-y))) volume:=by
  apply Integrable.const_mul _ _
  let J:=fun x:X d=>F (s⁻¹ • x)
  change Integrable (J ∘ fun x:X d=>x+ -y) volume
  apply (measurePreserving_add_right (volume:Measure (X d)) (-y)).integrable_comp_emb
    (measurableEmbedding_addRight _) |>.mpr
  unfold J
  exact (integrable_comp_smul_iff volume F (inv_ne_zero hs.ne')).mpr hF

lemma dilatedKernel_column_integrable {ψ:X d→ℝ} (hψ:Integrable ψ volume) {s:ℝ} (hs:0< s) (y:X d):
    Integrable (fun x=>dilatedKernel ψ s x y) volume:=scaled_translate_integrable ψ hψ hs y

lemma dilatedKernel_L1_mass {ψ:X d→ℝ} (hψ:Integrable ψ volume) {s:ℝ} (hs:0< s) (y:X d):
    (∫⁻x,ENNReal.ofReal |dilatedKernel ψ s x y| ∂volume)=ENNReal.ofReal (∫x,|ψ x| ∂volume):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (dilatedKernel_column_integrable hψ hs y).abs
    (Eventually.of_forall (fun _=>abs_nonneg _))]
  congr 1
  simp only [dilatedKernel,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  exact scaled_translate_integral (fun x=>|ψ x|) hs y

/-- Actual scale-normalized L1 translation modulus. Scaling cancels
precisely the full volume Jacobian, so the constant depends only on
the unit bump, not on any physical scale or packet index. -/
theorem dilatedKernel_L1_difference {ψ:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    {s:ℝ} (hs:0< s) (y z:X d):
    (∫⁻x,ENNReal.ofReal |dilatedKernel ψ s x y-dilatedKernel ψ s x z| ∂volume)≤
      ENNReal.ofReal (translationConstant ψ K R*min 1 (‖y-z‖/s)):=by
  have hI:Integrable ψ volume:=hψ.continuous.integrable_of_hasCompactSupport hS
  have hDiff : Integrable (fun x=>|dilatedKernel ψ s x y-dilatedKernel ψ s x z|) volume:=
    ((dilatedKernel_column_integrable hI hs y).sub (dilatedKernel_column_integrable hI hs z)).abs
  rw [←ofReal_integral_eq_lintegral_ofReal hDiff (Eventually.of_forall (fun _=>abs_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  let u:=s⁻¹ • (z-y)
  have he:∀x:X d,|dilatedKernel ψ s x y-dilatedKernel ψ s x z|=
      (s^d)⁻¹*|ψ (s⁻¹ • (x-z)+u)-ψ (s⁻¹ • (x-z))|:=by
    intro x
    unfold dilatedKernel
    rw [←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hs _))]
    have H:s⁻¹ • (x-y)=s⁻¹ • (x-z)+u:=by
      unfold u
      rw [←smul_add]
      congr 1
      abel
    rw [H]
  simp_rw [he]
  rw [scaled_translate_integral (fun x=>|ψ (x+u)-ψ x|) hs z]
  have H:=compact_lip_L1_translation_explicit hψ hS R hR u
  have hu:‖u‖=‖y-z‖/s:=by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),norm_sub_rev,div_eq_inv_mul]
  rwa [hu] at H

lemma dilatedKernel_row_density_integrable {ψ β:X d→ℝ} (hψ:Continuous ψ)
    (hS:HasCompactSupport ψ) (hm:Measurable β) (hβ:Integrable β volume) (s:ℝ) (x:X d):
    Integrable (fun y=>dilatedKernel ψ s x y*β y) volume:=by
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hψ
  apply (hβ.norm.const_mul (|(s^d)⁻¹| *max B 0)).mono'
  · exact (show Measurable (fun y=>dilatedKernel ψ s x y*β y) from
      ((dilatedKernel_measurable hψ.measurable s).comp (measurable_const.prodMk measurable_id)).mul hm).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    simp only [dilatedKernel,norm_mul,Real.norm_eq_abs,abs_mul]
    calc
      _≤(|(s^d)⁻¹| *max B 0)*|β y|:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (abs_nonneg _)) (abs_nonneg _)
      _=_:=by simp [mul_comm]

/-- Genuine H_k cancellation for one actual zero-mass packet β.
The L1 gain is r/s, capped by one; the density, ambient integral
and physical support are all literal. -/
theorem dilatedKernel_cancelled_density_L1 {ψ β:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    (hm:Measurable β) (hβ:Integrable β volume) (h0:∫y,β y ∂volume=0)
    {s:ℝ} (hs:0< s) (z:X d) {r:ℝ} (hr:0≤ r)
    (hβS:Function.support β⊆closedBall z r):
    (∫⁻x,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*β y ∂volume| ∂volume)≤
      ENNReal.ofReal (translationConstant ψ K R*min 1 (r/s))*ENNReal.ofReal (∫y,|β y| ∂volume):=by
  refine signed_density_L1_cancel volume volume (dilatedKernel_measurable hψ.continuous.measurable s)
    hm hβ h0 measurableSet_closedBall hβS z
    (Eventually.of_forall (dilatedKernel_row_density_integrable hψ.continuous hS hm hβ s)) ?_
  intro y hy
  refine (dilatedKernel_L1_difference hψ hS R hR hs y z).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hC:0≤ translationConstant ψ K R:=
    (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (min_le_min_left _ (div_le_div_of_nonneg_right (show ‖y-z‖≤ r by simpa [mem_closedBall,dist_eq_norm] using hy) hs.le)) hC

end
end R17

end

/-! ## R17.ActualBumpGradient -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual convolution sample H_s from one fixed normalized unit bump.
We may choose the compactly supported Lipschitz tent as kernel; the
smooth input ensures H_s is differentiable. -/
def bumpAverage (s:ℝ) (g:X d→ℝ) (x:X d):ℝ:=
    ∫ z,g (x-s • z) ∂bumpLaw d 1

def bumpAverageDerivative (s:ℝ) (g:X d→ℝ) (x:X d):X d→L[ℝ]ℝ:=
    ∫z,fderiv ℝ g (x-s • z) ∂bumpLaw d 1

lemma bumpAverage_hasFDerivAt (s:ℝ) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (x:X d):
    HasFDerivAt (bumpAverage s g) (bumpAverageDerivative s g x) x:=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  let F:X d→X d→ℝ:=fun x z=>g (x-s • z)
  let F':X d→X d→(X d→L[ℝ]ℝ):=fun x z=>fderiv ℝ g (x-s • z)
  obtain ⟨B,hB,hbound⟩:=contDiff_derivative_bounded hg hgc
  obtain ⟨A,hA⟩:=hgc.exists_bound_of_continuous hg.continuous
  have hder:∀x z,HasFDerivAt (fun y=>F y z) (F' x z) x:=by
    intro x z
    have H:=(hg.differentiable (by norm_num) (x-s • z)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (s • z))
    simpa [F,F',Function.comp_def,ContinuousLinearMap.comp_id] using H
  change HasFDerivAt (fun x=>∫z,F x z ∂μ) (∫z,F' x z ∂μ) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F':=F') (s:=ball x 1) (bound:=fun _=>B) (ball_mem_nhds x one_pos)
  · exact Eventually.of_forall fun x=>(show Continuous (F x) by dsimp [F];exact hg.continuous.comp (by fun_prop)).aestronglyMeasurable
  · apply (integrable_const A : Integrable (fun _:X d=>A) μ).mono'
    · exact (show Continuous (F x) by dsimp [F];exact hg.continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun z=>hA (x-s • z))
  · exact (show Continuous (F' x) by
      dsimp [F'];exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun z x _=>hbound (x-s • z))
  · exact integrable_const B
  · exact Eventually.of_forall (fun z x _=>hder x z)

lemma bumpAverageDerivative_apply (s:ℝ) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (x v:X d):
    bumpAverageDerivative s g x v=∫z,fderiv ℝ g (x-s • z) v ∂bumpLaw d 1:=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  obtain ⟨B,hB,hBd⟩:=contDiff_derivative_bounded hg hgc
  have H:Integrable (fun z=>fderiv ℝ g (x-s • z)) μ:=by
    apply (integrable_const B : Integrable (fun _:X d=>B) μ).mono'
    · exact ((hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun z=>hBd (x-s • z))
  unfold bumpAverageDerivative
  rw [ContinuousLinearMap.integral_apply H]

/-- Exact reflected affine Haar substitution for the actual bump
average. The normalized physical density really is dilatedKernel. -/
theorem bumpAverage_density {s:ℝ} (hs:0< s) (g:X d→ℝ) (x:X d):
    bumpAverage s g x=∫y,dilatedKernel (normalizedBump 1) s x y*g y ∂volume:=by
  unfold bumpAverage
  rw [bumpLaw_integral (by norm_num : (0:ℝ)<1)]
  let F:=fun z:X d=>normalizedBump 1 (-z)*g (x+s • z)
  have H:=scaled_translate_integral F hs x
  have he:∀y:X d,(s^d)⁻¹*F (s⁻¹ • (y-x))=dilatedKernel (normalizedBump 1) s x y*g y:=by
    intro y
    unfold F dilatedKernel
    rw [←smul_neg,neg_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,show x+(y-x)=y by abel]
    ring
  simp_rw [he] at H
  rw [H,←integral_neg_eq_self (f:=F)]
  unfold F
  simp [sub_eq_add_neg,smul_neg]

/-- Literal derivative of H_s against the true directional gradient
density of the input, with no numerical or abstract derivative model. -/
theorem bumpAverage_gradient_density {s:ℝ} (hs:0< s) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (x v:X d):
    fderiv ℝ (bumpAverage s g) x v=
      ∫y,dilatedKernel (normalizedBump 1) s x y*fderiv ℝ g y v ∂volume:=by
  rw [(bumpAverage_hasFDerivAt s hg hgc x).fderiv,bumpAverageDerivative_apply s hg hgc]
  exact bumpAverage_density hs (fun y=>fderiv ℝ g y v) x

end
end R17

end

/-! ## R17.CompactBands -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Every literal average vanishes if its samples miss the support. -/
theorem unitAvg_eq_zero_of_far {g:X d→ℝ} {R r:ℝ} (c:X d)
    (hS:tsupport g⊆closedBall 0 R) (hr:0≤ r) (hc:R+r<‖c‖) :
    unitAvg g c r=0 := by
  unfold unitAvg R136.ballAvg
  have h : ∀ u∈ball (0:X d) 1,g (c+r • u)=0 := by
    intro u hu
    have hn:‖u‖<1:=by simpa using hu
    by_contra hnon
    have H:=hS (subset_tsupport g hnon)
    have H' : ‖c+r • u‖≤ R:=by simpa using H
    have htri : ‖c‖≤‖c+r • u‖+‖r • u‖:=by simpa using norm_sub_le (c+r • u) (r • u)
    rw [norm_smul,Real.norm_of_nonneg hr] at htri
    nlinarith [mul_le_mul_of_nonneg_left hn.le hr]
  rw [setIntegral_eq_zero_of_forall_eq_zero h,zero_div]

/-- True compact support of the continuum-centre, compact bounded-radius
signed ball band of a compactly supported input. -/
theorem signedBand_compactSupport {g:X d→ℝ} (hg:Continuous g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJn:J.Nonempty) {α Rmax:ℝ}
    (hα:0≤α) (hRmax:0≤ Rmax) (hsub:J⊆Icc 0 Rmax):
    HasCompactSupport (signedBand J α g) := by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let T:=R+(1+α)*Rmax
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) T)
  intro x hx
  by_contra! hnot
  have hxR : T<‖x‖:=by
    apply lt_of_not_ge
    intro H;exact hnot (by simpa using H)
  have hzero : ∀ p∈bandParam J α,bandValue g x p=0 := by
    intro p hp
    have hr := (hsub hp.1).1
    have hrmax := (hsub hp.1).2
    have hb : ‖p.2‖≤α:=by simpa using hp.2
    have htri : ‖x‖≤‖x-p.1 • p.2‖+‖p.1 • p.2‖ := by
      simpa using norm_add_le (x-p.1 • p.2) (p.1 • p.2)
    rw [norm_smul,Real.norm_of_nonneg hr] at htri
    have H: R+p.1<‖x-p.1 • p.2‖ := by
      dsimp [T] at hxR
      nlinarith [mul_le_mul_of_nonneg_left hb hr,
        mul_le_mul_of_nonneg_left hrmax hα]
    exact unitAvg_eq_zero_of_far _ hR hr H
  have he : (bandValue g x '' bandParam (d:=d) J α)={0} := by
    ext a
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact mem_singleton_iff.mpr (hzero p hp)
    · intro ha
      obtain ⟨p,hp⟩:=bandParam_nonempty (d:=d) hJn hα
      exact ⟨p,hp,(hzero p hp).trans (mem_singleton_iff.mp ha).symm⟩
  apply hx
  rw [signedBand,he,csSup_singleton]

/-- A single finite radius band really is locally and globally integrable
with integrable directional derivatives, before the uniform multiscale
variation estimate. -/
theorem actual_band_and_derivative_integrable {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) {α Rmax:ℝ}
    (hα:0≤α) (hRmax:0≤ Rmax) (hsub:J⊆Icc 0 Rmax) (w:X d):
    Integrable (signedBand J α g) volume ∧
      Integrable (fun x=>fderiv ℝ (signedBand J α g) x w) volume := by
  have hG:=signedBand_lipschitz hg hJ hJn hα
  have hGc:=signedBand_compactSupport hg.continuous hS hJn hα hRmax hsub
  refine ⟨hG.continuous.integrable_of_hasCompactSupport hGc,?_⟩
  exact integrable_of_compact_support_bounded
    (measurable_fderiv_apply_const ℝ (signedBand J α g) w).aestronglyMeasurable
    (hGc.fderiv_apply (𝕜:=ℝ) w)
    (mul_nonneg K.coe_nonneg (norm_nonneg _))
    (directional_derivative_norm_bound hG w)

end
end R17

end

/-! ## R17.PaddedMeshReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)]

def coordinateBox (d:ℕ) (R:ℝ):Set (X d):={x|∀i,|x i| ≤ R}

lemma coordinateBox_closed (d:ℕ) (R:ℝ):IsClosed (coordinateBox d R):=by
  change IsClosed {x:X d|∀i,|x i| ≤ R}
  rw [show {x:X d|∀i,|x i| ≤ R}=⋂i:Fin d,{x:X d | |x i| ≤ R} by ext x;simp]
  exact isClosed_iInter (fun i=>isClosed_le ((EuclideanSpace.proj i).continuous.abs) continuous_const)

lemma coordinateBox_bound_gradient {g:X d→ℝ} {R:ℝ} (hS:Function.support g⊆coordinateBox d R):
    Function.support (gradient g)⊆coordinateBox d R:=by
  intro x hx
  by_contra h
  have hv:g =ᶠ[𝓝 x] (fun _:X d=>(0:ℝ)):=by
    filter_upwards [(coordinateBox_closed d R).isOpen_compl.mem_nhds h] with y hy
    by_contra H
    exact hy (hS H)
  have hF:fderiv ℝ g x=fderiv ℝ (fun _:X d=>(0:ℝ)) x:=hv.fderiv_eq
  apply hx
  unfold gradient
  rw [hF]
  simp

/-- Every true compact-radius aperture sample and normalized bump
lies in a mesh-s enlargement of the input's literal coordinate box. -/
theorem signedBand_coordinate_support {g:X d→ℝ} (hg:Continuous g)
    {R A α s L:ℝ} (hS:Function.support g⊆coordinateBox d R)
    (hα:0 ≤ α) (ha:α ≤ A) (hLp:0 < L) (hL:2*A+4 ≤ L) (hs:0 < s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJr:∀r∈J,0 < r∧r ≤ 2*s/L):
    Function.support (signedBand J α g)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by
    by_contra! H
    exact hbad H
  obtain ⟨i,hi⟩:=H
  obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg hJ hJn hα x
  have hr:0 < p.1:=(hJr p.1 hp.1).1
  have hb:‖p.2‖ ≤ α:=by simpa using hp.2
  have hR:(α+1)*p.1 ≤ s:=by
    calc
      _ ≤ (A+1)*(2*s/L):=mul_le_mul (by linarith) (hJr p.1 hp.1).2 hr.le (by linarith)
      _ ≤ s:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;nlinarith [mul_le_mul_of_nonneg_right hL hs.le]
  have hzero:∀z∈ball (0:X d) 1,g (x-p.1 • p.2+p.1 • z)=0:=by
    intro z hz
    by_contra hn
    have hcoord:=hS hn i
    have hz':‖z‖<1:=by simpa using hz
    have hB:|p.2 i| ≤ α:=(PiLp.norm_apply_le _ i).trans hb
    have hZ:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hz'.le
    have h1:=abs_sub_le (x i) ((x-p.1 • p.2+p.1 • z) i) 0
    have h2:|x i-((x-p.1 • p.2+p.1 • z) i)| ≤ p.1*(α+1):=by
      change |x i-(x i-p.1*p.2 i+p.1*z i)| ≤ _
      rw [show x i-(x i-p.1*p.2 i+p.1*z i)=p.1*(p.2 i-z i) by ring,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hB hZ)) hr.le
    rw [sub_zero,sub_zero] at h1
    change |((x-p.1 • p.2+p.1 • z) i)| ≤ R at hcoord
    linarith only [h1,h2,hcoord,hR,hi,mul_comm p.1 (α+1)]
  apply hx
  rw [he,bandValue]
  unfold unitAvg R136.ballAvg
  rw [setIntegral_eq_zero_of_forall_eq_zero hzero,zero_div]

lemma bumpAverage_coordinate_support {g:X d→ℝ} {R r s:ℝ}
    (hS:Function.support g⊆coordinateBox d R) (hr:0 ≤ r) (hrs:r ≤ s):
    Function.support (bumpAverage r g)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by by_contra! H;exact hbad H
  obtain ⟨i,hi⟩:=H
  have hz:∀ᵐz ∂bumpLaw d 1,g (x-r • z)=0:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) (by norm_num:(0:ℝ) < 1)] with z hz
    by_contra hn
    have hcoord:=hS hn i
    have hzn:‖z‖<1:=by simpa using hz
    have hZi:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hzn.le
    have h:=abs_sub_le (x i) ((x-r • z) i) 0
    rw [sub_zero,sub_zero] at h
    have h2:|x i-(x-r • z) i| ≤ r:=by
      change |x i-(x i-r*z i)| ≤ _
      rw [show x i-(x i-r*z i)=r*z i by ring,abs_mul,abs_of_nonneg hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hZi hr
    linarith only [h,hcoord,h2,hrs,hi]
  exact hx (integral_eq_zero_of_ae hz)

def validMeshCells (s B:ℝ):Finset (LatticeIndex d M):=
  univ.filter fun p=>gridCenter s p.1∈coordinateBox d (B+2*s)

lemma validMesh_cover {s B:ℝ} (hs:0 < s) (hd:0 < d)
    (hpad:B+4*s < s*(M:ℝ)) {x:X d}
    (hx:x∈coordinateBox d (B+s)):
    ∃p∈validMeshCells (d:=d) (M:=M) s B,∃j:Subcell d,x∈closedBall (subcellCenter s p j) s:=by
  obtain ⟨p,j,hj,hp⟩:=smallMeshCover_exists hs hd x
    (fun i=>(hx i).trans_lt (by linarith))
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,j,hj⟩
  intro i
  have H:=abs_sub_le (gridCenter s p.1 i) (x i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at H
  linarith only [H,hp i,hx i]

lemma meshBall_coordinate_near {s:ℝ} (hs:0 < s) (hd:0 < d)
    (p:LatticeIndex d M) (j:Subcell d) {x:X d} {r:ℝ}
    (hx:x∈closedBall (subcellCenter s p j) r):
    ∀i,|x i-gridCenter s p.1 i| ≤ r+s:=by
  intro i
  have H:|x i-subcellCenter s p j i| ≤ r:=(PiLp.norm_apply_le (x-subcellCenter s p j) i).trans
    (by simpa [mem_closedBall,dist_eq_norm] using hx)
  exact (abs_sub_le _ _ _).trans (add_le_add H (subcellCenter_near hs hd p j i))

lemma validMesh_local_partition {s B:ℝ} (hs:0 < s) (hd:0 < d)
    (hpad:B+8*s < s*(M:ℝ)) {p:LatticeIndex d M}
    (hp:p∈validMeshCells (d:=d) (M:=M) s B) (j:Subcell d):
    ∀x∈closedBall (subcellCenter s p j) (3*s),
      ∑q∈gridNeighborhood 5 p,tensorHat s q.1 x=1:=by
  intro x hx
  have H:=meshBall_coordinate_near hs hd p j hx
  have hp':gridCenter s p.1∈coordinateBox d (B+2*s):=(mem_filter.mp hp).2
  apply gridNeighborhood_partition_coord hs (p:=p) (R:=4) (L:=5)
  · intro i
    have hh:=abs_sub_le (x i) (gridCenter s p.1 i) 0
    rw [sub_zero,sub_zero] at hh
    linarith only [hh,H i,hp' i,hpad,hs]
  · intro i
    linarith only [H i]
  · norm_num

lemma validMesh_receiverCube {s:ℝ} (hs:0 < s) (hd:0 < d)
    {p q:LatticeIndex d M} (hq:q∈gridNeighborhood 5 p) (j:Subcell d):
    closedBall (subcellCenter s p j) s⊆receiverCube s q:=by
  intro x hx i
  have H:=meshBall_coordinate_near hs hd p j hx i
  have Hq:|gridCenter s p.1 i-gridCenter s q.1 i| ≤ 5*s:=by
    have h:=((Finset.mem_filter.mp hq).2 i)
    have hc:|(p.1 i:ℝ)-(q.1 i:ℝ)| ≤ 5:=by exact_mod_cast h
    unfold gridCenter
    rw [←mul_sub,abs_mul,abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left hc hs.le]
  exact (abs_sub_le _ _ _).trans (by linarith [H,Hq,hs])

lemma validMesh_neighborhood_center {s:ℝ} (hs:0 < s) (hd:0 < d)
    {p q:LatticeIndex d M} (hq:q∈gridNeighborhood 5 p) (j:Subcell d):
    ∀i,|gridCenter s q.1 i-subcellCenter s p j i| ≤ 6*s:=by
  intro i
  have Hq:|gridCenter s q.1 i-gridCenter s p.1 i| ≤ 5*s:=by
    have h:=((Finset.mem_filter.mp hq).2 i)
    have hc:|(p.1 i:ℝ)-(q.1 i:ℝ)| ≤ 5:=by exact_mod_cast h
    unfold gridCenter
    rw [←mul_sub,abs_mul,abs_of_pos hs,abs_sub_comm]
    linarith [mul_le_mul_of_nonneg_left hc hs.le]
  have H:=subcellCenter_near hs hd p j i
  rw [abs_sub_comm] at H
  exact (abs_sub_le _ _ _).trans (by linarith [H,Hq])

end
end R17

end

/-! ## R17.PotentialSupport -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The source bump's convex support enclosure is respected by the
actual kernel, exactly (not merely an enlarged radial bound). -/
theorem potentialKernel_support {ψ:X d→ℝ} {U:Set (X d)} (hU:Convex ℝ U)
    (hS:Function.support ψ⊆U) {x y:X d} (hx:x∈U) (hy:y∉U) :
    potentialKernel ψ x y=0 := by
  have hzero:∀t∈Ioc (0:ℝ) 1,ψ (x+t⁻¹ • (y-x))=0 := by
    intro t ht
    by_contra hne
    let z:=x+t⁻¹ • (y-x)
    have hz:z∈U:=hS hne
    have hcomb := hU hx hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    have he:(1-t) • x+t • z=y := by
      unfold z
      rw [sub_smul,smul_add,smul_smul,mul_inv_cancel₀ ht.1.ne',one_smul,one_smul]
      abel
    exact hy (he ▸ hcomb)
  have H:(∫ t in Ioc (0:ℝ) 1,t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x)) ∂volume)=0:=by
    calc
      _= ∫ _t:ℝ in Ioc (0:ℝ) 1,(0:ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [hzero t ht,mul_zero]
      _=0:=integral_zero _ _
  simp [potentialKernel,potentialIntegral,H]

/-- Scoped support form of the fixed-bump representation. It is valid
on a closed convex geometric receiver U containing the bump. -/
theorem potential_representation_on {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ)
    (hnorm:∫ z,ψ z ∂volume=1) {U:Set (X d)} (hU:Convex ℝ U)
    (hUm:MeasurableSet U) (hS:Function.support ψ⊆U) {x:X d} (hx:x∈U):
    g x-(∫ z,ψ z*g z ∂volume)=
      ∫ y in U,fderiv ℝ g y (potentialKernel ψ x y) ∂volume := by
  rw [potential_representation hg hgc hψ hψc hnorm,
    ←integral_indicator hUm]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:y∈U
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    change fderiv ℝ g y (potentialKernel ψ x y)=0
    rw [potentialKernel_support hU hS hx hy,map_zero]

/-- Integrability in the source variable, with the actual singularity
r^{1-d}, whenever the receiver and support lie in the same fixed ball. -/
theorem potentialKernel_integrable_source {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤ B)
    {x:X d} (hx:‖x‖≤ R) :
    IntegrableOn (fun y=>potentialKernel ψ x y) (closedBall 0 R) volume := by
  let q:=1-(d:ℝ)
  have hI:(∫⁻ y,nearRadial x (3*R) q y ∂volume)<⊤ := by
    rw [nearRadial_integral _ (by positivity:0<3*R) (by dsimp [q];linarith:0< q+(d:ℝ))]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top
  have H : ∀y∈closedBall (0:X d) R, ‖potentialKernel ψ x y‖ₑ≤
      ENNReal.ofReal (potentialSizeConstant d B R)*nearRadial x (3*R) q y := by
    intro y hy
    have hyn:‖y‖≤ R:=by simpa using hy
    have H := potentialKernel_size_moment_point hψ hB hR hS hbound (p:=1) zero_lt_one hx
      (y:=y) (T:=3*R) (by have H:=norm_sub_le x y;linarith)
    rw [Real.rpow_one,Real.rpow_one,mul_one,ofReal_norm] at H
    -- radial symmetry: the preceding bound used x as receiver and y as source.
    unfold nearRadial at H ⊢
    by_cases hxy:x=y
    · subst y
      simp [potentialKernel_self]
    · have hp:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hT:‖x-y‖<3*R:=by have H:=norm_sub_le x y;linarith
      rw [indicator_of_mem (show y∈{z:X d|0<‖z-x‖∧‖z-x‖<3*R} from
        by change 0<‖y-x‖∧‖y-x‖<3*R;rw [norm_sub_rev y x];exact ⟨hp,hT⟩),norm_sub_rev y x]
      rw [indicator_of_mem (show x∈{z:X d|0<‖z-y‖∧‖z-y‖<3*R} from ⟨hp,hT⟩)] at H
      exact H
  refine ⟨((potentialKernel_measurable hψ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  apply hasFiniteIntegral_iff_enorm.2
  have H' := lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall H)):∀ᵐ y∂(volume:Measure (X d)).restrict (closedBall 0 R), ‖potentialKernel ψ x y‖ₑ≤ ENNReal.ofReal (potentialSizeConstant d B R)*nearRadial x (3*R) q y)
  refine (H'.trans (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))).trans_lt ?_
  rw [lintegral_const_mul _ (nearRadial_measurable _ _ _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI

end
end R17

end

/-! ## R17.PotentialCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialCoord (ψ:X d→ℝ) (i:Fin d) (x y:X d):ℝ :=
    (potentialKernel ψ x y) i

lemma potentialCoord_measurable {ψ:X d→ℝ} (hψ:Measurable ψ) (i:Fin d):
    Measurable (fun q:X d×X d=>potentialCoord ψ i q.1 q.2) :=
  (EuclideanSpace.proj i).continuous.measurable.comp (potentialKernel_measurable hψ)

lemma potentialCoord_abs_le (ψ:X d→ℝ) (i:Fin d) (x y:X d):
    |potentialCoord ψ i x y|≤‖potentialKernel ψ x y‖ :=
  by simpa [potentialCoord,Real.norm_eq_abs] using (PiLp.norm_apply_le (potentialKernel ψ x y) i)

lemma potentialCoord_sub_abs_le (ψ:X d→ℝ) (i:Fin d) (x y y':X d):
    |potentialCoord ψ i x y-potentialCoord ψ i x y'|≤‖potentialKernel ψ x y-potentialKernel ψ x y'‖ :=
  by simpa [potentialCoord,Real.norm_eq_abs] using (PiLp.norm_apply_le (potentialKernel ψ x y-potentialKernel ψ x y') i)

def potentialSizeMomentConstant (d:ℕ) (B R:ℝ):ℝ≥0∞ :=
  let p:=potentialExponent d
  ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal ((3*R)^(p/2)/(p/2)))

theorem potentialCoord_pair_size {ψ β:X d→ℝ} (hψ:Measurable ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) (hβS:Function.support β⊆closedBall 0 R)
    (hd:1≤ d) (i:Fin d):
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤
      potentialSizeMomentConstant d B R*(ENNReal.ofReal (∫ y,|β y| ∂volume))^p := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤_
  have hp:=potentialExponent_gt_one hd
  refine signed_density_moment volume (volume.restrict (closedBall (0:X d) R)) (potentialCoord_measurable hψ i)
    hβm hβ measurableSet_closedBall hβS hp ?_
  intro y hy
  refine (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_abs_le ψ i x y) (by linarith:0≤ p)))).trans ?_
  exact potentialKernel_size_moment hψ hB hR hS hbound hd (by simpa using hy)

lemma potentialCoord_pair_integrable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβm:Measurable β)
    {B R T:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) (hβS:Function.support β⊆closedBall 0 R)
    (hT:0≤ T) (hβb:∀y,|β y|≤ T) {x:X d} (hx:‖x‖≤ R) (i:Fin d):
    Integrable (fun y=>potentialCoord ψ i x y*β y) volume := by
  have hI:IntegrableOn (fun y=>potentialKernel ψ x y) (closedBall 0 R) volume:=
    potentialKernel_integrable_source hψ hB hR hS hb hx
  have H:IntegrableOn (fun y=>potentialCoord ψ i x y*β y) (closedBall 0 R) volume:=by
    apply (hI.norm.const_mul T).mono' (((potentialCoord_measurable hψ i).comp
      (measurable_const.prodMk measurable_id)).mul hβm).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    change ‖potentialCoord ψ i x y*β y‖≤T*‖potentialKernel ψ x y‖
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (potentialCoord_abs_le ψ i x y) (hβb y) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have he:(fun y=>potentialCoord ψ i x y*β y)=(closedBall (0:X d) R).indicator (fun y=>potentialCoord ψ i x y*β y):=by
    funext y
    by_cases hy:y∈closedBall (0:X d) R
    · rw [indicator_of_mem hy]
    · have hzero:β y=0:=by by_contra hne;exact hy (hβS hne)
      rw [indicator_of_notMem hy,hzero,mul_zero]
  rw [he,integrable_indicator_iff measurableSet_closedBall]
  exact H

/-- Actual p*-moment of one localized zero-mass derivative component;
the exact sqrt diameter improvement is inherited from source K,
and the integrability needed for subtracting K(x,z₀) is proved
from the genuine radial singularity and bounded input density. -/
theorem potentialCoord_pair_cancel {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) (h0:∫ y,β y ∂volume=0)
    {B R T D:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) {S:Set (X d)} (hSm:MeasurableSet S)
    (hβS:Function.support β⊆S) (hSb:S⊆closedBall 0 R)
    (hT:0≤ T) (hβb:∀y,|β y|≤ T) (hD:0≤ D) (z₀:X d) (hdiam:∀y∈S,‖y-z₀‖≤ D)
    (hd:1≤ d) (i:Fin d) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤
      potentialMomentConstant d B (L:ℝ) R*ENNReal.ofReal (D^(p/2))*
        (ENNReal.ofReal (∫ y,|β y| ∂volume))^p := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤_
  have hp:=potentialExponent_gt_one hd
  have hi:∀ᵐ x∂(volume:Measure (X d)).restrict (closedBall 0 R),
      Integrable (fun y=>potentialCoord ψ i x y*β y) volume := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact potentialCoord_pair_integrable hψ.continuous.measurable hβm hB hR hS hb
      (hβS.trans hSb) hT hβb (by simpa using hx) i
  refine signed_density_moment_cancel volume (volume.restrict (closedBall (0:X d) R))
    (potentialCoord_measurable hψ.continuous.measurable i) hβm hβ h0 hSm hβS hp z₀ hi ?_
  intro y hy
  have H := potentialKernel_difference_moment hψ hB hR hS hb hd y z₀
  refine ((lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_sub_abs_le ψ i x y z₀) (by linarith:0≤ p)))).trans H).trans ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hdiam y hy) (by linarith:0≤ p/2))) _

end
end R17

end

/-! ## R17.PotentialLp -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)

def realMomentNorm (p:ℝ) (f:Y→ℝ):ℝ≥0∞ :=
    (∫⁻ y,ENNReal.ofReal (|f y|^p) ∂μ)^(1/p)

lemma realMomentNorm_eq {p:ℝ} (hp:0< p) (f:Y→ℝ) (hf : AEStronglyMeasurable f μ):
    realMomentNorm μ p f=eLpNorm f (ENNReal.ofReal p) μ := by
  unfold realMomentNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,←Real.norm_eq_abs,ofReal_norm]

theorem realMomentNorm_sum_le {J:Type*} [Fintype J] {f:J→Y→ℝ}
    (hf:∀j, AEStronglyMeasurable (f j) μ) {p:ℝ} (hp:1≤ p):
    realMomentNorm μ p (fun y=>∑ j,f j y) ≤ ∑ j,realMomentNorm μ p (f j) := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans_le hp
  have he:(fun y=>∑ j,f j y)=(∑ j,f j):=by funext y;rw [Finset.sum_apply]
  have hm : AEStronglyMeasurable (fun y=>∑ j,f j y) μ := by
    exact Finset.aestronglyMeasurable_fun_sum _ (fun j _=>hf j)
  rw [realMomentNorm_eq μ hp0 _ hm]
  simp_rw [realMomentNorm_eq μ hp0 _ (hf _)]
  rw [he]
  exact eLpNorm_sum_le (μ:=μ) (s:=Finset.univ) (p:=ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp)

variable {d:ℕ} [Nonempty (Fin d)]

lemma realMomentNorm_pair_measurable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβm:Measurable β) (i:Fin d):
    Measurable (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume) := by
  exact (((potentialCoord_measurable hψ i).mul (hβm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).measurable

theorem potentialCoord_pair_size_Lp {ψ β:X d→ℝ} (hψ:Measurable ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) (hβS:Function.support β⊆closedBall 0 R)
    (hd:1≤ d) (i:Fin d) :
    let p:=potentialExponent d
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) p
      (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume)≤
      (potentialSizeMomentConstant d B R)^(1/p)*ENNReal.ofReal (∫ y,|β y| ∂volume) := by
  let p:=potentialExponent d
  have hp:0< p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  unfold realMomentNorm
  have H:=ENNReal.rpow_le_rpow (potentialCoord_pair_size hψ hβm hβ hB hR hS hbound hβS hd i) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem potentialCoord_pair_cancel_Lp {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) (h0:∫ y,β y ∂volume=0)
    {B R T D:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) {S:Set (X d)} (hSm:MeasurableSet S)
    (hβS:Function.support β⊆S) (hSb:S⊆closedBall 0 R)
    (hT:0≤ T) (hβb:∀y,|β y|≤ T) (hD:0≤ D) (z₀:X d) (hdiam:∀y∈S,‖y-z₀‖≤ D)
    (hd:1≤ d) (i:Fin d) :
    let p:=potentialExponent d
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) p
      (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume)≤
      (potentialMomentConstant d B (L:ℝ) R)^(1/p)*ENNReal.ofReal (Real.sqrt D)*
        ENNReal.ofReal (∫ y,|β y| ∂volume) := by
  let p:=potentialExponent d
  have hp:0< p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  unfold realMomentNorm
  have H:=ENNReal.rpow_le_rpow (potentialCoord_pair_cancel hψ hβm hβ h0 hB hR hS hb hSm
    hβS hSb hT hβb hD z₀ hdiam hd i) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),
    ←ENNReal.ofReal_rpow_of_nonneg hD (by positivity:0≤ p/2),
    ←ENNReal.rpow_mul,show p/2*(1/p)=1/2 by field_simp <;> ring,
    ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),←Real.sqrt_eq_rpow] at H
  exact H

end
end R17

end

/-! ## R17.PotentialAssembly -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma derivative_coordinate_sum (g:X d→ℝ) (y v:X d):
    fderiv ℝ g y v=∑ i:Fin d,v i*fderiv ℝ g y (EuclideanSpace.single i 1) := by
  have he : (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v := by
    ext j
    change EuclideanSpace.proj j (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  conv_lhs => rw [←he]
  simp [map_sum,map_smul,smul_eq_mul]

/-- Exact finite local derivative decomposition through the source
potential K. There is no integration of an unproved distributional
identity: the input derivative is the actual Frechet derivative of g,
the scalar component densities are integrable and bounded, and every
pairing is proved integrable. -/
theorem potential_pair_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (hnorm:∫ z,ψ z ∂volume=1)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U) (hψU:Function.support ψ⊆U)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hψS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hβm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤ T i j) (hβb:∀i j y,|β i j y|≤ T i j)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    {x:X d} (hx:x∈U):
    g x-(∫z,ψ z*g z ∂volume)=∑i:Fin d,∑j,∫ y,potentialCoord ψ i x y*β i j y ∂volume := by
  rw [potential_representation hg hgc hψ hψc hnorm]
  have he : ∀y,fderiv ℝ g y (potentialKernel ψ x y)=
      ∑i:Fin d,∑j,potentialCoord ψ i x y*β i j y := by
    intro y
    by_cases hy:y∈U
    · rw [derivative_coordinate_sum]
      simp_rw [hdec y hy,potentialCoord,Finset.mul_sum]
    · rw [potentialKernel_support hU hψU hx hy,map_zero]
      simp [potentialCoord,potentialKernel_support hU hψU hx hy]
  simp_rw [he]
  have hI (i:Fin d) (j:J):Integrable (fun y=>potentialCoord ψ i x y*β i j y) volume:=
    potentialCoord_pair_integrable hψ.measurable (hβm i j) hB hR hψS hb (hβS i j)
      (hT i j) (hβb i j) (by simpa using hUR hx) i
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finsetSum _ (fun j _=>hI i j)

/-- Finite triangle assembly on the real receiver U (not merely at a
single point), using every actual signed scalar density pairing. The
cost may include the ordinary residual estimate and the proven
zero-mass square-root support saving, independently for each component. -/
theorem potential_Lp_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (hnorm:∫ z,ψ z ∂volume=1)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U) (hψU:Function.support ψ⊆U)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hψS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hβm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤ T i j) (hβb:∀i j y,|β i j y|≤ T i j)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    (hd:1≤ d) (cost:Fin d→J→ℝ≥0∞)
    (hcost:∀i j,realMomentNorm (volume.restrict (closedBall (0:X d) R)) (potentialExponent d)
      (fun x=>∫ y,potentialCoord ψ i x y*β i j y ∂volume)≤ cost i j) :
    realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>g x-(∫ z,ψ z*g z ∂volume))
      ≤∑i:Fin d,∑j,cost i j := by
  let p:=potentialExponent d
  let ν:Measure (X d):=volume.restrict (closedBall 0 R)
  let μ:Measure (X d):=volume.restrict U
  let F:=fun (i:Fin d) (j:J) (x:X d)=>∫y,potentialCoord ψ i x y*β i j y ∂volume
  have hF:∀i j,Measurable (F i j):=fun i j=>realMomentNorm_pair_measurable hψ.measurable (hβm i j) i
  have hp:1≤ p:=(potentialExponent_gt_one hd).le
  have H0:∀x∈U,g x-(∫ z,ψ z*g z ∂volume)=∑i:Fin d,∑j,F i j x :=
    fun x hx=>potential_pair_assembly hg hgc hψ hψc hnorm hU hUm hψU hB hR hψS hb hUR β hβm hβS T hT hβb hdec hx
  have Heq:realMomentNorm μ p (fun x=>g x-(∫ z,ψ z*g z ∂volume))=
      realMomentNorm μ p (fun x=>∑i:Fin d,∑j,F i j x):=by
    unfold realMomentNorm
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [H0 x hx]
  rw [Heq]
  have Hmono:realMomentNorm μ p (fun x=>∑i:Fin d,∑j,F i j x)≤
      realMomentNorm ν p (fun x=>∑i:Fin d,∑j,F i j x):=by
    unfold realMomentNorm
    exact ENNReal.rpow_le_rpow (lintegral_mono_set hUR) (by have H:=potentialExponent_gt_one hd;positivity)
  refine Hmono.trans ?_
  have hsum : ∀i:Fin d,AEStronglyMeasurable (fun x=>∑j,F i j x) ν:=fun i=>
    (Finset.measurable_sum _ (fun j _=>hF i j)).aestronglyMeasurable
  refine (realMomentNorm_sum_le ν hsum hp).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  refine (realMomentNorm_sum_le ν (fun j=>(hF i j).aestronglyMeasurable) hp).trans ?_
  exact Finset.sum_le_sum (fun j _=>hcost i j)

end
end R17

end

/-! ## R17.GridPacketWitness -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)]

def packetScale (s₀:ℝ) {M k:ℕ} (i:GridPacketIndex d M k):ℝ :=
  match i with
  | Sum.inl _=>1
  | Sum.inr t=>physicalScale s₀ t.2.1.val/physicalScale s₀ k

def packetAnchor (s₀:ℝ) {M k:ℕ} (i:GridPacketIndex d M k):X d:=
  match i with
  | Sum.inl q=>gridCenter (physicalScale s₀ k) q.1
  | Sum.inr t=>gridCenter (physicalScale s₀ t.2.1.val) t.2.2.1

lemma packetScale_pos {s₀:ℝ} (hs:0< s₀) {M k:ℕ} (i:GridPacketIndex d M k):
    0< packetScale s₀ i:=by
  cases i with
  | inl => norm_num [packetScale]
  | inr t =>
    exact div_pos (physicalScale_pos hs _) (physicalScale_pos hs _)

lemma packetScale_le_one {s₀:ℝ} (hs:0< s₀) {M k:ℕ} (i:GridPacketIndex d M k):
    packetScale s₀ i≤1:=by
  cases i with
  | inl => norm_num [packetScale]
  | inr t =>
    apply (div_le_one (physicalScale_pos hs _)).mpr
    apply physicalScale_mono hs
    exact Nat.le_of_lt_succ t.2.1.isLt

/-- Explicit local signed error packet supplies all actual hypotheses
of the single-scale reverse-gradient theorem. No assumed local measure
decomposition remains; each norm and support saving comes from
the constructed finite grid cancellation. -/
def localErrorWitness {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k):
    DensityError (localErrorPacket hf hI hs M k S good i) (physicalScale s₀ k*(d:ℝ)) where
  integrable:=localError_integrable hf hI hs M k S good i
  scale:=packetScale s₀ i
  scale_pos:=packetScale_pos hs i
  scale_le:=packetScale_le_one hs i
  anchor:=packetAnchor s₀ i
  support_diameter:=by
    intro y hy
    cases i with
    | inl q =>
      have h: y∈Function.support (tensorHat (physicalScale s₀ k) q.1):=by
        by_cases hb:q∈S ∧ good q=false
        · exact (actualGrid_cancellation_support hf hI hs M k q).1 (by
            simpa [localErrorPacket,hb] using hy)
        · exact (hy (by simp [localErrorPacket,hb])).elim
      simpa [packetScale,packetAnchor,mul_comm] using tensorHat_radius_bound (physicalScale_pos hs k) h
    | inr t =>
      let l:=t.2.1.val
      let q:=t.2.2
      have h:y∈Function.support (tensorHat (physicalScale s₀ l) q.1):=by
        by_cases hq:t.1∈S
        · apply (actualGrid_cancellation_support hf hI hs M l q).2
          intro hz
          apply hy
          simp [localErrorPacket,hq,l,q] at hz ⊢
          exact Or.inr hz
        · exact (hy (by simp [localErrorPacket,hq])).elim
      have he:physicalScale s₀ k*(d:ℝ)*packetScale s₀ (.inr t)=
          (d:ℝ)*physicalScale s₀ l:=by
        unfold packetScale l
        field_simp [(physicalScale_pos hs k).ne']
      rw [he]
      exact tensorHat_radius_bound (physicalScale_pos hs l) h
  zero_mass:=by
    intro hscale
    cases i with
    | inl q => exact ((lt_irrefl (1:ℝ)) hscale).elim
    | inr t =>
      by_cases hq:t.1∈S
      · simp only [localErrorPacket,hq,if_true,integral_const_mul,cancellationError_zero,mul_zero]
      · simp [localErrorPacket,hq]

lemma packetScale_sqrt_le {s₀:ℝ} (hs:0< s₀) {M k:ℕ} (t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M):
    Real.sqrt (packetScale s₀ (.inr t))≤(3/4:ℝ)^(k-t.2.1.val):=by
  let l:=t.2.1.val
  have hk:l≤ k:=Nat.le_of_lt_succ t.2.1.isLt
  have he:packetScale s₀ (.inr t)=(1/2:ℝ)^(k-l):=by
    change s₀*(2:ℝ)^l/(s₀*(2:ℝ)^k)=(1/2:ℝ)^(k-l)
    have ht:(k-l)+l=k:=Nat.sub_add_cancel hk
    have hpow:(2:ℝ)^k=2^(k-l)*2^l:=(congrArg (fun n:ℕ=>(2:ℝ)^n) ht.symm).trans (pow_add _ _ _)
    rw [hpow,div_pow,one_pow]
    field_simp [hs.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
  have hsqrt:∀m:ℕ,Real.sqrt ((1/2:ℝ)^m)=(Real.sqrt (1/2))^m:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [he,hsqrt]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num) _

end
end R17

end

