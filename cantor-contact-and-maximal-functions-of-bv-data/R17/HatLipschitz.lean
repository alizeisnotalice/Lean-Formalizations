module

public import R17.PotentialKernel
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import R17.BallBandGradient
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! ## R17.PotentialKernelBounds -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialSizeConstant (d:ℕ) (B R:ℝ):ℝ :=
  B*(4*R)^(d:ℝ)/(d:ℝ)
def potentialDiffConstant (d:ℕ) (B L R:ℝ):ℝ :=
  potentialSizeConstant d B R+2*L*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)

lemma potentialIntegral_bound_power {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y:X d} (hx:‖x‖≤ R) (hxy:x≠y) :
    |potentialIntegral ψ x y|≤ potentialSizeConstant d B R*‖x-y‖^(-(d:ℝ)) := by
  have H:=(potentialIntegral_estimate hψ hB hR hS hbound hx hxy).2
  refine H.trans_eq ?_
  rw [Real.div_rpow (norm_nonneg _) (by positivity),Real.rpow_neg (by positivity : 0≤4*R)]
  unfold potentialSizeConstant
  rw [div_inv_eq_mul]
  ring

theorem potentialKernel_size {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y:X d} (hx:‖x‖≤ R) (hxy:x≠y) :
    ‖potentialKernel ψ x y‖≤ potentialSizeConstant d B R*‖x-y‖^(1-(d:ℝ)) := by
  unfold potentialKernel
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right
    (potentialIntegral_bound_power hψ hB hR hS hbound hx hxy) (norm_nonneg _)).trans_eq ?_
  have hpow : ‖x-y‖^(-(d:ℝ))*‖x-y‖=‖x-y‖^(1-(d:ℝ)) := by
    calc
      _ = ‖x-y‖^(-(d:ℝ))*‖x-y‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]; congr 1; ring
  rw [mul_assoc,hpow]

theorem potentialIntegral_difference {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y y':X d} (hx:‖x‖≤ R)
    (hfar:2*‖y-y'‖<‖x-y‖) :
    |potentialIntegral ψ x y-potentialIntegral ψ x y'|≤
      (L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*‖x-y‖^(-(d:ℝ)-1) := by
  have hr:0<‖x-y‖:=(by positivity:0≤2*‖y-y'‖).trans_lt hfar
  have hxy:x≠y:=sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
  have htri:‖x-y‖≤‖x-y'‖+‖y-y'‖:=by
    have H:=norm_add_le (x-y') (y'-y)
    rw [show x-y'+(y'-y)=x-y by abel,norm_sub_rev y' y] at H
    exact H
  have hr':0<‖x-y'‖:=by linarith
  have hxy':x≠y':=sub_ne_zero.mp (norm_ne_zero_iff.mp hr'.ne')
  have hI:=(potentialIntegral_estimate hψ.continuous.measurable hB hR hS hbound hx hxy).1
  have hI':=(potentialIntegral_estimate hψ.continuous.measurable hB hR hS hbound hx hxy').1
  let a:=‖x-y‖/(8*R)
  have ha:0< a:=div_pos hr (by positivity)
  have hcut:2*R*a<‖x-y‖ := by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [mul_pos hr hR])
  have hcut':2*R*a<‖x-y'‖ := by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2
      (by nlinarith only [mul_pos (show 0<‖x-y'‖*4-‖x-y‖ by linarith) hR])
  let F:ℝ→ℝ:=fun t=>t^(-(d:ℝ)-1)*(ψ (x+t⁻¹ • (y-x))-ψ (x+t⁻¹ • (y'-x)))
  have hF:Measurable F := by
    unfold F
    exact (measurable_id.pow_const _).mul
      ((hψ.continuous.measurable.comp (measurable_const.add (measurable_id.inv.smul measurable_const))).sub
        (hψ.continuous.measurable.comp (measurable_const.add (measurable_id.inv.smul measurable_const))))
  have hFbound:∀t∈Ioc (0:ℝ) 1,a< t→|F t|≤((L:ℝ)*‖y-y'‖)*t^(-(d:ℝ)-2):=by
    intro t ht _
    unfold F
    have H:=hψ.dist_le_mul (x+t⁻¹ • (y-x)) (x+t⁻¹ • (y'-x))
    rw [Real.dist_eq,dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,
      show y-x-(y'-x)=y-y' by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)] at H
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    have he : t^(-(d:ℝ)-1)*t⁻¹=t^(-(d:ℝ)-2) := by
      rw [←Real.rpow_neg_one,←Real.rpow_add ht.1]
      congr 1
      ring
    calc
      t^(-(d:ℝ)-1)*((L:ℝ)*(t⁻¹*‖y-y'‖))=
        ((L:ℝ)*‖y-y'‖)*(t^(-(d:ℝ)-1)*t⁻¹):=by ring
      _=_:=by rw [he]
  have hDz:∀t∈Ioc (0:ℝ) 1,t≤ a→F t=0:=by
    intro t ht hta
    unfold F
    rw [potential_bump_zero hR hS hx ht.1 hta hcut,
      potential_bump_zero hR hS hx ht.1 hta hcut',sub_self,mul_zero]
  have hd:0≤(d:ℝ):=Nat.cast_nonneg _
  have H:=cutoff_integral_bound hF (a:=a) (q:= -(d:ℝ)-2)
    ha (by linarith) (show 0≤(L:ℝ)*‖y-y'‖ by positivity) hDz hFbound
  have heq : potentialIntegral ψ x y-potentialIntegral ψ x y'=
      ∫ t in Ioc (0:ℝ) 1,F t ∂volume:=by
    unfold potentialIntegral F
    simp_rw [mul_sub]
    rw [integral_sub hI hI']
  rw [heq]
  refine H.2.trans_eq ?_
  rw [show -(d:ℝ)-2+1= -((d:ℝ)+1) by ring,neg_div_neg_eq]
  dsimp [a]
  rw [Real.div_rpow (norm_nonneg _) (by positivity),Real.rpow_neg (by positivity : 0≤8*R),div_inv_eq_mul]
  rw [show -((d:ℝ)+1)= -(d:ℝ)-1 by ring]
  ring

/-- Actual far-field modulus of the source kernel. The proof directly
compares Lipschitz bump values; it does not assert regularity on the
singular diagonal. -/
theorem potentialKernel_difference {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) {x y y':X d} (hx:‖x‖≤ R)
    (hfar:2*‖y-y'‖<‖x-y‖) :
    ‖potentialKernel ψ x y-potentialKernel ψ x y'‖≤
      potentialDiffConstant d B (L:ℝ) R*‖y-y'‖*‖x-y‖^(-(d:ℝ)) := by
  have hr:0<‖x-y‖:=(by positivity:0≤2*‖y-y'‖).trans_lt hfar
  have hxy:x≠y:=sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
  have htri:‖x-y'‖≤2*‖x-y‖:=by
    have HH:=norm_add_le (x-y) (y-y')
    rw [show x-y+(y-y')=x-y' by abel] at HH
    linarith
  let a:=potentialIntegral ψ x y
  let b:=potentialIntegral ψ x y'
  have heq : potentialKernel ψ x y-potentialKernel ψ x y'=
      a • (y'-y)+(a-b) • (x-y'):=by
    unfold potentialKernel a b
    rw [sub_smul,←add_sub_assoc,←smul_add]
    congr 2
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_sub_rev y' y]
  have h1:=mul_le_mul_of_nonneg_right
    (potentialIntegral_bound_power hψ.continuous.measurable hB hR hS hbound hx hxy) (norm_nonneg (y-y'))
  have h2:=mul_le_mul
    (potentialIntegral_difference hψ hB hR hS hbound hx hfar) htri (norm_nonneg _) (by positivity)
  refine (add_le_add h1 h2).trans_eq ?_
  unfold potentialDiffConstant
  have hpow : ‖x-y‖^(-(d:ℝ)-1)*‖x-y‖=‖x-y‖^(-(d:ℝ)) := by
    calc
      _ = ‖x-y‖^(-(d:ℝ)-1)*‖x-y‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; congr 1; ring
  rw [show ((L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*‖x-y‖^(-(d:ℝ)-1))*
      (2*‖x-y‖)=
      2*(L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*(‖x-y‖^(-(d:ℝ)-1)*‖x-y‖) by ring,hpow]
  ring

end
end R17

end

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

/-! ## R17.ScalarCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- A literal cancellation of a finite signed density. The total residual
and error norms add to the input norm, and the zero-mass error and
sign-definite remainder never create new pointwise support. -/
structure DensitySplit (μ : Measure Z) (f : Z→ℝ) where
  rem : Z→ℝ
  err : Z→ℝ
  rem_integrable : Integrable rem μ
  err_integrable : Integrable err μ
  split : ∀ x, rem x+err x=f x
  zero_err : ∫ x,err x ∂μ=0
  rem_mass : ∫ x,rem x ∂μ=∫ x,f x ∂μ
  rem_nonneg : (0≤∫ x,f x ∂μ) → ∀x,0≤ rem x
  rem_nonpos : ((∫ x,f x ∂μ)≤0) → ∀x,rem x≤0
  norm_split : ∀ x, |rem x|+|err x|=|f x|
  rem_support : Function.support rem⊆Function.support f
  err_support : Function.support err⊆Function.support f

lemma densitySplit_norm {f : Z→ℝ} (S : DensitySplit μ f) :
    (∫ x,|S.rem x| ∂μ)+(∫ x,|S.err x| ∂μ)=∫ x,|f x| ∂μ := by
  rw [←integral_add S.rem_integrable.abs S.err_integrable.abs]
  exact integral_congr_ae (Eventually.of_forall S.norm_split)

/-- Positive total mass case of the proportional cancellation in §5.1. -/
theorem density_split_nonneg {f : Z→ℝ} (hf : Integrable f μ)
    (hF : 0≤∫ x,f x ∂μ) : Nonempty (DensitySplit μ f) := by
  classical
  let p : Z→ℝ := fun x=>(|f x|+f x)/2
  let n : Z→ℝ := fun x=>(|f x|-f x)/2
  have hp : Integrable p μ := (hf.abs.add hf).div_const 2
  have hn : Integrable n μ := (hf.abs.sub hf).div_const 2
  have hp0 : ∀x,0≤ p x := by intro x; dsimp [p]; linarith [neg_abs_le (f x)]
  have hn0 : ∀x,0≤ n x := by intro x; dsimp [n]; linarith [le_abs_self (f x)]
  have hpn : ∀x,p x-n x=f x := by intro x; dsimp [p,n]; ring
  let P:=∫ x,p x ∂μ
  let N:=∫ x,n x ∂μ
  have hP : 0≤ P := integral_nonneg hp0
  have hN : 0≤ N := integral_nonneg hn0
  have hmass : P-N=∫ x,f x ∂μ := by
    dsimp [P,N]
    rw [←integral_sub hp hn]
    exact integral_congr_ae (Eventually.of_forall hpn)
  have hNP : N≤ P := by linarith
  by_cases hz:P=0
  · have hzero : ∫ x,f x ∂μ=0 := by linarith
    refine ⟨{
      rem := fun _=>0
      err := f
      rem_integrable := integrable_zero _ _ _
      err_integrable := hf
      split := by simp
      zero_err := hzero
      rem_mass := by simp [hzero]
      rem_nonneg := by simp
      rem_nonpos := by simp
      norm_split := by simp
      rem_support := by simp
      err_support := Subset.rfl }⟩
  · have hPpos : 0< P := lt_of_le_of_ne hP (Ne.symm hz)
    let c := N/P
    have hc0 : 0≤ c := div_nonneg hN hP
    have hc1 : c≤1 := (div_le_one hPpos).mpr hNP
    have hcP : c*P=N := div_mul_cancel₀ _ hz
    let r : Z→ℝ := fun x=>(1-c)*p x
    let b : Z→ℝ := fun x=>c*p x-n x
    have hr : Integrable r μ := hp.const_mul _
    have hb : Integrable b μ := (hp.const_mul _).sub hn
    have hsplit : ∀x,r x+b x=f x := by
      intro x
      dsimp [r,b]
      rw [←hpn x]
      ring
    have hbm : ∫ x,b x ∂μ=0 := by
      simp only [b, integral_sub (hp.const_mul c) hn, integral_const_mul]
      change c*P-N=0
      rw [hcP,sub_self]
    have hrm : ∫ x,r x ∂μ=∫ x,f x ∂μ := by
      have H : (∫ x,r x ∂μ)+(∫ x,b x ∂μ)=∫ x,f x ∂μ := by
        rw [←integral_add hr hb]
        exact integral_congr_ae (Eventually.of_forall hsplit)
      linarith
    have hr0 : ∀x,0≤ r x := fun x=>mul_nonneg (sub_nonneg.mpr hc1) (hp0 x)
    have hrneg : (∫ x,f x ∂μ)≤0 → ∀x,r x≤0 := by
      intro hf0 x
      have hPN : P=N := by linarith
      have hc : c=1 := by dsimp [c]; rw [←hPN,div_self hz]
      simp [r,hc]
    have hnorm : ∀x, |r x|+|b x|=|f x| := by
      intro x
      by_cases hx : 0≤ f x
      · have hp' : p x=f x := by dsimp [p]; rw [abs_of_nonneg hx]; ring
        have hn' : n x=0 := by dsimp [n]; rw [abs_of_nonneg hx,sub_self,zero_div]
        have hb0 : 0≤ b x := by rw [show b x = c*p x-n x by rfl,hn',sub_zero]; exact mul_nonneg hc0 (hp0 x)
        rw [abs_of_nonneg (hr0 x),abs_of_nonneg hb0,abs_of_nonneg hx,hsplit x]
      · have hx' : f x≤0 := le_of_not_ge hx
        have hp' : p x=0 := by dsimp [p]; rw [abs_of_nonpos hx']; ring
        have hrz : r x=0 := by simp [r,hp']
        rw [hrz,abs_zero,zero_add]
        have hb' : b x=f x := by simpa [hrz] using hsplit x
        rw [hb']
    have hrem_s : Function.support r⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [r,p,hx0]
    have herr_s : Function.support b⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [b,p,n,hx0]
    exact ⟨⟨r,b,hr,hb,hsplit,hbm,hrm,fun _=>hr0,hrneg,hnorm,hrem_s,herr_s⟩⟩

/-- Actual scalar cancellation for every integrable signed density. -/
theorem density_split {f : Z→ℝ} (hf : Integrable f μ) :
    Nonempty (DensitySplit μ f) := by
  by_cases hF:0≤∫ x,f x ∂μ
  · exact density_split_nonneg hf hF
  · have hF' : 0≤∫ x,-f x ∂μ := by rw [integral_neg]; linarith
    obtain ⟨S⟩:=density_split_nonneg hf.neg hF'
    refine ⟨{
      rem := fun x=>-S.rem x
      err := fun x=>-S.err x
      rem_integrable := S.rem_integrable.neg
      err_integrable := S.err_integrable.neg
      split := ?_
      zero_err := by rw [integral_neg,S.zero_err,neg_zero]
      rem_mass := by rw [integral_neg,S.rem_mass]; simp only [Pi.neg_apply,integral_neg,neg_neg]
      rem_nonneg := by intro H; exact (hF H).elim
      rem_nonpos := ?_
      norm_split := by intro x; simpa [abs_neg] using S.norm_split x
      rem_support := ?_
      err_support := ?_ }⟩
    · intro x
      have h:=S.split x
      simp only [Pi.neg_apply] at h
      linarith
    · intro _ x
      exact neg_nonpos.mpr (S.rem_nonneg hF' x)
    · intro x hx
      have ht : x ∈ Function.support S.rem := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.rem_support ht
    · intro x hx
      have ht : x ∈ Function.support S.err := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.err_support ht

end
end R17

end

/-! ## R17.CancellationPairing -/

@[expose] public section

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- Pair a bounded kernel with an actual signed integrable density on its
support. No measure mass or sign of the density is assumed. -/
theorem bounded_density_pair {T β : Z→ℝ} (hT : Measurable T)
    (hβ : Integrable β μ) {S : Set Z} (hs : Function.support β⊆S)
    {M : ℝ} (hM : 0≤ M)
    (hbound : ∀ x∈S, |T x|≤ M) :
    Integrable (fun x=>T x*β x) μ ∧
      |∫ x,T x*β x ∂μ|≤ M*(∫ x,|β x| ∂μ) := by
  have hu : ∀x, ‖T x*β x‖≤ M*|β x| := by
    intro x
    by_cases hx : β x=0
    · simp [hx]
    · have hxS : x∈S := hs hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound x hxS) (abs_nonneg _)
  have hI : Integrable (fun x=>T x*β x) μ :=
    (hβ.abs.const_mul M).mono' (hT.aestronglyMeasurable.mul hβ.aestronglyMeasurable)
      (Eventually.of_forall (fun x=>hu x))
  refine ⟨hI,?_⟩
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  exact integral_mono hI.norm (hβ.abs.const_mul M) hu

/-- Zero-mass cancellation paired against a real kernel having a small
oscillation on the actual support. This is the reusable estimate in §3/§5. -/
theorem zero_mass_density_pair {T β : Z→ℝ} (hT : Measurable T)
    (hβ : Integrable β μ) (hzero : ∫ x,β x ∂μ=0)
    {S : Set Z} (hs : Function.support β⊆S)
    (c M : ℝ) (hM : 0≤ M) (hbound : ∀ x∈S, |T x-c|≤ M) :
    Integrable (fun x=>T x*β x) μ ∧
      |∫ x,T x*β x ∂μ|≤ M*(∫ x,|β x| ∂μ) := by
  have H := bounded_density_pair (hT.sub measurable_const) hβ hs hM hbound
  have he : (fun x=>T x*β x)=(fun x=>(T x-c)*β x+c*β x) := by
    funext x;ring
  have hI : Integrable (fun x=>T x*β x) μ := by
    rw [he];exact H.1.add (hβ.const_mul c)
  refine ⟨hI,?_⟩
  have hI1 : Integrable (fun x => (T x-c)*β x) μ := H.1.congr (Eventually.of_forall fun x=>by simp only [Pi.sub_apply])
  rw [he,integral_add hI1 (hβ.const_mul c),integral_const_mul,hzero,mul_zero,add_zero]
  simpa [Pi.sub_apply] using H.2

/-- True Hölder cancellation on a support of known diameter, with anchor
inside the actual support. Converts the real size h into sqrt h. -/
theorem sqrt_holder_cancellation
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {T β : Y→ℝ} (hT : Measurable T) (hβ : Integrable β ν)
    (hzero : ∫ x,β x ∂ν=0) {S : Set Y} (hs : Function.support β⊆S)
    (z : S) {L D : ℝ} (hL : 0≤ L) (hD : 0≤ D)
    (hdiam : ∀ x∈S, dist x z≤ D)
    (hholder : ∀ x y, |T x-T y|≤ L*Real.sqrt (dist x y)) :
    |∫ x,T x*β x ∂ν|≤ L*Real.sqrt D*(∫ x,|β x| ∂ν) := by
  have H:=zero_mass_density_pair hT hβ hzero hs (T z) (L*Real.sqrt D)
    (mul_nonneg hL (Real.sqrt_nonneg D)) (by
      intro x hx
      exact (hholder x z).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdiam x hx)) hL))
  exact H.2

/-- A nonnegative kernel against a genuine one-sign nonnegative density
makes a nonnegative contribution. -/
theorem positive_density_pair {T σ : Z→ℝ}
    (hT : ∀ x,0≤ T x) (hσ : ∀x,0≤σ x) : 0≤∫ x,T x*σ x ∂μ :=
  integral_nonneg (fun x=>mul_nonneg (hT x) (hσ x))

/-- Finite sum of true scalar error pairings plus a positive density.
This is the exact sign-decomposition algebra after the actual kernel
movement identity and Hölder estimates. -/
theorem finite_error_lower {I : Type*} [Fintype I]
    (T σ : Z→ℝ) (β : I→Z→ℝ) (hT : ∀x,0≤ T x) (hσ : ∀x,0≤σ x)
    (hσI : Integrable (fun x=>T x*σ x) μ)
    (hβI : ∀i,Integrable (fun x=>T x*β i x) μ)
    (cost : I→ℝ) (hcost : ∀i, |∫ x,T x*β i x ∂μ|≤ cost i) :
    -(∑ i,cost i) ≤ ∫ x,T x*(σ x+∑ i,β i x) ∂μ := by
  have hsum : Integrable (fun x=> ∑ i,T x*β i x) μ :=
    integrable_finsetSum _ (fun i _=>hβI i)
  simp_rw [mul_add, Finset.mul_sum]
  rw [integral_add hσI hsum,integral_finsetSum _ (fun i _=>hβI i)]
  have hp:=positive_density_pair (μ:=μ) hT hσ
  have he : (∑ i,-cost i)≤∑ i,∫ x,T x*β i x ∂μ := by
    apply Finset.sum_le_sum
    intro i hi
    exact (neg_le_neg (hcost i)).trans (neg_abs_le _)
  rw [Finset.sum_neg_distrib] at he
  linarith

end
end R17

end

/-! ## R17.DropBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {d:ℕ}

structure DensityError (β:X d→ℝ) (D:ℝ) where
  integrable : Integrable β volume
  scale : ℝ
  scale_pos : 0< scale
  scale_le : scale≤1
  anchor : X d
  support_diameter : ∀x∈Function.support β,dist x anchor≤ D*scale
  zero_mass : scale<1 → ∫x,β x ∂volume=0

def errorCost {β:X d→ℝ} {D:ℝ} (E:DensityError β D):ℝ :=
  Real.sqrt E.scale*(∫x,|β x| ∂volume)

/-- True error pairing against a real bounded Hölder kernel. The
scale-one errors pay the size bound, and all smaller errors use their
actual zero integral. -/
theorem density_error_cost {T β:X d→ℝ} {D L B:ℝ}
    (E:DensityError β D) (hD:0≤ D) (hL:0≤ L) (hB:0≤ B)
    (hTm:Measurable T) (hsize:∀x,|T x|≤ B)
    (hhold:∀x y,|T x-T y|≤ L*Real.sqrt (dist x y)) :
    Integrable (fun x=>T x*β x) volume ∧
      |∫x,T x*β x ∂volume|≤ max B (L*Real.sqrt D)*errorCost E := by
  have hI:=bounded_density_pair hTm E.integrable (S:=Set.univ)
    (fun _ _=>mem_univ _) hB (fun x _=>hsize x)
  refine ⟨hI.1,?_⟩
  have hmass:0≤∫x,|β x| ∂volume:=integral_nonneg fun _=>abs_nonneg _
  by_cases hh:E.scale<1
  · let S:=insert E.anchor (Function.support β)
    have hdist : ∀x∈S, dist x (E.anchor)≤ D*E.scale := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl|hx
      · rw [dist_self]
        exact mul_nonneg hD E.scale_pos.le
      · exact E.support_diameter x hx
    have H:=sqrt_holder_cancellation hTm E.integrable (E.zero_mass hh)
      (S:=S) (subset_insert _ _) ⟨E.anchor,mem_insert _ _⟩ hL
      (mul_nonneg hD E.scale_pos.le) hdist hhold
    rw [Real.sqrt_mul hD] at H
    unfold errorCost
    exact H.trans (by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right B (L*Real.sqrt D))
        (mul_nonneg (Real.sqrt_nonneg E.scale) hmass)])
  · have he:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt hh)
    refine hI.2.trans ?_
    unfold errorCost
    rw [he,Real.sqrt_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hmass

/-- Receiver within a genuine local domain: outside Ω the swept kernel
vanishes, so the decomposition is needed only on Ω. In particular no
false global-gradient decomposition is introduced. -/
theorem local_density_error_lower {ι:Type*} [Fintype ι]
    {T σ H:X d→ℝ} (β:ι→X d→ℝ) {D L B:ℝ}
    (E:∀i,DensityError (β i) D) (hD:0≤ D) (hL:0≤ L) (hB:0≤ B)
    (hTm:Measurable T) (hsize:∀x,|T x|≤ B)
    (hhold:∀x y,|T x-T y|≤ L*Real.sqrt (dist x y))
    (hTn:∀x,0≤ T x) (hσn:∀x,0≤σ x) (hσ:Integrable σ volume)
    {Ω:Set (X d)} (hTs:Function.support T⊆Ω)
    (hdec:∀x∈Ω,H x=σ x+∑i,β i x):
    -(max B (L*Real.sqrt D)*∑ i,errorCost (E i))≤∫ x,H x*T x ∂volume := by
  have hIσ:Integrable (fun x=>T x*σ x) volume :=
    (bounded_density_pair hTm hσ (S:=Set.univ) (fun _ _=>mem_univ _) hB
      (fun x _=>hsize x)).1
  have hE i:=density_error_cost (E i) hD hL hB hTm hsize hhold
  have Hmain := finite_error_lower T σ β hTn hσn hIσ (fun i=>(hE i).1)
    (fun i=>max B (L*Real.sqrt D)*errorCost (E i)) (fun i=>(hE i).2)
  rw [←mul_sum] at Hmain
  refine Hmain.trans_eq ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change T x*(σ x+∑ i,β i x)=H x*T x
  by_cases hx:x∈Ω
  · rw [hdec x hx,mul_comm]
  · have hT0 : T x=0 := not_not.mp (fun hn=>hx (hTs hn))
    simp [hT0]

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

/-! ## R17.DyadicHats -/

@[expose] public section

namespace R17
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

/-- The genuine one-dimensional piecewise-linear hat. -/
def hat (x : ℝ) : ℝ := max 0 (1-|x|)

lemma hat_nonneg (x:ℝ) : 0≤ hat x := le_max_left _ _
lemma hat_le_one (x:ℝ) : hat x≤1 := by
  apply max_le (by norm_num)
  linarith [abs_nonneg x]
lemma hat_eq_zero_of_one_le_abs {x:ℝ} (h:1≤|x|) : hat x=0 := by
  unfold hat
  rw [max_eq_left]
  linarith

/-- Exact adjacent-scale hat refinement, for every real argument. This is
literal interpolation, not a stipulated partition identity. -/
theorem hat_dyadic_refine (x:ℝ) :
    hat x=hat (2*x)+(1/2:ℝ)*hat (2*x-1)+(1/2:ℝ)*hat (2*x+1) := by
  have hneg : ∀ y:ℝ,hat (-y)=hat y := by intro y; simp [hat,abs_neg]
  suffices h : ∀ x:ℝ,0≤ x → hat x=hat (2*x)+(1/2:ℝ)*hat (2*x-1)+(1/2:ℝ)*hat (2*x+1) by
    by_cases hx:0≤ x
    · exact h x hx
    · have H:=h (-x) (by linarith)
      rw [hneg,show 2*(-x)=-(2*x) by ring,
        show -(2*x)-1=-(2*x+1) by ring,
        show -(2*x)+1=-(2*x-1) by ring,hneg,hneg,hneg] at H
      linarith
  intro y hy
  have hz : hat (2*y+1)=0 := by
    apply hat_eq_zero_of_one_le_abs
    rw [abs_of_nonneg (by linarith : 0≤2*y+1)]
    linarith
  rw [hz,mul_zero,add_zero]
  by_cases h1 : y≤1/2
  · have hA : hat y=1-y := by
      rw [hat,abs_of_nonneg hy,max_eq_right (by linarith)]
    have hB : hat (2*y)=1-2*y := by
      rw [hat,abs_of_nonneg (by linarith : 0≤2*y),max_eq_right (by linarith)]
    have hC : hat (2*y-1)=2*y := by
      rw [hat,abs_of_nonpos (by linarith : 2*y-1≤0)]
      rw [max_eq_right (by linarith)]
      ring
    rw [hA,hB,hC];ring
  · by_cases h2:y≤1
    · have hA : hat y=1-y := by
        rw [hat,abs_of_nonneg hy,max_eq_right (by linarith)]
      have hB : hat (2*y)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y)]
        linarith
      have hC : hat (2*y-1)=2-2*y := by
        rw [hat,abs_of_nonneg (by linarith : 0≤2*y-1)]
        rw [max_eq_right (by linarith)]
        ring
      rw [hA,hB,hC];ring
    · have hA : hat y=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg hy];linarith
      have hB : hat (2*y)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y)];linarith
      have hC : hat (2*y-1)=0 := by
        apply hat_eq_zero_of_one_le_abs
        rw [abs_of_nonneg (by linarith : 0≤2*y-1)];linarith
      rw [hA,hB,hC];ring

/-- The two nonzero hats at any real grid phase sum to exactly one. -/
theorem hat_partition_two {x:ℝ} (hx0:0≤ x) (hx1:x≤1) :
    hat x+hat (x-1)=1 := by
  rw [hat,hat,abs_of_nonneg hx0,abs_of_nonpos (by linarith : x-1≤0)]
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

/-- Outside the two integer neighbors of the floor, every real grid hat
is zero. -/
theorem hat_grid_zero_other (x:ℝ) (p:ℤ)
    (hp : p ≠ ⌊x⌋) (hp' : p ≠ ⌊x⌋+1) : hat (x-(p:ℝ))=0 := by
  apply hat_eq_zero_of_one_le_abs
  have h0 : (⌊x⌋:ℝ)≤ x := Int.floor_le x
  have h1 : x<(⌊x⌋:ℝ)+1 := Int.lt_floor_add_one x
  by_cases hh:p<⌊x⌋
  · have hq : p+1≤⌊x⌋ := hh
    have hq' : (p:ℝ)+1≤(⌊x⌋:ℝ) := by exact_mod_cast hq
    rw [abs_of_nonneg (by linarith : 0≤ x-(p:ℝ))]
    linarith
  · have hq : ⌊x⌋+2≤ p := by omega
    have hq' : (⌊x⌋:ℝ)+2≤(p:ℝ) := by exact_mod_cast hq
    rw [abs_of_nonpos (by linarith : x-(p:ℝ)≤0)]
    linarith

theorem hat_grid_partition_finset (x:ℝ) (F:Finset ℤ)
    (h0 : ⌊x⌋∈F) (h1 : ⌊x⌋+1∈F) :
    ∑ p∈F,hat (x-(p:ℝ))=1 := by
  have hsub : ({⌊x⌋,⌊x⌋+1}:Finset ℤ)⊆F := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  rw [←sum_subset hsub (fun p hp hpn=>hat_grid_zero_other x p
    (by intro he;apply hpn;simp [he]) (by intro he;apply hpn;simp [he]))]
  rw [sum_insert (by simp),sum_singleton]
  have H:=hat_partition_two (x:=x-(⌊x⌋:ℝ)) (by linarith [Int.floor_le x])
    (by linarith [Int.lt_floor_add_one x])
  push_cast
  convert H using 1 <;> congr 1 <;> ring

end
end R17

end

/-! ## R17.TensorHats -/

@[expose] public section

namespace R17
open Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

def childShift (j:Fin 3):ℤ := if j=0 then -1 else if j=1 then 0 else 1
def childWeight (j:Fin 3):ℝ := if j=1 then 1 else 1/2
lemma childWeight_pos (j:Fin 3):0< childWeight j := by unfold childWeight;split_ifs <;> norm_num
lemma childShift_abs_le (j:Fin 3):|((childShift j:ℤ):ℝ)|≤1 := by
  fin_cases j <;> norm_num [childShift]

/-- Literal scaled 1D hat refinement at every real point. -/
theorem hat_scaled_refine {s:ℝ} (hs:s≠0) (p:ℤ) (x:ℝ) :
    hat (x/s-p)=∑ j:Fin 3, childWeight j*hat (x/(s/2)-((2*p+childShift j:ℤ):ℝ)) := by
  rw [Fin.sum_univ_three]
  have h0 : (0:Fin 3) ≠ 1 := by decide
  have h1 : (1:Fin 3) ≠ 0 := by decide
  have h2 : (2:Fin 3) ≠ 0 := by decide
  have h3 : (2:Fin 3) ≠ 1 := by decide
  simp [childWeight,childShift,h0,h1,h2,h3,Int.cast_add,Int.cast_mul]
  have h : x/(s/2)=2*(x/s) := by field_simp <;> ring
  rw [h]
  have ha : 2*(x/s)-(2*(p:ℝ)+(-1))=2*(x/s-p)+1 := by ring
  have hb : 2*(x/s)-(2*(p:ℝ))=2*(x/s-p) := by ring
  have hc : 2*(x/s)-(2*(p:ℝ)+1)=2*(x/s-p)-1 := by ring
  rw [ha,hb,hc]
  linarith [hat_dyadic_refine (x/s-p)]

/-- The actual multidimensional product hat of source §4.1. -/
def tensorHat {d:ℕ} (s:ℝ) (p:Fin d→ℤ) (x:X d):ℝ :=
    ∏ i,hat (x i/s-p i)

def fineChild {d:ℕ} (p:Fin d→ℤ) (j:Fin d→Fin 3):Fin d→ℤ :=
  fun i=>2*p i+childShift (j i)
def fineWeight {d:ℕ} (j:Fin d→Fin 3):ℝ := ∏ i,childWeight (j i)

theorem tensorHat_nonneg {d:ℕ} (s:ℝ) (p:Fin d→ℤ) (x:X d) :
    0≤ tensorHat s p x :=
  prod_nonneg (fun _ _=>hat_nonneg _)

theorem fineWeight_nonneg {d:ℕ} (j:Fin d→Fin 3):0≤ fineWeight j :=
  prod_nonneg (fun _ _=>(childWeight_pos _).le)

/-- Exact tensor-product adjacent-level refinement, not an abstract λ
hypothesis. Every fine child center has the source interpolation weight. -/
theorem tensorHat_refine {d:ℕ} {s:ℝ} (hs:s≠0) (p:Fin d→ℤ) (x:X d) :
    tensorHat s p x=∑ j:Fin d→Fin 3, fineWeight j*tensorHat (s/2) (fineChild p j) x := by
  unfold tensorHat
  simp_rw [hat_scaled_refine hs (p _) (x _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro j hj
  simp only [fineWeight,fineChild,prod_mul_distrib]

/-- Fine-level hat nonzero implies parent hat nonzero. Hence the
topological support of the fine hat lies in the topological support of
the true parent, used for genuine zero-mass cancellations. -/
theorem fineHat_support_subset {d:ℕ} {s:ℝ} (hs:0< s) (p:Fin d→ℤ)
    (j:Fin d→Fin 3) :
    Function.support (tensorHat (s/2) (fineChild p j)) ⊆
      Function.support (tensorHat s p) := by
  intro x hx
  change (∏ i,hat (x i/(s/2)-(fineChild p j i)))≠0 at hx
  change (∏ i,hat (x i/s-p i))≠0
  apply prod_ne_zero_iff.mpr
  intro i hi
  have hn := (prod_ne_zero_iff.mp hx) i hi
  have hf : |x i/(s/2)-(fineChild p j i)|<1 := by
    by_contra! H
    exact hn (hat_eq_zero_of_one_le_abs H)
  have he : x i/s-p i=(1/2:ℝ)*(x i/(s/2)-(fineChild p j i))+
      (1/2:ℝ)*(childShift (j i):ℤ) := by
    dsimp [fineChild];push_cast;field_simp [hs.ne'];ring
  have hh : |x i/s-p i|<1 := by
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    nlinarith [childShift_abs_le (j i)]
  unfold hat
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hh) (le_max_right _ _))

theorem fineHat_tsupport_subset {d:ℕ} {s:ℝ} (hs:0< s) (p:Fin d→ℤ)
    (j:Fin d→Fin 3) :
    tsupport (tensorHat (s/2) (fineChild p j))⊆tsupport (tensorHat s p) :=
  closure_mono (fineHat_support_subset hs p j)

end
end R17

end

/-! ## R17.GridPartition -/

@[expose] public section

namespace R17
open Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Actual finite tensor-product grid partition on every x when the
coordinate boxes contain its two neighboring integers. The finite family
can be chosen uniformly on any bounded support. -/
theorem tensorHat_partition_finite {d:ℕ} (s:ℝ) (F:Fin d→Finset ℤ)
    (x:X d) (h0:∀ i,⌊x i/s⌋∈F i) (h1:∀i,⌊x i/s⌋+1∈F i):
    ∑ p∈Fintype.piFinset F,tensorHat s p x=1 := by
  unfold tensorHat
  rw [←Finset.prod_univ_sum F (fun i j=>hat (x i/s-(j:ℝ)))]
  simp_rw [hat_grid_partition_finset _ _ (h0 _) (h1 _)]
  simp

/-- Every actual tensor-grid hat has support in the coordinate cell
expanded by one mesh width. -/
theorem tensorHat_support_coordinate {d:ℕ} {s:ℝ} (hs:0< s)
    {p:Fin d→ℤ} {x:X d} (hx:tensorHat s p x≠0) :
    ∀i,|x i-s*(p i:ℝ)|< s := by
  intro i
  have h : hat (x i/s-p i)≠0:=by
    exact (prod_ne_zero_iff.mp hx) i (mem_univ _)
  have ht : |x i/s-p i|<1 := by by_contra! hn;exact h (hat_eq_zero_of_one_le_abs hn)
  have hEq : x i-s*(p i:ℝ)=s*(x i/s-p i):=by field_simp <;> ring
  rw [hEq,abs_mul,abs_of_pos hs]
  simpa using mul_lt_mul_of_pos_left ht hs

/-- Exact parent-grid column sum from the true parent hats evaluated at a
fine lattice point, not a stochastic hypothesis. -/
theorem actual_interpolation_column {d:ℕ} (s:ℝ) (F:Fin d→Finset ℤ)
    (q:Fin d→ℤ) (h0:∀ i,⌊((s/2)*(q i:ℝ))/s⌋∈F i)
    (h1:∀ i,⌊((s/2)*(q i:ℝ))/s⌋+1∈F i):
    ∑ p∈Fintype.piFinset F,tensorHat s p
      (WithLp.toLp 2 (fun i=>(s/2)*(q i:ℝ)))=1 := by
  apply tensorHat_partition_finite
  · simpa only [PiLp.toLp_apply] using h0
  · simpa only [PiLp.toLp_apply] using h1

end
end R17

end

/-! ## R17.HatLipschitz -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}

lemma hat_lipschitz : LipschitzWith 1 hat := by
  have H:LipschitzWith 1 (fun t:ℝ=>1-|t|):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show 1-|x|-(1-|y|)=-(|x|-|y|) by ring,abs_neg,
      NNReal.coe_one,one_mul,Real.dist_eq]
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  exact H.const_max 0

lemma coordinate_scaled_hat_lipschitz {s:ℝ} (hs:0< s) (p:Fin d→ℤ) (i:Fin d) :
    LipschitzWith ⟨s⁻¹,inv_nonneg.mpr hs.le⟩ (fun x:X d=>hat (x i/s-p i)) := by
  have H : LipschitzWith ⟨s⁻¹,inv_nonneg.mpr hs.le⟩ (fun x:X d=>x i/s-(p i:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show x i/s-↑(p i)-(y i/s-↑(p i))=(x i-y i)/s by ring,
      abs_div,abs_of_pos hs,div_eq_inv_mul,dist_eq_norm]
    have H:=PiLp.norm_apply_le (x-y) i
    change |x i-y i|≤‖x-y‖ at H
    exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hs.le)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hat_lipschitz.dist_le_mul (x i/s-(p i:ℝ)) (y i/s-(p i:ℝ))
  rw [NNReal.coe_one,one_mul] at h
  exact h.trans (H.dist_le_mul x y)

set_option backward.isDefEq.respectTransparency false in
/-- Actual d-dimensional hat Lipschitz constant d/s, obtained by
multiplying the normalized coordinate hats (each between zero and one). -/
theorem tensorHat_lipschitz {s:ℝ} (hs:0< s) (p:Fin d→ℤ) :
    LipschitzWith (d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)) (tensorHat s p) := by
  let L:ℝ≥0:=⟨s⁻¹,inv_nonneg.mpr hs.le⟩
  let φ:Fin d→X d→ℝ:=fun i x=>hat (x i/s-p i)
  have hφ (i:Fin d): LipschitzWith L (φ i):=coordinate_scaled_hat_lipschitz hs p i
  have hbound (A:Finset (Fin d)) (x:X d):0≤∏ i∈A,φ i x ∧ ∏i∈A,φ i x≤1:=by
    exact ⟨prod_nonneg (fun i _=>hat_nonneg _),prod_le_one₀ (fun i _=>hat_nonneg _)
      (fun i _=>hat_le_one _)⟩
  have hProd : ∀ A:Finset (Fin d),LipschitzWith (A.card • L) (fun x=>∏i∈A,φ i x) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [card_empty,zero_nsmul,prod_empty]
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp
    | insert i A hi ih =>
      have H:=bounded_lipschitz_mul (F:=1) (G:=1) (hφ i) ih
        (fun x=>by
          change ‖hat (x i/s-p i)‖≤1
          rw [Real.norm_of_nonneg (hat_nonneg _)]
          exact hat_le_one _)
        (fun x=>by rw [Real.norm_of_nonneg (hbound A x).1];exact (hbound A x).2)
      simp only [one_mul] at H
      rw [card_insert_of_notMem hi,add_nsmul,one_nsmul]
      simpa [prod_insert hi] using H
  have H:=hProd univ
  have he : tensorHat s p = (fun x => ∏ i,φ i x) := by funext x; unfold tensorHat φ; rfl
  rw [he]
  rw [card_univ,Fintype.card_fin] at H
  change LipschitzWith (d • L) (fun x => ∏ i,φ i x)
  exact H

/-- A finite subfamily of actual hats has total weight at most one.
Complete partition for arbitrary positions comes from adding the two
true neighboring coordinates to the finite rectangular grid. -/
theorem finite_tensorHats_subpartition (s:ℝ) (P:Finset (Fin d→ℤ)) (x:X d):
    ∑ p∈P,tensorHat s p x≤1 := by
  let F:Fin d→Finset ℤ:=fun i=>P.image (fun p=>p i)∪{⌊x i/s⌋,⌊x i/s⌋+1}
  have hsub:P⊆Fintype.piFinset F:=by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_union_left _ (mem_image_of_mem _ hp)
  have h0:∀i,⌊x i/s⌋∈F i:=fun i=>mem_union_right _ (mem_insert_self _ _)
  have h1:∀i,⌊x i/s⌋+1∈F i:=fun i=>mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>tensorHat_nonneg s p x)).trans_eq
    (tensorHat_partition_finite s F x h0 h1)

/-- At most 2^d actual product hats are active at any point. This is
not a bound on topological boundary cells, but on nonzero hats, which
is the correct count for their actual ae gradients. -/
theorem finite_active_hats_card (s:ℝ) (P:Finset (Fin d→ℤ)) (x:X d):
    (P.filter fun p=>tensorHat s p x≠0).card≤2^d := by
  let F:Fin d→Finset ℤ:=fun i=>{⌊x i/s⌋,⌊x i/s⌋+1}
  have hsub:(P.filter fun p=>tensorHat s p x≠0)⊆Fintype.piFinset F:=by
    intro p hp
    have hh := (mem_filter.mp hp).2
    rw [Fintype.mem_piFinset]
    intro i
    have hn:hat (x i/s-p i)≠0:=(prod_ne_zero_iff.mp hh) i (mem_univ _)
    by_contra hp'
    have h₀:p i≠⌊x i/s⌋:=by
      intro h;apply hp';dsimp [F];rw [h];exact mem_insert_self _ _
    have h₁:p i≠⌊x i/s⌋+1:=by
      intro h;apply hp';dsimp [F];rw [h];exact mem_insert_of_mem (mem_singleton_self _)
    exact hn (hat_grid_zero_other _ _ h₀ h₁)
  refine (card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hF (i:Fin d):(F i).card=2:=by
    dsimp [F]
    rw [card_insert_of_notMem,card_singleton]
    simp
  simp_rw [hF]
  simp

end
end R17

end
