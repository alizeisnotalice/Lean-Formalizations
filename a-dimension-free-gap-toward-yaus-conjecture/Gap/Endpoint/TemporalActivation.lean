module

public import Gap.Endpoint.ActivationDensity
public import Gap.Moving.ScaleRates
public import Mathlib.Topology.Order.ProjIcc

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Moving
open scoped Topology ENNReal

/-- The exact average of the elementary near-zero majorant (B t) for
the physical saturated heat scale. -/
theorem scaleAverage_linear_upper {m : ℝ → ℝ} {B t : ℝ} (ht : 0 < t)
    (hInt : IntegrableOn (fun l => m l / l^97) (Ioi t))
    (hm : ∀ l > t, m l ≤ B * l) :
    scaleAverage m t ≤ (96/95) * B * t := by
  have hB : IntegrableOn (fun l : ℝ => B*l^(-96 : ℝ)) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-96 : ℝ) < -1) ht).const_mul B
  have hle : (∫ l in Ioi t, m l / l^97) ≤ B * ∫ l in Ioi t, l^(-96 : ℝ) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hInt hB measurableSet_Ioi
    intro l hl
    have hpos := ht.trans hl
    have hpow : l^(-96 : ℝ) = (l^96)⁻¹ := by
      simpa using (div_pow_eq_rpow_neg hpos 96).symm
    rw [hpow]
    refine (div_le_div_of_nonneg_right (hm l hl) (by positivity : 0 ≤ l^97)).trans_eq ?_
    field_simp [hpos.ne']
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-96 : ℝ) < -1) ht] at hle
  have h' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 96*t^96 by positivity)
  refine h'.trans_eq ?_
  have he : t ^ ((-96 : ℝ)+1) = (t^95)⁻¹ := by
    rw [show (-96 : ℝ)+1 = -((95 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [he]
  field_simp [ht.ne']
  ring

/-- The crossing interval uses only the scale on the positive bounded
time window. This avoids an extension assumption at larger heat times. -/
theorem logTime_crossing_lower_on
    (v : ℝ → ℝ) {T a b s speed : ℝ} (hs : 0 < s) (hab : a ≤ b)
    (hbT : Real.exp b ≤ T) (hspeed : 0 < speed)
    (hV : ∀ z ∈ Icc a b, 0 < v (Real.exp z))
    (hCont : ContinuousOn (fun z => Real.log (v (Real.exp z)/s)) (Icc a b))
    (ha : v (Real.exp a) ≤ s) (hb : 2*s ≤ v (Real.exp b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      Real.log (v (Real.exp y)/s) - Real.log (v (Real.exp x)/s) ≤ speed*(y-x)) :
    ENNReal.ofReal (Real.log 2/speed) ≤ logTime T {t | s ≤ v t ∧ v t ≤ 2*s} := by
  let c := projIcc a b hab
  let L := fun z => Real.log (v (Real.exp z)/s)
  let F := fun z => L (c z).val
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp hCont).comp continuous_projIcc
  have hFL (z : ℝ) (hz : z ∈ Icc a b) : F z = L z := by
    unfold F c
    exact congrArg L (congrArg Subtype.val (projIcc_of_mem hab hz))
  have hFa : F a ≤ 0 := by
    rw [hFL a (left_mem_Icc.mpr hab), ← Real.log_one]
    exact Real.log_le_log (div_pos (hV a (left_mem_Icc.mpr hab)) hs)
      ((div_le_iff₀ hs).2 (by simpa using ha))
  have hFb : Real.log 2 ≤ F b := by
    rw [hFL b (right_mem_Icc.mpr hab)]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hs).2 hb)
  have hDiff (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      F y-F x ≤ speed*(y-x) := by
    rw [hFL x hx,hFL y hy]
    exact hLip x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨l,r,hl,hr,hlen,hband⟩ :=
    exists_interval_in_crossed_band F hF hab hlog hspeed hFa hFb hDiff
  have hlr : l ≤ r := by
    rw [sub_zero] at hlen
    linarith only [hlen, div_nonneg hlog.le hspeed.le]
  have hContained : Icc (Real.exp l) (Real.exp r) ⊆ {t | s ≤ v t ∧ v t ≤ 2*s} := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc hlr Real.continuous_exp.continuousOn ht
    have hzab : z ∈ Icc a b := ⟨hl.1.trans hz.1,hz.2.trans hr.2⟩
    have h := hband hz
    change F z ∈ Icc 0 (Real.log 2) at h
    rw [show F z = _ from hFL z hzab] at h
    have hpos := div_pos (hV z hzab) hs
    have hlo : (1 : ℝ) ≤ v (Real.exp z)/s :=
      (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 1) hpos).1 (by simpa using h.1)
    have hhi : v (Real.exp z)/s ≤ 2 :=
      (Real.log_le_log_iff hpos (by norm_num)).1 h.2
    exact ⟨by simpa using (le_div_iff₀ hs).1 hlo,(div_le_iff₀ hs).1 hhi⟩
  have hlogT : logTime T (Icc (Real.exp l) (Real.exp r)) = ENNReal.ofReal (r-l) :=
    logTime_Icc_exp hlr ((Real.exp_le_exp.mpr hr.2).trans hbT)
  exact (ENNReal.ofReal_le_ofReal (by simpa using hlen)).trans
    (hlogT.ge.trans (measure_mono hContained))

/-- The activation time lower bound from the genuine log derivative,
terminal crossing, and any near-zero linear majorant. The linear
majorant affects the initial time only. -/
theorem logTime_crossing_of_derivative
    (v : ℝ → ℝ) {T s K speed : ℝ} (hT : 0 < T) (hs : 0 < s) (hK : 0 ≤ K)
    (hspeed : 0 < speed)
    (hPos : ∀ t ∈ Ioc 0 T, 0 < v t)
    (hBound : ∀ t ∈ Ioc 0 T, v t ≤ K*t)
    (hD : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ v t)
    (hSpeed : ∀ t ∈ Ioc 0 T, t * deriv (fun r => Real.log (v r)) t ≤ speed)
    (hCross : 2*s ≤ v T) :
    ENNReal.ofReal (Real.log 2/speed) ≤ logTime T {t | s ≤ v t ∧ v t ≤ 2*s} := by
  let t₀ := min (T/2) (s/(K+1))
  have ht₀ : 0 < t₀ := lt_min (half_pos hT) (div_pos hs (by positivity))
  have ht₀T : t₀ ≤ T := (min_le_left _ _).trans (half_le_self hT.le)
  let a := Real.log t₀
  let b := Real.log T
  have hab : a ≤ b := Real.log_le_log ht₀ ht₀T
  have ha : Real.exp a = t₀ := Real.exp_log ht₀
  have hb : Real.exp b = T := Real.exp_log hT
  have hz (z : ℝ) (hz : z ∈ Icc a b) : Real.exp z ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.exp_le_exp.mpr hz.2).trans_eq hb⟩
  have hInit : v (Real.exp a) ≤ s := by
    rw [ha]
    refine (hBound t₀ ⟨ht₀,ht₀T⟩).trans ?_
    have h0 := mul_le_mul_of_nonneg_left (min_le_right (T/2) (s/(K+1))) hK
    refine h0.trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < K+1)).2 (by linarith only [hs])
  let L := fun z => Real.log (v (Real.exp z)/s)
  have hDL (z : ℝ) (hz' : z ∈ Icc a b) :
      HasDerivAt L
        (deriv (fun r => Real.log (v r)) (Real.exp z) * Real.exp z) z := by
    let r := Real.exp z
    have hV := hPos r (hz z hz')
    have hd := ((hD r (hz z hz')).hasDerivAt.log hV.ne')
    have hd' : HasDerivAt (fun u => Real.log (v u)) (deriv (fun u => Real.log (v u)) r) r :=
      hd.deriv ▸ hd
    have hComp := (hd'.comp z (Real.hasDerivAt_exp z)).sub_const (Real.log s)
    change HasDerivAt (fun y => Real.log (v (Real.exp y))-Real.log s) _ z at hComp
    refine hComp.congr_of_eventuallyEq ?_
    have hVC := ((hD r (hz z hz')).continuousAt.comp (Real.continuous_exp.continuousAt (x := z)))
    filter_upwards [hVC.eventually (lt_mem_nhds hV)] with y hy
    exact Real.log_div hy.ne' hs.ne'
  have hCont : ContinuousOn L (Icc a b) := fun z hz => (hDL z hz).continuousAt.continuousWithinAt
  have hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → L y-L x ≤ speed*(y-x) := by
    let F := fun z => speed*z-L z
    have hF (z : ℝ) (hz' : z ∈ Icc a b) :
        HasDerivAt F (speed-deriv (fun r => Real.log (v r)) (Real.exp z)*Real.exp z) z := by
      change HasDerivAt ((fun y => speed*y)-L) _ z
      simpa only [id, mul_one] using ((hasDerivAt_id z).const_mul speed).sub (hDL z hz')
    have hMono : MonotoneOn F (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun z hz => (hF z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hF z (interior_subset hz)).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [(hF z (interior_subset hz)).deriv, sub_nonneg, mul_comm]
        exact hSpeed _ (by exact ⟨Real.exp_pos _, (Real.exp_le_exp.mpr (interior_subset hz).2).trans_eq hb⟩)
    intro x hx y hy hxy
    have hh := hMono hx hy hxy
    dsimp only [F] at hh
    linarith only [hh]
  exact logTime_crossing_lower_on v hs hab hb.le hspeed (fun z hz' => hPos _ (hz z hz'))
    hCont hInit (hb ▸ hCross) hLip

end YauGap.Endpoint
