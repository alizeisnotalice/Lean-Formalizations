module
public import R552.ActualSmallForwardGeometry
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardGapInterval {n : ℕ} (j : Fin (n+1)) : Set ℝ := Ioo (j.val:ℝ) (j.val+1:ℝ)
def smallForwardAngle {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) (t : ℝ) : ℝ :=
  uniformBoundaryAngle (p:ℝ) (2*Real.pi*(t-j.val))
def smallForwardBoundaryF (n : ℕ) (hn : 0<n) (p : StrictExponent) (t : ℝ) : ℝ :=
  if h : ⌊t⌋₊<n+1 then actualToothAngleInverse n hn p ⟨⌊t⌋₊,h⟩
    (smallForwardAngle p ⟨⌊t⌋₊,h⟩ t) else 0

theorem smallForwardBoundaryF_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    smallForwardBoundaryF n hn p t=actualToothAngleInverse n hn p j (smallForwardAngle p j t) := by
  have hJ := Nat.floor_eq_on_Ico j.val t ⟨ht.1.le,ht.2⟩
  unfold smallForwardBoundaryF
  rw [dif_pos (hJ ▸ j.isLt)]
  have hj : (⟨⌊t⌋₊,hJ ▸ j.isLt⟩:Fin (n+1))=j := Fin.ext hJ
  rw [hj]

theorem smallForward_gap_scale {n : ℕ} (j : Fin (n+1)) {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    2*Real.pi*(t-j.val)∈Ioo (0:ℝ) (2*Real.pi) := by
  constructor
  · exact mul_pos (by positivity) (sub_pos.mpr ht.1)
  · have H : t-j.val<1 := by linarith [ht.2]
    nlinarith [mul_lt_mul_of_pos_left H (show 0<2*Real.pi by positivity)]

theorem smallForward_gap_angle_mem {n : ℕ} (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈smallForwardGapInterval j) : smallForwardAngle p j t∈toothAngleInterval := by
  simpa [smallForwardAngle,toothAngleInterval,neg_div] using abs_lt.mp
    (actual_uniformBoundaryAngle_range p.2 (smallForward_gap_scale j ht))

theorem smallForward_boundary_gap {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈smallForwardGapInterval j) : toothGap n p (smallForwardBoundaryF n hn p t) := by
  rw [smallForwardBoundaryF_eq hn p j ht]
  exact actual_toothGap_between_nodes p j (actual_toothAngleInverse_right hn p j (smallForward_gap_angle_mem p j ht)).1

theorem smallForwardPhysical_boundary_limit {n : ℕ} (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    Tendsto (smallForwardPhysical p) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝 (uniformBoundaryMap (p:ℝ) (2*Real.pi*(t-j.val)) + ((j.val:ℝ)*uniformPeriod (p:ℝ):ℝ))) := by
  let u (z : ℂ) := (2*Real.pi:ℝ)*(z-(j.val:ℝ))
  have hU : Tendsto u (𝓝[upperHalfPlane] (t:ℂ)) (𝓝[upperHalfPlane] (2*Real.pi*(t-j.val):ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    have H : Continuous u := continuous_const.mul (continuous_id.sub continuous_const)
    refine ⟨?_,?_⟩
    · simpa [u,Complex.ofReal_mul,Complex.ofReal_sub] using (H.tendsto (t:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0<(u z).im
      simp [u,Complex.mul_im,Complex.sub_im,Real.pi_pos,show 0<z.im from hz]
  have H := ((actual_uniformMap_boundary_limit p.2 (smallForward_gap_scale j ht)).comp hU).add_const
    (((j.val:ℝ)*uniformPeriod (p:ℝ):ℝ):ℂ)
  apply H.congr'
  filter_upwards with z
  have he : ((2*Real.pi:ℝ):ℂ)*z=u z+((j.val:ℝ)*(2*Real.pi):ℝ) := by unfold u; push_cast; ring
  unfold smallForwardPhysical
  rw [he]
  have h := actual_uniformMap_int_period (p:ℝ) (u z) (j.val:ℤ)
  rw [Int.cast_natCast] at h
  exact h.symm

theorem smallForward_boundary_arc_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    uniformBoundaryMap (p:ℝ) (2*Real.pi*(t-j.val)) + ((j.val:ℝ)*uniformPeriod (p:ℝ):ℝ)=
    toothBoundaryMap n p (smallForwardBoundaryF n hn p t) := by
  rw [actual_uniform_boundary_arc p.2 (smallForward_gap_scale j ht),
      actual_tooth_boundary_arc p (smallForward_boundary_gap hn p j ht)]
  have hS := (actual_toothAngleInverse_right hn p j (smallForward_gap_angle_mem p j ht))
  rw [smallForwardBoundaryF_eq hn p j ht,actual_rootsBefore_gap_rank p j hS.1,hS.2]
  unfold smallForwardAngle toothCenter uniformPeriod
  push_cast
  ring

theorem smallForwardF_boundary_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    (j : Fin (n+1)) {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    Tendsto (actualComparisonF n hn p) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (smallForwardBoundaryF n hn p t:ℂ)) := by
  have H := smallForwardPhysical_boundary_limit p j ht
  rw [smallForward_boundary_arc_eq hn p j ht] at H
  have hV : Tendsto (smallForwardPhysical p) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝[actualToothDomain n p] (toothBoundaryMap n p (smallForwardBoundaryF n hn p t))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨H,?_⟩
    have hE : ∀ᶠ w : ℂ in 𝓝[upperHalfPlane] (t:ℂ), w.re∈Ioo 0 (n+1:ℝ) := by
      have hj : (j.val:ℝ)<n+1 := by exact_mod_cast j.isLt
      have hj1 : (j.val:ℝ)+1≤n+1 := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
      exact (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem
        (isOpen_Ioo.mem_nhds ⟨(show 0≤(j.val:ℝ) by positivity).trans_lt ht.1,ht.2.trans_le hj1⟩)
    filter_upwards [hE,self_mem_nhdsWithin] with w hw hy
    exact smallForwardPhysical_domain p hp.le hy hw.1.le hw.2.le
  exact (actualToothInverse_boundary_limit hn p (smallForward_boundary_gap hn p j ht)).comp hV

def smallForwardBoundaryD (n : ℕ) (hn : 0<n) (p : StrictExponent) (t : ℝ) : ℝ :=
  ‖toothBoundaryValue n p (periodicExp (smallForwardBoundaryF n hn p t:ℂ))‖*(uniformForcing (p:ℝ)).re*(2*Real.pi)/
    ‖uniformBoundaryValue (p:ℝ) (periodicExp ((2*Real.pi*t:ℝ):ℂ))‖

theorem smallForward_boundary_exp_eq {n : ℕ} (j : Fin (n+1)) (t : ℝ) :
    periodicExp ((2*Real.pi*t:ℝ):ℂ)=periodicExp ((2*Real.pi*(t-j.val):ℝ):ℂ) := by
  have h := periodicExp_int_period ((2*Real.pi*(t-j.val):ℝ):ℂ) (j.val:ℤ)
  rw [Int.cast_natCast] at h
  rw [←h]
  congr 1
  push_cast
  ring

theorem smallForwardBoundaryD_complex {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    toothBoundaryValue n p (periodicExp (smallForwardBoundaryF n hn p t:ℂ))*
      (uniformForcing (p:ℝ)/uniformBoundaryValue (p:ℝ) (periodicExp ((2*Real.pi*t:ℝ):ℂ))*(2*Real.pi:ℝ))=
      (smallForwardBoundaryD n hn p t:ℂ) := by
  let A := toothBoundaryValue n p (periodicExp (smallForwardBoundaryF n hn p t:ℂ))
  let B := uniformBoundaryValue (p:ℝ) (periodicExp ((2*Real.pi*t:ℝ):ℂ))
  let C := uniformForcing (p:ℝ)
  have ha : 0<A.re := actual_toothGap_boundary_re_pos p (smallForward_boundary_gap hn p j ht)
  have hb : 0<B.re := by unfold B; rw [smallForward_boundary_exp_eq j]; exact actual_uniformGap_boundary_re_pos p.2 (smallForward_gap_scale j ht)
  have ha0 : A≠0 := by intro h; rw [h,Complex.zero_re] at ha; linarith
  have hb0 : B≠0 := by intro h; rw [h,Complex.zero_re] at hb; linarith
  have harg : A.arg=B.arg := by
    change toothBoundaryAngle n p (smallForwardBoundaryF n hn p t)=B.arg
    rw [smallForwardBoundaryF_eq hn p j ht,(actual_toothAngleInverse_right hn p j (smallForward_gap_angle_mem p j ht)).2]
    unfold B smallForwardAngle uniformBoundaryAngle
    rw [←smallForward_boundary_exp_eq j t]
  have hmul : (‖B‖:ℂ)*A=(‖A‖:ℂ)*B := by
    have H := (Complex.arg_eq_arg_iff hb0 ha0).mp harg.symm
    have Hn : (‖B‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr hb0
    field_simp [Hn] at H
    linear_combination -H
  have hc : 0<C.re := uniformForcing_re_pos (by linarith [p.2])
  have hci : C.im=0 := by unfold C uniformForcing; simp [Complex.mul_im]
  have hce : C=(C.re:ℂ) := Complex.ext rfl (by simpa using hci)
  change A*(C/B*(2*Real.pi:ℝ))=(‖A‖*C.re*(2*Real.pi)/‖B‖:ℝ)
  rw [hce]
  push_cast
  field_simp [hb0,show (‖B‖:ℂ)≠0 by exact_mod_cast norm_ne_zero_iff.mpr hb0]
  linear_combination (C.re:ℂ)*hmul

theorem smallForwardF_boundary_deriv_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    (j : Fin (n+1)) {t : ℝ} (ht : t∈smallForwardGapInterval j) :
    Tendsto (deriv (actualComparisonF n hn p)) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (smallForwardBoundaryD n hn p t:ℂ)) := by
  have hF := smallForwardF_boundary_limit hn p hp j ht
  have hE : ∀ᶠ w : ℂ in 𝓝[upperHalfPlane] (t:ℂ), w.re∈Ioo 0 (n+1:ℝ) := by
    have hj1 : (j.val:ℝ)+1≤n+1 := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    exact (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem
      (isOpen_Ioo.mem_nhds ⟨(show 0≤(j.val:ℝ) by positivity).trans_lt ht.1,ht.2.trans_le hj1⟩)
  have HU : Tendsto (fun w=>periodicExp (actualComparisonF n hn p w)) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝[Metric.ball 0 1] (periodicExp (smallForwardBoundaryF n hn p t:ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(periodicExp_derivative _).continuousAt.tendsto.comp hF,?_⟩
    filter_upwards [hE,self_mem_nhdsWithin] with w hw hy
    exact mem_ball_zero_iff.mpr (periodicExp_norm_lt (smallForward_actual_range hn p hp hy hw.1.le hw.2.le).1)
  have HV : Tendsto (fun w=>periodicExp ((2*Real.pi:ℝ)*w)) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝[Metric.ball 0 1] (periodicExp ((2*Real.pi*t:ℝ):ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    have H : Continuous (fun w:ℂ=>((2*Real.pi:ℝ):ℂ)*w) := continuous_const.mul continuous_id
    refine ⟨?_,?_⟩
    · simpa [Complex.ofReal_mul,Function.comp_def] using (periodicExp_derivative _).continuousAt.tendsto.comp
        ((H.tendsto (t:ℂ)).mono_left (nhdsWithin_le_nhds (s:=upperHalfPlane)))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact mem_ball_zero_iff.mpr (periodicExp_norm_lt (by change 0<(((2*Real.pi:ℝ):ℂ)*w).im; simp [Complex.mul_im,show 0<w.im from hw,Real.pi_pos]))
  have hA := (actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit (smallForwardBoundaryF n hn p t))).comp HU
  have hB := (actual_uniformBoundaryValue_limit p.2 (periodicExp_real_unit (2*Real.pi*t))).comp HV
  have hb0 : uniformBoundaryValue (p:ℝ) (periodicExp ((2*Real.pi*t:ℝ):ℂ))≠0 := by
    rw [smallForward_boundary_exp_eq j]
    intro he
    have H := actual_uniformGap_boundary_re_pos p.2 (smallForward_gap_scale j ht)
    rw [he,Complex.zero_re] at H; linarith
  have H := hA.mul ((((tendsto_const_nhds (x:=uniformForcing (p:ℝ))).div hB hb0).mul_const ((2*Real.pi:ℝ):ℂ)))
  rw [smallForwardBoundaryD_complex hn p j ht] at H
  apply H.congr'
  filter_upwards [hE,self_mem_nhdsWithin] with w hw hy
  exact (actualComparisonF_derivative hn p hy (smallForwardPhysical_domain p hp.le hy hw.1.le hw.2.le)).deriv.symm

end R552
