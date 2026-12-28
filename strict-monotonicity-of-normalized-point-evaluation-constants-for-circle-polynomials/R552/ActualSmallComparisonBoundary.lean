module
public import R552.ActualSmallComparisonLocal
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem smallComparisonL_boundary_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {t : ℝ} (ht : toothGap n p t) :
    Tendsto (actualComparisonL n p) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (actualComparisonBoundaryL n p t:ℂ)) := by
  let θ := toothBoundaryAngle n p t
  let u := uniformAngleInverse (p:ℝ) p.2 θ
  let j := rootsBefore n p t
  have hθ : θ∈toothAngleInterval := by simpa [θ,toothAngleInterval,neg_div] using abs_lt.mp (actual_toothBoundaryAngle_range p ht)
  have hu := actual_uniformAngleInverse_right p.2 hθ
  have he : toothBoundaryMap n p t=uniformBoundaryMap (p:ℝ) u+((j:ℝ)*uniformPeriod (p:ℝ):ℝ) := by
    rw [actual_tooth_boundary_arc p ht,actual_uniform_boundary_arc p.2 hu.1]
    change ((toothCenter p j+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)=
      ((Real.pi+uniformBoundaryAngle (p:ℝ) u:ℝ):ℂ)+Complex.I*(Real.log (Real.cos (uniformBoundaryAngle (p:ℝ) u)):ℂ)+((j:ℝ)*uniformPeriod (p:ℝ):ℝ)
    rw [hu.2]
    unfold toothCenter uniformPeriod
    push_cast
    ring
  have H : Tendsto (actualToothMap n p) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝[uniformToothDomain (p:ℝ)] (toothBoundaryMap n p t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨actualToothMap_boundary_limit p ht,?_⟩
    exact smallComparison_eventually_domain hn p hp ⟨ht.1,ht.2.1⟩
  have h := uniformInverse_shifted_boundary_limit p.2 hu.1 (j:ℤ)
  rw [Int.cast_natCast] at h
  change Tendsto (uniformToothInverse (p:ℝ) p.2) (𝓝[uniformToothDomain (p:ℝ)] (uniformBoundaryMap (p:ℝ) u+((j:ℝ)*uniformPeriod (p:ℝ):ℝ))) (𝓝 ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))) at h
  rw [←he] at h
  have hh := (h.comp H).div_const ((2*Real.pi:ℝ):ℂ)
  have heq : ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))/(2*Real.pi:ℝ)=(actualComparisonBoundaryL n p t:ℂ) := by
    change ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))/(2*Real.pi:ℝ)=((j:ℝ)+u/(2*Real.pi):ℝ)
    push_cast
    field_simp [show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
    ring
  rw [heq] at hh
  exact hh

theorem smallComparisonL_boundary_deriv_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {t : ℝ} (ht : toothGap n p t) :
    Tendsto (deriv (actualComparisonL n p)) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (actualComparisonBoundaryD n p t:ℂ)) := by
  let U (z : ℂ) := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  let u := actualComparisonBoundaryU n p t
  let j := rootsBefore n p t
  have hL := (smallComparisonL_boundary_limit hn p hp ht).mul_const ((2*Real.pi:ℝ):ℂ)
  have he : (actualComparisonBoundaryL n p t:ℂ)*((2*Real.pi:ℝ):ℂ)=(u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ) := by
    change (((j:ℝ)+u/(2*Real.pi):ℝ):ℂ)*((2*Real.pi:ℝ):ℂ)=_
    push_cast
    field_simp [show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
    ring
  rw [he] at hL
  have HU : Tendsto U (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))) := by
    apply hL.congr'
    filter_upwards with z
    change U z/((2*Real.pi:ℝ):ℂ)*((2*Real.pi:ℝ):ℂ)=U z
    exact div_mul_cancel₀ _ (by exact_mod_cast (show (2*Real.pi:ℝ)≠0 from by positivity))
  have hUdom := smallComparison_eventually_domain hn p hp ⟨ht.1,ht.2.1⟩
  have hE : Tendsto (fun z=>periodicExp (U z)) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝[Metric.ball 0 1] (periodicExp (u:ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have H := (periodicExp_derivative ((u:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))).continuousAt.tendsto.comp HU
      have he := periodicExp_int_period (u:ℂ) (j:ℤ)
      rw [Int.cast_natCast] at he
      rwa [he] at H
    · filter_upwards [hUdom] with z hz
      exact mem_ball_zero_iff.mpr (periodicExp_norm_lt (uniformToothInverse_right p.2 hz).1)
  have hB := (actual_uniformBoundaryValue_limit p.2 (periodicExp_real_unit u)).comp hE
  have hA := (actual_toothBoundaryValue_limit (n:=n) p (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))
  have hA0 : toothBoundaryValue n p (periodicExp t)≠0 := by intro h; have H := actual_toothGap_boundary_re_pos p ht; rw [h,Complex.zero_re] at H; linarith
  have H := ((hB.div_const (uniformForcing (p:ℝ))).mul (hA.inv₀ hA0)).div_const ((2*Real.pi:ℝ):ℂ)
  rw [actualComparisonBoundaryD_complex p ht] at H
  apply H.congr'
  filter_upwards [hUdom,self_mem_nhdsWithin] with z hz hz'
  exact (actualComparisonL_derivative hn p hz' hz).deriv.symm

end R552
