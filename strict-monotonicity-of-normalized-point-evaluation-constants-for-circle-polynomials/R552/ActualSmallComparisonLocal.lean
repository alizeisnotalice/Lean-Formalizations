module
public import R552.ActualComparisonFullL
public import R552.ActualSmallExponentCutDomain
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallComparison_offset_sum {n : ℕ} (p : StrictExponent) :
    uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ)=toothPeriod n p-uniformOffset (p:ℝ) := by
  rw [actual_toothPeriod_eq]
  unfold uniformOffset uniformPeriod
  ring

theorem smallComparison_local_domain {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hz : z∈upperHalfPlane)
    (h0 : uniformOffset (p:ℝ)≤(actualToothMap n p z).re)
    (h1 : (actualToothMap n p z).re≤toothPeriod n p-uniformOffset (p:ℝ)) :
    actualToothMap n p z∈uniformToothDomain (p:ℝ) := by
  have hh : 0≤uniformOffset (p:ℝ) := by unfold uniformOffset; nlinarith [Real.pi_pos]
  apply (actual_uniform_domain_strip_eq p (max_le (hh.trans h0) h0)
    (le_min (by linarith) (by rw [smallComparison_offset_sum]; exact h1))).mp
  exact actualToothMap_image_subset_domain hn p ⟨z,hz,rfl⟩

theorem smallComparison_local_range {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hd : actualToothMap n p z∈uniformToothDomain (p:ℝ))
    (h0 : uniformOffset (p:ℝ)<(actualToothMap n p z).re)
    (h1 : (actualToothMap n p z).re<toothPeriod n p-uniformOffset (p:ℝ)) :
    0<(actualComparisonL n p z).re ∧ (actualComparisonL n p z).re<(n+1:ℝ) := by
  let U := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  have hU := uniformToothInverse_right p.2 hd
  have H := (uniformToothMap_vertical_strip_iff p.2 hU.1 0 (n+1:ℤ)).mpr (by
    rw [hU.2]
    push_cast
    simp only [zero_mul,add_zero,smallComparison_offset_sum]
    exact ⟨h0,h1⟩)
  unfold actualComparisonL
  simp only [Complex.div_ofReal_re]
  push_cast at H
  simp only [zero_mul] at H
  exact ⟨div_pos H.1 (by positivity),(div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr (by simpa [mul_comm] using H.2)⟩

theorem smallComparison_gap_bounds {n : ℕ} (p : StrictExponent)
    {t : ℝ} (ht : toothGap n p t) :
    uniformOffset (p:ℝ)<(toothBoundaryMap n p t).re ∧
    (toothBoundaryMap n p t).re<toothPeriod n p-uniformOffset (p:ℝ) := by
  have hθ := abs_lt.mp (actual_toothBoundaryAngle_range p ht)
  have hj : (rootsBefore n p t:ℝ)≤n := by exact_mod_cast actual_rootsBefore_le p t
  have hj0 : 0≤(rootsBefore n p t:ℝ) := by positivity
  have hp0 : 0<(p:ℝ) := by linarith [p.2]
  rw [actual_tooth_boundary_arc p ht]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  unfold toothCenter uniformOffset
  rw [actual_toothPeriod_eq]
  constructor <;> nlinarith [mul_nonneg hj0 (show 0≤Real.pi*(p:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hj (show 0≤Real.pi*(p:ℝ) by positivity),
    mul_pos Real.pi_pos (sub_pos.mpr p.2)]

theorem smallComparison_exists_gap {n : ℕ} (p : StrictExponent) {a b : ℝ}
    (ha : 0≤a) (hb : b≤2*Real.pi) (hab : a<b) : ∃ t∈Ioo a b,toothGap n p t := by
  let S := Set.range (toothNode n p)
  have hS : S.Finite := Set.finite_range _
  obtain ⟨t,ht,hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hS
  refine ⟨t,ht,ha.trans_lt ht.1,ht.2.trans_le hb,?_⟩
  intro hR
  obtain ⟨j,hj⟩ := actualComparisonRootSet_mem_of_root p ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩ hR
  exact hnot ⟨j,by simpa using congrArg Complex.re hj⟩

theorem smallComparison_vertical_limit {n : ℕ} (p : StrictExponent)
    {s t : ℝ} (hs : toothGap n p s) :
    Tendsto (fun z : ℂ=>(actualToothMap n p ((s:ℂ)+(z.im:ℂ)*Complex.I)).re)
      (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (toothBoundaryMap n p s).re) := by
  have hv : Tendsto (fun z : ℂ=>(s:ℂ)+(z.im:ℂ)*Complex.I)
      (𝓝[upperHalfPlane] (t:ℂ)) (𝓝[upperHalfPlane] (s:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    have H : Continuous (fun z : ℂ=>(s:ℂ)+(z.im:ℂ)*Complex.I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
    refine ⟨?_,?_⟩
    · simpa using (H.tendsto (t:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa [upperHalfPlane,Complex.add_im,Complex.mul_im] using hz
  exact Complex.continuous_re.continuousAt.tendsto.comp ((actualToothMap_boundary_limit p hs).comp hv)

theorem smallComparison_eventually_right {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    ∀ᶠ z in 𝓝[upperHalfPlane] (t:ℂ), uniformOffset (p:ℝ)<(actualToothMap n p z).re ∧
      (actualToothMap n p z).re<toothPeriod n p-uniformOffset (p:ℝ) := by
  obtain ⟨s,hs,hsg⟩ := smallComparison_exists_gap (n:=n) p le_rfl ht.2.le ht.1
  obtain ⟨u,hu,hug⟩ := smallComparison_exists_gap (n:=n) p ht.1.le le_rfl ht.2
  have hL := (smallComparison_vertical_limit (t:=t) p hsg).eventually (Ioi_mem_nhds (smallComparison_gap_bounds p hsg).1)
  have hR := (smallComparison_vertical_limit (t:=t) p hug).eventually (Iio_mem_nhds (smallComparison_gap_bounds p hug).2)
  have hzR : ∀ᶠ z : ℂ in 𝓝[upperHalfPlane] (t:ℂ), z.re∈Ioo s u :=
    (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem (isOpen_Ioo.mem_nhds ⟨hs.2,hu.1⟩)
  filter_upwards [hL,hR,hzR,self_mem_nhdsWithin] with z hl hr hzu hz
  have hM := actual_toothMap_horizontal_strictMono hn p (show 0<z.im from hz)
  have he : (z.re:ℂ)+(z.im:ℂ)*Complex.I=z := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have H0 := hM hzu.1
  have H1 := hM hzu.2
  dsimp only at H0 H1
  rw [he] at H0 H1
  exact ⟨hl.trans H0,H1.trans hr⟩

theorem smallComparison_eventually_domain {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (hp : (p:ℝ)≤2) {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    ∀ᶠ z in 𝓝[upperHalfPlane] (t:ℂ), actualToothMap n p z∈uniformToothDomain (p:ℝ) := by
  filter_upwards [smallComparison_eventually_right hn p ht,self_mem_nhdsWithin] with z hz hz'
  exact smallComparison_local_domain hn p hp hz' hz.1.le hz.2.le

end R552
