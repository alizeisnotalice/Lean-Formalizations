module
public import R552.ActualUniformAngleInverse
public import R552.ActualComparisonSeamZero
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonBoundaryL (n : ℕ) (p : StrictExponent) (t : ℝ) : ℝ :=
  (rootsBefore n p t:ℝ)+uniformAngleInverse (p:ℝ) p.2 (toothBoundaryAngle n p t)/(2*Real.pi)

theorem uniformInverse_sub_period {p : ℝ} (hp : 1<p) {w : ℂ}
    (hw : w∈uniformToothDomain p) (j : ℤ) :
    w-((j:ℝ)*uniformPeriod p:ℝ)∈uniformToothDomain p ∧
    uniformToothInverse p hp (w-((j:ℝ)*uniformPeriod p:ℝ))=
      uniformToothInverse p hp w-((j:ℝ)*(2*Real.pi):ℝ) := by
  let u := uniformToothInverse p hp w-((j:ℝ)*(2*Real.pi):ℝ)
  have hu : u∈upperHalfPlane := by
    have H := (uniformToothInverse_right hp hw).1
    simpa [u,upperHalfPlane,Complex.sub_im] using H
  have H := actual_uniformMap_int_period p u j
  have hZ : u+((j:ℝ)*(2*Real.pi):ℝ)=uniformToothInverse p hp w := sub_add_cancel _ _
  rw [hZ,(uniformToothInverse_right hp hw).2] at H
  have hM : uniformToothMap p u=w-((j:ℝ)*uniformPeriod p:ℝ) := eq_sub_of_add_eq H.symm
  exact ⟨actual_uniformMap_image_subset_domain hp ⟨_,hu,hM⟩,hM ▸ uniformToothInverse_left hp hu⟩

theorem uniformInverse_shifted_boundary_limit {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) (j : ℤ) :
    Tendsto (uniformToothInverse p hp)
      (𝓝[uniformToothDomain p] (uniformBoundaryMap p t+((j:ℝ)*uniformPeriod p:ℝ)))
      (𝓝 ((t:ℂ)+((j:ℝ)*(2*Real.pi):ℝ))) := by
  let c : ℂ := ((j:ℝ)*uniformPeriod p:ℝ)
  have hT : Tendsto (fun w : ℂ=>w-c) (𝓝[uniformToothDomain p] (uniformBoundaryMap p t+c))
      (𝓝[uniformToothDomain p] (uniformBoundaryMap p t)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun w : ℂ=>w-c) (uniformBoundaryMap p t+c) := continuousAt_id.sub continuousAt_const
      have H := h.continuousWithinAt (s:=uniformToothDomain p)
      change Tendsto (fun w : ℂ=>w-c) _ (𝓝 (uniformBoundaryMap p t+c-c)) at H
      rwa [add_sub_cancel_right] at H
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (uniformInverse_sub_period hp hw j).1
  have H := (uniformToothInverse_boundary_limit hp ht).comp hT
  have HH := H.add_const (((j:ℝ)*(2*Real.pi):ℝ):ℂ)
  apply HH.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  change uniformToothInverse p hp (w-c)+((j:ℝ)*(2*Real.pi):ℝ)=uniformToothInverse p hp w
  rw [(uniformInverse_sub_period hp hw j).2]
  exact sub_add_cancel _ _

theorem actualComparisonL_boundary_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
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
    have hR : ∀ᶠ z : ℂ in 𝓝[upperHalfPlane] (t:ℂ), z.re∈Ioo (0:ℝ) (2*Real.pi) :=
      (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem (isOpen_Ioo.mem_nhds ⟨ht.1,ht.2.1⟩)
    filter_upwards [hR,self_mem_nhdsWithin] with z hz hz'
    exact actualComparisonL_domain hn p hp hz' hz.1.le hz.2.le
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

end R552
