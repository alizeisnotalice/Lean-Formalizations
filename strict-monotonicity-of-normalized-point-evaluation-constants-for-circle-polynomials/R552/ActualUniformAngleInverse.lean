module
public import R552.ActualUniformInverseBoundary
public import R552.ActualToothAngleInverse
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_uniformAngle_surjective {p : ℝ} (hp : 1<p) {θ : ℝ} (hθ : θ∈toothAngleInterval) :
    ∃ t∈Ioo (0:ℝ) (2*Real.pi),uniformBoundaryAngle p t=θ := by
  obtain ⟨t,ht,he⟩ := actual_uniform_arc_surjective hp hθ
  have H := congrArg Complex.re he
  rw [actual_uniformBoundaryMap_re ht] at H
  simp [Complex.add_re,Complex.mul_re] at H
  exact ⟨t,ht,H⟩

def uniformAngleInverse (p : ℝ) (hp : 1<p) (θ : ℝ) : ℝ :=
    if h : θ∈toothAngleInterval then Classical.choose (actual_uniformAngle_surjective hp h)
    else 0

theorem actual_uniformAngleInverse_right {p : ℝ} (hp : 1<p)
    {θ : ℝ} (hθ : θ∈toothAngleInterval) :
    uniformAngleInverse p hp θ∈Ioo (0:ℝ) (2*Real.pi) ∧
      uniformBoundaryAngle p (uniformAngleInverse p hp θ)=θ := by
  unfold uniformAngleInverse
  rw [dif_pos hθ]
  exact Classical.choose_spec (actual_uniformAngle_surjective hp hθ)

theorem actual_uniformAngle_gap_mem {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) : uniformBoundaryAngle p t∈toothAngleInterval := by
  have H := abs_lt.mp (actual_uniformBoundaryAngle_range hp ht)
  change -Real.pi/2<uniformBoundaryAngle p t ∧ uniformBoundaryAngle p t<Real.pi/2
  constructor <;> linarith [H.1,H.2]

theorem actual_uniformAngleInverse_left {p : ℝ} (hp : 1<p)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    uniformAngleInverse p hp (uniformBoundaryAngle p t)=t := by
  have h := actual_uniformAngleInverse_right hp (actual_uniformAngle_gap_mem hp ht)
  exact (actual_uniformBoundaryAngle_strictMono hp).injOn h.1 ht h.2

theorem actual_uniformAngleInverse_mono {p : ℝ} (hp : 1<p) :
    StrictMonoOn (uniformAngleInverse p hp) toothAngleInterval := by
  intro a ha b hb hab
  have A := actual_uniformAngleInverse_right hp ha
  have B := actual_uniformAngleInverse_right hp hb
  have H := actual_uniformBoundaryAngle_strictMono hp
  exact (H.lt_iff_lt A.1 B.1).mp (by rw [A.2,B.2]; exact hab)

theorem actual_uniformAngleInverse_continuous {p : ℝ} (hp : 1<p)
    {θ : ℝ} (hθ : θ∈toothAngleInterval) : ContinuousAt (uniformAngleInverse p hp) θ := by
  apply (actual_uniformAngleInverse_mono hp).continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hθ)
  have hS : uniformAngleInverse p hp '' toothAngleInterval=Ioo (0:ℝ) (2*Real.pi) := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (actual_uniformAngleInverse_right hp hu).1
    · intro ht
      exact ⟨uniformBoundaryAngle p t,actual_uniformAngle_gap_mem hp ht,actual_uniformAngleInverse_left hp ht⟩
  rw [hS]
  exact isOpen_Ioo.mem_nhds (actual_uniformAngleInverse_right hp hθ).1


end R552
