module
public import R552.ActualLogPotentialBoundaryDerivative
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.MonotoneContinuity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothAngleInterval : Set ℝ := Ioo (-Real.pi/2) (Real.pi/2)

def toothGapInterval (n : ℕ) (p : StrictExponent) (j : Fin (n+1)) : Set ℝ :=
    Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)

def actualToothAngleInverse (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) (θ : ℝ) : ℝ :=
    if h : θ∈toothAngleInterval then Classical.choose (actual_toothGap_angle_surjective hn p j h)
    else 0

theorem actual_toothAngleInverse_right {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {θ : ℝ} (hθ : θ∈toothAngleInterval) :
    actualToothAngleInverse n hn p j θ∈toothGapInterval n p j ∧
      toothBoundaryAngle n p (actualToothAngleInverse n hn p j θ)=θ := by
  unfold actualToothAngleInverse
  rw [dif_pos hθ]
  exact Classical.choose_spec (actual_toothGap_angle_surjective hn p j hθ)

theorem actual_toothAngle_gap_mem {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) {t : ℝ}
    (ht : t∈toothGapInterval n p j) : toothBoundaryAngle n p t∈toothAngleInterval := by
  have H := abs_lt.mp (actual_toothBoundaryAngle_range p (actual_toothGap_between_nodes p j ht))
  change -Real.pi/2<toothBoundaryAngle n p t ∧ toothBoundaryAngle n p t<Real.pi/2
  constructor <;> linarith [H.1,H.2]

theorem actual_toothAngleInverse_left {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {t : ℝ} (ht : t∈toothGapInterval n p j) :
    actualToothAngleInverse n hn p j (toothBoundaryAngle n p t)=t := by
  have h := actual_toothAngleInverse_right hn p j (actual_toothAngle_gap_mem p j ht)
  exact (actual_toothBoundaryAngle_strictMono hn p j).injOn h.1 ht h.2

theorem actual_toothAngleInverse_mono {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    StrictMonoOn (actualToothAngleInverse n hn p j) toothAngleInterval := by
  intro a ha b hb hab
  have A := actual_toothAngleInverse_right hn p j ha
  have B := actual_toothAngleInverse_right hn p j hb
  have H := actual_toothBoundaryAngle_strictMono hn p j
  exact (H.lt_iff_lt A.1 B.1).mp (by rw [A.2,B.2]; exact hab)

theorem actual_toothAngleInverse_continuous {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {θ : ℝ} (hθ : θ∈toothAngleInterval) : ContinuousAt (actualToothAngleInverse n hn p j) θ := by
  apply (actual_toothAngleInverse_mono hn p j).continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hθ)
  have hS : actualToothAngleInverse n hn p j '' toothAngleInterval=toothGapInterval n p j := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (actual_toothAngleInverse_right hn p j hu).1
    · intro ht
      exact ⟨toothBoundaryAngle n p t,actual_toothAngle_gap_mem p j ht,actual_toothAngleInverse_left hn p j ht⟩
  rw [hS]
  exact isOpen_Ioo.mem_nhds (actual_toothAngleInverse_right hn p j hθ).1

theorem actual_toothAngleInverse_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    {θ : ℝ} (hθ : θ∈toothAngleInterval) :
    HasDerivAt (actualToothAngleInverse n hn p j)
      (((toothBoundaryValue n p (periodicExp (actualToothAngleInverse n hn p j θ)))⁻¹).re)⁻¹ θ := by
  let t := actualToothAngleInverse n hn p j θ
  have ht := (actual_toothAngleInverse_right hn p j hθ).1
  have hg := actual_toothGap_between_nodes p j ht
  have hD := actual_toothBoundaryAngle_derivative hn p hg j ht
  have hpos := actual_toothBoundaryAngle_derivative_pos hn p j ht
  rw [hD.deriv] at hpos
  exact HasDerivAt.of_local_left_inverse (actual_toothAngleInverse_continuous hn p j hθ) hD hpos.ne'
    (Filter.Eventually.mono (show ∀ᶠ u in 𝓝 θ,u∈toothAngleInterval from isOpen_Ioo.mem_nhds hθ)
      (fun u hu => (actual_toothAngleInverse_right hn p j hu).2))

theorem actual_toothAngleInverse_at_left {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    Tendsto (actualToothAngleInverse n hn p j) (𝓝[>] (-Real.pi/2)) (𝓝 (toothNode n p j.castSucc)) := by
  let a := toothNode n p j.castSucc
  let b := toothNode n p j.succ
  let L := -Real.pi/2
  let R := Real.pi/2
  have hab : a<b := (toothNode n p).strictMono Fin.castSucc_lt_succ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let s := a+min (ε/2) ((b-a)/2)
  have hs : s∈toothGapInterval n p j := by
    change a<s ∧ s<b
    have H : 0<min (ε/2) ((b-a)/2) := lt_min (by positivity) (by linarith)
    dsimp [s]
    constructor <;> linarith [min_le_right (ε/2) ((b-a)/2)]
  let θ := toothBoundaryAngle n p s
  have hθ := actual_toothAngle_gap_mem p j hs
  have hθ0 : L<θ := hθ.1
  refine ⟨θ-L,sub_pos.mpr hθ0,?_⟩
  intro u hu hnear
  have h':u<θ := by
    rw [Real.dist_eq,abs_lt] at hnear
    change L<u at hu
    change -(θ-L)<u-L ∧ u-L<θ-L at hnear
    linarith
  have hu' : u∈toothAngleInterval := ⟨hu,h'.trans hθ.2⟩
  have H := actual_toothAngleInverse_mono hn p j hu' hθ h'
  rw [actual_toothAngleInverse_left hn p j hs] at H
  have hs0 := (actual_toothAngleInverse_right hn p j hu').1.1
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs0)]
  dsimp [s] at H
  linarith [min_le_left (ε/2) ((b-a)/2)]

theorem actual_toothAngleInverse_at_right {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    Tendsto (actualToothAngleInverse n hn p j) (𝓝[<] (Real.pi/2)) (𝓝 (toothNode n p j.succ)) := by
  let a := toothNode n p j.castSucc
  let b := toothNode n p j.succ
  let L := -Real.pi/2
  let R := Real.pi/2
  have hab : a<b := (toothNode n p).strictMono Fin.castSucc_lt_succ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let s := b-min (ε/2) ((b-a)/2)
  have hs : s∈toothGapInterval n p j := by
    change a<s ∧ s<b
    have H : 0<min (ε/2) ((b-a)/2) := lt_min (by positivity) (by linarith)
    dsimp [s]
    constructor <;> linarith [min_le_right (ε/2) ((b-a)/2)]
  let θ := toothBoundaryAngle n p s
  have hθ := actual_toothAngle_gap_mem p j hs
  have hθ0 : θ<R := hθ.2
  refine ⟨R-θ,sub_pos.mpr hθ0,?_⟩
  intro u hu hnear
  have h' : θ<u := by
    rw [Real.dist_eq,abs_lt] at hnear
    change u<R at hu
    change -(R-θ)<u-R ∧ u-R<R-θ at hnear
    linarith [hnear.1]
  have hu' : u∈toothAngleInterval := ⟨hθ.1.trans h',hu⟩
  have H := actual_toothAngleInverse_mono hn p j hθ hu' h'
  rw [actual_toothAngleInverse_left hn p j hs] at H
  have hs0 := (actual_toothAngleInverse_right hn p j hu').1.2
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hs0)]
  dsimp [s] at H
  linarith [min_le_left (ε/2) ((b-a)/2)]
end R552
