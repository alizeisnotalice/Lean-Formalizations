module
public import Gap.Recovery.ActualPhaseDefectFields
public import Gap.Endpoint.DefectTest

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff NNReal Topology

theorem exists_phase_defect_profile_bound (χ Φ ζ : ℝ→ℝ)
    (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζ) :
    ∃ Kp≥1,∀ y,|χ y|≤Kp ∧ |deriv χ y|≤Kp ∧ |Φ y|≤Kp ∧ |deriv Φ y|≤Kp ∧
      |ζ y|≤Kp ∧ |deriv ζ y|≤Kp := by
  obtain ⟨A,hA,hAb⟩ := exists_abs_bound_of_compact_support hχ.continuous hχc
  obtain ⟨B,hB,hBb⟩ := exists_abs_bound_of_compact_support hΦ.continuous hΦc
  obtain ⟨C,hC,hCb⟩ := exists_abs_bound_of_compact_support hζ.continuous hζc
  obtain ⟨D,hD,hDb⟩ := exists_abs_bound_of_compact_support
    (show ContDiff ℝ (1+1) χ from hχ).deriv'.continuous hχc.deriv
  obtain ⟨E,hE,hEb⟩ := exists_abs_bound_of_compact_support
    (show ContDiff ℝ (1+1) Φ from hΦ).deriv'.continuous hΦc.deriv
  obtain ⟨F,hF,hFb⟩ := exists_abs_bound_of_compact_support
    (show ContDiff ℝ (1+1) ζ from hζ).deriv'.continuous hζc.deriv
  let Kp := 1+A+B+C+D+E+F
  refine ⟨Kp,by unfold Kp; linarith only [hA,hB,hC,hD,hE,hF],fun y=>?_⟩
  exact ⟨(hAb y).trans (by unfold Kp; linarith only [hB,hC,hD,hE,hF]),
    (hDb y).trans (by unfold Kp; linarith only [hA,hB,hC,hE,hF]),
    (hBb y).trans (by unfold Kp; linarith only [hA,hC,hD,hE,hF]),
    (hEb y).trans (by unfold Kp; linarith only [hA,hB,hC,hD,hF]),
    (hCb y).trans (by unfold Kp; linarith only [hA,hB,hD,hE,hF]),
    (hFb y).trans (by unfold Kp; linarith only [hA,hB,hC,hD,hE])⟩

/-- A compact smooth realization of the original upper-tail cutoff on
its true nonnegative physical range. This avoids the impossible
requirement that a globally compact function equal one on all negative
arguments. -/
def localTailCutoff (ζ : ℝ→ℝ) (x : ℝ) : ℝ := risingCutoff (-2) (-1) x*ζ x

theorem localTailCutoff_smooth {ζ : ℝ→ℝ} (hζ : ContDiff ℝ 2 ζ) :
    ContDiff ℝ 2 (localTailCutoff ζ) :=
  ((risingCutoff_smooth (-2) (-1)).of_le (by norm_num)).mul hζ

theorem localTailCutoff_compact {ζ : ℝ→ℝ} (hζ₀ : ∀ x≥1/2,ζ x=0) :
    HasCompactSupport (localTailCutoff ζ) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=1/2))
  intro x hx
  rw [mem_Icc,not_and_or,not_le,not_le] at hx
  rcases hx with hx|hx
  · unfold localTailCutoff
    rw [risingCutoff_zero (by norm_num : (-2:ℝ)< -1) hx.le,zero_mul]
  · unfold localTailCutoff
    rw [hζ₀ x hx.le,mul_zero]

theorem localTailCutoff_eq {ζ : ℝ→ℝ} {x : ℝ} (hx : 0≤x) :
    localTailCutoff ζ x=ζ x := by
  unfold localTailCutoff
  rw [risingCutoff_one (by norm_num : (-2:ℝ)< -1) (by linarith only [hx]),one_mul]

/-- A compact smooth profile equal to one on an arbitrary fixed
bounded real interval; used to recover the unmultiplied P24 base jet
through the same exterior receiver. -/
def fullBoundBump {B : ℝ} (hB : 0<B) : ContDiffBump (0:ℝ) :=
  ⟨B,B+1,hB,by linarith⟩

theorem fullBoundBump_one {B : ℝ} (hB : 0<B) {x : ℝ} (hx : |x|≤B) :
    fullBoundBump hB x=1 := by
  apply (fullBoundBump hB).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  change |x|≤B
  exact hx

end YauGap.Recovery
