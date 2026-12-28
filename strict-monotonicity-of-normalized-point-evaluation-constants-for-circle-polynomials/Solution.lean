module
public import Mathlib
public import R552.ActualCircleFinal
public import R552.ActualDiskTheorem
@[expose] public section

namespace PalomarR552
noncomputable section
open Set MeasureTheory Polynomial

/-- The normalized Haar probability moment on one full complex unit circle. -/
def circleMoment (p:ℝ) (P:Polynomial ℂ) : ℝ :=
  ∫ x : AddCircle (2 * Real.pi), ‖P.eval (AddCircle.toCircle x : ℂ)‖ ^ p
    ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩)

/-- The supremum over every nonzero polynomial of degree at most n and every unit-circle point. -/
def circleEvaluation (n:ℕ) (p:ℝ) : ℝ :=
  sSup {k | ∃ (P:Polynomial ℂ) (z:ℂ), P≠0 ∧ P.natDegree≤n ∧ ‖z‖=1 ∧
    k=‖P.eval z‖^p/circleMoment p P}

/-- The supremum over every nonzero polynomial of degree at most n at a fixed complex point. -/
def pointEvaluation (n:ℕ) (p:ℝ) (z:ℂ) : ℝ :=
  sSup {k | ∃ P:Polynomial ℂ, P≠0 ∧ P.natDegree≤n ∧ k=‖P.eval z‖^p/circleMoment p P}

def normalizedCircleEvaluation (n:ℕ) (p:ℝ) : ℝ := circleEvaluation n p/(1+(n:ℝ)*p/2)


/-- Original Theorem 1.1, including the degree-one counterexample to all-positive monotonicity. -/
theorem theorem_1_1 (n:ℕ) (hn:0<n) :
    StrictAntiOn (normalizedCircleEvaluation n) (Ici 1) ∧
      (∀ p:ℝ,1<p→deriv (normalizedCircleEvaluation n) p<0) ∧
      (∀ p:ℝ,1≤p→p<2→1+(n:ℝ)*p/2<circleEvaluation n p) ∧
      (circleEvaluation n 2=(n:ℝ)+1) ∧
      (∀ p:ℝ,2<p→circleEvaluation n p<1+(n:ℝ)*p/2) ∧
      (∃ p:ℝ,0<p∧p<1∧normalizedCircleEvaluation 1 p<normalizedCircleEvaluation 1 1) := by
  exact R552.literal_circle_main hn

/-- Original Theorem 1.2, all positive exponents and every interior radial point. -/
theorem theorem_1_2 (n:ℕ) (hn:0<n) (r:ℝ) (hr0:0<r) (hr1:r<1) :
    (∀ p:ℝ,2<p→(1-r^2)*pointEvaluation n p (r:ℂ)<1-r^((n:ℝ)*p+2)) ∧
    ((1-r^2)*pointEvaluation n 2 (r:ℂ)=1-r^((n:ℝ)*2+2)) ∧
    (∀ p:ℝ,0<p→p<2→1-r^((n:ℝ)*p+2)<(1-r^2)*pointEvaluation n p (r:ℂ)) := by
  exact R552.literal_disk_comparison hn hr0 hr1

end

end PalomarR552
