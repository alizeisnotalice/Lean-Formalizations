module
public import R587.PublicPaperVocabulary
public import R587.ActualGapConcentration
@[expose] public section
namespace R587
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
variable {k:ℕ}
-- R587.PaperRadialProjection is defined in the literal public mathematical vocabulary.

-- R587.paperGapReal is defined in the literal public mathematical vocabulary.
-- R587.paperGapLaw is defined in the literal public mathematical vocabulary.
-- R587.paperGapCenter is defined in the literal public mathematical vocabulary.
def PaperRadialProjection.toActual {k:ℕ}(D:PaperRadialProjection k):SmallRadialProjection k where
  k_ge:=D.k_ge
  angle:=D.angle
  angle_mem:=D.angle_mem
  Q:=D.Q
  mem:=D.mem
  selfadjoint:=D.selfadjoint
  idem:=D.idem
  norm_le:=D.norm_le
  strong:=by simpa only [radialCutoffOp_cfc] using D.strong
  trace:=D.trace
def PaperRadialProjection.ofActual {k:ℕ}(D:SmallRadialProjection k):PaperRadialProjection k where
  k_ge:=D.k_ge
  angle:=D.angle
  angle_mem:=D.angle_mem
  Q:=D.Q
  mem:=D.mem
  selfadjoint:=D.selfadjoint
  idem:=D.idem
  norm_le:=D.norm_le
  strong:=by simpa only [radialCutoffOp_cfc] using D.strong
  trace:=D.trace
theorem paperGapLaw_eq (D:PaperRadialProjection k)(b:Bool):
  paperGapLaw D b=(gapLaw D.toActual b).toMeasure:=by
  classical
  ext S hS
  rw [paperGapLaw,Measure.sum_apply _ hS,PMF.toMeasure_apply _ hS]
  apply tsum_congr
  intro g
  rw [Measure.smul_apply,Measure.dirac_apply' _ hS]
  by_cases hg:g∈S
  · simp [hg, Set.indicator_of_mem, gapLaw_apply]
    cases b <;> rfl
  · simp [hg]
theorem paperGapCenter_eq (C₀ C₁ ε:ℝ)(n:ℕ)(D:PaperRadialProjection k)(ell:FreeRankTwo→ℝ):
  paperGapCenter C₀ C₁ ε n D ell=actualGapCenter C₀ C₁ ε n D.toActual ell:=by
  rw [paperGapCenter,paperGapLaw_eq]
  rfl
theorem paperSmallRadialProjection_nonempty {k:ℕ}(hk:2≤k):Nonempty (PaperRadialProjection k):=by
  obtain ⟨D⟩:=smallRadialProjection_nonempty hk
  exact ⟨PaperRadialProjection.ofActual D⟩
theorem paperLemma7_2_tail {C₀:ℝ}(hC₀:0≤C₀)(D:PaperRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hell:∀g,ell g≤C₀*g.norm)(T:ℝ)(hT:0 < T):
    (paperGapLaw D false).real {g|T < ell g}+
    (paperGapLaw D true).real {g|T < ell g}≤
      (2+4*C₀+6*gapTailConst*C₀)*min 1 (gapRoot k/T):=by
  simp only [paperGapLaw_eq]
  exact actual_gap_probability_tail hC₀ D.toActual ell hell T hT

theorem paperLemma7_2_concentration {C₀ C₁ ε:ℝ}
    (h₀:0 ≤ C₀)(h₁:0 ≤ C₁)(hε:0 < ε){n k:ℕ}(hn:2 ≤ n)
    (D:PaperRadialProjection k)(ell:FreeRankTwo→ℝ)(hell₀:∀g,0 ≤ ell g)
    (hell:∀g,ell g ≤ C₀*g.norm)(he:ell 1=0)
    {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (d:ℕ)(hd:(d:ℝ) ≤ C₁*n)(b:Fin d→Bool)(X:Fin d→Ω→FreeRankTwo)
    (hX:∀i,Measurable (X i))(hLaw:∀i,HasLaw (X i) (paperGapLaw D (b i)) P)
    (hind:Pairwise (fun i j=>IndepFun (X i) (X j) P)):
    P.real {ω|gapConcentrationC C₀ C₁ ε*n*gapRoot k*(1+Real.log (2*n)/k)  < 
      |(∑i:Fin d,ell (X i ω))-(d:ℝ)*paperGapCenter C₀ C₁ ε n D ell|} ≤ ε:=by
  simp only [paperGapCenter_eq]
  simp_rw [paperGapLaw_eq] at hLaw
  exact actual_gap_concentration h₀ h₁ hε hn D.toActual ell hell₀ hell he P d hd b X hX hLaw hind

theorem paperLemma7_2_center {C₀ C₁ ε:ℝ}
    (h₀:0 ≤ C₀)(h₁:0 ≤ C₁)(hε:0 < ε){n k:ℕ}(hn:2 ≤ n)
    (D:PaperRadialProjection k)(ell:FreeRankTwo→ℝ)(hell₀:∀g,0 ≤ ell g)(hell:∀g,ell g ≤ C₀*g.norm):
    0 ≤ paperGapCenter C₀ C₁ ε n D ell ∧
    paperGapCenter C₀ C₁ ε n D ell  ≤  gapMeanConstant C₀ C₁ ε*gapRoot k*Real.log (2*n):=by
  simp only [paperGapCenter_eq]
  exact actualGapCenter_bound h₀ h₁ hε hn D.toActual ell hell₀ hell

end
end R587
