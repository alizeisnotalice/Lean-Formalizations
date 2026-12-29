module
public import R532.ActualAnnularPaperTheorem

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Metric FourierTransform
open R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-- The manuscript explicitly enlarges the zeroth and first bounds.
This is a choice of numerical bounds, not an extra assumption on φ. -/
def paperAnnularEnlargedBounds (C:ℕ→ℝ)(j:ℕ):ℝ:=
  if j=0 then max (C 0) (9*C 2/2) else if j=1 then max (C 1) (3*C 2) else C j

theorem paperAnnularEnlargedBounds_ge (C:ℕ→ℝ)(j:ℕ):C j≤paperAnnularEnlargedBounds C j:=by
  unfold paperAnnularEnlargedBounds
  split <;> rename_i h
  · subst j; exact le_max_left _ _
  · split
    · rename_i h';subst j; exact le_max_left _ _
    · exact le_rfl

theorem paperAnnularEnlargedBounds_zero (C:ℕ→ℝ):
    9*paperAnnularEnlargedBounds C 2/2≤paperAnnularEnlargedBounds C 0:=by
  simp only [paperAnnularEnlargedBounds,show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,
    if_false,if_true]
  exact le_max_right _ _

theorem paperAnnularEnlargedBounds_one (C:ℕ→ℝ):
    3*paperAnnularEnlargedBounds C 2≤paperAnnularEnlargedBounds C 1:=by
  simp only [paperAnnularEnlargedBounds,show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,
    show ¬ (1:ℕ)=0 by decide,if_false,if_true]
  exact le_max_right _ _

theorem paperAnnularPhase_enlarge {C:ℕ→ℝ}{c:ℝ}{φ:ℝ→ℝ}
    (hφ:ActualCFJLZPhaseClass C c φ):ActualCFJLZPhaseClass (paperAnnularEnlargedBounds C) c φ:=
  ⟨hφ.smooth,fun j x hx=>(hφ.bounds j x hx).trans (paperAnnularEnlargedBounds_ge C j),hφ.nondegenerate⟩

/-- All graph width parameters chosen solely from the original uniform
phase and slope bounds. The graph coefficient b is derived, not assumed. -/
def paperAnnularWidth (C:ℕ→ℝ)(Cstar:ℝ):ℝ:=max 1 (Cstar+C 1)

theorem paperAnnularCoefficient_bound {C:ℕ→ℝ}{c Cstar a b:ℝ}{φ:ℝ→ℝ}
    (hφ:ActualCFJLZPhaseClass C c φ)(ha:|a|≤1)
    (hSlope:∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤Cstar):
    |b|≤Cstar+C 1:=by
  have hz:(0:ℝ)∈phaseDomain:=by norm_num [phaseDomain]
  have hD:|deriv φ 0|≤C 1:=by simpa only [iteratedDeriv_one] using hφ.bounds 1 0 hz
  calc
    |b|=|(b-a*deriv φ 0)+a*deriv φ 0|:=by congr 1;ring
    _≤|b-a*deriv φ 0|+|a*deriv φ 0|:=abs_add_le _ _
    _≤Cstar+C 1:=by
      rw [abs_mul]
      have h:=mul_le_mul_of_nonneg_right ha (abs_nonneg (deriv φ 0))
      rw [one_mul] at h
      exact add_le_add (hSlope 0 hz) (h.trans hD)

def paperAnnularRawGraph {C:ℕ→ℝ}{c Cstar:ℝ}{φ:ℝ→ℝ}
    (hφ:ActualCFJLZPhaseClass C c φ)(E:Set ℝ)(X T:ℝ→ℝ)
    (a b R:ℝ)(hX:Measurable X)(hT:Measurable T)(ha:|a|≤1)(hR:1≤R)
    (hTime:∀w∈E,|T w|≤R)(hGraph:∀w∈E,w=a*X w+b*T w)
    (hSlope:∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤Cstar):AnnularGraph E where
  X:=X
  T:=T
  a:=a
  b:=b
  W:=paperAnnularWidth C Cstar
  R:=R
  hX:=hX
  hT:=hT
  hW:=le_max_left _ _
  ha:=ha.trans (le_max_left _ _)
  hb:=(paperAnnularCoefficient_bound hφ ha hSlope).trans (le_max_right _ _)
  hR:=hR
  hTime:=hTime
  hGraph:=hGraph

theorem paperAnnularWidth_slope (C:ℕ→ℝ)(Cstar:ℝ)(hC:0≤C 1):Cstar≤paperAnnularWidth C Cstar:=
  (le_add_of_nonneg_right hC).trans (le_max_right _ _)

/-- Literal distribution statement of Proposition 3.1, first range.
Uniform constants depend only on the original fixed numerical bounds. -/
theorem actual_paper_prop31_mixed_raw (C:ℕ→ℝ)(c Cstar p:ℝ)(hc:0<c)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:ℝ→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤R→
      (∀w∈E,|T w|≤R)→(∀w∈E,w=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w=>(X w,T w)) (volume.restrict E) {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/2-1/p)*paperAnnularPNorm p g/t)^(2*p/(p-1))):=by
  let W:=paperAnnularWidth C Cstar
  let C':=paperAnnularEnlargedBounds C
  obtain ⟨A,hA,H⟩:=actual_paper_prop31_mixed C' c W p hc (le_max_left _ _) hp hp3
    (fun j=>(hC j).trans (paperAnnularEnlargedBounds_ge C j))
    (paperAnnularEnlargedBounds_zero C) (paperAnnularEnlargedBounds_one C)
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ X T hX hT a b R ha hR hTime hGraph hSlope g hg t ht
  let G:=paperAnnularRawGraph hφ E X T a b R hX hT ha hR hTime hGraph hSlope
  have hComp:G.phaseCompatible φ:=⟨ha,fun ξ hξ=>(hSlope ξ hξ).trans (paperAnnularWidth_slope C Cstar (hC 1))⟩
  exact H hE G (le_refl W) (paperAnnularPhase_enlarge hφ) hComp g hg t ht

/-- Same literal statement at p=3 and arbitrary finite q>3. -/
theorem actual_paper_prop31_cubic_raw (C:ℕ→ℝ)(c Cstar q:ℝ)(hc:0<c)(hq:3<q)
    (hC:∀j,0≤C j):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:ℝ→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤R→
      (∀w∈E,|T w|≤R)→(∀w∈E,w=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w=>(X w,T w)) (volume.restrict E) {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/6:ℝ)*paperAnnularPNorm 3 g/t)^q):=by
  let W:=paperAnnularWidth C Cstar
  let C':=paperAnnularEnlargedBounds C
  obtain ⟨A,hA,H⟩:=actual_paper_prop31_cubic C' c W q hc (le_max_left _ _) hq
    (fun j=>(hC j).trans (paperAnnularEnlargedBounds_ge C j))
    (paperAnnularEnlargedBounds_zero C) (paperAnnularEnlargedBounds_one C)
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ X T hX hT a b R ha hR hTime hGraph hSlope g hg t ht
  let G:=paperAnnularRawGraph hφ E X T a b R hX hT ha hR hTime hGraph hSlope
  have hComp:G.phaseCompatible φ:=⟨ha,fun ξ hξ=>(hSlope ξ hξ).trans (paperAnnularWidth_slope C Cstar (hC 1))⟩
  exact H hE G (le_refl W) (paperAnnularPhase_enlarge hφ) hComp g hg t ht

end
end R532
