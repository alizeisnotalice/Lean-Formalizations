module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualNormalTracialBallClosure
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion TopologicalSpace
open scoped ENNReal Topology CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal

/-- The simple fields can be chosen in the very same operator norm ball
inside the original algebra, while converging in physical tracial L².
The separable set used for approximation is the range of the field,
not a separability premise on the ambient algebra. -/
theorem actual_bounded_tracial_simple_approx (τ:ComplexTracialState A)
    (f:ActualTime2 τ){C:ℝ}(hC:0≤C)
    (hF:∀ᵐz∂circleProbability,f z∈tracialBoundedBall τ C):
    ∃s:ℕ→SimpleFunc Circle (Core2 τ),
      (∀n z,‖(show A from s n z)‖≤C) ∧
      Tendsto (fun n=>
        actualTimeRealization2 τ ((((s n).memLp_of_isFiniteMeasure (ENNReal.ofReal 2) circleProbability).toLp (s n):TimeCore2 τ):TimeComplete2 τ))
        atTop (𝓝 f):=by
  classical
  borelize (Complete2 τ)
  let K: Set (Complete2 τ):=tracialBoundedBall τ C
  let S: Set (Complete2 τ):=(range (f:Circle → Complete2 τ)∪{0})∩K
  have hzK:(0:Complete2 τ)∈K:=⟨0,by simpa using hC,by
    change ((0:Core2 τ):Complete2 τ)=0
    rw [Completion.coe_zero]⟩
  have hzS:(0:Complete2 τ)∈S:=⟨by simp,hzK⟩
  have hsep:SeparableSpace S:=by
    apply IsSeparable.separableSpace
    exact ((Lp.stronglyMeasurable f).isSeparable_range.union (finite_singleton _).isSeparable).mono inter_subset_left
  have hf:Measurable (f:Circle → Complete2 τ):=(Lp.stronglyMeasurable f).measurable
  let v:=SimpleFunc.approxOn (f:Circle → Complete2 τ) hf S 0 hzS
  have hv:∀n z,v n z∈K:=fun n z=>(SimpleFunc.approxOn_mem hf hzS n z).2
  have hChoice:∀w:Complete2 τ,∃a:A,‖a‖≤C ∧ (w∈K → ((show Core2 τ from a):Complete2 τ)=w):=by
    intro w
    by_cases hw:w∈K
    · obtain ⟨a,ha,hE⟩:=hw
      exact ⟨a,ha,fun _=>hE⟩
    · exact ⟨0,by simpa using hC,fun H=>(hw H).elim⟩
  choose a ha using hChoice
  let s:=fun n=>(v n).map (fun w=>(show Core2 τ from a w))
  have hs (n:ℕ):∀z,((s n z:Core2 τ):Complete2 τ)=v n z:=fun z=>(ha _).2 (hv n z)
  have hBound:∀n z,‖(show A from s n z)‖≤C:=fun n z=>(ha _).1
  refine ⟨s,hBound,?_⟩
  let hsLp:=fun n=>(s n).memLp_of_isFiniteMeasure (ENNReal.ofReal 2) circleProbability
  let hvLp:=fun n=>(v n).memLp_of_isFiniteMeasure (ENNReal.ofReal 2) circleProbability
  have hE:∀n,actualTimeRealization2 τ ((hsLp n).toLp (s n):TimeComplete2 τ)=(hvLp n).toLp (v n):=by
    intro n
    apply Lp.ext
    filter_upwards [actualTimeRealization2_on_core τ ((hsLp n).toLp (s n)),(hsLp n).coeFn_toLp,(hvLp n).coeFn_toLp] with z h1 h2 h3
    rw [h1,h2,h3,hs]
  simp_rw [hE]
  have hconv:Tendsto (fun n=>eLpNorm (⇑(v n)-(f:Circle → Complete2 τ)) (ENNReal.ofReal 2) circleProbability) atTop (𝓝 0):=by
    apply SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf hzS ENNReal.ofReal_ne_top
    · exact hF.mono fun z h=>subset_closure ⟨Or.inl (mem_range_self z),h⟩
    · simpa using (Lp.memLp f).eLpNorm_lt_top
  have ht:Tendsto (fun n=>(hvLp n).toLp (v n)) atTop (𝓝 ((Lp.memLp f).toLp (f:Circle → Complete2 τ))):=by
    simpa only [Lp.tendsto_Lp_iff_tendsto_eLpNorm''] using hconv
  simpa only [Lp.toLp_coeFn] using ht

end R587
