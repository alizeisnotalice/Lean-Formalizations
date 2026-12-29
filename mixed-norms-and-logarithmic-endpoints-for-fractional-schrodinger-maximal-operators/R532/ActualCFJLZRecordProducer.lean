module
public import R532.ActualCFJLZPrepareRecords

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def RecordProducer (L:ℕ)(d b₀ ζ Cg τ δ ω V:ℝ)(N:ℕ)
    (a D c₀ γ b u v p:ℝ)(Cphase Cparent:ℕ→ℝ)(c:ℝ):Prop:=
    ∀ᶠK:ℝ in atTop,
      ∀(T:BetaFrequencyTree),T.branching=L→K^b₀/(L:ℝ)≤T.H→T.H≤K→
      ∀(μ:Measure Plane)[IsFiniteMeasure μ](o:Plane),o.2=0→
      (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
      ∀(E:Set Plane)(M P:ℝ),0<M→0<P→MeasurableSet E→E⊆halfOpenSquare o (K^2)→
      μ.real E≤M→M/P≤μ.real E→P≤T.H^ζ→4*P≤(Real.log (2*K))^2→
      (∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤Cg*M*T.H^ζ*(l/K^2)^d)→
      ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∫ξ,‖h ξ‖^2)≤1→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
      ∀lam:ℝ,K^(-5:ℝ)≤lam→
      E⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Cparent→
      (∀z∈E,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖∧‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam)→
      K^(D-2*c₀)<lam^2*(μ.real E)^(2/3:ℝ)→
      ∃A⊆E,MeasurableSet A∧M/(2*P)≤μ.real A∧0<μ.real A∧
        ∀z∈A,InductionRecordGood d o T h K V ω δ τ φ N u v p lam z

def CFJLZAllIncidence (V:ℝ):Prop:=
  ∀d∈Ioo (0:ℝ) 2,∀η∈Ioo (0:ℝ) (1/4),∃δmax cInc:ℝ,0<δmax∧0<cInc∧CFJLZIncidenceUniform d η V δmax cInc

theorem incidence_uniform_shrink {d η V δ c δ' c':ℝ}
    (h:CFJLZIncidenceUniform d η V δ c)(hδ:δ'≤δ)(hc:c'≤c):
    CFJLZIncidenceUniform d η V δ' c':=by
  intro δ₁ hδ₁ hδ₁'
  have H:CFJLZIncidenceAt d η V δ₁ c:=h δ₁ hδ₁ (hδ₁'.trans hδ)
  intro α μ P hP hSub C u B F hC hu hB hF hGrowth v b L A hL hSlope hSep hAbs hRel
  have h0:=H μ P hP hSub C u B F hC hu hB hF hGrowth v b L A hL hSlope hSep hAbs hRel
  -- The entire right multiplier in (2.8) is nonnegative.
  have hMult:0≤δ₁^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*μ.real P/C:=by positivity
  have HH:=mul_le_mul_of_nonneg_right hc hMult
  calc
    _=c'*(δ₁^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*μ.real P/C):=by ring
    _≤c*(δ₁^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*μ.real P/C):=HH
    _≤_:=by convert h0 using 1 <;> ring

end R532.CFJLZSelection
