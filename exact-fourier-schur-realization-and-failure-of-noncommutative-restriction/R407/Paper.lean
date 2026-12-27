module

public import R407.ActualTraceTwoHaar
public import R407.ActualCommonDomainAll
public import R407.GPPWActualFourier
public import R407.ActualOverlapFinal

/-! ## R407.ActualPhaseTwo -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoPhaseFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

/-- Actual physical Haar intertwining of the true trace-two extension,
every vector, obtained by dense approximation rather than a postulate. -/
theorem traceTwoHaar_ambient_intertwine (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')(h:finiteLabelSchurBound m 2 C)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD 2):
    actualTraceTwoHaarIso D hD ρ hdis e he (actualAmbientSchur D hD 2 m h X)=
      haarLabelMul ρ m hm (actualTraceTwoHaarIso D hD ρ hdis e he X):=by
  let J:=actualTraceTwoHaarIso D hD ρ hdis e he
  let T:=actualAmbientSchur D hD 2 m h
  let L:=haarLabelMul ρ m hm
  change J (T X)=L (J X)
  refine (actualTraceSimpleCompletionMap_denseRange D hD 2).induction_on X
    (isClosed_eq (J.continuous.comp T.continuous) (L.continuous.comp J.continuous)) ?_
  intro q
  have hT:T (actualTraceSimpleCompletionMap D hD 2 q)=actualTraceSimpleCompletionMap D hD 2 (sparseSchurSimple D m q):=
    actualAmbientSchur_on_simple D hD 2 m h q
  rw [hT]
  unfold J L
  rw [actualTraceTwoHaarIso_on_simple,actualTraceTwoHaarIso_on_simple]
  exact (actualHaarCoreMap_schur ρ D hD e he hdis m hm q).symm

include ρ hdis e he in
/-- At p=2 every modulus-one phase is isometric in the actual ambient
trace completion, as in V6 Section 5. -/
theorem actualAmbient_phase_two_isometry (m:Γ→ℂ)(hm:∀g,‖m g‖=1){C:ℝ}(h:finiteLabelSchurBound m 2 C)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD 2):
    ‖actualAmbientSchur D hD 2 m h X‖=‖X‖:=by
  let J:=actualTraceTwoHaarIso D hD ρ hdis e he
  calc
    _=‖J (actualAmbientSchur D hD 2 m h X)‖:=(J.norm_map _).symm
    _=‖haarLabelMul ρ m (fun g=>(hm g).le) (J X)‖:=congrArg norm (traceTwoHaar_ambient_intertwine D hD ρ hdis e he m (fun g=>(hm g).le) h X)
    _=‖J X‖:=haarLabelMul_phase_isometry ρ m hm (J X)
    _=‖X‖:=J.norm_map X

end
end R407

end

/-! ## R407.Paper -/

@[expose] public section
namespace R407
open MeasureTheory Set Matrix Filter Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance paperFreeTopo:TopologicalSpace FreeRankTwo:=⊥
local instance paperFreeDiscrete:DiscreteTopology FreeRankTwo:=⟨rfl⟩
local instance paperFreeMeas:MeasurableSpace FreeRankTwo:=⊤
local instance paperFreeSingleton:MeasurableSingletonClass FreeRankTwo:=⟨fun _=>trivial⟩
local instance paperFreeBorel:BorelSpace FreeRankTwo:=⟨borel_eq_top_of_discrete.symm⟩
local instance paperFreeRepDiscrete:DiscreteTopology (Set.range (matRep realRankTwoEmbedding)):=explicit_rep_range_discrete
local instance paperFreeCountable:Countable FreeRankTwo:=countable_of_matRep realRankTwoEmbedding realRankTwoEmbedding_injective

/-- R407 V6 Corollary 1.2: the one literal bounded continuous symbol
M(v,g)=i^(reduced-word-length g) is completely bounded on the true
ambient trace Lp space, every positive finite matrix amplification,
for every real 1<p<infinity with p≠2; its actual subgroup Fourier
action is unbounded already on the genuine finite group-algebra core.
The concrete determinant-one matrix embedding and exact Haar group law
are independently constructed. The GPPW phase separation is proved
inside this development, including all real p, rather than assumed. -/
theorem paperR407_failure (p:ℝ)(hp:1<p)(hp2:p≠2):
    letI:Fact (1≤p):=⟨hp.le⟩
    let Q:=freePaperRealizationDomain
    (∃ B:ℝ,actualFourierCbBudget Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he p
      actualFreePhysicalSymbol actualFreePhysicalSymbol_measurable (fun z=>(actualFreePhysicalSymbol_norm z).le) B)
    ∧ FourierCoreUnbounded p (fun g=>actualFreeGroupSymbol (actualZeroEmbedding realRankTwoEmbedding g)):=by
  intro Q
  refine ⟨paperR407_free_ambient_cb p hp,?_⟩
  simpa only [actualFreeGroupSymbol_restriction] using gppw_actual_FourierCoreUnbounded p hp hp2

/-- The exceptional p=2 isometry on both sides, using actual trace
norms and genuine Haar-Plancherel identification. -/
theorem paperR407_phase_two :
    letI:Fact (1≤(2:ℝ)):=⟨by norm_num⟩
    let Q:=freePaperRealizationDomain
    (∃ (C:ℝ)(h:finiteLabelSchurBound (freePhaseSymbol Complex.I) 2 C),
      ∀ X:ActualTraceLpCompletion (Γ:=FreeRankTwo) Q.D Q.hD 2,
        ‖actualAmbientSchur Q.D Q.hD 2 (freePhaseSymbol Complex.I) h X‖=‖X‖)
    ∧ ∀ f:FreeRankTwo→₀ℂ,groupCoreLp 2 (fourierCoefficients (freePhaseSymbol Complex.I) f)=groupCoreLp 2 f:=by
  intro Q
  letI:Fact (1≤(2:ℝ)):=⟨by norm_num⟩
  obtain ⟨C,hC,h⟩:=gppw_actual_finiteLabelSchurBound 2 (by norm_num)
  refine ⟨⟨C,h,?_⟩,?_⟩
  · intro X
    exact actualAmbient_phase_two_isometry Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he
      (freePhaseSymbol Complex.I) (norm_freePhaseSymbol Complex.I Complex.norm_I) h X
  · intro f
    exact fourier_groupCoreLp_two_isometric (freePhaseSymbol Complex.I) (norm_freePhaseSymbol Complex.I Complex.norm_I) f

end
end R407

end
