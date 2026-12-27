module

public import R407.ActualPaperImage
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import R407.GPPWActualFourier
public import R407.ActualOverlapFinal
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! ## R407.ActualCbAttainment -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}[TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

theorem actualSchurCbBudget_closed (m:Γ→ℂ):IsClosed {B:ℝ|actualSchurCbBudget p m B}:=by
  have hEq:{B:ℝ|actualSchurCbBudget p m B}={B:ℝ|0≤B ∧
    ∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A}:=by
    ext B
    exact actualSchurCbBudget_iff_rectangular p m B
  rw [hEq]
  simp only [setOf_and,setOf_forall]
  refine isClosed_Ici.inter ?_
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro ι
  apply isClosed_iInter
  intro A
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

/-- For a truly completely bounded Schur symbol the infimum of
all-dimensional genuine norm caps is itself a valid cap. -/
theorem actualSchurCbNorm_attained (m:Γ→ℂ)(h:SchurCoreCbBounded p m):
    actualSchurCbBudget p m (actualSchurCbNorm p m):=by
  obtain ⟨B,hB⟩:=(actualSchurCbBounded_iff_paper p m).mpr h
  have hne:{B:ℝ|actualSchurCbBudget p m B}.Nonempty:=⟨B,hB⟩
  have hl:BddBelow {B:ℝ|actualSchurCbBudget p m B}:=⟨0,fun B hB=>hB.1⟩
  exact (actualSchurCbBudget_closed p m).csInf_mem hne hl

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hρ:Function.Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:2≤d)

/-- R407 V6 Theorem 1.1, explicit attainment of the optimal completely
bounded quotient extension norm by the actual constant-in-vector
symbol. All bounds are literal uniform operator norms, at every
positive finite matrix level, and the optimal cap is valid. -/
theorem paperR407_optimal_cb_attained (m:Γ→ℂ)(h:SchurCoreCbBounded p m):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    let B:=actualSchurCbNorm p m
    ∃(hm:∀g,‖m g‖≤B),
      actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) B
      ∧ sInf {t:ℝ|actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) t}=B
      ∧ sInf (actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m)=B:=by
  intro Q B
  have hB:actualSchurCbBudget p m B:=actualSchurCbNorm_attained p m h
  have hm:=finiteLabelSchurBound_symbol m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) hB.2.1
  refine ⟨hm,actualSchurCbBudget_ambient Q.D Q.hD ρ Q.hdis Q.e Q.he p Q.hpos m hm hB,?_,?_⟩
  · have hSet:{t:ℝ|actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) t}={t:ℝ|actualSchurCbBudget p m t}:=by
      ext t
      exact actual_constant_cb_budget_eq Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m hB.1 hm t
    rw [hSet]
    rfl
  · exact actual_quotient_norm_eq_all Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m

end
end R407

end

/-! ## R407.ActualGroupSmooth -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}[TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

def actualMatrixActionCLM (g:Γ):RealMat d→L[ℝ]RealMat d where
  toLinearMap:={
    toFun:=matrixAction ρ g
    map_add':=by intro x y;change alphaAct (ρ g) (x+y)=alphaAct (ρ g) x+alphaAct (ρ g) y;exact Matrix.mul_add _ _ _
    map_smul':=by intro r x;exact matrixAction_smul ρ g r x}
  cont:=matrixAction_cont ρ g

/-- Smooth coordinate operations on every actual open Euclidean
discrete-label component. The ambient dimension is d². -/
theorem actual_group_smooth_coordinates (g:Γ):
    ContDiff ℝ ⊤ (fun v:RealMat d×RealMat d=>v.1+matrixAction ρ g v.2) ∧
    ContDiff ℝ ⊤ (fun v:RealMat d=>-matrixAction ρ g⁻¹ v):=by
  refine ⟨?_,?_⟩
  · exact contDiff_fst.add ((actualMatrixActionCLM ρ g).contDiff.comp contDiff_snd)
  · exact ((actualMatrixActionCLM ρ g⁻¹).contDiff).neg

def actualGroupFiber (g:Γ):Set (ActualG ρ):={x|(actualGCoords ρ x).2=g}
lemma actualGroupFiber_open (g:Γ):IsOpen (actualGroupFiber ρ g):=
  (isOpen_discrete {g}).preimage (actualGHomeo ρ).continuous.snd

/-- Each open component of the actual semidirect product has an explicit
global Euclidean chart; transitions on overlapping components are
identity. Thus the above smooth formulas are genuine Lie charts. -/
def actualGroupFiberChart (g:Γ):actualGroupFiber ρ g≃ₜRealMat d where
  toEquiv:={
    toFun:=fun x=>(actualGCoords ρ x.val).1
    invFun:=fun v=>⟨actualGPair ρ v g,rfl⟩
    left_inv:=by intro x;apply Subtype.ext;apply (actualGCoords ρ).injective;exact Prod.ext rfl x.property.symm
    right_inv:=fun v=>rfl}
  continuous_toFun:=(actualGHomeo ρ).continuous.fst.comp continuous_subtype_val
  continuous_invFun:=by
    apply Continuous.subtype_mk
    exact (actualGHomeo ρ).symm.continuous.comp (continuous_id.prodMk continuous_const)

def actualZeroEmbedding :Γ→*ActualG ρ where
  toFun g:=actualGPair ρ 0 g
  map_one':=rfl
  map_mul' g h:=by rw [actualG_mul];change actualGPair ρ 0 (g*h)=actualGPair ρ (0+matrixAction ρ g 0) (g*h);rw [show matrixAction ρ g 0=0 from (actualMatrixActionCLM ρ g).map_zero,add_zero]

theorem actualZeroEmbedding_closed :IsClosed (Set.range (actualZeroEmbedding ρ)):=by
  have h:Set.range (actualZeroEmbedding ρ)={x|(actualGCoords ρ x).1=0}:=by
    ext x
    constructor
    · rintro ⟨g,rfl⟩;rfl
    · intro hx
      refine ⟨(actualGCoords ρ x).2,?_⟩
      apply (actualGCoords ρ).injective
      exact Prod.ext hx.symm rfl
  rw [h]
  exact isClosed_eq (actualGHomeo ρ).continuous.fst continuous_const

def actualZeroEmbeddingHomeo :Γ≃ₜSet.range (actualZeroEmbedding ρ) where
  toEquiv:={
    toFun:=fun g=>⟨actualZeroEmbedding ρ g,⟨g,rfl⟩⟩
    invFun:=fun x=>(actualGCoords ρ x.val).2
    left_inv:=fun g=>rfl
    right_inv:=by rintro ⟨x,⟨g,rfl⟩⟩;rfl}
  continuous_toFun:=continuous_of_discreteTopology
  continuous_invFun:=(actualGHomeo ρ).continuous.snd.comp continuous_subtype_val

theorem actualZeroEmbedding_discrete :DiscreteTopology (Set.range (actualZeroEmbedding ρ)):=
  (actualZeroEmbeddingHomeo ρ).discreteTopology

theorem actual_continuous_constant_symbol (m:Γ→ℂ):
    Continuous (fun x:ActualG ρ=>m (actualGCoords ρ x).2):=
  (continuous_of_discreteTopology:Continuous m).comp (actualGHomeo ρ).continuous.snd

end
end R407

end

/-! ## R407.ActualFreeAmbient -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set Filter Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance freeTopo:TopologicalSpace FreeRankTwo:=⊥
local instance freeDiscrete:DiscreteTopology FreeRankTwo:=⟨rfl⟩
local instance freeMeas:MeasurableSpace FreeRankTwo:=⊤
local instance freeSingleton:MeasurableSingletonClass FreeRankTwo:=⟨fun _=>trivial⟩
local instance freeBorel:BorelSpace FreeRankTwo:=⟨borel_eq_top_of_discrete.symm⟩
local instance freeRepDiscrete:DiscreteTopology (Set.range (matRep realRankTwoEmbedding)):=explicit_rep_range_discrete
local instance freeCountable:Countable FreeRankTwo:=countable_of_matRep realRankTwoEmbedding realRankTwoEmbedding_injective

def freePaperRealizationDomain :PaperRealizationDomain realRankTwoEmbedding:=
  paperRealizationDomain realRankTwoEmbedding realRankTwoEmbedding_injective (by norm_num)

def actualFreePhysicalSymbol :RealMat 2×FreeRankTwo→ℂ:=fun z=>freePhaseSymbol Complex.I z.2
lemma actualFreePhysicalSymbol_norm (z:RealMat 2×FreeRankTwo):
    ‖actualFreePhysicalSymbol z‖=1:=norm_freePhaseSymbol Complex.I Complex.norm_I z.2
lemma actualFreePhysicalSymbol_measurable:Measurable actualFreePhysicalSymbol:=
  (measurable_of_countable (freePhaseSymbol Complex.I)).comp measurable_snd

def actualFreeGroupSymbol :ActualG realRankTwoEmbedding→ℂ:=
  actualFreePhysicalSymbol∘actualGCoords realRankTwoEmbedding
theorem actualFreeGroupSymbol_continuous:Continuous actualFreeGroupSymbol:=
  actual_continuous_constant_symbol realRankTwoEmbedding (freePhaseSymbol Complex.I)
lemma actualFreeGroupSymbol_norm (x:ActualG realRankTwoEmbedding):‖actualFreeGroupSymbol x‖=1:=
  actualFreePhysicalSymbol_norm (actualGCoords realRankTwoEmbedding x)
@[simp] theorem actualFreeGroupSymbol_restriction (g:FreeRankTwo):
    actualFreeGroupSymbol (actualZeroEmbedding realRankTwoEmbedding g)=freePhaseSymbol Complex.I g:=rfl

/-- The one literal fixed phase symbol, independently of p, is a
completely bounded actual ambient Fourier multiplier for every 1<p<∞.
The GPPW Schur half has been fully kernel-proved in this package;
the free-group Fourier unboundedness is a separate theorem. -/
theorem paperR407_free_ambient_cb (p:ℝ)(hp:1<p):
    letI:Fact (1≤p):=⟨hp.le⟩
    let Q:=freePaperRealizationDomain
    ∃ B:ℝ,actualFourierCbBudget Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he p
      actualFreePhysicalSymbol actualFreePhysicalSymbol_measurable (fun z=>(actualFreePhysicalSymbol_norm z).le) B:=by
  intro Q
  letI:Fact (1≤p):=⟨hp.le⟩
  obtain ⟨B,hB⟩:=(actualSchurCbBounded_iff_paper p (freePhaseSymbol Complex.I)).mpr (gppw_actual_SchurCoreCbBounded p hp)
  exact ⟨B,actualSchurCbBudget_ambient Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he p Q.hpos
    (freePhaseSymbol Complex.I) (fun g=>(norm_freePhaseSymbol Complex.I Complex.norm_I g).le) hB⟩

/-- Actual second-countable unimodular group, actual closed-discrete
embedded subgroup, continuous phase symbol, smooth Euclidean chart
operations, and the exact all-p ambient multiplier half of Cor.1.2. -/
theorem paperR407_free_geometry :
    Function.Injective realRankTwoEmbedding ∧ IsClosed (Set.range rankTwoRealCoordinates) ∧
    DiscreteTopology (Set.range (matRep realRankTwoEmbedding)) ∧
    (actualHaar realRankTwoEmbedding).IsMulLeftInvariant ∧ (actualHaar realRankTwoEmbedding).IsMulRightInvariant ∧
    IsClosed (Set.range (actualZeroEmbedding realRankTwoEmbedding)) ∧
    DiscreteTopology (Set.range (actualZeroEmbedding realRankTwoEmbedding)) ∧
    Continuous actualFreeGroupSymbol ∧ (∀x,‖actualFreeGroupSymbol x‖=1):=by
  exact ⟨realRankTwoEmbedding_injective,rankTwoRealCoordinates_closed,explicit_rep_range_discrete,
    (actualHaar_both_invariant realRankTwoEmbedding).1,(actualHaar_both_invariant realRankTwoEmbedding).2,
    actualZeroEmbedding_closed realRankTwoEmbedding,actualZeroEmbedding_discrete realRankTwoEmbedding,
    actualFreeGroupSymbol_continuous,actualFreeGroupSymbol_norm⟩

end
end R407

end

/-! ## R407.ActualTraceTwoCore -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

lemma actualHaarCoreMap_norm_two (q:FiniteCoreSimple (Γ:=Γ) D):
    ‖actualHaarCoreMap ρ D hD e he hdis q‖=‖coreSimpleTraceMap D hD 2 q‖:=
  actualHaarCoreVector_norm ρ D hD e he hdis q

lemma traceSimpleHaar_eq_of_trace_eq (q r:FiniteCoreSimple (Γ:=Γ) D)
    (h:coreSimpleTraceMap D hD 2 q=coreSimpleTraceMap D hD 2 r):
    actualHaarCoreMap ρ D hD e he hdis q=actualHaarCoreMap ρ D hD e he hdis r:=by
  have h1:=map_sub (actualHaarCoreMap ρ D hD e he hdis) q r
  have h2:=map_sub (coreSimpleTraceMap D hD 2) q r
  have heq:‖actualHaarCoreMap ρ D hD e he hdis q-actualHaarCoreMap ρ D hD e he hdis r‖=0:=calc
    _=‖actualHaarCoreMap ρ D hD e he hdis (q-r)‖:=congrArg norm h1.symm
    _=‖coreSimpleTraceMap D hD 2 (q-r)‖:=actualHaarCoreMap_norm_two D hD ρ hdis e he (q-r)
    _=‖coreSimpleTraceMap D hD 2 q-coreSimpleTraceMap D hD 2 r‖:=congrArg norm h2
    _=0:=by rw [h,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)

lemma traceSimpleChoice_Haar_eq (x:TraceSimpleRange (Γ:=Γ) D hD 2)(q:FiniteCoreSimple (Γ:=Γ) D)
    (hq:coreSimpleTraceMap D hD 2 q=x.val):
    actualHaarCoreMap ρ D hD e he hdis (traceSimpleChoice D hD 2 x)=actualHaarCoreMap ρ D hD e he hdis q:=
  traceSimpleHaar_eq_of_trace_eq D hD ρ hdis e he _ _ ((traceSimpleChoice_spec D hD 2 x).trans hq.symm)

def traceSimpleHaarIsometry:TraceSimpleRange (Γ:=Γ) D hD 2→ₗᵢ[ℂ]HaarHilbert (actualHaar ρ) where
  toLinearMap:={
    toFun:=fun x=>actualHaarCoreMap ρ D hD e he hdis (traceSimpleChoice D hD 2 x)
    map_add':=by
      intro x y
      rw [traceSimpleChoice_Haar_eq D hD ρ hdis e he (x+y) (traceSimpleChoice D hD 2 x+traceSimpleChoice D hD 2 y) (by
        rw [map_add,traceSimpleChoice_spec,traceSimpleChoice_spec];rfl),map_add]
    map_smul':=by
      intro c x
      rw [traceSimpleChoice_Haar_eq D hD ρ hdis e he (c•x) (c•traceSimpleChoice D hD 2 x) (by
        rw [map_smul,traceSimpleChoice_spec];rfl),map_smul]
      rfl}
  norm_map' x:=by
    change ‖actualHaarCoreMap ρ D hD e he hdis (traceSimpleChoice D hD 2 x)‖=‖x.val‖
    rw [actualHaarCoreMap_norm_two,traceSimpleChoice_spec]

def actualTraceTwoCoreHaarL :ActualTraceLpCore (Γ:=Γ) D hD 2→L[ℂ]HaarHilbert (actualHaar ρ):=
  (traceSimpleHaarIsometry D hD ρ hdis e he).toContinuousLinearMap.extend (Submodule.subtypeL (TraceSimpleRange D hD 2))

lemma actualTraceTwoCoreHaarL_on_simple (x:TraceSimpleRange (Γ:=Γ) D hD 2):
    actualTraceTwoCoreHaarL D hD ρ hdis e he x.val=traceSimpleHaarIsometry D hD ρ hdis e he x:=
  ContinuousLinearMap.extend_eq _
    (traceSimpleRange_dense D hD 2).denseRange_val isUniformEmbedding_subtype_val.isUniformInducing x

lemma actualTraceTwoCoreHaarL_norm (x:ActualTraceLpCore (Γ:=Γ) D hD 2):
    ‖actualTraceTwoCoreHaarL D hD ρ hdis e he x‖=‖x‖:=by
  refine (traceSimpleRange_dense D hD 2).denseRange_val.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceTwoCoreHaarL D hD ρ hdis e he).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceTwoCoreHaarL_on_simple,LinearIsometry.norm_map]
    rfl

def actualTraceTwoHaarL:ActualTraceLpCompletion (Γ:=Γ) D hD 2→L[ℂ]HaarHilbert (actualHaar ρ):=
  (actualTraceTwoCoreHaarL D hD ρ hdis e he).extend UniformSpace.Completion.toComplL

lemma actualTraceTwoHaarL_on_core (x:ActualTraceLpCore (Γ:=Γ) D hD 2):
    actualTraceTwoHaarL D hD ρ hdis e he (x:ActualTraceLpCompletion D hD 2)=actualTraceTwoCoreHaarL D hD ρ hdis e he x:=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe (ActualTraceLpCore (Γ:=Γ) D hD 2)) x
lemma actualTraceTwoHaarL_norm (x:ActualTraceLpCompletion (Γ:=Γ) D hD 2):
    ‖actualTraceTwoHaarL D hD ρ hdis e he x‖=‖x‖:=by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceTwoHaarL D hD ρ hdis e he).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceTwoHaarL_on_core,actualTraceTwoCoreHaarL_norm,UniformSpace.Completion.norm_coe]

def actualTraceTwoHaarIso :ActualTraceLpCompletion (Γ:=Γ) D hD 2→ₗᵢ[ℂ]HaarHilbert (actualHaar ρ) where
  toLinearMap:=(actualTraceTwoHaarL D hD ρ hdis e he).toLinearMap
  norm_map':=actualTraceTwoHaarL_norm D hD ρ hdis e he

lemma actualTraceTwoHaarIso_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    actualTraceTwoHaarIso D hD ρ hdis e he (actualTraceSimpleCompletionMap D hD 2 q)=actualHaarCoreMap ρ D hD e he hdis q:=by
  change actualTraceTwoHaarL D hD ρ hdis e he ((coreSimpleTraceMap D hD 2 q):ActualTraceLpCompletion (Γ:=Γ) D hD 2)=_
  rw [actualTraceTwoHaarL_on_core]
  exact (actualTraceTwoCoreHaarL_on_simple D hD ρ hdis e he ⟨coreSimpleTraceMap D hD 2 q,⟨q,rfl⟩⟩).trans
    (traceSimpleChoice_Haar_eq D hD ρ hdis e he _ q rfl)


end
end R407

end

/-! ## R407.ActualTraceTwoSurjective -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoSurjFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

lemma actualHaarField_measurable_actual (f:HaarHilbert (actualHaar ρ))(t s:Γ):
    Measurable (fun x=>actualHaarField ρ f x t s):=
  (Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹))).measurable.comp (realDualAct_measurable ρ t)

lemma actualHaarField_memLp (f:HaarHilbert (actualHaar ρ))(t s:Γ):
    MemLp (fun x=>actualHaarField ρ f x t s) 2 (volume.restrict D):=by
  let a:=partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹)
  exact ((Lp.memLp a).comp_measurePreserving (betaAct_measurePreserving (ρ t))).mono_measure Measure.restrict_le_self

lemma actualHaar_local_inner_integral (f:HaarHilbert (actualHaar ρ))(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ⟪orbitCellBasis D hD E hE hEf t s⁻¹,actualOrbitHilbertEquiv ρ D hD hDX hU hdis f⟫_ℂ=
      ∫x in E,actualHaarField ρ f x t s∂volume.restrict D:=by
  rw [L2.inner_def]
  have hEq:(∫p,⟪orbitCellBasis D hD E hE hEf t s⁻¹ p,
      actualOrbitHilbertEquiv ρ D hD hDX hU hdis f p⟫_ℂ∂orbitProductMeasure D)=
      ∫p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=s⁻¹ then actualHaarField ρ f p.1.1.val t s else 0∂orbitProductMeasure D:=by
    apply integral_congr_ae
    filter_upwards [orbitCellBasis_ae D hD E hE hEf t s⁻¹,actualOrbitField_ae D hD ρ hDX hU hdis f] with x hx1 hx2
    rw [hx1,hx2]
    unfold orbitCellSet
    by_cases hx:x.1.1.val∈E <;> by_cases ht:x.1.2=t <;> by_cases hr:x.2=s⁻¹ <;> simp [hx,ht,hr]
  rw [hEq,orbitCellIntegral_eq D hD E hE t s⁻¹ (fun x:D=>actualHaarField ρ f x.val t s)
    ((actualHaarField_measurable_actual ρ f t s).comp measurable_subtype_coe)]
  exact (orbitDomain_subtype_preserving D hD).setIntegral_preimage_emb (MeasurableEmbedding.subtype_coe hD) (fun x:RealMat d=>actualHaarField ρ f x t s) E

lemma actualHaarCellBasis_from_simple (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ∃q:FiniteCoreSimple (Γ:=Γ) D,actualOrbitHilbertEquiv ρ D hD hDX hU hdis
      (actualHaarCoreMap ρ D hD e he hdis q)=orbitCellBasis D hD E hE hEf t s⁻¹:=by
  let F:Finset Γ:={t,s}
  let i:F:=⟨t,by simp [F]⟩
  let j:F:=⟨s,by simp [F]⟩
  let A:Matrix F F ℂ:=fun u v=>if u=i∧v=j then 1 else 0
  let q:=indicatorMatrixCore D hD E hE hEf F A
  refine ⟨q,?_⟩
  have hcore (u v:Γ):matrixToCore F A (u,v)=if u=t∧v=s then 1 else 0:=by
    unfold matrixToCore
    rw [Finsupp.onFinset_apply]
    by_cases h:u∈F∧v∈F
    · rw [dif_pos h]
      simp [A,i,j,Subtype.ext_iff]
    · rw [dif_neg h]
      have hh:¬(u=t∧v=s):=fun hz=>h ⟨by simp [F,hz.1],by simp [F,hz.2]⟩
      rw [if_neg hh]
  apply Lp.ext
  filter_upwards [actualOrbitField_on_simple D hD ρ hDX hU hdis e he q,orbitCellBasis_ae D hD E hE hEf t s⁻¹] with x hx1 hx2
  rw [hx1,hx2]
  unfold q
  change (indicatorMatrixCore D hD E hE hEf F A).val x.1.1 (x.1.2,x.2⁻¹)=_
  rw [indicatorMatrixCore_apply]
  unfold orbitCellSet
  by_cases hx:x.1.1.val∈E <;> by_cases ht:x.1.2=t <;> by_cases hr:x.2=s⁻¹
  all_goals simp [hx,ht,hr,hcore,inv_eq_iff_eq_inv]

include hDX hU in
/-- The actual Haar L² space is precisely the completion of the true
bounded finite trace-two core. Prove surjectivity by localization over
arbitrary finite-measure cells, which separate every countable matrix
entry of a vector orthogonal to the core. -/
theorem actualTraceTwoHaarIso_surjective:Surjective (actualTraceTwoHaarIso D hD ρ hdis e he):=by
  let J:=actualTraceTwoHaarIso D hD ρ hdis e he
  let K:=LinearMap.range J.toLinearMap
  have hK:IsClosed (K:Set (HaarHilbert (actualHaar ρ))):=J.isometry.isClosedEmbedding.isClosed_range
  letI:CompleteSpace K:=hK.completeSpace_coe
  have horth:Kᗮ=⊥:=by
    apply le_antisymm ?_ bot_le
    intro f hf
    have hfzero:f=0:=by
      have hin:=actualHaarField_injective_ae ρ D hdis
      apply hin
      intro t s
      let b:=fun x:RealMat d=>actualHaarField ρ f x t s
      have hb:=actualHaarField_memLp D ρ f t s
      let B:=hb.toLp b
      have hB:(B:RealMat d→ℂ)=ᵐ[volume.restrict D] b:=hb.coeFn_toLp
      have hz (E:Set (RealMat d))(hE:MeasurableSet E)(hEf: (volume.restrict D) E<∞):
          ∫x in E,b x∂volume.restrict D=0:=by
        let S:=E∩D
        have hS:MeasurableSet S:=hE.inter hD
        have hSf:volume S<∞:=by rw [←Measure.restrict_apply hE];exact hEf
        obtain ⟨q,hq⟩:=actualHaarCellBasis_from_simple D hD ρ hDX hU hdis e he S hS hSf t s
        have hk:actualHaarCoreMap ρ D hD e he hdis q∈K:=⟨actualTraceSimpleCompletionMap D hD 2 q,actualTraceTwoHaarIso_on_simple D hD ρ hdis e he q⟩
        have hinner:⟪actualHaarCoreMap ρ D hD e he hdis q,f⟫_ℂ=0:=(K.mem_orthogonal f).mp hf _ hk
        have hh:⟪orbitCellBasis D hD S hS hSf t s⁻¹,actualOrbitHilbertEquiv ρ D hD hDX hU hdis f⟫_ℂ=0:=by
          rw [←hq,LinearIsometryEquiv.inner_map_map,hinner]
        rw [actualHaar_local_inner_integral] at hh
        have hmeas:(volume.restrict D).restrict E=(volume.restrict D).restrict S:=by
          simp only [Measure.restrict_restrict hE,Measure.restrict_restrict hS,S,inter_assoc,inter_self]
        rw [hmeas]
        exact hh
      have hB0:B=ᵐ[volume.restrict D] (0:RealMat d→ℂ):=by
        apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero B (by norm_num)
        · intro E hE hEf
          letI:IsFiniteMeasure ((volume.restrict D).restrict E):=⟨by rw [Measure.restrict_apply_univ];exact hEf⟩
          exact MemLp.integrable (by norm_num) ((Lp.memLp B).mono_measure Measure.restrict_le_self)
        · intro E hE hEf
          rw [integral_congr_ae (ae_mono Measure.restrict_le_self hB)]
          exact hz E hE hEf
      have hb0:b=ᵐ[volume.restrict D] (0:RealMat d→ℂ):=hB.symm.trans hB0
      have hzero:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
        (actualHaarField_smul ρ (0:ℂ) f t s)
      filter_upwards [hb0,hzero] with x hx hy
      change actualHaarField ρ f x t s=actualHaarField ρ 0 x t s
      change actualHaarField ρ f x t s=0 at hx
      have hz:actualHaarField ρ (0:HaarHilbert (actualHaar ρ)) x t s=0:=by
        simpa only [zero_smul,zero_mul] using hy
      exact hx.trans hz.symm
    simpa only [hfzero] using (Submodule.zero_mem (⊥:Submodule ℂ (HaarHilbert (actualHaar ρ)))) 
  have htop:K=⊤:=Submodule.orthogonal_eq_bot_iff.mp horth
  intro f
  have hf:f∈K:=by rw [htop];trivial
  exact hf

def actualTraceTwoHaarEquiv:ActualTraceLpCompletion (Γ:=Γ) D hD 2≃ₗᵢ[ℂ]HaarHilbert (actualHaar ρ):=
  LinearIsometryEquiv.ofSurjective (actualTraceTwoHaarIso D hD ρ hdis e he) (actualTraceTwoHaarIso_surjective D hD ρ hDX hU hdis e he)

end
end R407

end

/-! ## R407.ActualTraceTwoHaar -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoDomainFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

variable (p:ℝ)[Fact (1≤p)]
/-- Every actual bounded operator in the true trace-Lp/L2 intersection
maps into the literal closed common Haar/trace-p domain. This is direct
joint approximation in its two real trace norms. -/
theorem actual_bounded_commonHaarTrace (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    (hpT:actualTraceMoment D hD p T≠∞)(h2T:actualTraceMoment D hD 2 T≠∞):
    (actualTraceTwoHaarIso D hD ρ hdis e he
        (@UniformSpace.Completion.coe' (ActualTraceLpCore (Γ:=Γ) D hD 2) _ ⟨T,hT,h2T⟩),
      (@UniformSpace.Completion.coe' (ActualTraceLpCore (Γ:=Γ) D hD p) _ ⟨T,hT,hpT⟩))
      ∈actualCommonHaarTrace D hD ρ e he hdis p:=by
  let T2:ActualTraceLpCore (Γ:=Γ) D hD 2:=⟨T,hT,h2T⟩
  let Tp:ActualTraceLpCore (Γ:=Γ) D hD p:=⟨T,hT,hpT⟩
  change (actualTraceTwoHaarIso D hD ρ hdis e he (T2:ActualTraceLpCompletion (Γ:=Γ) D hD 2),
      (Tp:ActualTraceLpCompletion (Γ:=Γ) D hD p))∈closure (↑(LinearMap.range (actualHaarTraceSimplePair D hD ρ e he hdis p)) :
        Set (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q,hp,h2⟩:=actual_joint_simple_density D hD T hT p 2 (Fact.out:(1:ℝ)≤p) (by norm_num) hpT h2T hε
  refine ⟨actualHaarTraceSimplePair D hD ρ e he hdis p q,⟨q,rfl⟩,?_⟩
  rw [dist_eq_norm]
  change max ‖actualTraceTwoHaarIso D hD ρ hdis e he (T2:ActualTraceLpCompletion (Γ:=Γ) D hD 2)-
      actualHaarCoreMap ρ D hD e he hdis q‖ ‖(Tp:ActualTraceLpCompletion (Γ:=Γ) D hD p)-actualTraceSimpleCompletionMap D hD p q‖<ε
  apply max_lt_iff.mpr
  constructor
  · rw [←actualTraceTwoHaarIso_on_simple D hD ρ hdis e he q,←map_sub,LinearIsometry.norm_map]
    change ‖(T2:ActualTraceLpCompletion (Γ:=Γ) D hD 2)-((coreSimpleTraceMap D hD 2 q):ActualTraceLpCompletion (Γ:=Γ) D hD 2)‖<ε
    rw [←UniformSpace.Completion.coe_sub,UniformSpace.Completion.norm_coe]
    exact h2
  · change ‖(Tp:ActualTraceLpCompletion (Γ:=Γ) D hD p)-((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion (Γ:=Γ) D hD p)‖<ε
    rw [←UniformSpace.Completion.coe_sub,UniformSpace.Completion.norm_coe]
    exact hp

end
end R407

end
