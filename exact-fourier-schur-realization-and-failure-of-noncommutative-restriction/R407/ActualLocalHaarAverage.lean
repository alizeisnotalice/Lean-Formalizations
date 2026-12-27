module

public import R407.ActualSimpleFieldNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import R407.ActualBlockCoefficient
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import R407.ActualFiniteAverageApprox
public import R407.ActualOverlapFinal
public import R407.ActualCornerWitness
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! ## R407.ActualSimpleFieldMaps -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def finiteSimpleSubmodule:Submodule ℂ (CoreSimpleFn (Γ:=Γ) D) where
  carrier:={q|orbitDomainMeasure D {x:D|q x≠0}<∞}
  zero_mem':=by simp
  add_mem':=by
    intro q r hq hr
    have hsub:{x:D|(q+r) x≠0}⊆{x:D|q x≠0}∪{x:D|r x≠0}:=by
      intro x hx
      by_contra hn
      have hqn:q x=0:=by by_contra h;exact hn (Or.inl h)
      have hrn:r x=0:=by by_contra h;exact hn (Or.inr h)
      exact hx (by simp [hqn,hrn])
    exact (measure_mono hsub).trans_lt (measure_union_le _ _ |>.trans_lt (ENNReal.add_lt_top.mpr ⟨hq,hr⟩))
  smul_mem':=by
    intro c q hq
    have hsub:{x:D|(c•q) x≠0}⊆{x:D|q x≠0}:=by intro x hx hn;exact hx (by simp [show q x=0 from hn])
    exact (measure_mono hsub).trans_lt hq

abbrev FiniteCoreSimple:=finiteSimpleSubmodule (Γ:=Γ) D

variable (p:ℝ)[Fact (1≤p)]

def coreSimpleTraceMap : FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]ActualTraceLpCore (Γ:=Γ) D hD p where
  toFun q:=⟨coreSimpleOp D hD q.val,coreSimpleOp_mem D hD q.val,
    coreSimpleOp_moment_finite D hD q.val q.property (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))⟩
  map_add' q r:=Subtype.ext (coreSimpleOp_add D hD q.val r.val)
  map_smul' c q:=Subtype.ext (coreSimpleOp_smul D hD c q.val)

def coreSimpleFieldMap :FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toFun q:=coreSimpleBochner D p q.val q.property
  map_add' q r:=by
    let v:=coreSimpleBochner D p q.val q.property
    let w:=coreSimpleBochner D p r.val r.property
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (coreSimpleValue_memLp D p (q+r).val (q+r).property),
      MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),
      MemLp.coeFn_toLp (coreSimpleValue_memLp D p r.val r.property),Lp.coeFn_add v w] with x h1 h2 h3 h4
    change coreSimpleBochner D p (q+r).val (q+r).property x=(v+w) x
    rw [h4]
    change coreSimpleBochner D p (q+r).val (q+r).property x=v x+w x
    change coreSimpleBochner D p (q+r).val (q+r).property x=_ at h1
    change v x=_ at h2
    change w x=_ at h3
    rw [h1,h2,h3]
    exact coreValueCompletion_add p (q.val x) (r.val x)
  map_smul' c q:=by
    let v:=coreSimpleBochner D p q.val q.property
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (coreSimpleValue_memLp D p (c•q).val (c•q).property),
      MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),Lp.coeFn_smul c v] with x h1 h2 h3
    change coreSimpleBochner D p (c•q).val (c•q).property x=(c•v) x
    rw [h3]
    change coreSimpleBochner D p (c•q).val (c•q).property x=c•v x
    change coreSimpleBochner D p (c•q).val (c•q).property x=_ at h1
    change v x=_ at h2
    rw [h1,h2]
    exact coreValueCompletion_smul p c (q.val x)

lemma coreSimpleMaps_norm (q:FiniteCoreSimple (Γ:=Γ) D):
    ‖coreSimpleFieldMap D p q‖=‖coreSimpleTraceMap D hD p q‖:=
  coreSimpleBochner_norm_eq D hD p q.val q.property

lemma coreSimpleMaps_eq_of_trace_eq (q r:FiniteCoreSimple (Γ:=Γ) D)
    (h:coreSimpleTraceMap D hD p q=coreSimpleTraceMap D hD p r):
    coreSimpleFieldMap D p q=coreSimpleFieldMap D p r:=by
  have h1:coreSimpleFieldMap D p (q-r)=coreSimpleFieldMap D p q-coreSimpleFieldMap D p r:=map_sub (coreSimpleFieldMap D p) q r
  have h2:coreSimpleTraceMap D hD p (q-r)=coreSimpleTraceMap D hD p q-coreSimpleTraceMap D hD p r:=map_sub (coreSimpleTraceMap D hD p) q r
  have he:‖coreSimpleFieldMap D p q-coreSimpleFieldMap D p r‖=0:=calc
    _=‖coreSimpleFieldMap D p (q-r)‖:=congrArg norm h1.symm
    _=‖coreSimpleTraceMap D hD p (q-r)‖:=coreSimpleMaps_norm D hD p (q-r)
    _=‖coreSimpleTraceMap D hD p q-coreSimpleTraceMap D hD p r‖:=congrArg norm h2
    _=0:=by rw [h,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

abbrev TraceSimpleRange:=LinearMap.range (coreSimpleTraceMap (Γ:=Γ) D hD p)

def traceSimpleChoice (x:TraceSimpleRange (Γ:=Γ) D hD p):FiniteCoreSimple (Γ:=Γ) D:=Classical.choose x.property
lemma traceSimpleChoice_spec (x:TraceSimpleRange (Γ:=Γ) D hD p):
    coreSimpleTraceMap D hD p (traceSimpleChoice D hD p x)=x.val:=Classical.choose_spec x.property

lemma traceSimpleChoice_field_eq (x:TraceSimpleRange (Γ:=Γ) D hD p)(q:FiniteCoreSimple (Γ:=Γ) D)
    (hq:coreSimpleTraceMap D hD p q=x.val):
    coreSimpleFieldMap D p (traceSimpleChoice D hD p x)=coreSimpleFieldMap D p q:=
  coreSimpleMaps_eq_of_trace_eq D hD p _ _ ((traceSimpleChoice_spec D hD p x).trans hq.symm)

/-- The canonical simple range of the actual trace Lp space embeds isometrically
and linearly in its genuine Bochner counterpart. Well-definedness follows
from the true trace norm identity, not an injection field or hypothesis. -/
def traceSimpleIsometry :TraceSimpleRange (Γ:=Γ) D hD p→ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toLinearMap:={
    toFun:=fun x=>coreSimpleFieldMap D p (traceSimpleChoice D hD p x)
    map_add':=by
      intro x y
      rw [traceSimpleChoice_field_eq D hD p (x+y) (traceSimpleChoice D hD p x+traceSimpleChoice D hD p y) (by
        rw [map_add,traceSimpleChoice_spec,traceSimpleChoice_spec];rfl),map_add]
    map_smul':=by
      intro c x
      rw [traceSimpleChoice_field_eq D hD p (c•x) (c•traceSimpleChoice D hD p x) (by
        rw [map_smul,traceSimpleChoice_spec];rfl),map_smul]
      rfl }
  norm_map' x:=by
    change ‖coreSimpleFieldMap D p (traceSimpleChoice D hD p x)‖=‖x.val‖
    rw [coreSimpleMaps_norm D hD p,traceSimpleChoice_spec]

lemma traceSimpleIsometry_of_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    traceSimpleIsometry D hD p ⟨coreSimpleTraceMap D hD p q,⟨q,rfl⟩⟩=coreSimpleFieldMap D p q:=
  traceSimpleChoice_field_eq D hD p _ q rfl

end
end R407

end

/-! ## R407.ActualSimpleCornerReceiver -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- Literal finite-valued sparse matrix for every finite corner simple
function, zero off its finite spatial set. No approximation is used here. -/
def coreSimpleOfCorner (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    CoreSimpleFn (Γ:=Γ) D:=SimpleFunc.piecewise {x:D|x.val∈E} (measurable_subtype_coe hE)
      (q.map (fun a=>matrixToCore F (fun i j=>a (i,j)))) 0

lemma coreSimpleOfCorner_apply (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ))(x:D):
    coreSimpleOfCorner D E hE F q x=if x.val∈E then matrixToCore F (fun i j=>q x (i,j)) else 0:=by
  simp [coreSimpleOfCorner,SimpleFunc.coe_piecewise,Set.indicator_apply]

include hD in
lemma coreSimpleOfCorner_finite (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
    (F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    orbitDomainMeasure D {x:D|coreSimpleOfCorner D E hE F q x≠0}<∞:=by
  have hsub:{x:D|coreSimpleOfCorner D E hE F q x≠0}⊆{x:D|x.val∈E}:=by
    intro x hx
    by_contra hn
    exact hx (by rw [coreSimpleOfCorner_apply D E hE F q x,if_neg (show x.val∉E from hn)])
  have hμ:orbitDomainMeasure D {x:D|x.val∈E}≤volume E:=by
    unfold orbitDomainMeasure
    change (Measure.comap ((↑):D→RealMat d) volume) (((↑):D→RealMat d) ⁻¹' E)≤volume E
    rw [Measure.comap_apply ((↑):D→RealMat d) Subtype.val_injective
      (fun s hs=>(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hs) (volume:Measure (RealMat d)) (measurable_subtype_coe hE)]
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩;exact hx
  exact ((measure_mono hsub).trans hμ).trans_lt hEf

lemma coreSimpleOfCorner_labels (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    simpleCoeffLabels D (coreSimpleOfCorner D E hE F q)⊆F.product F:=by
  intro z hz
  obtain ⟨a,ha,hz'⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨x,rfl⟩:=SimpleFunc.mem_range.mp ha
  rw [coreSimpleOfCorner_apply] at hz'
  by_cases hx:x.val∈E
  · rw [if_pos hx] at hz'
    exact Finsupp.support_onFinset_subset hz'
  · rw [if_neg hx] at hz'
    simp at hz'

/-- The sparse-function linear map agrees exactly with the previous genuine
spatial simple-block operator, including on all canonical exhausting cells. -/
theorem coreSimpleOfCorner_operator (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    coreSimpleOp D hD (coreSimpleOfCorner D E hE F q)=simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F))
      (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) (fun k=>fun i j=>k.val (i,j)) :=by
  let r:=coreSimpleOfCorner D E hE F q
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  have hco (i j:F)(x:D):r x (i.val,j.val)=simpleCornerEntry D E q i j x:=by
    unfold r
    rw [coreSimpleOfCorner_apply D E hE F q x]
    by_cases hx:x.val∈E
    · rw [if_pos hx,simpleCornerEntry,if_pos hx,matrixToCore_on]
    · simp [hx,simpleCornerEntry]
  let C:=∑ z∈F.product F,simpleCoeffBound D r z
  have hC:0≤C:=Finset.sum_nonneg (fun z _=>simpleCoeffBound_nonneg D r z)
  have hb (i j:F)(x:D):‖simpleCornerEntry D E q i j x‖≤C:=by
    rw [←hco i j x]
    exact (simpleCoeffBound_valid D r (i.val,j.val) x).trans
      (Finset.single_le_sum (fun z _=>simpleCoeffBound_nonneg D r z) (Finset.mem_product.mpr ⟨i.property,j.property⟩))
  have hEq (i j:F):simpleCoeffUnit D hD r (i.val,j.val)=orbitMatrixUnit D hD (simpleCornerEntry D E q i j)
      (simpleCornerEntry_measurable D E hE q i j) hC (hb i j) (ι i) (ι j):=by
    ext f
    filter_upwards [simpleCoeffUnit_ae D hD r (i.val,j.val) f,
      orbitMatrixUnit_ae D hD (simpleCornerEntry D E q i j) (simpleCornerEntry_measurable D E hE q i j) hC (hb i j) (ι i) (ι j) f] with x h1 h2
    change simpleCoeffUnit D hD r (i.val,j.val) f x=orbitMatrixUnit D hD _ _ _ _ _ _ f x
    rw [h1,h2,hco]
    rfl
  change coreSimpleOp D hD r=_
  rw [coreSimpleOp_sum_on D hD r (F.product F) (coreSimpleOfCorner_labels D E hE F q),
    simpleCornerBlock_eq_weighted D hD E hE q ι hC hb]
  calc
    _=∑ t∈F,∑ s∈F,simpleCoeffUnit D hD r (t,s):=Finset.sum_product F F _
    _=∑ i:F,∑ j:F,simpleCoeffUnit D hD r (i.val,j.val):=by
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_attach]
      simp
    _=_:=by simp_rw [hEq]

/-- The linear range of true sparse finite simple fields is dense in the
actual bounded finite-trace Lp core. -/
theorem traceSimpleRange_dense (p:ℝ)[Fact (1≤p)]:Dense ((↑(TraceSimpleRange (Γ:=Γ) D hD p)):Set (ActualTraceLpCore (Γ:=Γ) D hD p)):=by
  apply Metric.dense_iff.mpr
  intro T ε hε
  obtain ⟨n,q,_,hclose⟩:=actual_simple_trace_dense D hD T.val T.property.1 (Fact.out:(1:ℝ)≤p) T.property.2 hε
  let r:FiniteCoreSimple (Γ:=Γ) D:=⟨coreSimpleOfCorner D (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionLabels (Γ:=Γ) n) q,coreSimpleOfCorner_finite D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
      (orbitExhaustionSet_finite D n) _ q⟩
  let U:=coreSimpleTraceMap D hD p r
  refine ⟨U,?_ ,⟨r,rfl⟩⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm]
  change actualTracePNorm D hD p (T.val-coreSimpleOp D hD r.val)<ε
  unfold r
  rw [coreSimpleOfCorner_operator]
  exact hclose

end
end R407

end

/-! ## R407.ActualSimpleBochnerDensity -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

def finiteSimpleIndicator (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞)(a:Γ×Γ→₀ℂ):
    FiniteCoreSimple (Γ:=Γ) D:=by
  let q:CoreSimpleFn (Γ:=Γ) D:=SimpleFunc.piecewise E hE (SimpleFunc.const D a) 0
  refine ⟨q,?_⟩
  apply (measure_mono _).trans_lt hEf
  intro x hx
  by_contra he
  exact hx (by simp [q,SimpleFunc.coe_piecewise,he])

lemma fieldMap_simpleIndicator (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞)(a:Γ×Γ→₀ℂ):
    coreSimpleFieldMap D p (finiteSimpleIndicator D E hE hEf a)=
      indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf.ne (coreValueCompletion p a) :=by
  let q:=finiteSimpleIndicator D E hE hEf a
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),
    indicatorConstLp_coeFn (p:=schattenLpExponent p) (hs:=hE.nullMeasurableSet) (hμs:=hEf.ne) (c:=coreValueCompletion p a)] with x h1 h2
  change coreSimpleBochner D p q.val q.property x=_
  change coreSimpleBochner D p q.val q.property x=_ at h1
  rw [h1,h2]
  change coreValueCompletion p (q.val x)=_
  by_cases hx:x∈E
  · simp [q,finiteSimpleIndicator,SimpleFunc.coe_piecewise,hx]
  · simp [q,finiteSimpleIndicator,SimpleFunc.coe_piecewise,hx,coreValueCompletion_zero]

lemma indicatorCoreField_continuous (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞):
    Continuous (fun c:ActualSchattenCompletion Γ p=>indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf.ne c):=by
  have hp0:schattenLpExponent p≠0:=ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  let C:ℝ:=(orbitDomainMeasure D).real E^(1/(schattenLpExponent p).toReal)
  have hC:0≤C:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hLip:LipschitzWith ⟨C,hC⟩ (fun c:ActualSchattenCompletion Γ p=>indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf.ne c):=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm,indicatorConstLp_sub,norm_indicatorConstLp hp0 ENNReal.ofReal_ne_top,dist_eq_norm]
    change _≤C*‖a-b‖
    unfold C
    rw [mul_comm]
  exact hLip.continuous

abbrev FieldSimpleRange:=LinearMap.range (coreSimpleFieldMap (Γ:=Γ) D p)

lemma indicatorField_mem_closure (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞)
    (a:ActualSchattenCompletion Γ p):
    indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf.ne a∈(FieldSimpleRange (Γ:=Γ) D p).topologicalClosure :=by
  let R:=FieldSimpleRange (Γ:=Γ) D p
  have hClosed:IsClosed {a:ActualSchattenCompletion Γ p|indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf.ne a∈R.topologicalClosure}:=
    R.isClosed_topologicalClosure.preimage (indicatorCoreField_continuous D p E hE hEf)
  refine UniformSpace.Completion.induction_on a hClosed ?_
  intro x
  have he:=fieldMap_simpleIndicator D p E hE hEf (show Γ×Γ→₀ℂ from x)
  change indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf.ne (coreValueCompletion p x)∈R.topologicalClosure
  rw [←he]
  exact R.le_topologicalClosure ⟨finiteSimpleIndicator D E hE hEf x,rfl⟩

/-- Bochner density of genuine finite-valued finite matrix fields. It
uses density of the actual finite Schatten matrices in their Banach
completion followed by the ordinary Lp indicator induction theorem. -/
theorem coreSimpleFieldMap_denseRange :DenseRange (coreSimpleFieldMap (Γ:=Γ) D p):=by
  let R:=FieldSimpleRange (Γ:=Γ) D p
  let μ:=orbitDomainMeasure D
  let V:=ActualSchattenCompletion Γ p
  let r:=schattenLpExponent p
  let P: (D→V)→Prop:=fun f=>∀ hf:MemLp f r μ,hf.toLp f∈R.topologicalClosure
  have hind:∀ (c:V) ⦃E:Set D⦄,MeasurableSet E→μ E<∞→P (E.indicator fun _=>c):=by
    intro c E hE hEf hf
    exact indicatorField_mem_closure D p E hE hEf c
  have hadd:∀ ⦃f g:D→V⦄,Disjoint (Function.support f) (Function.support g)→MemLp f r μ→MemLp g r μ→P f→P g→P (f+g):=by
    intro f g _ hf hg hPf hPg hfg
    have he:(hfg.toLp (f+g))=hf.toLp f+hg.toLp g:=MemLp.toLp_add hf hg
    rw [he]
    exact R.topologicalClosure.add_mem (hPf hf) (hPg hg)
  have hclosed:IsClosed {f:Lp V r μ|P f}:=by
    convert R.isClosed_topologicalClosure using 1
    ext f
    change (∀ hf:MemLp f r μ,hf.toLp f∈R.topologicalClosure)↔f∈R.topologicalClosure
    simp only [Lp.toLp_coeFn]
    exact ⟨fun h=>h (Lp.memLp f),fun h _=>h⟩
  have hae:∀ ⦃f g:D→V⦄,f=ᵐ[μ]g→MemLp f r μ→P f→P g:=by
    intro f g he hf hPf hg
    rw [←MemLp.toLp_congr hf hg he]
    exact hPf hf
  have hAll:=MemLp.induction (μ:=μ) (p:=r) ENNReal.ofReal_ne_top P hind hadd hclosed hae
  intro f
  have hf:=hAll (Lp.memLp f) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at hf
  exact hf

end
end R407

end

/-! ## R407.ActualTraceBochnerIso -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

def actualTraceCoreFieldL :ActualTraceLpCore (Γ:=Γ) D hD p→L[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  (traceSimpleIsometry D hD p).toContinuousLinearMap.extend (Submodule.subtypeL (TraceSimpleRange D hD p))

lemma actualTraceCoreFieldL_on_simple (x:TraceSimpleRange (Γ:=Γ) D hD p):
    actualTraceCoreFieldL D hD p x.val=traceSimpleIsometry D hD p x:=
  ContinuousLinearMap.extend_eq _ (traceSimpleRange_dense D hD p).denseRange_val isUniformEmbedding_subtype_val.isUniformInducing _

lemma actualTraceCoreFieldL_norm (x:ActualTraceLpCore (Γ:=Γ) D hD p):
    ‖actualTraceCoreFieldL D hD p x‖=‖x‖:=by
  refine (traceSimpleRange_dense D hD p).denseRange_val.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceCoreFieldL D hD p).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceCoreFieldL_on_simple,LinearIsometry.norm_map]
    rfl

def actualTraceCoreFieldIso :ActualTraceLpCore (Γ:=Γ) D hD p→ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toLinearMap:=(actualTraceCoreFieldL D hD p).toLinearMap
  norm_map':=actualTraceCoreFieldL_norm D hD p

def actualTraceCompletionFieldL :ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  (actualTraceCoreFieldL D hD p).extend UniformSpace.Completion.toComplL

lemma actualTraceCompletionFieldL_on_core (x:ActualTraceLpCore (Γ:=Γ) D hD p):
    actualTraceCompletionFieldL D hD p (x:ActualTraceLpCompletion D hD p)=actualTraceCoreFieldL D hD p x :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe (ActualTraceLpCore (Γ:=Γ) D hD p)) _

lemma actualTraceCompletionFieldL_norm (x:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    ‖actualTraceCompletionFieldL D hD p x‖=‖x‖:=by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceCompletionFieldL D hD p).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceCompletionFieldL_on_core,actualTraceCoreFieldL_norm,UniformSpace.Completion.norm_coe]

def actualTraceCompletionFieldIso :ActualTraceLpCompletion (Γ:=Γ) D hD p→ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toLinearMap:=(actualTraceCompletionFieldL D hD p).toLinearMap
  norm_map':=actualTraceCompletionFieldL_norm D hD p

lemma actualTraceCompletionFieldIso_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    actualTraceCompletionFieldIso D hD p ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p)=coreSimpleFieldMap D p q:=by
  change actualTraceCompletionFieldL D hD p _=_
  rw [actualTraceCompletionFieldL_on_core]
  exact (actualTraceCoreFieldL_on_simple D hD p ⟨coreSimpleTraceMap D hD p q,⟨q,rfl⟩⟩).trans
    (traceSimpleIsometry_of_simple D hD p q)

lemma actualTraceCompletionFieldIso_surjective :Function.Surjective (actualTraceCompletionFieldIso (Γ:=Γ) D hD p):=by
  let f:=actualTraceCompletionFieldIso (Γ:=Γ) D hD p
  have hd:DenseRange f:=by
    apply (coreSimpleFieldMap_denseRange (Γ:=Γ) D p).mono
    rintro _ ⟨q,rfl⟩
    exact ⟨(coreSimpleTraceMap D hD p q:ActualTraceLpCompletion D hD p),actualTraceCompletionFieldIso_on_simple D hD p q⟩
  have hc:IsClosed (Set.range f):=f.isometry.isClosedEmbedding.isClosed_range
  intro y
  have hy:=hd y
  rwa [hc.closure_eq] at hy

/-- V6 Proposition 3.1 isometric Lp identification: the genuine
bounded trace-finite VN core completion is the actual Bochner Lp space
with values in the genuine Schatten normed completion, all 1≤p<∞.
It agrees on the literal finite matrix fields on both sides. -/
def actualTraceBochnerEquiv :ActualTraceLpCompletion (Γ:=Γ) D hD p≃ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  LinearIsometryEquiv.ofSurjective (actualTraceCompletionFieldIso D hD p) (actualTraceCompletionFieldIso_surjective D hD p)

lemma actualTraceBochnerEquiv_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    actualTraceBochnerEquiv D hD p ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p)=coreSimpleFieldMap D p q:=
  actualTraceCompletionFieldIso_on_simple D hD p q

end
end R407

end

/-! ## R407.ActualFieldNormExact -/

@[expose] public section
namespace R407
open Filter Set Matrix MeasureTheory UniformSpace
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {Γ:Type*} [Group Γ]
variable (m:Γ→ℂ)(p:ℝ)[Fact (1≤p)]
variable {X:Type*} [MeasurableSpace X](μ:Measure X)
variable {E:Set X}(hE:MeasurableSet E)(hE0:μ E≠0)(hEf:μ E≠∞)

lemma fieldSchur_indicator {C:ℝ}(h:finiteLabelSchurBound m p C)
    (a:ActualSchattenCompletion Γ p) :
    actualFieldSchur m p μ h (indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf a)=
      indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf (completedSchur m p h a) := by
  apply Lp.ext
  filter_upwards [actualFieldSchur_ae m p μ h (indicatorConstLp (schattenLpExponent p) hE.nullMeasurableSet hEf a),
    indicatorConstLp_coeFn (p:=schattenLpExponent p) (c:=a) (hs:=hE.nullMeasurableSet) (hμs:=hEf),
    indicatorConstLp_coeFn (p:=schattenLpExponent p) (c:=completedSchur m p h a) (hs:=hE.nullMeasurableSet) (hμs:=hEf)] with x h1 h2 h3
  rw [h1,h2,h3]
  by_cases hx:x∈E <;> simp [hx]

include hE hE0 hEf in
/-- Exact Bochner operator norm, not merely an upper bound: any genuine
positive finite measure cell tests the complete Schatten norm. -/
theorem actualFieldSchur_norm_eq {C:ℝ}(h:finiteLabelSchurBound m p C):
    ‖actualFieldSchur m p μ h‖=‖completedSchur m p h‖ := by
  apply le_antisymm (ContinuousLinearMap.norm_compLpL_le _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  let r:=schattenLpExponent p
  have hr0:r≠0:=ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  have hrTop:r≠∞:=ENNReal.ofReal_ne_top
  have hv:0<(μ E).toReal^(1/r.toReal):=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hE0 hEf) _
  have hb:‖actualFieldSchur m p μ h (indicatorConstLp r hE.nullMeasurableSet hEf a)‖≤
      ‖actualFieldSchur m p μ h‖*‖indicatorConstLp r hE.nullMeasurableSet hEf a‖ :=
    (actualFieldSchur m p μ h).le_opNorm _
  rw [fieldSchur_indicator m p μ hE hEf h a,norm_indicatorConstLp hr0 hrTop,
    norm_indicatorConstLp hr0 hrTop] at hb
  apply le_of_mul_le_mul_right _ hv
  change _* (μ E).toReal^(1/r.toReal) ≤ _
  simpa only [Measure.real,mul_assoc,actualFieldSchur] using hb
end
end R407

end

/-! ## R407.ActualAmbientSchur -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)] (m:Γ→ℂ)

def sparseSchurSimple (q:FiniteCoreSimple (Γ:=Γ) D):FiniteCoreSimple (Γ:=Γ) D:=by
  refine ⟨q.val.map (coreSchur m),?_⟩
  apply (measure_mono _).trans_lt q.property
  intro x hx
  change q.val x≠0
  intro hz
  apply hx
  change coreSchur m (q.val x)=0
  rw [hz]
  ext z
  simp

lemma completedSchur_coreValue {C:ℝ}(h:finiteLabelSchurBound m p C)(a:Γ×Γ→₀ℂ):
    completedSchur m p h (coreValueCompletion p a)=coreValueCompletion p (coreSchur m a):=
  completedSchurAdd_coe m p h (a:ActualSchattenCore Γ p)

lemma fieldSchur_sparseSimple {C:ℝ}(h:finiteLabelSchurBound m p C)(q:FiniteCoreSimple (Γ:=Γ) D):
    actualFieldSchur m p (orbitDomainMeasure D) h (coreSimpleFieldMap D p q)=
      coreSimpleFieldMap D p (sparseSchurSimple D m q) :=by
  let r:=sparseSchurSimple D m q
  apply Lp.ext
  filter_upwards [actualFieldSchur_ae m p (orbitDomainMeasure D) h (coreSimpleFieldMap D p q),
    MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),
    MemLp.coeFn_toLp (coreSimpleValue_memLp D p r.val r.property)] with x h1 h2 h3
  rw [h1]
  change completedSchur m p h (coreSimpleBochner D p q.val q.property x)=coreSimpleBochner D p r.val r.property x
  change coreSimpleBochner D p q.val q.property x=_ at h2
  change coreSimpleBochner D p r.val r.property x=_ at h3
  rw [h2,h3]
  exact completedSchur_coreValue p m h (q.val x)

/-- Realized operator on the actual finite-trace VN Lp Banach completion.
The transfer is an actual isometric equivalence, not an arbitrary oracle. -/
def actualAmbientSchur {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p:=
  let e:=actualTraceBochnerEquiv (Γ:=Γ) D hD p
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((actualFieldSchur m p (orbitDomainMeasure D) h).comp e.toLinearIsometry.toContinuousLinearMap)

lemma actualAmbientSchur_apply {C:ℝ}(h:finiteLabelSchurBound m p C)(x:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    actualAmbientSchur D hD p m h x=(actualTraceBochnerEquiv D hD p).symm
      (actualFieldSchur m p (orbitDomainMeasure D) h (actualTraceBochnerEquiv D hD p x)):=rfl

/-- Exact action on the genuine finite spatial core, hence on the original
finite Haar convolution coefficient witnesses. -/
theorem actualAmbientSchur_on_simple {C:ℝ}(h:finiteLabelSchurBound m p C)(q:FiniteCoreSimple (Γ:=Γ) D):
    actualAmbientSchur D hD p m h ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p)=
      ((coreSimpleTraceMap D hD p (sparseSchurSimple D m q)):ActualTraceLpCompletion D hD p):=by
  rw [actualAmbientSchur_apply,actualTraceBochnerEquiv_on_simple,fieldSchur_sparseSimple D p m h]
  apply (actualTraceBochnerEquiv D hD p).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualTraceBochnerEquiv_on_simple]

/-- Exact ordinary operator norm, given one nonnull finite spatial cell. -/
theorem actualAmbientSchur_norm_eq {C:ℝ}(h:finiteLabelSchurBound m p C)
    (E:Set D)(hE:MeasurableSet E)(hE0:orbitDomainMeasure D E≠0)(hEf:orbitDomainMeasure D E≠∞):
    ‖actualAmbientSchur D hD p m h‖=‖completedSchur m p h‖ :=by
  let e:=actualTraceBochnerEquiv (Γ:=Γ) D hD p
  let F:=actualFieldSchur m p (orbitDomainMeasure D) h
  let T:=actualAmbientSchur D hD p m h
  have hEq:‖T‖=‖F‖:=by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
      intro x
      change ‖T x‖≤‖F‖*‖x‖
      rw [actualAmbientSchur_apply,LinearIsometryEquiv.norm_map]
      exact (F.le_opNorm (e x)).trans_eq (by rw [e.norm_map])
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
      intro y
      have h1:‖T (e.symm y)‖≤‖T‖*‖e.symm y‖:=T.le_opNorm _
      change ‖e.symm (F (e (e.symm y)))‖≤‖T‖*‖e.symm y‖ at h1
      simpa only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using h1
  exact hEq.trans (actualFieldSchur_norm_eq m p (orbitDomainMeasure D) hE hE0 hEf h)

end
end R407

end

/-! ## R407.ActualFinitePhysicalSchur -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

def actualHaarField (f:HaarHilbert (actualHaar ρ)) (x:RealMat d) (t s:Γ):ℂ :=
  actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s

include hdis in
/-- Genuine L² field recovery is unique. An almost-everywhere equality of
all orbit matrix coefficients determines the actual physical Haar L² vector,
using the full orbit measure disintegration, not an injected norm axiom. -/
theorem actualHaarField_injective_ae (f g:HaarHilbert (actualHaar ρ))
    (hEq:∀t s:Γ,(fun x=>actualHaarField ρ f x t s)=ᵐ[volume.restrict D]fun x=>actualHaarField ρ g x t s) :
    f=g := by
  let a:=fun γ=>partialCoefficients d (actualHaarToProduct ρ f) γ
  let b:=fun γ=>partialCoefficients d (actualHaarToProduct ρ g) γ
  have hCoeff(γ:Γ):(a γ:RealMat d→ℂ)=ᵐ[volume] b γ := by
    let F:RealMat d→ℝ≥0∞:=fun x=>‖a γ x-b γ x‖ₑ^2
    have hFm:Measurable F:=(((Lp.stronglyMeasurable (a γ)).measurable.sub
      (Lp.stronglyMeasurable (b γ)).measurable).enorm.pow_const 2)
    have hZero(t:Γ):∀ᵐ x ∂volume.restrict D,F (realDualAct ρ t x)=0 := by
      filter_upwards [hEq t (γ⁻¹*t)] with x hx
      have hLabel:t*(γ⁻¹*t)⁻¹=γ:=by group
      change a (t*(γ⁻¹*t)⁻¹) (realDualAct ρ t x)=b (t*(γ⁻¹*t)⁻¹) (realDualAct ρ t x) at hx
      rw [hLabel] at hx
      simp [F,hx]
    have he:∫⁻ x,F x∂volume=0 := by
      rw [hdis F hFm]
      have hsum:(fun x=>∑'t:Γ,F (realDualAct ρ t x))=ᵐ[volume.restrict D]0 := by
        filter_upwards [ae_all_iff.mpr hZero] with x hx
        simp_rw [hx,tsum_zero]
        rfl
      rw [lintegral_congr_ae hsum];simp
    filter_upwards [(lintegral_eq_zero_iff hFm).mp he] with x hx
    change ‖a γ x-b γ x‖ₑ^2=0 at hx
    have hz:‖a γ x-b γ x‖ₑ=0:=by simpa only [pow_eq_zero_iff (by norm_num:2≠0)] using hx
    exact sub_eq_zero.mp (enorm_eq_zero.mp hz)
  have hp:(fun z:RealMat d×Γ=>a z.2 z.1)=ᵐ[volume.prod Measure.count]fun z=>b z.2 z.1 :=
    (counted_ae_eq volume
      (measurable_from_prod_countable_left (fun γ=>(Lp.stronglyMeasurable (a γ)).measurable))
      (measurable_from_prod_countable_left (fun γ=>(Lp.stronglyMeasurable (b γ)).measurable))).mpr hCoeff
  apply (actualGroupPartialFourier ρ).injective
  apply Lp.ext
  exact (actualGroupPartialFourier_ae ρ f).trans (hp.trans (actualGroupPartialFourier_ae ρ g).symm)

variable {I:Type*} [Fintype I] (ι:I↪Γ) (E:Set (RealMat d)) (hE:MeasurableSet E)
def blockSchur (m:Γ→ℂ) (A:Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j=>m (ι i*(ι j)⁻¹)*A i j

lemma finiteBlockField_schur (m:Γ→ℂ) (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ) :
    finiteBlockField E ι (blockSchur ι m A) x t s=m (t*s⁻¹)*finiteBlockField E ι A x t s := by
  unfold finiteBlockField
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:x∈E∧t=ι i∧s=ι j
  · simp [blockSchur,h,h.2.1,h.2.2]
  · simp [h]

variable (e:D×Γ≃ᵐnonsingular d)
variable (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)

include hD hE he hdis in
/-- Every finite spatial test matrix has a genuine Haar L² convolution
coefficient vector; its actual physical multiplication by m(g) is the
genuine Haar L² vector for the Schur product, not a merely formal
identification of two matrices. -/
theorem actual_finite_physical_Schur (m:Γ→ℂ) {C:ℝ}(hm:∀γ,‖m γ‖≤C)
    (A:Matrix I I ℂ)(hED:E⊆D)(hEf:volume E<∞) :
    ∃ f:HaarHilbert (actualHaar ρ),
      (∀t s:Γ,(fun x=>actualHaarField ρ f x t s)=ᵐ[volume.restrict D]
        fun x=>finiteBlockField E ι A x t s) ∧
      (∀t s:Γ,(fun x=>actualHaarField ρ (haarLabelMul ρ m hm f) x t s)=ᵐ[volume.restrict D]
        fun x=>finiteBlockField E ι (blockSchur ι m A) x t s) := by
  obtain ⟨f,hf,_⟩:=finiteBlock_true_Haar_witness ρ D hD E hE ι e he hdis A hED hEf
  refine ⟨f,hf,fun t s=>?_⟩
  have h:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actual_L2_Schur_intertwine ρ m hm f t s)
  filter_upwards [h,hf t s] with x h1 h2
  change actualHaarField ρ (haarLabelMul ρ m hm f) x t s=
      m (t*s⁻¹)*actualHaarField ρ f x t s at h1
  change actualHaarField ρ f x t s=finiteBlockField E ι A x t s at h2
  rw [h1,h2]
  exact (finiteBlockField_schur (Γ:=Γ) (E:=E) (ι:=ι) m A x t s).symm

end
end R407

end

/-! ## R407.ActualHaarSimpleEnergy -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000

lemma finiteSchatten_two_frobenius {I:Type*}[Fintype I](A:Matrix I I ℂ):
    (finiteSchatten 2 A)^2=∑ i:I,∑ j:I,‖A i j‖^2 :=by
  have he:=finiteSchatten_pow_trace (p:=2) A (by norm_num)
  rw [show (2:ℝ)/2=1 by norm_num] at he
  simp_rw [Real.rpow_one] at he
  have hC:cfc (fun t:ℝ=>t) (star A*A)=star A*A:=cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self A)
  rw [hC] at he
  have he':(finiteSchatten 2 A)^2=Complex.re (Matrix.trace (star A*A)):=by
    simpa only [Real.rpow_two] using he
  calc
    _=∑ i:I,∑ j:I,‖A j i‖^2:=by
      rw [he',Matrix.trace,Complex.re_sum]
      simp only [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      change (star (A j i)*A j i).re=‖A j i‖^2
      rw [show star (A j i)*A j i=(Complex.normSq (A j i):ℂ) from Complex.normSq_eq_conj_mul_self.symm,
        Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    _=_:=Finset.sum_comm

variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma coreMatrix_frobenius (a:Γ×Γ→₀ℂ):
    ∑'t:Γ,∑'s:Γ,‖a (t,s)‖ₑ^2=ENNReal.ofReal ((finitelySupportedSchattenPNorm 2 a)^2) :=by
  let F:=matrixCoreLabels a
  have hrow (t:Γ)(ht:t∉F):(∑'s:Γ,‖a (t,s)‖ₑ^2)=0:=by
    have hz (s:Γ):a (t,s)=0:=by
      by_contra hn
      exact ht (matrixCoreLabels_mem a t s hn).1
    simp_rw [hz,enorm_zero,zero_pow (by norm_num:2≠0),tsum_zero]
  rw [tsum_eq_sum hrow]
  have hcol (t:Γ):∑'s:Γ,‖a (t,s)‖ₑ^2=∑ s∈F,‖a (t,s)‖ₑ^2:=by
    apply tsum_eq_sum
    intro s hs
    have hz:a (t,s)=0:=by
      by_contra hn
      exact hs (matrixCoreLabels_mem a t s hn).2
    simp [hz]
  simp_rw [hcol]
  unfold finitelySupportedSchattenPNorm
  rw [finiteSchatten_two_frobenius,ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_attach,ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro j hj
  change ‖a (i.val,j.val)‖ₑ^2=ENNReal.ofReal (‖a (i.val,j.val)‖^2)
  rw [←ofReal_norm,←Real.rpow_natCast,←ENNReal.rpow_natCast,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]

/-- For the physical Fourier coefficient recovery, extend the sparse
matrix entries literally by zero outside the actual measurable transversal. -/
def coreRawField (q:CoreSimpleFn (Γ:=Γ) D)(x:RealMat d)(t s:Γ):ℂ:=
  if hx:x∈D then q ⟨x,hx⟩ (t,s) else 0
lemma coreRawField_inside (q:CoreSimpleFn (Γ:=Γ) D)(x:D)(t s:Γ):coreRawField D q x.val t s=q x (t,s):=by
  unfold coreRawField
  rw [dif_pos x.property]
include hD in
lemma coreRawField_measurable (q:CoreSimpleFn (Γ:=Γ) D)(t s:Γ):Measurable (fun x=>coreRawField D q x t s):=by
  unfold coreRawField
  exact Measurable.dite (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using
    (q.map (fun a:Γ×Γ→₀ℂ=>a (t,s))).measurable) measurable_const hD

/-- Actual Haar coefficient square energy equals the genuine trace-square
on the full finite sparse matrix field core. -/
theorem coreRawField_energy (q:FiniteCoreSimple (Γ:=Γ) D):
    ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖coreRawField D q.val x t s‖ₑ^2 ∂volume=
    actualTraceMoment D hD 2 (coreSimpleOp D hD q.val):=by
  rw [coreSimpleOp_moment_eq D hD q.val q.property (by norm_num:0<(2:ℝ))]
  rw [←lintegral_subtype_comap (μ:=volume) hD]
  apply lintegral_congr
  intro x
  simp_rw [coreRawField_inside]
  rw [Real.rpow_two]
  exact coreMatrix_frobenius (q.val x)

end
end R407

end

/-! ## R407.ActualHaarSimpleMap -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (D:Set (RealMat d))(hD:MeasurableSet D)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma fiberFamily_add_actual (a b:ProductL2 (I:=Γ) (volume:Measure (RealMat d))):
    fiberFamily volume (a+b)=fiberFamily volume a+fiberFamily volume b:=by
  apply (assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).injective
  rw [assemble_fiberFamily,map_add,assemble_fiberFamily,assemble_fiberFamily]
lemma fiberFamily_smul_actual (c:ℂ)(a:ProductL2 (I:=Γ) (volume:Measure (RealMat d))):
    fiberFamily volume (c•a)=c•fiberFamily volume a:=by
  apply (assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).injective
  rw [assemble_fiberFamily,map_smul,assemble_fiberFamily]
lemma partialCoefficients_add_actual (a b:ProductL2 (I:=Γ) (volume:Measure (RealMat d)))(g:Γ):
    partialCoefficients d (a+b) g=partialCoefficients d a g+partialCoefficients d b g:=by
  have h:=congrArg (fun f:FiberFamily (I:=Γ) (volume:Measure (RealMat d))=>f g) (fiberFamily_add_actual a b)
  change fiberLp volume (a+b) g=fiberLp volume a g+fiberLp volume b g at h
  unfold partialCoefficients
  rw [h,LinearIsometryEquiv.map_add]
lemma partialCoefficients_smul_actual (c:ℂ)(a:ProductL2 (I:=Γ) (volume:Measure (RealMat d)))(g:Γ):
    partialCoefficients d (c•a) g=c•partialCoefficients d a g:=by
  have h:=congrArg (fun f:FiberFamily (I:=Γ) (volume:Measure (RealMat d))=>f g) (fiberFamily_smul_actual c a)
  change fiberLp volume (c•a) g=c•fiberLp volume a g at h
  unfold partialCoefficients
  rw [h,LinearIsometryEquiv.map_smul]

lemma actualHaarField_add (f g:HaarHilbert (actualHaar ρ))(t s:Γ):
    (fun x=>actualHaarField ρ (f+g) x t s)=ᵐ[volume] fun x=>actualHaarField ρ f x t s+actualHaarField ρ g x t s:=by
  let γ:=t*s⁻¹
  have h:=Lp.coeFn_add (partialCoefficients d (actualHaarToProduct ρ f) γ) (partialCoefficients d (actualHaarToProduct ρ g) γ)
  rw [←partialCoefficients_add_actual,←LinearIsometryEquiv.map_add] at h
  exact (betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae h
lemma actualHaarField_smul (c:ℂ)(f:HaarHilbert (actualHaar ρ))(t s:Γ):
    (fun x=>actualHaarField ρ (c•f) x t s)=ᵐ[volume] fun x=>c*actualHaarField ρ f x t s:=by
  let γ:=t*s⁻¹
  have h:=Lp.coeFn_smul c (partialCoefficients d (actualHaarToProduct ρ f) γ)
  rw [←partialCoefficients_smul_actual,←LinearIsometryEquiv.map_smul] at h
  exact (betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae h

include hD e he hdis in
/-- Genuine Haar L² inverse of every finite simple matrix field. -/
theorem actualHaarCoreVector_exists (q:FiniteCoreSimple (Γ:=Γ) D):
    ∃ f:HaarHilbert (actualHaar ρ),∀t s:Γ,(fun x=>actualHaarField ρ f x t s)=ᵐ[volume.restrict D]
      (fun x=>coreRawField D q.val x t s):=by
  apply actual_coefficient_recovery ρ hD e he hdis (coreRawField D q.val) (coreRawField_measurable D hD q.val)
  rw [coreRawField_energy D hD q]
  exact lt_top_iff_ne_top.mpr (coreSimpleOp_moment_finite D hD q.val q.property (by norm_num:0<(2:ℝ)))

def actualHaarCoreVector (q:FiniteCoreSimple (Γ:=Γ) D):HaarHilbert (actualHaar ρ):=
  Classical.choose (actualHaarCoreVector_exists ρ D hD e he hdis q)
lemma actualHaarCoreVector_spec (q:FiniteCoreSimple (Γ:=Γ) D)(t s:Γ):
    (fun x=>actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q) x t s)=ᵐ[volume.restrict D]
      (fun x=>coreRawField D q.val x t s):=Classical.choose_spec (actualHaarCoreVector_exists ρ D hD e he hdis q) t s

lemma actualHaarCoreVector_norm (q:FiniteCoreSimple (Γ:=Γ) D):
    ‖actualHaarCoreVector ρ D hD e he hdis q‖=actualTracePNorm D hD 2 (coreSimpleOp D hD q.val):=by
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  have hpl:=actual_Plancherel_field ρ D hdis (actualHaarToProduct ρ f)
  rw [LinearIsometryEquiv.norm_map] at hpl
  have heq:(∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualHaarField ρ f x t s‖ₑ^2 ∂volume)=
      ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖coreRawField D q.val x t s‖ₑ^2 ∂volume:=by
    apply lintegral_congr_ae
    have hx:∀ᵐ x∂volume.restrict D,∀t s:Γ,actualHaarField ρ f x t s=coreRawField D q.val x t s:=
      ae_all_iff.mpr (fun t=>ae_all_iff.mpr (actualHaarCoreVector_spec ρ D hD e he hdis q t))
    filter_upwards [hx] with x hx
    simp_rw [hx]
  change (∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualHaarField ρ f x t s‖ₑ^2 ∂volume)=ENNReal.ofReal (‖f‖^2) at hpl
  rw [heq,coreRawField_energy D hD q] at hpl
  unfold actualTracePNorm
  rw [hpl,ENNReal.toReal_ofReal (sq_nonneg _),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  norm_num [Real.rpow_one]
  rfl

lemma actualHaarCoreVector_add (q r:FiniteCoreSimple (Γ:=Γ) D):
    actualHaarCoreVector ρ D hD e he hdis (q+r)=actualHaarCoreVector ρ D hD e he hdis q+actualHaarCoreVector ρ D hD e he hdis r:=by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have ha:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actualHaarField_add ρ (actualHaarCoreVector ρ D hD e he hdis q) (actualHaarCoreVector ρ D hD e he hdis r) t s)
  filter_upwards [ha,actualHaarCoreVector_spec ρ D hD e he hdis (q+r) t s,
    actualHaarCoreVector_spec ρ D hD e he hdis q t s,actualHaarCoreVector_spec ρ D hD e he hdis r t s,
    ae_restrict_mem hD] with x h1 h2 h3 h4 hx
  rw [h2,h1,h3,h4]
  simp [coreRawField,hx]

lemma actualHaarCoreVector_smul (c:ℂ)(q:FiniteCoreSimple (Γ:=Γ) D):
    actualHaarCoreVector ρ D hD e he hdis (c•q)=c•actualHaarCoreVector ρ D hD e he hdis q:=by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have ha:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actualHaarField_smul ρ c (actualHaarCoreVector ρ D hD e he hdis q) t s)
  filter_upwards [ha,actualHaarCoreVector_spec ρ D hD e he hdis (c•q) t s,
    actualHaarCoreVector_spec ρ D hD e he hdis q t s,ae_restrict_mem hD] with x h1 h2 h3 hx
  rw [h2,h1,h3]
  simp [coreRawField,hx]

def actualHaarCoreMap :FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]HaarHilbert (actualHaar ρ) where
  toFun:=actualHaarCoreVector ρ D hD e he hdis
  map_add':=actualHaarCoreVector_add ρ D hD e he hdis
  map_smul':=actualHaarCoreVector_smul ρ D hD e he hdis

/-- Physical multiplication by the constant-in-vector symbol equals
actual sparse Schur multiplication on the complete common simple core. -/
theorem actualHaarCoreMap_schur (m:Γ→ℂ){C:ℝ}(hm:∀g,‖m g‖≤C)(q:FiniteCoreSimple (Γ:=Γ) D):
    haarLabelMul ρ m hm (actualHaarCoreMap ρ D hD e he hdis q)=actualHaarCoreMap ρ D hD e he hdis (sparseSchurSimple D m q):=by
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have h:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actual_L2_Schur_intertwine ρ m hm (actualHaarCoreVector ρ D hD e he hdis q) t s)
  filter_upwards [h,actualHaarCoreVector_spec ρ D hD e he hdis q t s,
    actualHaarCoreVector_spec ρ D hD e he hdis (sparseSchurSimple D m q) t s,ae_restrict_mem hD] with x h1 h2 h3 hx
  change actualHaarField ρ (haarLabelMul ρ m hm (actualHaarCoreVector ρ D hD e he hdis q)) x t s=
    actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis (sparseSchurSimple D m q)) x t s
  change actualHaarField ρ _ x t s=m (t*s⁻¹)*actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q) x t s at h1
  rw [h1,h2,h3]
  simp [coreRawField,hx,sparseSchurSimple]

end
end R407

end

/-! ## R407.ActualMultiplierLimit -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}

/-- Strong L² convergence of uniformly bounded measurable multipliers
under genuine pointwise convergence. This is the analytic DCT needed
in the physical dilation proof of restriction. -/
theorem actual_boundedMul_strong_limit
    (b:ℕ→X→ℂ) (a:X→ℂ) (hb:∀n,Measurable (b n)) (ha:Measurable a)
    {C:ℝ} (hC0:0≤C) (hB:∀n x,‖b n x‖≤C) (hA:∀x,‖a x‖≤C)
    (hlim:∀ᵐ x∂μ,Tendsto (fun n=>b n x) atTop (𝓝 (a x))) (v:Lp ℂ 2 μ) :
    Tendsto (fun n=>boundedMulOp (b n) (hb n) (hB n) v) atTop
      (𝓝 (boundedMulOp a ha hA v)) := by
  let V:=fun n=>boundedMulOp (b n) (hb n) (hB n) v
  let W:=boundedMulOp a ha hA v
  let E:ℕ→X→ℝ≥0∞:=fun n x=>‖(V n-W) x‖ₑ^2
  let Ec:X→ℝ≥0∞:=fun x=>(ENNReal.ofReal (2*C))^2*‖v x‖ₑ^2
  have hEq(n:ℕ):E n=ᵐ[μ]fun x=>‖(b n x-a x)*v x‖ₑ^2 := by
    filter_upwards [boundedMulOp_ae (b n) (hb n) (hB n) v,boundedMulOp_ae a ha hA v,
      Lp.coeFn_sub (V n) W] with x h1 h2 h3
    change ‖(V n-W) x‖ₑ^2=_
    rw [h3]
    change ‖V n x-W x‖ₑ^2=_
    rw [h1,h2,sub_mul]
  have hDom(n:ℕ):E n≤ᵐ[μ]Ec := by
    filter_upwards [hEq n] with x hx
    rw [hx]
    have hn:‖b n x-a x‖≤2*C:=by linarith [norm_sub_le (b n x) (a x),hB n x,hA x]
    have he:‖b n x-a x‖ₑ≤ENNReal.ofReal (2*C):=by
      rw [←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hn
    rw [enorm_mul,mul_pow]
    unfold Ec
    gcongr
  have hLim:∀ᵐ x∂μ,Tendsto (fun n=>E n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hEq,hlim] with x hx ht
    simp_rw [hx]
    have h := (ht.sub (tendsto_const_nhds (x:=a x))).mul (tendsto_const_nhds (x:=v x))
    rw [sub_self,zero_mul] at h
    have h':Tendsto (fun n=>‖(b n x-a x)*v x‖ₑ) atTop (𝓝 0):=by
      simpa only [enorm_zero] using! continuous_enorm.continuousAt.tendsto.comp h
    simpa only [Function.comp_def,zero_pow (by norm_num:2≠0)] using (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h'
  have hFin:(∫⁻x,Ec x∂μ)≠∞ := by
    unfold Ec
    rw [lintegral_const_mul _ ((Lp.stronglyMeasurable v).measurable.enorm.pow_const 2),←actualLp2_energy v]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hDCT:=tendsto_lintegral_of_dominated_convergence' Ec
    (fun n=>((Lp.stronglyMeasurable (V n-W)).measurable.enorm.pow_const 2).aemeasurable)
    hDom hFin hLim
  simp only [lintegral_zero] at hDCT
  have hsq:Tendsto (fun n=>ENNReal.ofReal (‖V n-W‖^2)) atTop (𝓝 0) :=
    hDCT.congr (fun n=>(actualLp2_energy (V n-W)).symm)
  have hr: Tendsto (fun n=>‖V n-W‖^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (sq_nonneg _)] using
      ((ENNReal.continuousAt_toReal (x:=0) (by simp)).tendsto.comp hsq)
  have hn:Tendsto (fun n=>‖V n-W‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hr
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Actual physical rescaling of the symbol, no continuity in the discrete
index needed. The rescaled physical multiplier tends strongly to the
constant-in-vector symbol at every Haar L² vector. -/
theorem actual_physical_symbol_dilation_limit
    (M:RealMat d×Γ→ℂ) (hM:Measurable M) (hMc:∀g,Continuous (fun x=>M (x,g)))
    {C:ℝ} (hC0:0≤C) (hC:∀p,‖M p‖≤C)
    (r:ℕ→ℝ) (hr:Tendsto r atTop (𝓝 0)) (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    Tendsto (fun n=>boundedMulOp (μ:=((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)))
      (fun p:RealMat d×Γ=>M (r n • p.1,p.2))
      (hM.comp (measurable_fst.const_smul (r n) |>.prodMk measurable_snd))
      (fun p=>hC _) f) atTop (𝓝 (productLabelMul (fun g=>M (0,g)) (fun g=>hC _) f)) := by
  apply actual_boundedMul_strong_limit
  · exact hC0
  · filter_upwards with p
    have hs:Tendsto (fun n=>r n • p.1) atTop (𝓝 0) := by
      simpa only [zero_smul] using hr.smul (tendsto_const_nhds (x:=p.1))
    exact ((hMc p.2).tendsto 0).comp hs

end
end R407

end

/-! ## R407.ActualProductDilation -/

@[expose] public section
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}

abbrev PhysicalProductL2 (Γ:Type*) [MeasurableSpace Γ] (d:ℕ):=ProductL2 (I:=Γ) (volume:Measure (RealMat d))
def scaleProduct (r:ℝ)(z:RealMat d×Γ):RealMat d×Γ:=(r•z.1,z.2)
lemma scaleProduct_measurable (r:ℝ):Measurable (scaleProduct (Γ:=Γ) (d:=d) r):=
  (measurable_fst.const_smul r).prodMk measurable_snd
lemma scaleProduct_map {r:ℝ}(hr:0<r):
    Measure.map (scaleProduct (Γ:=Γ) (d:=d) r) ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ))=
    ENNReal.ofReal ((scaleVol d r)⁻¹)•((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)):=by
  change Measure.map (Prod.map (fun x:RealMat d=>r•x) id) ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ))=_
  rw [←Measure.map_prod_map (volume:Measure (RealMat d)) (Measure.count:Measure Γ) (continuous_const_smul r).measurable measurable_id,Measure.map_id,scaleMap_volume hr,Measure.prod_smul_left]
lemma scaleProduct_QMP {r:ℝ}(hr:0<r):QuasiMeasurePreserving (scaleProduct (Γ:=Γ) (d:=d) r)
    ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)) ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)):=by
  refine ⟨(scaleProduct_measurable r).aemeasurable,?_⟩
  rw [scaleProduct_map hr]
  exact Measure.smul_absolutelyContinuous
lemma productRawScale_energy {r:ℝ}(hr:0<r)(f:PhysicalProductL2 Γ d):
    ∫⁻z:RealMat d×Γ,‖f (scaleProduct r z)‖ₑ^2 ∂((volume:Measure (RealMat d)).prod Measure.count)=
      ENNReal.ofReal ((scaleVol d r)⁻¹)*ENNReal.ofReal (‖f‖^2):=by
  have hm:Measurable (fun z:RealMat d×Γ=>‖f z‖ₑ^2):=(Lp.stronglyMeasurable f).measurable.enorm.pow_const 2
  rw [←lintegral_map hm (scaleProduct_measurable r),scaleProduct_map hr,lintegral_smul_measure,actualLp2_energy]
  rfl

def productRawScale (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d):PhysicalProductL2 Γ d:=
  (memLp2_of_energy ((Lp.stronglyMeasurable f).measurable.comp (scaleProduct_measurable r))
    (by change (∫⁻z:RealMat d×Γ,‖f (scaleProduct r z)‖ₑ^2∂((volume:Measure (RealMat d)).prod Measure.count))<∞;rw [productRawScale_energy hr f];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).toLp (fun z=>f (scaleProduct r z))
lemma productRawScale_ae (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d):
    (productRawScale r hr f:RealMat d×Γ→ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] fun z=>f (scaleProduct r z):=MemLp.coeFn_toLp _
lemma productRawScale_norm (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d):
    ‖productRawScale r hr f‖=Real.sqrt ((scaleVol d r)⁻¹)*‖f‖:=by
  have he:=actualLp2_energy (productRawScale r hr f)
  have hE:(fun x:RealMat d×Γ=>‖productRawScale r hr f x‖ₑ^2)=ᵐ[((volume:Measure (RealMat d)).prod Measure.count)]fun x=>‖f (scaleProduct r x)‖ₑ^2:=(productRawScale_ae r hr f).fun_comp (fun z:ℂ=>‖z‖ₑ^2)
  rw [lintegral_congr_ae hE,productRawScale_energy hr f] at he
  have hh:=congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hroot:=congrArg Real.sqrt hh
  rw [Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_sq_eq_abs,abs_norm] at hroot
  exact hroot
lemma productRawScale_add (r:ℝ)(hr:0<r)(f g:PhysicalProductL2 Γ d):productRawScale r hr (f+g)=productRawScale r hr f+productRawScale r hr g:=by
  apply Lp.ext
  filter_upwards [productRawScale_ae r hr (f+g),productRawScale_ae r hr f,productRawScale_ae r hr g,
    Lp.coeFn_add (productRawScale r hr f) (productRawScale r hr g),
    (scaleProduct_QMP (Γ:=Γ) (d:=d) hr).ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1,h4]
  change (f+g) (scaleProduct r x)=productRawScale r hr f x+productRawScale r hr g x
  rw [h2,h3,h5]
  rfl
lemma productRawScale_smul (r:ℝ)(hr:0<r)(c:ℂ)(f:PhysicalProductL2 Γ d):productRawScale r hr (c•f)=c•productRawScale r hr f:=by
  apply Lp.ext
  filter_upwards [productRawScale_ae r hr (c•f),productRawScale_ae r hr f,Lp.coeFn_smul c (productRawScale r hr f),
    (scaleProduct_QMP (Γ:=Γ) (d:=d) hr).ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1,h3]
  change (c•f) (scaleProduct r x)=c•productRawScale r hr f x
  rw [h2,h4]
  rfl

def productRawScaleLinear (r:ℝ)(hr:0<r):PhysicalProductL2 Γ d→ₗ[ℂ]PhysicalProductL2 Γ d where
  toFun:=productRawScale r hr
  map_add':=productRawScale_add r hr
  map_smul':=productRawScale_smul r hr

def productRawScaleL (r:ℝ)(hr:0<r):PhysicalProductL2 Γ d→L[ℂ]PhysicalProductL2 Γ d:=
  (productRawScaleLinear r hr).mkContinuous (Real.sqrt ((scaleVol d r)⁻¹)) (fun f=>(productRawScale_norm r hr f).le)

lemma fiberLp_productScale (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d)(g:Γ):
    fiberLp volume (productRawScale r hr f) g=matRawScale r hr (fiberLp volume f g):=by
  have h:=(counted_ae_eq (volume:Measure (RealMat d)) (Lp.stronglyMeasurable (productRawScale r hr f)).measurable
    ((Lp.stronglyMeasurable f).measurable.comp (scaleProduct_measurable r))).mp (productRawScale_ae r hr f) g
  apply Lp.ext
  filter_upwards [fiberLp_ae volume (productRawScale r hr f) g,matRawScale_ae r hr (fiberLp volume f g),
    (scaleQuasiPreserving (d:=d) hr).ae (fiberLp_ae volume f g),h] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  rfl
lemma partialCoefficients_productScale (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d)(g:Γ):
    partialCoefficients d (productRawScale r hr f) g=((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) (partialCoefficients d f g):=by
  unfold partialCoefficients
  rw [fiberLp_productScale,matDilation_covariance]

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
/-- Actual physical narrowing by positive r. It sends a spatial Fourier
field to its dilation at rξ, without an extra amplitude. -/
def haarNarrow (r:ℝ)(hr:0<r):HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ):=
  (actualHaarToProduct ρ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((((scaleVol d r)⁻¹:ℂ)•productRawScaleL r⁻¹ (inv_pos.mpr hr)).comp (actualHaarToProduct ρ).toContinuousLinearEquiv.toContinuousLinearMap)
lemma haarNarrow_coords (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ)):
    actualHaarToProduct ρ (haarNarrow ρ r hr f)=((scaleVol d r)⁻¹:ℂ)•productRawScale r⁻¹ (inv_pos.mpr hr) (actualHaarToProduct ρ f):=
  (actualHaarToProduct ρ).apply_symm_apply _
lemma haarNarrow_norm (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ)):
    ‖haarNarrow ρ r hr f‖=(Real.sqrt (scaleVol d r))⁻¹*‖f‖:=by
  rw [←(actualHaarToProduct ρ).norm_map,haarNarrow_coords,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (scaleVol_pos (d:=d) hr).le,productRawScale_norm,scaleVol_inv,inv_inv,
    LinearIsometryEquiv.norm_map,←mul_assoc]
  congr 1
  have hs:0<Real.sqrt (scaleVol d r):=Real.sqrt_pos.mpr (scaleVol_pos hr)
  have he:Real.sqrt (scaleVol d r)^2=scaleVol d r:=Real.sq_sqrt (scaleVol_pos hr).le
  rw [←he,pow_two]
  field_simp
  exact Real.sq_sqrt (sq_nonneg _)
lemma haarNarrow_coeff (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ))(g:Γ):
    partialCoefficients d (actualHaarToProduct ρ (haarNarrow ρ r hr f)) g=matRawScale r hr (partialCoefficients d (actualHaarToProduct ρ f) g):=by
  rw [haarNarrow_coords,partialCoefficients_smul_actual,partialCoefficients_productScale,scaleVol_inv,smul_smul]
  have h:((scaleVol d r)⁻¹:ℂ)*(((scaleVol d r)⁻¹:ℝ):ℂ)⁻¹=1:=by
    rw [Complex.ofReal_inv,inv_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (scaleVol_pos hr).ne')]
  rw [h,one_smul]
  simp only [inv_inv]
end
end R407

end

/-! ## R407.ActualHomogeneousDomain -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {d:ℕ}{Γ:Type*}[Group Γ]

/-- Determinant normalization gives a positive-scale invariant selector.
Using the ordinary selector only on normalized matrices avoids needing
a different measurable transversal at every dilation. -/
def detNormalize (x:RealMat d):RealMat d:=Real.exp (Real.log |Matrix.det x| * (-(1/(d:ℝ)))) • x
lemma detNormalize_measurable :Measurable (detNormalize (d:=d)):=by
  unfold detNormalize
  exact (Real.measurable_exp.comp ((Real.measurable_log.comp (continuous_abs.measurable.comp (continuous_det_mat d).measurable)).mul measurable_const)).smul measurable_id
lemma detNormalize_nonsingular (x:RealMat d)(hx:x∈nonsingular d):detNormalize x∈nonsingular d:=by
  have hdet:Matrix.det x≠0:=hx
  have hc:0 < Real.exp (Real.log |Matrix.det x| * (-(1/(d:ℝ)))):=Real.exp_pos _
  change Matrix.det (detNormalize x)≠0
  unfold detNormalize
  rw [Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ hc.ne') hdet
lemma matrixAction_smul (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(g:Γ)(r:ℝ)(x:RealMat d):
    matrixAction ρ g (r•x)=r•matrixAction ρ g x :=by
  ext i j
  change alphaAct (ρ g) (r•x) i j=(r•alphaAct (ρ g) x) i j
  unfold alphaAct
  rw [Matrix.mul_smul]
lemma detNormalize_action (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(g:Γ)(x:RealMat d):
    detNormalize (matrixAction ρ g x)=matrixAction ρ g (detNormalize x):=by
  unfold detNormalize
  rw [matrixAction_det,matrixAction_smul]

lemma detNormalize_smul {r:ℝ}(hr:0<r)(hd:0<d)(x:RealMat d)(hx:x∈nonsingular d):
    detNormalize (r•x)=detNormalize x:=by
  have hd0:0<(d:ℝ):=by exact_mod_cast hd
  have hx0:0 < |Matrix.det x| :=abs_pos.mpr hx
  have hdet:0 < |Matrix.det (r•x)|:=by
    rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_pow,abs_of_pos hr]
    exact mul_pos (pow_pos hr _) hx0
  unfold detNormalize
  rw [←Real.rpow_def_of_pos hdet,←Real.rpow_def_of_pos hx0]
  rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_pow,abs_of_pos hr,Real.mul_rpow (pow_nonneg hr.le _) hx0.le,
    ←Real.rpow_natCast,←Real.rpow_mul hr.le]
  have he:(d:ℝ)*(-(1/(d:ℝ)))= -1:=by field_simp
  rw [he,Real.rpow_neg_one,smul_smul]
  congr 1
  field_simp

/-- The arbitrary closed-discrete faithful determinant-one action has
a Borel fundamental domain homogeneous under every positive dilation. -/
theorem homogeneous_matrix_transversal (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(hρ:Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))](hd:0<d):
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D⊆nonsingular d ∧
      (∀x∈nonsingular d,∃g:Γ,matrixAction ρ g x∈D) ∧
      (∀x∈D,∀g:Γ,matrixAction ρ g x∈D → g = 1) ∧
      (∀r:ℝ,0 < r → ∀ x:RealMat d, r•x∈D ↔ x∈D) :=by
  obtain ⟨E,hE,hEX,hC,hU⟩:=matrix_Borel_transversal ρ hρ
  let D:=nonsingular d∩detNormalize ⁻¹' E
  have hD:MeasurableSet D:=(measurableSet_det_ne d).inter (detNormalize_measurable hE)
  refine ⟨D,hD,inter_subset_left,?_,?_,?_⟩
  · intro x hx
    obtain ⟨g,hg⟩:=hC (detNormalize x) (detNormalize_nonsingular x hx)
    refine ⟨g,⟨?_,?_⟩⟩
    · change Matrix.det (matrixAction ρ g x)≠0
      rw [matrixAction_det];exact hx
    · change detNormalize (matrixAction ρ g x)∈E
      rwa [detNormalize_action]
  · intro x hx g h
    exact hU (detNormalize x) hx.2 g (by rw [←detNormalize_action];exact h.2)
  · intro r hr x
    have hn:(r•x∈nonsingular d)↔x∈nonsingular d:=by
      change Matrix.det (r•x)≠0↔Matrix.det x≠0
      rw [Matrix.det_smul,Fintype.card_fin,mul_ne_zero_iff]
      simp [pow_ne_zero _ hr.ne']
    constructor
    · intro hx
      exact ⟨hn.mp hx.1,by change detNormalize x∈E;rw [←detNormalize_smul hr hd x (hn.mp hx.1)];exact hx.2⟩
    · intro hx
      exact ⟨hn.mpr hx.1,by change detNormalize (r•x)∈E;rw [detNormalize_smul hr hd x hx.1];exact hx.2⟩

/-- Homogeneous actual dual transversal with exact positive measure and
canonical unique orbit disintegration, useful for physical narrowing. -/
theorem homogeneous_dual_domain (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(hρ:Injective ρ)
    [Countable Γ][DiscreteTopology (Set.range (matRep ρ))](hd:0<d):
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D⊆nonsingular d ∧ 0<(volume:Measure (RealMat d)) D ∧
      (∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x) ∧
      (∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ x,h x ∂volume=∫⁻x in D,∑' g:Γ,h (realDualAct ρ g x) ∂volume) ∧
      (∀r:ℝ,0 < r → ∀ x:RealMat d, r•x∈D ↔ x∈D):=by
  let σ:=dualRep ρ
  letI:=dualRep_discrete ρ
  obtain ⟨D,hD,hDX,hC,hU,hHom⟩:=homogeneous_matrix_transversal σ (dualRep_injective ρ hρ) hd
  have hEq (g:Γ)(x:RealMat d):matrixAction σ g x=realDualAct ρ g x:=dualRep_act_eq ρ g x
  refine ⟨D,hD,hDX,actual_domain_positive σ D hD hDX hC hU,?_,?_,hHom⟩
  · intro x hx
    obtain ⟨g,hg⟩:=hC x hx
    let p:D×Γ:=(⟨matrixAction σ g x,hg⟩,g⁻¹)
    refine ⟨p,?_,?_⟩
    · dsimp [p]
      rw [←hEq,←matrixAction_mul,inv_mul_cancel,matrixAction_one]
    · rintro ⟨y,k⟩ hk
      rw [←hEq] at hk
      have h:=congrArg (matrixAction σ g) hk
      rw [←matrixAction_mul] at h
      have h':g*k=1:=hU y y.property (g*k) (h ▸ hg)
      have hkg:k=g⁻¹:=by
        have hh:=congrArg (fun z:Γ=>g⁻¹*z) h'
        simpa [←mul_assoc] using hh
      apply Prod.ext
      · apply Subtype.ext
        change (y:RealMat d)=matrixAction σ g x
        rwa [h',matrixAction_one] at h
      · exact hkg
  · intro h hh
    simp_rw [←hEq]
    exact actual_domain_disintegrate σ D hD hDX hC hU h hh

end
end R407

end

/-! ## R407.ActualCommonCore -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- The true finite-valued spatial matrix fields are jointly dense in two
actual trace norms on every bounded member of their intersection, with
one common simple field. In particular this holds at p and 2, and uses
the same actual spectral carriers and orbital exhaustion. -/
theorem actual_joint_simple_density (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    (p r:ℝ)(hp:1≤p)(hr:1≤r)(hTp:actualTraceMoment D hD p T≠∞)(hTr:actualTraceMoment D hD r T≠∞)
    {ε:ℝ}(hε:0<ε):
    ∃ q:FiniteCoreSimple (Γ:=Γ) D,
      actualTracePNorm D hD p (T-coreSimpleOp D hD q.val)<ε ∧
      actualTracePNorm D hD r (T-coreSimpleOp D hD q.val)<ε :=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hr0:0<r:=zero_lt_one.trans_le hr
  let X (m:ℕ):=T*cfc (traceHighPass m) (star T*T)
  have hcut (u:ℝ)(hu:0<u)(hTu:actualTraceMoment D hD u T≠∞):
      ∀ᶠ m:ℕ in atTop,actualTracePNorm D hD u (T-X m)<ε/3:=
    (tendsto_order.mp (tracePNorm_tendsto_zero D hD (fun m=>T-X m) hu
      (cutoffTraceMoment_error_tendsto D hD T hT hu hTu))).2 (ε/3) (by positivity)
  obtain ⟨m,hm⟩:=((hcut p hp0 hTp).and (hcut r hr0 hTr)).exists
  let Q:=cfc (traceHighCarrier m) (star T*T)
  let Q':=cfc (traceHighCarrier m) (T*star T)
  obtain ⟨hXm,hQ,hQ',hXQ,hQX,hQf,hQ'f⟩:=actual_cutoff_finite_carriers D hD T hT hp0 hTp m
  have hcorner (u:ℝ)(hu:1≤u):∀ᶠ n:ℕ in atTop,
      actualTracePNorm D hD u (X m-orbitFiniteP D hD n*X m*orbitFiniteP D hD n)<ε/3:=
    (tendsto_order.mp (twoCarrier_finite_corner_dense D hD (X m) Q Q' hXm hQ hQ' hQf hQ'f hXQ hQX hu)).2 (ε/3) (by positivity)
  obtain ⟨n,hn⟩:=((hcorner p hp).and (hcorner r hr)).exists
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let U:=P*X m*P
  have hP:0≤P:=orbitFiniteP_nonneg D hD n
  have hPf:localizedTraceWeight D hD P≠∞:=(orbitFiniteP_trace_finite D hD n).ne
  have hPm:P∈TrueOrbitVNSet D hD:=orbitFiniteP_mem D hD n
  have hP2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have hUm:U∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (actual_bicomm_mul _ hPm hXm) hPm
  have hUP:U*P=U:=by unfold U;rw [mul_assoc (_*_) P P,hP2]
  let C (u:ℝ):ℝ:=(localizedTraceWeight D hD P).toReal^(1/u)
  have hC (u:ℝ):0≤C u:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ:ℝ:=(ε/3)/(C p+C r+1)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨v,hv⟩:=actual_finiteCorner_uniform_simple D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionSet_finite D n) (X m) hXm (orbitExhaustionLabels (Γ:=Γ) n) hδ
  let S:=exhaustionSimpleOp D hD n v
  have hSP:S*P=S:=exhaustionSimpleOp_supported D hD n v
  have hSm:S∈TrueOrbitVNSet D hD:=exhaustionSimpleOp_mem D hD n v
  have hUS:(U-S)*P=U-S:=by rw [sub_mul,hUP,hSP]
  have hclose:∀u:ℝ,1≤u→actualTraceMoment D hD u T≠∞→C u≤C p+C r→
      actualTracePNorm D hD u (T-X m)<ε/3→actualTracePNorm D hD u (X m-U)<ε/3→actualTracePNorm D hD u (T-S)<ε:=by
    intro u hu hTu hCu hm' hn'
    have hu0:0<u:=zero_lt_one.trans_le hu
    have hXf:=cutoffTraceMoment_finite D hD T hu0 hTu m
    have hUf:=finiteMoment_of_carrier D hD U P hP hPf hUP hu0
    have hUSf:=finiteMoment_of_carrier D hD (U-S) P hP hPf hUS hu0
    have hUSn:actualTracePNorm D hD u (U-S)<ε/3:=by
      have hh:=actualTracePNorm_le_opnorm_carrier D hD (U-S) P hP hPf hUS hu0
      change ‖U-S‖≤δ at hv
      have hbound:actualTracePNorm D hD u (U-S)≤δ*C u:=hh.trans (mul_le_mul_of_nonneg_right hv (hC u))
      apply hbound.trans_lt
      have he:δ*(C p+C r+1)=ε/3:=div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hCu hδ.le]
    have hTXf:=actualTraceMoment_sub_finite D hD T (X m) hT hXm hu hTu hXf
    have hXUf:=actualTraceMoment_sub_finite D hD (X m) U hXm hUm hu hXf hUf
    have hTXm:=trueOrbitVN_sub D hD T (X m) hT hXm
    have hXUm:=trueOrbitVN_sub D hD (X m) U hXm hUm
    have hUSm:=trueOrbitVN_sub D hD U S hUm hSm
    have hsum:=actualTraceMoment_add_finite D hD _ _ hTXm hXUm hu hTXf hXUf
    have hTri1:=actualTracePNorm_triangle D hD _ _ hTXm hXUm hu hTXf hXUf
    have hTri2:=actualTracePNorm_triangle D hD ((T-X m)+(X m-U)) (U-S)
      (trueOrbitVN_add D hD _ _ hTXm hXUm) hUSm hu hsum hUSf
    rw [show (T-X m)+(X m-U)+(U-S)=T-S by abel] at hTri2
    linarith
  let q:FiniteCoreSimple (Γ:=Γ) D:=⟨coreSimpleOfCorner D (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionLabels (Γ:=Γ) n) v,coreSimpleOfCorner_finite D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
      (orbitExhaustionSet_finite D n) _ v⟩
  have hq:coreSimpleOp D hD q.val=S:=coreSimpleOfCorner_operator D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels (Γ:=Γ) n) v
  refine ⟨q,?_⟩
  rw [hq]
  exact ⟨hclose p hp hTp (le_add_of_nonneg_right (hC r)) hm.1 hn.1,
    hclose r hr hTr (le_add_of_nonneg_left (hC p)) hm.2 hn.2⟩

section CommonGraph
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (p:ℝ)[Fact (1≤p)]

def actualTraceSimpleCompletionMap:FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p:=
  UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp (coreSimpleTraceMap D hD p)

def actualHaarTraceSimplePair:FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ](HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p):=
  (actualHaarCoreMap ρ D hD e he hdis).prod (actualTraceSimpleCompletionMap D hD p)

/-- The closed common domain is the literal simultaneous Haar L²/trace-Lp
closure of the actual finite simple convolution vectors, not an arbitrary
membership predicate. -/
def actualCommonHaarTrace:Submodule ℂ (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p):=
  (LinearMap.range (actualHaarTraceSimplePair D hD ρ e he hdis p)).topologicalClosure

/-- Physical Haar multiplication and the exact ambient trace-Lp operator
agree under simultaneous closure of the genuine common Fourier core. -/
theorem actualCommonHaarTrace_schur (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')
    (h:finiteLabelSchurBound m p C) (f:HaarHilbert (actualHaar ρ))(x:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hfx:(f,x)∈actualCommonHaarTrace D hD ρ e he hdis p):
    (haarLabelMul ρ m hm f,actualAmbientSchur D hD p m h x)∈actualCommonHaarTrace D hD ρ e he hdis p:=by
  let R:=LinearMap.range (actualHaarTraceSimplePair D hD ρ e he hdis p)
  let L:=(haarLabelMul ρ m hm).prodMap (actualAmbientSchur D hD p m h)
  have hpair (q:FiniteCoreSimple (Γ:=Γ) D):actualHaarTraceSimplePair D hD ρ e he hdis p (sparseSchurSimple D m q)=
      L (actualHaarTraceSimplePair D hD ρ e he hdis p q):=by
    apply Prod.ext
    · exact (actualHaarCoreMap_schur ρ D hD e he hdis m hm q).symm
    · exact (actualAmbientSchur_on_simple D hD p m h q).symm
  have hMaps:MapsTo L (↑R:Set (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p)) (↑R:Set _) :=by
    intro z hz
    obtain ⟨q,hq⟩:=hz
    exact ⟨sparseSchurSimple D m q,(hpair q).trans (congrArg L hq)⟩
  have hc:MapsTo L (closure (↑R:Set _)) (closure (↑R:Set _)):=hMaps.closure L.continuous
  change (f,x)∈closure (↑R:Set _) at hfx
  change L (f,x)∈closure (↑R:Set _)
  exact hc hfx

end CommonGraph
end
end R407

end

/-! ## R407.ActualHaarSimpleConvolution -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma coreSimpleOp_localBasis_ae (q:CoreSimpleFn (Γ:=Γ) D)(W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
    (coreSimpleOp D hD q (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈W∧p.2=1 then q p.1.1 (p.1.2,s) else 0:=by
  let f:=orbitLocalBasis D hD W hW hWf s
  have hunit (z:Γ×Γ):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,simpleCoeffUnit D hD q z f p=
      if p.1.1.val∈W∧p.2=1∧p.1.2=z.1∧s=z.2 then q p.1.1 z else 0:=
    weightedMatrixUnit_localBasis_ae D hD (fun x=>q x z)
      (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using! (q.map (fun a:Γ×Γ→₀ℂ=>a z)).measurable)
      (simpleCoeffBound_nonneg D q z) (simpleCoeffBound_valid D q z) W hW hWf s z.1 z.2
  filter_upwards [orbitOp_sum_ae D (simpleCoeffLabels D q) (simpleCoeffUnit D hD q) f,ae_all_iff.mpr hunit] with p h1 h2
  change (∑ z∈simpleCoeffLabels D q,simpleCoeffUnit D hD q z) f p=_
  rw [h1]
  simp_rw [h2]
  by_cases hx:p.1.1.val∈W∧p.2=1
  · rw [if_pos hx]
    simp only [hx.1,hx.2,true_and]
    by_cases hz:(p.1.2,s)∈simpleCoeffLabels D q
    · rw [Finset.sum_eq_single_of_mem _ hz]
      · simp
      · intro z hz' hne
        apply if_neg
        intro he
        exact hne (Prod.ext he.1.symm he.2.symm)
    · have hz':q p.1.1 (p.1.2,s)=0:=by
        by_contra h
        exact hz (simpleCoeffLabels_mem D q p.1.1 _ h)
      rw [hz']
      apply Finset.sum_eq_zero
      intro z hz'
      have hne:¬(p.1.2=z.1∧s=z.2):=by
        intro he
        have heq:z=(p.1.2,s):=Prod.ext he.1.symm he.2.symm
        exact hz (heq ▸ hz')
      rw [if_neg hne]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro z hz
    apply if_neg
    intro h
    exact hx ⟨h.1,h.2.1⟩

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

/-- Every actual sparse simple matrix field is the spatial coefficient
convolution operator, established on true local basis vectors and then
by faithfulness on the concrete VN algebra. -/
theorem coreSimple_actual_coeff_operator (q:CoreSimpleFn (Γ:=Γ) D)
    (a:Γ→RealMat d→ℂ)(ha:∀g,Measurable (a g))(C:Γ→ℝ)(hC:∀g x,‖a g x‖≤C g)
    (F:Finset Γ)(hF:∀g∉F,∀x,a g x=0)
    (hEq:∀x:D,∀t s:Γ,actualField ρ a x.val t s=q x (t,s)):
    finiteOrbitOp ρ D hD a ha C hC F=coreSimpleOp D hD q:=by
  let T:=finiteOrbitOp ρ D hD a ha C hC F
  let S:=coreSimpleOp D hD q
  have hTm:=finiteOrbitOp_mem_tensor ρ D hD a ha C hC F
  have hSm:=coreSimpleOp_mem D hD q
  have hDiff:=trueOrbitVN_sub D hD T S hTm hSm
  have hBasis (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
      (T-S) (orbitLocalBasis D hD W hW hWf s)=0:=by
    rw [_root_.sub_apply,sub_eq_zero]
    apply Lp.ext
    filter_upwards [finiteOrbitOp_localBasis_ae ρ D hD a ha C hC F hF W hW hWf s,
      coreSimpleOp_localBasis_ae D hD q W hW hWf s] with p hp hq
    change T (orbitLocalBasis D hD W hW hWf s) p=S (orbitLocalBasis D hD W hW hWf s) p
    rw [hp,hq,hEq p.1.1 p.1.2 s]
  have hZero:localizedTraceWeight D hD (star (T-S)*(T-S))=0:=by
    unfold localizedTraceWeight
    simp_rw [actual_square_inner,hBasis,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,Finset.sum_const_zero,iSup_const]
    exact le_antisymm (iSup_le (fun _=>le_rfl)) (zero_le)
  exact sub_eq_zero.mp (localizedTraceWeight_faithful D hD (T-S) hDiff hZero)

def sparseGroupLabels (q:CoreSimpleFn (Γ:=Γ) D):Finset Γ:=
  (simpleCoeffLabels D q).image (fun z=>z.1*z.2⁻¹)

def sparseCoeffUniformBound (q:CoreSimpleFn (Γ:=Γ) D):ℝ:=∑z∈simpleCoeffLabels D q,simpleCoeffBound D q z
lemma sparseCoeffUniformBound_nonneg (q:CoreSimpleFn (Γ:=Γ) D):0≤ sparseCoeffUniformBound D q:=
  Finset.sum_nonneg (fun z _=>simpleCoeffBound_nonneg D q z)
lemma coreRawField_bound (q:CoreSimpleFn (Γ:=Γ) D)(x:RealMat d)(t s:Γ):
    ‖coreRawField D q x t s‖≤ sparseCoeffUniformBound D q:=by
  unfold coreRawField
  split
  · rename_i hx
    by_cases hq:q ⟨x,hx⟩ (t,s)=0
    · rw [hq,norm_zero];exact sparseCoeffUniformBound_nonneg D q
    · exact (simpleCoeffBound_valid D q (t,s) ⟨x,hx⟩).trans
        (Finset.single_le_sum (fun z _=>simpleCoeffBound_nonneg D q z) (simpleCoeffLabels_mem D q ⟨x,hx⟩ _ hq))
  · rw [norm_zero];exact sparseCoeffUniformBound_nonneg D q

variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
lemma sparseRecovered_bound (q:CoreSimpleFn (Γ:=Γ) D)(g:Γ)(ξ:RealMat d):
    ‖recoveredCoeff e (coreRawField D q) g ξ‖≤ sparseCoeffUniformBound D q:=by
  unfold recoveredCoeff
  split
  · exact coreRawField_bound D q _ _ _
  · rw [norm_zero];exact sparseCoeffUniformBound_nonneg D q
lemma sparseRecovered_support (q:CoreSimpleFn (Γ:=Γ) D)(g:Γ)(hg:g∉sparseGroupLabels D q)(ξ:RealMat d):
    recoveredCoeff e (coreRawField D q) g ξ=0:=by
  unfold recoveredCoeff
  split
  · rename_i hx
    let p:=e.symm ⟨ξ,hx⟩
    change coreRawField D q p.1.val p.2 (g⁻¹*p.2)=0
    rw [coreRawField_inside]
    by_contra hn
    have hz:=simpleCoeffLabels_mem D q p.1 (p.2,g⁻¹*p.2) hn
    exact hg (Finset.mem_image.mpr ⟨_,hz,by group⟩)
  · rfl
include he in
/-- The recovered genuine partial Fourier coefficients of a finite
sparse matrix field give precisely its bounded actual spatial VN operator. -/
theorem sparseRecovered_actual_convolution (q:CoreSimpleFn (Γ:=Γ) D):
    finiteOrbitOp ρ D hD (recoveredCoeff e (coreRawField D q))
      (recoveredCoeff_measurable e _ (coreRawField_measurable D hD q))
      (fun _=>sparseCoeffUniformBound D q) (sparseRecovered_bound D e q) (sparseGroupLabels D q)=coreSimpleOp D hD q:=by
  apply coreSimple_actual_coeff_operator D hD ρ q _ _ _ _ _ (sparseRecovered_support D e q)
  intro x t s
  rw [recoveredCoeff_exact ρ e he,coreRawField_inside]
end
end R407

end

/-! ## R407.ActualHaarOrbitField -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

/-- The actual spatial unitary on the regular Haar Hilbert space is the
literal countable matrix coefficient field, with inverted column label
in the untouched representation-multiplicity coordinate. -/
theorem actualOrbitField_ae (f:HaarHilbert (actualHaar ρ)):
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>actualHaarField ρ f p.1.1.val p.1.2 p.2⁻¹ :=by
  have h1:=actualOrbitHilbertEquiv_ae ρ D hD hDX hU hdis f
  have h2:=(fullOrbitCoords_measurePreserving ρ D hD hdis).quasiMeasurePreserving.ae (actualGroupPartialFourier_ae ρ f)
  filter_upwards [h1,h2] with p hp1 hp2
  rw [hp1,hp2]
  simp [fullOrbitCoords,actualHaarField,actualField]

include hD in
lemma orbitDomain_subtype_preserving:MeasurePreserving ((↑):D→RealMat d) (orbitDomainMeasure D) (volume.restrict D):=
  ⟨measurable_subtype_coe,map_comap_subtype_coe hD (volume:Measure (RealMat d))⟩

variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

/-- Every finite simple field is represented literally by the actual
spatial Haar unitary, not merely as a collection of independent coefficient
a.e. equalities. -/
theorem actualOrbitField_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q):((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>q.val p.1.1 (p.1.2,p.2⁻¹):=by
  letI:SigmaFinite (orbitDomainMeasure D):=by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  have hf:=actualOrbitField_ae D hD ρ hDX hU hdis f
  change (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>q.val p.1.1 (p.1.2,p.2⁻¹)
  have ha (t s:Γ): (fun x:D=>actualHaarField ρ f x.val t s)=ᵐ[orbitDomainMeasure D] fun x=>coreRawField D q.val x.val t s:=
    (orbitDomain_subtype_preserving D hD).quasiMeasurePreserving.ae (actualHaarCoreVector_spec ρ D hD e he hdis q t s)
  have h1 (t s:Γ):(fun x:D=>actualHaarField ρ f x.val t s)=ᵐ[orbitDomainMeasure D] fun x=>q.val x (t,s):=by
    filter_upwards [ha t s] with x hx
    exact hx.trans (coreRawField_inside D q.val x t s)
  have hAll:∀ᵐ x:D∂orbitDomainMeasure D,∀t s:Γ,actualHaarField ρ f x.val t s=q.val x (t,s):=
    ae_all_iff.mpr (fun t=>ae_all_iff.mpr (h1 t))
  have hLift1:∀ᵐ x:D×Γ∂(orbitDomainMeasure D).prod (Measure.count:Measure Γ),
      ∀t s:Γ,actualHaarField ρ f x.1.val t s=q.val x.1 (t,s):=
    Measure.quasiMeasurePreserving_fst.ae hAll
  have hLift2:∀ᵐ x:(D×Γ)×Γ∂orbitProductMeasure D,∀t s:Γ,
      actualHaarField ρ f x.1.1.val t s=q.val x.1.1 (t,s):=Measure.quasiMeasurePreserving_fst.ae hLift1
  refine hf.trans ?_
  exact hLift2.mono (fun x hx=>hx x.1.2 x.2⁻¹)

end
end R407

end

/-! ## R407.ActualLocalHaarAverage -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def orbitCellSet (E:Set (RealMat d))(t r:Γ):Set ((D×Γ)×Γ):=((((↑):D→RealMat d)⁻¹' E)×ˢ{t})×ˢ{r}
lemma orbitCellSet_measurable {E:Set (RealMat d)}(hE:MeasurableSet E)(t r:Γ):MeasurableSet (orbitCellSet D E t r):=
  ((measurable_subtype_coe hE).prod (measurableSet_singleton t)).prod (measurableSet_singleton r)
include hD in
lemma orbitCellSet_measure (E:Set (RealMat d))(t r:Γ):orbitProductMeasure (Γ:=Γ) D (orbitCellSet D E t r)=volume (D∩E):=by
  unfold orbitProductMeasure orbitCellSet
  rw [Measure.prod_prod,Measure.prod_prod,Measure.count_singleton,Measure.count_singleton,mul_one,mul_one]
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨y.property,hy⟩
  · intro hx;exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
def orbitCellBasis (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t r:Γ):orbitHilbert (Γ:=Γ) D:=
  indicatorConstLp 2 (orbitCellSet_measurable D hE t r).nullMeasurableSet (by rw [orbitCellSet_measure D hD E t r];exact ((measure_mono inter_subset_right).trans_lt hEf).ne) 1
lemma orbitCellBasis_ae (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t r:Γ):
    (orbitCellBasis D hD E hE hEf t r:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (orbitCellSet D E t r).indicator (fun _=>1):=indicatorConstLp_coeFn

include hD in
lemma orbitCellIntegral_eq (E:Set (RealMat d))(hE:MeasurableSet E)(t r:Γ)(b:D→ℂ)(hb:Measurable b):
    (∫ p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=r then b p.1.1 else 0 ∂orbitProductMeasure D)=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,b x ∂orbitDomainMeasure D:=by
  letI:SigmaFinite (orbitDomainMeasure D):=by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  have he:(fun p:((D×Γ)×Γ)=>if p.1.1.val∈E∧p.1.2=t∧p.2=r then b p.1.1 else 0)=
    (orbitCellSet D E t r).indicator (fun p=>b p.1.1):=by
    funext p
    unfold orbitCellSet
    by_cases hx:p.1.1.val∈E <;> by_cases ht:p.1.2=t <;> by_cases hr:p.2=r <;> simp [hx,ht,hr]
  rw [he,integral_indicator (orbitCellSet_measurable D hE t r)]
  unfold orbitProductMeasure orbitCellSet
  rw [←Measure.prod_restrict,←Measure.prod_restrict,
    Measure.restrict_singleton,Measure.restrict_singleton,Measure.count_singleton,Measure.count_singleton,one_smul,one_smul,
    Measure.prod_dirac,Measure.prod_dirac]
  let μ0:Measure D:=(orbitDomainMeasure D).restrict (((↑):D→RealMat d) ⁻¹' E)
  let μ1:Measure (D×Γ):=Measure.map (fun x:D=>(x,t)) μ0
  calc
    _=∫ z:D×Γ,b z.1 ∂μ1:=integral_map (μ:=μ1) (f:=fun p:((D×Γ)×Γ)=>b p.1.1)
      ((show Measurable (fun z:D×Γ=>(z,r)) from measurable_id.prodMk measurable_const).aemeasurable)
      (show AEStronglyMeasurable (fun p:((D×Γ)×Γ)=>b p.1.1) _ from (hb.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable)
    _=_:=integral_map (μ:=μ0) (f:=fun z:D×Γ=>b z.1)
      (show Measurable (fun x:D=>(x,t)) from measurable_id.prodMk measurable_const).aemeasurable
      (show AEStronglyMeasurable (fun z:D×Γ=>b z.1) _ from (hb.comp measurable_fst).aestronglyMeasurable)

lemma coreSimple_row_inner (q:CoreSimpleFn (Γ:=Γ) D)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ⟪orbitLocalBasis D hD E hE hEf t,coreSimpleOp D hD q (orbitLocalBasis D hD E hE hEf s)⟫_ℂ=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,q x (t,s) ∂orbitDomainMeasure D:=by
  rw [L2.inner_def]
  have hEq:(∫p,⟪orbitLocalBasis D hD E hE hEf t p,coreSimpleOp D hD q (orbitLocalBasis D hD E hE hEf s) p⟫_ℂ
      ∂orbitProductMeasure D)=∫p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=1 then q p.1.1 (t,s) else 0 ∂orbitProductMeasure D:=by
    apply integral_congr_ae
    filter_upwards [orbitLocalBasis_ae D hD E hE hEf t,coreSimpleOp_localBasis_ae D hD q E hE hEf s] with p hp hq
    rw [hp,hq]
    unfold localizedBasisSet
    by_cases hx:p.1.1.val∈E <;> by_cases ht:p.1.2=t <;> by_cases hr:p.2=1 <;> simp [hx,ht,hr]
  rw [hEq]
  exact orbitCellIntegral_eq D hD E hE t 1 (fun x=>q x (t,s)) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using! (q.map (fun a:Γ×Γ→₀ℂ=>a (t,s))).measurable)

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

lemma coreSimple_Haar_cell_inner (q:FiniteCoreSimple (Γ:=Γ) D)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ⟪orbitCellBasis D hD E hE hEf t s⁻¹,
      actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q)⟫_ℂ=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,q.val x (t,s) ∂orbitDomainMeasure D:=by
  rw [L2.inner_def]
  have hEq:(∫p,⟪orbitCellBasis D hD E hE hEf t s⁻¹ p,
      actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q) p⟫_ℂ
      ∂orbitProductMeasure D)=∫p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=s⁻¹ then q.val p.1.1 (t,s) else 0∂orbitProductMeasure D:=by
    apply integral_congr_ae
    filter_upwards [orbitCellBasis_ae D hD E hE hEf t s⁻¹,actualOrbitField_on_simple D hD ρ hDX hU hdis e he q] with p hp hq
    rw [hp,hq]
    unfold orbitCellSet
    by_cases hx:p.1.1.val∈E <;> by_cases ht:p.1.2=t <;> by_cases hr:p.2=s⁻¹ <;> simp [hx,ht,hr]
  rw [hEq]
  exact orbitCellIntegral_eq D hD E hE t s⁻¹ (fun x=>q.val x (t,s)) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using! (q.val.map (fun a:Γ×Γ→₀ℂ=>a (t,s))).measurable)

/-- Actual continuous Haar coefficient receiver equals genuine local
matrix averaging on every sparse common-core input. -/
lemma coreSimple_Haar_localAverage (q:FiniteCoreSimple (Γ:=Γ) D)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
    (hE0:volume (D∩E)≠0){I:Type*}(ι:I↪Γ)(i j:I):
    localAverageCompression D hD E hE hEf ι (coreSimpleOp D hD q.val) i j=
      ((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf (ι i) (ι j)⁻¹,
        actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q)⟫_ℂ:=by
  let T:=coreSimpleOp D hD q.val
  change ⟪normalizedOrbitLocalBasis D hD E hE hEf (ι i),T (normalizedOrbitLocalBasis D hD E hE hEf (ι j))⟫_ℂ=_
  unfold normalizedOrbitLocalBasis
  rw [ContinuousLinearMap.map_smul,inner_smul_left,inner_smul_right,
    coreSimple_row_inner,coreSimple_Haar_cell_inner]
  have hvol:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  let a:=Real.sqrt (volume (D∩E)).toReal
  have ha:0<a:=Real.sqrt_pos.mpr hvol
  have ha2:a^2=(volume (D∩E)).toReal:=Real.sq_sqrt hvol.le
  change (starRingEnd ℂ ((a:ℂ)⁻¹))*((a:ℂ)⁻¹*_) = ((volume (D∩E)).toReal:ℂ)⁻¹*_
  rw [show starRingEnd ℂ ((a:ℂ)⁻¹)=((a:ℂ)⁻¹) by simp [Complex.star_def],←mul_assoc]
  have hC:(a:ℂ)⁻¹*(a:ℂ)⁻¹=((volume (D∩E)).toReal:ℂ)⁻¹:=by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_inv]
    congr 1
    rw [←ha2,pow_two,mul_inv]
  rw [hC]
end
end R407

end
