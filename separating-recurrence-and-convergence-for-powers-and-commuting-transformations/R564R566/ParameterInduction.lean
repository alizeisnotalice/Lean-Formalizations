module
public import R564R566.ParameterOrder
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

/-- The actual multiple convolution average of the original manuscript. -/
def convolutionAverage {Ω G I:Type*} [AddCommGroup G] [Fintype I]
    (T : G   →   Ω   →   Ω) (f : I   →   Ω   →   ComplexDisk) (a:I  →  G) (w:IntWeights) (x:Ω) : ℂ :=
  intAverage w (fun n=>shiftedProduct T f a n x)

def ConvolutionSquareCauchy {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype I]
    (P:IntegerParameterLaw) (μ:Measure Ω) (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (a:I  →  G) (u:ℝ) (r:ℕ) : Prop :=
  ∀ ε:ℝ, 0<ε   →   ∃ K:ℕ,∀ N N':ℕ,K  ≤  N  →  K  ≤  N'  →   ∀ t∈P.terminals N,∀ t'∈P.terminals N',
    (∫ x,‖convolutionAverage T f a (P.sigma u r N t) x -
        convolutionAverage T f a (P.sigma u r N' t') x‖^2 ∂μ) < ε^2

section Circle
variable {G I:Type*} [AddCommGroup G] [Fintype I]
def cylinderInput (a:I  →  G) (last:G) (d:ℤ) (i:I) (y:OrbitConfig G (Bool×I)) : ComplexDisk :=
  ⟨(y (d • a i) (false,i):ℂ)*(y (d • last) (true,i):ℂ),by
    change dist (_*_) 0   ≤   1
    rw [dist_zero_right,norm_mul]
    exact mul_le_one₀ (disk_norm_le _) (norm_nonneg _) (disk_norm_le _)⟩

theorem cylinderInput_continuous (a:I  →  G) (last:G) (d:ℤ) (i:I) :
    Continuous (cylinderInput a last d i) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp ((continuous_apply (false,i)).comp (continuous_apply (d • a i)))).mul
    (continuous_subtype_val.comp ((continuous_apply (true,i)).comp (continuous_apply (d • last))))

theorem cylinderInput_actual (a:I  →  G) (last:G) (d h:ℤ) (y:OrbitConfig G (Bool×I)) :
    shiftedProduct (orbitShift (I:=Bool×I)) (cylinderInput a last d) a h y =
      orderCylinder a last d h y := by
  unfold shiftedProduct orderCylinder
  apply Finset.prod_congr rfl
  intro i hi
  simp [cylinderInput,orbitShift,add_zsmul,add_comm]

theorem cylinderAverage_actual (a:I  →  G) (last:G) (d:ℤ) (w:IntWeights) (y:OrbitConfig G (Bool×I)) :
    convolutionAverage (orbitShift (I:=Bool×I)) (cylinderInput a last d) a w y =
      orderCylinderAverage a last d w y := by
  unfold convolutionAverage orderCylinderAverage
  simp_rw [cylinderInput_actual]
end Circle

/-- The dual cluster span argument is an actual theorem for one fixed system
and order, with the lower-order theorem on the specific compact systems as its sole
inductive input. -/
theorem orderInduction_step {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G]
    [Countable G] [Fintype I] (P:IntegerParameterLaw) (μ:Measure Ω) [IsProbabilityMeasure μ]
    [SeparableSpace (ParameterL2 μ)] (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
    (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
    (hzero:∀x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I  →  G) (last:G) (r:ℕ)
    (hOrder:∀ ν:ProbabilityMeasure (OrbitConfig G (Bool×I)),
      (∀ g:G,MeasurePreserving (orbitShift (I:=Bool×I) g) (ν:Measure _) (ν:Measure _))   →  
        ∀ᵐ u ∂parameterMeasure,CylinderCauchy P ν a last u) :
    ∀ᵐ u ∂parameterMeasure,∀ g:ParameterL2 μ,
      UniformTailCauchy P.terminals (fun N t=> lastAverageOp μ T f hT hf a last (P.sigma u r N t) g) := by
  let D := fun u=>parameterDualClusters μ T f hT hf a last P.terminals
      (P.sigma u r) (P.sigma_prob u r)
  let A := fun u N t=>lastAverageOp μ T f hT hf a last (P.sigma u r N t)
  let Good := fun u=>uniformCauchySpace P.terminals (A u)
  have hClosed : ∀ u,IsClosed (Good u:Set (ParameterL2 μ)) :=
    fun u=>uniformCauchySpace_closed _ _ (fun N t=>lastAverageOp_norm μ T f hT hf a last _ (P.sigma_prob u r N t))
  have hLower : ∀ v∈Set.Ioo (0:ℝ) 1,∀ R∈D v,∀ᵐ u ∂parameterMeasure,u<v  →  R∈Good u :=
    fun v hv R hR=>lowerParameter_dual μ T f hT hf P hadd a last r hOrder v hv R hR
  have hOrth : ∀ u∈Set.Ioo (0:ℝ) 1,∀ g:ParameterL2 μ,g∈(higherEqSpan D u)ᗮ  →  g∈Good u := by
    intro u hu g hg
    have hD : ∀ R∈D u,⟪R,g⟫_ℂ=0 := by
      intro R hR
      have hmem : R∈higherEqDuals D u := ⟨u,hu,le_rfl,hR⟩
      have hspan : R∈higherEqSpan D u := Submodule.le_topologicalClosure _ (Submodule.subset_span hmem)
      exact (Submodule.mem_orthogonal _ _).mp hg R hspan
    change UniformTailCauchy P.terminals (fun N t=> A u N t g)
    intro ε hε
    obtain ⟨K,hK⟩ := parameterDual_orthogonal_L2 μ T f hT hf hzero hadd a last P.terminals
      (P.sigma u r) (P.sigma_prob u r) g hD (ε/2) (by positivity)
    refine ⟨K,?_⟩
    intro N N' hN hN' t ht t' ht'
    have h1:=hK N hN t ht
    have h2:=hK N' hN' t' ht'
    exact (norm_sub_le _ _).trans_lt (by dsimp [A]; linarith)
  exact higherSpan_ae_transfer D Good hClosed hLower hOrth

section Product
variable {Ω G:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Countable G] (μ:Measure Ω) [IsProbabilityMeasure μ]

theorem fullProduct_last {k:ℕ} (T:G  →  Ω  →  Ω) (f:Fin (k+1)  →  Ω  →  ComplexDisk)
    (a:Fin (k+1)  →  G) (w:IntWeights) (x:Ω) :
    convolutionAverage T f a w x =
      lastAverage T (fun i:Fin k=>f i.castSucc) (fun i:Fin k=>a i.castSucc) (a (Fin.last k)) w
        (fun x=>(f (Fin.last k) x:ℂ)) x := by
  unfold convolutionAverage lastAverage shiftedProduct
  congr 1;funext n
  rw [Fin.prod_univ_castSucc]

theorem fullProduct_last_ae {k:ℕ} (T:G  →  Ω  →  Ω) (f:Fin (k+1)  →  Ω  →  ComplexDisk)
    (a:Fin (k+1)  →  G) (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
    (w:IntWeights) :
    lastAverageOp μ T (fun i:Fin k=>f i.castSucc) hT (fun i:Fin k=>hf i.castSucc)
       (fun i:Fin k=>a i.castSucc) (a (Fin.last k)) w (phaseLp μ (f (Fin.last k)) (hf _)) =ᵐ[μ]
      convolutionAverage T f a w := by
  have h := lastAverageOp_coe μ T (fun i:Fin k=>f i.castSucc) hT (fun i:Fin k=>hf i.castSucc)
    (fun i:Fin k=>a i.castSucc) (a (Fin.last k)) w (phaseLp μ (f (Fin.last k)) (hf _))
  have h2 := lastAverage_congr_ae μ T (fun i:Fin k=>f i.castSucc) hT (fun i:Fin k=>hf i.castSucc)
    (fun i:Fin k=>a i.castSucc) (a (Fin.last k)) w (phaseLp_coe μ (f (Fin.last k)) (hf _))
  exact h.trans (h2.trans (ae_of_all μ (fun x=>(fullProduct_last T f a w x).symm)))

end Product

end PTZ.R564R566

namespace PTZ.R564R566
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset

/-- The exact order induction on all separable probability systems.  No hypothesis
of any lower-order average is left in the result. -/
theorem parameterized_convolution_separable {G:Type} [AddCommGroup G] [Countable G]
    (P:IntegerParameterLaw) (k:ℕ) :
    ∀ (Ω:Type) [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
      [SeparableSpace (ParameterL2 μ)] (T:G → Ω → Ω) (f:Fin k → Ω → ComplexDisk)
      (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
      (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
      (a:Fin k → G),∀ᵐ u ∂parameterMeasure,∀ r,ConvolutionSquareCauchy P μ T f a u r := by
  induction k with
  | zero =>
    intro Ω _ μ _ _ T f hT hf hzero hadd a
    have hconst : ∀ w:IntWeights,IsFiniteProb w → ∀ x,convolutionAverage T f a w x=1 := by
      intro w hw x
      unfold convolutionAverage shiftedProduct
      simp only [Finset.univ_eq_empty,Finset.prod_empty]
      exact intAverage_fun_const w hw 1
    apply ae_of_all
    intro u r ε hε
    refine ⟨0,?_⟩
    intro N N' hN hN' t ht t' ht'
    simp only [hconst _ (P.sigma_prob u r N t),hconst _ (P.sigma_prob u r N' t'),sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),integral_zero]
    positivity
  | succ k ih =>
    intro Ω _ μ _ _ T f hT hf hzero hadd a
    let a₀ := fun i:Fin k=>a i.castSucc
    let f₀ := fun i:Fin k=>f i.castSucc
    let last := a (Fin.last k)
    have hOrder : ∀ ν:ProbabilityMeasure (OrbitConfig G (Bool×Fin k)),
        (∀ g:G,MeasurePreserving (orbitShift (I:=Bool×Fin k) g) (ν:Measure _) (ν:Measure _))  → 
        ∀ᵐ u ∂parameterMeasure,CylinderCauchy P ν a₀ last u := by
      intro ν hν
      letI : SecondCountableTopology (OrbitConfig G (Bool×Fin k)) := inferInstance
      letI : MeasurableSpace.CountablyGenerated (OrbitConfig G (Bool×Fin k)) := inferInstance
      letI : IsProbabilityMeasure (ν:Measure (OrbitConfig G (Bool×Fin k))) := ν.prop
      letI : MeasureTheory.IsSeparable (ν:Measure (OrbitConfig G (Bool×Fin k))) := inferInstance
      letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
      letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
      letI : SecondCountableTopology (ParameterL2 (ν:Measure (OrbitConfig G (Bool×Fin k)))) := by
        unfold ParameterL2
        infer_instance
      letI : SeparableSpace (ParameterL2 (ν:Measure (OrbitConfig G (Bool×Fin k)))) := inferInstance
      have hAll : ∀ d:ℤ,∀ᵐ u ∂parameterMeasure,∀ r,
        ConvolutionSquareCauchy P (ν:Measure _) (orbitShift (I:=Bool×Fin k))
          (cylinderInput a₀ last d) a₀ u r := by
        intro d
        exact ih _ (ν:Measure _) (orbitShift (I:=Bool×Fin k)) (cylinderInput a₀ last d) hν
          (fun i=>(cylinderInput_continuous a₀ last d i).measurable)
          orbitShift_zero orbitShift_add a₀
      have hAll' := ae_all_iff.mpr hAll
      filter_upwards [hAll'] with u hu
      intro d m ε hε
      obtain ⟨K,hK⟩ := hu d m ε hε
      refine ⟨K,?_⟩
      intro N N' hN hN' t ht t' ht'
      simpa only [cylinderAverage_actual] using hK N N' hN hN' t ht t' ht'
    have hAll : ∀ r:ℕ,∀ᵐ u ∂parameterMeasure,∀ g:ParameterL2 μ,
        UniformTailCauchy P.terminals
          (fun N t=>lastAverageOp μ T f₀ hT (fun i=>hf i.castSucc) a₀ last (P.sigma u r N t) g) := by
      intro r
      exact orderInduction_step P μ T f₀ hT (fun i=>hf i.castSucc) hzero hadd a₀ last r hOrder
    have hAll' := ae_all_iff.mpr hAll
    filter_upwards [hAll'] with u hu
    intro r ε hε
    let g := phaseLp μ (f (Fin.last k)) (hf _)
    obtain ⟨K,hK⟩ := hu r g ε hε
    refine ⟨K,?_⟩
    intro N N' hN hN' t ht t' ht'
    let X := lastAverageOp μ T f₀ hT (fun i=>hf i.castSucc) a₀ last (P.sigma u r N t) g
    let Y := lastAverageOp μ T f₀ hT (fun i=>hf i.castSucc) a₀ last (P.sigma u r N' t') g
    have hnorm : ‖X-Y‖ < ε := hK N N' hN hN' t ht t' ht'
    have he : (∫ x,‖convolutionAverage T f a (P.sigma u r N t) x -
        convolutionAverage T f a (P.sigma u r N' t') x‖^2 ∂μ)=‖X-Y‖^2 := by
      rw [parameterL2_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub X Y,fullProduct_last_ae μ T f a hT hf (P.sigma u r N t),
        fullProduct_last_ae μ T f a hT hf (P.sigma u r N' t')] with x hx hX hY
      rw [hx]
      change ‖convolutionAverage T f a (P.sigma u r N t) x -
        convolutionAverage T f a (P.sigma u r N' t') x‖^2 = ‖X x-Y x‖^2
      exact congrArg (fun z:ℂ=>‖z‖^2) (congrArg₂ (·-·) hX.symm hY.symm)
    rw [he]
    nlinarith [norm_nonneg (X-Y)]

end PTZ.R564R566
