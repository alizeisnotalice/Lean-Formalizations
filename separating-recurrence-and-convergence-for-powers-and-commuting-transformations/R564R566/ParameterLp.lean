module
public import R564R566.ParameterReduction
public import R564R566.ParameterCauchy
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)

abbrev ParameterL2 (μ:Measure Ω) := Lp ℂ 2 μ

theorem boundedMul_memLp (m:Ω→ℂ) (hm:Measurable m) (hB:∀ x,‖m x‖ ≤ 1)
    (g:ParameterL2 μ) : MemLp (fun x=>m x*g x) 2 μ := by
  apply (Lp.memLp g).of_le_mul (c:=1) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
  exact ae_of_all _ (fun x=>by change ‖m x*g x‖ ≤ 1*‖g x‖; rw [norm_mul,one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hB _))

def boundedMulLinear (m:Ω→ℂ) (hm:Measurable m) (hB:∀ x,‖m x‖ ≤ 1) :
    ParameterL2 μ →ₗ[ℂ] ParameterL2 μ where
  toFun g := (boundedMul_memLp μ m hm hB g).toLp _
  map_add' g h := by
    apply Lp.ext
    filter_upwards [(boundedMul_memLp μ m hm hB (g+h)).coeFn_toLp,
      (boundedMul_memLp μ m hm hB g).coeFn_toLp,(boundedMul_memLp μ m hm hB h).coeFn_toLp,
      Lp.coeFn_add g h,Lp.coeFn_add ((boundedMul_memLp μ m hm hB g).toLp _)
      ((boundedMul_memLp μ m hm hB h).toLp _)] with x h1 h2 h3 h4 h5
    simp only [h1,h5,Pi.add_apply,h4,h2,h3,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(boundedMul_memLp μ m hm hB (c•g)).coeFn_toLp,
      (boundedMul_memLp μ m hm hB g).coeFn_toLp,Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((boundedMul_memLp μ m hm hB g).toLp _)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,h1,h4,Pi.smul_apply,h3,h2,smul_eq_mul]
    ring

theorem boundedMulLinear_norm (m:Ω→ℂ) (hm:Measurable m) (hB:∀ x,‖m x‖ ≤ 1)
    (g:ParameterL2 μ) : ‖boundedMulLinear μ m hm hB g‖ ≤ 1*‖g‖ := by
  rw [one_mul]
  change ‖(boundedMul_memLp μ m hm hB g).toLp _‖ ≤ ‖g‖
  rw [Lp.norm_toLp,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
  exact eLpNorm_mono ((boundedMul_memLp μ m hm hB g).aestronglyMeasurable)
    (fun x=>by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hB _))

def boundedMulOp (m:Ω→ℂ) (hm:Measurable m) (hB:∀ x,‖m x‖ ≤ 1) :
    ParameterL2 μ →L[ℂ] ParameterL2 μ :=
  (boundedMulLinear μ m hm hB).mkContinuous 1 (boundedMulLinear_norm μ m hm hB)

theorem boundedMulOp_norm (m:Ω→ℂ) (hm:Measurable m) (hB:∀ x,‖m x‖ ≤ 1) :
    ‖boundedMulOp μ m hm hB‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem boundedMulOp_coe (m:Ω→ℂ) (hm:Measurable m) (hB:∀ x,‖m x‖ ≤ 1)
    (g:ParameterL2 μ) : boundedMulOp μ m hm hB g =ᵐ[μ] (fun x=>m x*g x) :=
  (boundedMul_memLp μ m hm hB g).coeFn_toLp

variable {G I:Type*} [AddCommGroup G] [Fintype I]
variable (T : G → Ω → Ω) (f : I → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))

include hT hf

theorem shiftedProduct_measurable (a:I→G) (n:ℤ) : Measurable (shiftedProduct T f a n) := by
  unfold shiftedProduct
  exact Finset.measurable_prod _ (fun i _=>measurable_subtypeVal.comp ((hf i).comp (hT _).measurable))

def lastStepOp (a:I→G) (last:G) (n:ℤ) : ParameterL2 μ →L[ℂ] ParameterL2 μ :=
  (boundedMulOp μ (shiftedProduct T f a n)
    (shiftedProduct_measurable μ T f hT hf a n) (shiftedProduct_norm_le T f a n)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (T (n • last)) (hT _)).toContinuousLinearMap

theorem lastStepOp_norm (a:I→G) (last:G) (n:ℤ) :
    ‖lastStepOp μ T f hT hf a last n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro g
  change ‖boundedMulOp μ (shiftedProduct T f a n) (shiftedProduct_measurable μ T f hT hf a n) (shiftedProduct_norm_le T f a n) (Lp.compMeasurePreservingₗᵢ ℂ (T (n • last)) (hT _) g)‖ ≤ _
  have hh:=boundedMulOp_norm μ (shiftedProduct T f a n)
    (shiftedProduct_measurable μ T f hT hf a n) (shiftedProduct_norm_le T f a n)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem lastStepOp_coe (a:I→G) (last:G) (n:ℤ) (g:ParameterL2 μ) :
    lastStepOp μ T f hT hf a last n g =ᵐ[μ]
      (fun x=>shiftedProduct T f a n x*g (T (n • last) x)) := by
  have h := boundedMulOp_coe μ (shiftedProduct T f a n)
    (shiftedProduct_measurable μ T f hT hf a n) (shiftedProduct_norm_le T f a n)
    (Lp.compMeasurePreservingₗᵢ ℂ (T (n • last)) (hT _) g)
  filter_upwards [h,Lp.coeFn_compMeasurePreserving g (hT (n • last))] with x hx hy
  refine hx.trans ?_
  change shiftedProduct T f a n x * (Lp.compMeasurePreserving (T (n • last)) (hT _) g) x = _
  rw [hy]
  rfl

def lastAverageOp (a:I→G) (last:G) (w:IntWeights) : ParameterL2 μ →L[ℂ] ParameterL2 μ :=
  intAverage w (lastStepOp μ T f hT hf a last)

theorem lastAverageOp_norm (a:I→G) (last:G) (w:IntWeights) (hw:IsFiniteProb w) :
    ‖lastAverageOp μ T f hT hf a last w‖ ≤ 1 :=
  intAverage_prob_norm_le w hw _ 1 (lastStepOp_norm μ T f hT hf a last)

theorem lastAverageOp_coe (a:I→G) (last:G) (w:IntWeights) (g:ParameterL2 μ) :
    lastAverageOp μ T f hT hf a last w g =ᵐ[μ] lastAverage T f a last w g := by
  unfold lastAverageOp intAverage Finsupp.sum lastAverage
  have he : (∑ n∈w.coeff.support, (w.coeff n) • lastStepOp μ T f hT hf a last n) g =
      ∑ n∈w.coeff.support, (w.coeff n) • (lastStepOp μ T f hT hf a last n g) := by
    simp
  rw [he]
  have h1 := Lp.coeFn_finsetSum (f:=fun n=>(w.coeff n) • (lastStepOp μ T f hT hf a last n g)) w.coeff.support
  filter_upwards [h1,
    ae_all_iff.mpr (fun n:ℤ=>Lp.coeFn_smul (w.coeff n) (lastStepOp μ T f hT hf a last n g)),
    ae_all_iff.mpr (fun n:ℤ=>lastStepOp_coe μ T f hT hf a last n g)] with x hx hsm hstep
  rw [hx]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hsm n]
  change (w.coeff n) • lastStepOp μ T f hT hf a last n g x = _
  rw [hstep n]

end PTZ.R564R566
