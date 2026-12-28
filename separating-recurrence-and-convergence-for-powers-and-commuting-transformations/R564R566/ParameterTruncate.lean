module
public import R564R566.ParameterCluster
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
def cutoffSet (g:ParameterL2 μ) (B:ℝ): Set Ω := {x | ‖g x‖ ≤ B}
theorem cutoffSet_measurable (g:ParameterL2 μ) (B:ℝ): MeasurableSet (cutoffSet μ g B) :=
  measurableSet_le (Lp.stronglyMeasurable g).measurable.norm measurable_const

def boundedCut (g:ParameterL2 μ) (B:ℝ): ParameterL2 μ :=
  ((Lp.memLp g).indicator (cutoffSet_measurable μ g B).nullMeasurableSet).toLp _

theorem boundedCut_coe (g:ParameterL2 μ) (B:ℝ) :
    boundedCut μ g B =ᵐ[μ] (cutoffSet μ g B).indicator g := MemLp.coeFn_toLp _

theorem boundedCut_bound (g:ParameterL2 μ) {B:ℝ} (hB:0≤B) :
    ∀ᵐ x ∂μ,‖boundedCut μ g B x‖ ≤ B := by
  filter_upwards [boundedCut_coe μ g B] with x hx
  rw [hx]
  by_cases h:x∈cutoffSet μ g B
  · rw [indicator_of_mem h]; exact h
  · rw [indicator_of_notMem h,norm_zero]; exact hB

theorem boundedCut_tail_sq_tendsto (g:ParameterL2 μ) :
    Tendsto (fun B:ℕ=>‖g-boundedCut μ g B‖^2) atTop (𝓝 0) := by
  let F : ℕ → Ω → ℝ := fun B x=>
    ‖g x-(cutoffSet μ g B).indicator g x‖^2
  have hF : ∀ B, AEStronglyMeasurable (F B) μ := by
    intro B
    exact (((Lp.stronglyMeasurable g).sub
      ((Lp.stronglyMeasurable g).indicator (cutoffSet_measurable μ g B))).norm.pow 2).aestronglyMeasurable
  have hDom : ∀ B,∀ᵐ x ∂μ, ‖F B x‖ ≤ ‖g x‖^2 := by
    intro B
    apply ae_of_all
    intro x
    unfold F
    by_cases hx:x∈cutoffSet μ g B
    · rw [indicator_of_mem hx,sub_self,norm_zero,zero_pow (by decide),norm_zero]; exact sq_nonneg _
    · rw [indicator_of_notMem hx,sub_zero,Real.norm_of_nonneg (sq_nonneg _)]
  have hPoint : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 0) := by
    apply ae_of_all
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge ‖g x‖
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n] with B hB
    have hx : x∈cutoffSet μ g B := hn.trans (by exact_mod_cast hB)
    simp [F,indicator_of_mem hx]
  have hInt := tendsto_integral_of_dominated_convergence _ hF
    ((Lp.memLp g).integrable_norm_pow (p:=2) (by decide)) hDom hPoint
  simp only [integral_zero] at hInt
  apply Tendsto.congr' _ hInt
  apply Eventually.of_forall
  intro B
  change (∫ x,F B x ∂μ)=‖g-boundedCut μ g B‖^2
  rw [parameterL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub g (boundedCut μ g B),boundedCut_coe μ g B] with x hx hy
  simp only [hx,Pi.sub_apply,hy,F]

variable {G I:Type*} [AddCommGroup G] [Fintype I]
variable (T : G → Ω → Ω) (f : I → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

theorem lastAverageOp_ae_bound (a:I→G) (last:G) (w:IntWeights) (hw:IsFiniteProb w)
    (g:ParameterL2 μ) (B:ℝ) (hB:0≤B) (hg:∀ᵐ x ∂μ,‖g x‖≤B) :
    ∀ᵐ x ∂μ,‖lastAverageOp μ T f hT hf a last w g x‖ ≤ B := by
  have hall : ∀ᵐ x ∂μ,∀ n:ℤ,‖g (T (n • last) x)‖≤B :=
    ae_all_iff.mpr (fun n=>(hT (n • last)).quasiMeasurePreserving.ae hg)
  filter_upwards [lastAverageOp_coe μ T f hT hf a last w g,hall] with x hx hy
  rw [hx,lastAverage]
  apply intAverage_prob_norm_le w hw
  intro n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (shiftedProduct_norm_le T f a n x)).trans (hy n)

/-- L¹ convergence implies L² for the orbit of a single L² input under all the
positive convolution operators, by the original uniform truncation inequality. -/
theorem lastAverageOp_truncation_bound (a:I→G) (last:G) (w:IntWeights) (hw:IsFiniteProb w)
    (g:ParameterL2 μ) (B:ℝ) (hB:0≤B) :
    ‖lastAverageOp μ T f hT hf a last w g‖^2 ≤
      2*B*(∫ x,‖lastAverageOp μ T f hT hf a last w g x‖ ∂μ)+‖g-boundedCut μ g B‖^2 := by
  let A := lastAverageOp μ T f hT hf a last w
  let X := A g
  let Y := A (boundedCut μ g B)
  let Z := A (g-boundedCut μ g B)
  have hXZ : X=Y+Z := by simp [X,Y,Z,map_sub]
  have hY := lastAverageOp_ae_bound μ T f hT hf a last w hw (boundedCut μ g B) B hB
    (boundedCut_bound μ g hB)
  have hpoint : ∀ᵐ x ∂μ, ‖X x‖^2 ≤ 2*B*‖X x‖+‖Z x‖^2 := by
    have hE : X=ᵐ[μ] (fun x=>Y x+Z x) := hXZ ▸ Lp.coeFn_add Y Z
    filter_upwards [hY,hE] with x hy he
    have ht : ‖X x‖≤B+‖Z x‖ := by rw [he]; exact (norm_add_le _ _).trans (add_le_add hy le_rfl)
    have hm := mul_le_mul_of_nonneg_right ht (norm_nonneg (X x))
    nlinarith [sq_nonneg (‖X x‖-‖Z x‖)]
  have hInt1 : Integrable (fun x=>‖X x‖^2) μ := (Lp.memLp X).integrable_norm_pow (p:=2) (by decide)
  have hInt2 : Integrable (fun x=>‖Z x‖^2) μ := (Lp.memLp Z).integrable_norm_pow (p:=2) (by decide)
  have hInt3 : Integrable (fun x=>2*B*‖X x‖) μ := ((Lp.memLp X).integrable (by norm_num)).norm.const_mul _
  have hI := integral_mono_ae hInt1 (hInt3.add hInt2) hpoint
  have hNormA : ‖A‖ ≤ 1 := lastAverageOp_norm μ T f hT hf a last w hw
  have hnormZ : ‖Z‖ ≤ ‖g-boundedCut μ g B‖ := by
    refine (A.le_opNorm _).trans ?_
    have hh := mul_le_mul_of_nonneg_right hNormA (norm_nonneg (g-boundedCut μ g B))
    simpa only [one_mul] using hh
  change (∫ x,‖X x‖^2 ∂μ) ≤ ∫ x,2*B*‖X x‖+‖Z x‖^2 ∂μ at hI
  rw [←parameterL2_norm_sq μ X] at hI
  rw [integral_add hInt3 hInt2,integral_const_mul,←parameterL2_norm_sq μ Z] at hI
  exact hI.trans (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hnormZ 2))

end PTZ.R564R566

namespace PTZ.R564R566
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
variable {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype I]
variable (μ:Measure Ω) [IsProbabilityMeasure μ] [SeparableSpace (ParameterL2 μ)]
variable (T : G → Ω → Ω) (f : I → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

theorem parameterDual_orthogonal_L2
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I→G) (last:G) (C:ℕ→Finset ℤ)
    (w:ℕ→ℤ→IntWeights) (hw:∀ N t,IsFiniteProb (w N t))
    (g:ParameterL2 μ)
    (hOrth:∀ R∈parameterDualClusters μ T f hT hf a last C w hw,⟪R,g⟫_ℂ=0) :
    ∀ ε>0,∃ K:ℕ,∀ N≥K,∀ t∈C N,
      ‖lastAverageOp μ T f hT hf a last (w N t) g‖ < ε := by
  intro ε hε
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp (boundedCut_tail_sq_tendsto μ g) (ε^2/2) (by positivity)
  have ht := hB B le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at ht
  let δ := ε^2/(4*((B:ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨K,hK⟩ := parameterDual_orthogonal_L1 μ T f hT hf hzero hadd a last C w hw g hOrth δ hδ
  refine ⟨K,?_⟩
  intro N hN t ht'
  have hL1 := hK N hN t ht'
  have hb := lastAverageOp_truncation_bound μ T f hT hf a last (w N t) (hw N t) g B (by positivity)
  have hI : 0≤∫ x,‖lastAverageOp μ T f hT hf a last (w N t) g x‖ ∂μ :=
    integral_nonneg fun _=>norm_nonneg _
  have hnum := mul_lt_mul_of_pos_left hL1 (by positivity : 0<2*((B:ℝ)+1))
  dsimp [δ] at hnum
  have he : 2*((B:ℝ)+1)*(ε^2/(4*((B:ℝ)+1)))=ε^2/2 := by
    field_simp; ring
  rw [he] at hnum
  have hlt : ‖lastAverageOp μ T f hT hf a last (w N t) g‖^2 < ε^2 := by nlinarith
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0≤‖lastAverageOp μ T f hT hf a last (w N t) g‖+ε)]

end PTZ.R564R566
