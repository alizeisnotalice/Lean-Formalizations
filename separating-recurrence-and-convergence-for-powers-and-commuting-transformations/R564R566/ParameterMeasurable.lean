module
public import R564R566.ParameterActual
public import R564R566.ParameterMixture
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

/-- Coefficients are measurable even when the finite support depends on the
parameter: finite-coordinate partial sums converge eventually at each parameter. -/
theorem coefficient_mul_measurable {P:Type*} [MeasurableSpace P] (a b:P → IntWeights)
    (ha:∀ n,Measurable (fun u=>(a u).coeff n))
    (hb:∀ n,Measurable (fun u=>(b u).coeff n)) (n:ℤ) :
    Measurable (fun u=>(a u*b u).coeff n) := by
  let F:Finset ℤ → P → ℝ:=fun S u=>∑ d∈S,(a u).coeff d*(b u).coeff (-d+n)
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ)) (f:=F)
  · intro S
    exact Finset.measurable_sum _ (fun d _=>(ha d).mul (hb (-d+n)))
  · apply tendsto_pi_nhds.mpr
    intro u
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (a u).coeff.support] with S hS
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    unfold F Finsupp.sum
    exact Finset.sum_subset hS (fun d _ hd=>by simp [Finsupp.notMem_support_iff.mp hd])

theorem coefficient_prod_measurable {P J:Type*} [MeasurableSpace P] (S:Finset J)
    (a:P → J → IntWeights) (ha:∀ i n,Measurable (fun u=>(a u i).coeff n)) (n:ℤ) :
    Measurable (fun u=>(∏ i∈S,a u i).coeff n) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact coefficient_mul_measurable (fun u=>a u i) (fun u=>∏ j∈S,a u j) (ha i) ih n

theorem finiteSigma_coefficient_measurable {P:Type*} [MeasurableSpace P] (ρ γ:P → ℕ → IntWeights)
    (hρ:∀ i n,Measurable (fun u=>(ρ u i).coeff n))
    (hγ:∀ i n,Measurable (fun u=>(γ u i).coeff n))
    (r N:ℕ) (t n:ℤ) : Measurable (fun u=>(finiteSigma (ρ u) (γ u) r N t).coeff n) := by
  unfold finiteSigma
  exact coefficient_mul_measurable _ _ (coefficient_mul_measurable _ _
    (coefficient_prod_measurable _ ρ hρ) (hγ N)) (fun _=>measurable_const) n

variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}
variable (μ:Measure Ω) [IsProbabilityMeasure μ] (T : G → Ω → Ω) (f:Fin k → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))

def productStepLp (a:Fin k → G) (n:ℤ) : ParameterL2 μ :=
  (MemLp.of_bound (shiftedProduct_measurable μ T f hT hf a n).aestronglyMeasurable 1
    (ae_of_all μ (shiftedProduct_norm_le T f a n))).toLp _

include hT hf
theorem productStepLp_coe (a:Fin k → G) (n:ℤ) :
    productStepLp μ T f hT hf a n =ᵐ[μ] shiftedProduct T f a n := MemLp.coeFn_toLp _

theorem productStepLp_norm (a:Fin k → G) (n:ℤ) : ‖productStepLp μ T f hT hf a n‖ ≤ 1 := by
  have h : ∀ᵐ x ∂μ, ‖productStepLp μ T f hT hf a n x‖ ≤ 1 := by
    filter_upwards [productStepLp_coe μ T f hT hf a n] with x hx
    rw [hx]
    exact shiftedProduct_norm_le T f a n x
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one h

def convolutionAverageLp (a:Fin k → G) (w:IntWeights) : ParameterL2 μ :=
  intAverage w (productStepLp μ T f hT hf a)

theorem convolutionAverageLp_coe (a:Fin k → G) (w:IntWeights) :
    convolutionAverageLp μ T f hT hf a w =ᵐ[μ] convolutionAverage T f a w := by
  unfold convolutionAverageLp convolutionAverage intAverage Finsupp.sum
  have h1 := Lp.coeFn_finsetSum (f:=fun n=>(w.coeff n) • productStepLp μ T f hT hf a n) w.coeff.support
  filter_upwards [h1,ae_all_iff.mpr (fun n:ℤ=>Lp.coeFn_smul (w.coeff n) (productStepLp μ T f hT hf a n)),
    ae_all_iff.mpr (productStepLp_coe μ T f hT hf a)] with x hx hsm hs
  rw [hx]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hsm n]
  change w.coeff n • productStepLp μ T f hT hf a n x = _
  rw [hs n]

theorem convolutionAverageLp_norm (a:Fin k → G) (w:IntWeights) (hw:IsFiniteProb w) :
    ‖convolutionAverageLp μ T f hT hf a w‖  ≤  1 :=
  intAverage_prob_norm_le w hw _ 1 (productStepLp_norm μ T f hT hf a)

omit hT hf in
theorem intAverage_stronglyMeasurable {P E:Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w:P → IntWeights) (f:ℤ → E) (hw:∀ n,Measurable (fun u=>(w u).coeff n)) :
    StronglyMeasurable (fun u=>intAverage (w u) f) := by
  let F : Finset ℤ → P → E := fun S u => ∑ n∈S,(w u).coeff n • f n
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset ℤ)) (f:=F)
  · intro S
    have H := Finset.stronglyMeasurable_sum S (fun n _ => (hw n).stronglyMeasurable.smul (stronglyMeasurable_const (b:=f n)))
    convert H using 1
    ext u
    simp [F,Finset.sum_apply,Pi.smul_apply]
  · apply tendsto_pi_nhds.mpr
    intro u
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (w u).coeff.support] with S hS
    exact intAverage_eq_sum _ _ S hS

theorem convolutionAverageLp_stronglyMeasurable {P:Type*} [MeasurableSpace P] (a:Fin k → G)
    (w:P → IntWeights) (hw:∀ n,Measurable (fun u=>(w u).coeff n)) :
    StronglyMeasurable (fun u=>convolutionAverageLp μ T f hT hf a (w u)) :=
  intAverage_stronglyMeasurable w _ hw

theorem convolutionAverageLp_square (a:Fin k → G) (w w':IntWeights) :
    ‖convolutionAverageLp μ T f hT hf a w-convolutionAverageLp μ T f hT hf a w'‖^2 =
      ∫ x,‖convolutionAverage T f a w x-convolutionAverage T f a w' x‖^2 ∂μ := by
  rw [parameterL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (convolutionAverageLp μ T f hT hf a w)
    (convolutionAverageLp μ T f hT hf a w'),convolutionAverageLp_coe μ T f hT hf a w,
    convolutionAverageLp_coe μ T f hT hf a w'] with x hx hw hw'
  simp only [hx,Pi.sub_apply,hw,hw']

theorem parameterized_convolution_L2_actual (P:IntegerParameterLaw) (a:Fin k → G)
    (hadd:∀ h k x,T (h+k) x=T h (T k x)) :
    ∀ᵐ u ∂parameterMeasure,∀ r,UniformTailCauchy P.terminals
      (fun N t=>convolutionAverageLp μ T f hT hf a (P.sigma u r N t)) := by
  filter_upwards [parameterized_convolution_actual T f P μ hT hf hadd a] with u hu
  intro r ε hε
  obtain ⟨K,hK⟩ := hu r ε hε
  refine ⟨K,?_⟩
  intro N N' hN hN' t ht t' ht'
  have h := hK N N' hN hN' t ht t' ht'
  rw [←convolutionAverageLp_square μ T f hT hf a] at h
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : (2:ℕ)≠0)).mp h

end PTZ.R564R566
