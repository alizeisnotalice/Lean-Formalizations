module
public import R564R566.ParameterPath
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}

def normalizeInput (f:Fin k  →  Ω  →  ℂ) (B:ℝ) (hB:0<B) (hf:∀ i x,‖f i x‖  ≤  B) (i:Fin k) (x:Ω) : ComplexDisk :=
  ⟨f i x / (B:ℂ),by
    change dist (_ / _) 0   ≤   1
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
    exact (div_le_one hB).mpr (hf i x)⟩

theorem normalizeInput_measurable (f:Fin k  →  Ω  →  ℂ) (B:ℝ) (hB:0<B) (hf:∀ i x,‖f i x‖  ≤  B)
    (hm:∀ i,Measurable (f i)) (i:Fin k) : Measurable (normalizeInput f B hB hf i) :=
  ((hm i).div_const _).subtype_mk

def actualBoundedAverage (T:G  →  Ω  →  Ω) (f:Fin k  →  Ω  →  ℂ) (a:Fin k  →  G) (w:IntWeights) (x:Ω) : ℂ :=
  intAverage w (fun n=>∏ i,f i (T (n • a i) x))

theorem actualBoundedAverage_normalized (T:G  →  Ω  →  Ω) (f:Fin k  →  Ω  →  ℂ) (a:Fin k  →  G) (w:IntWeights)
    (B:ℝ) (hB:0<B) (hf:∀ i x,‖f i x‖  ≤  B) (x:Ω) :
    actualBoundedAverage T f a w x = (B:ℂ)^k *
      convolutionAverage T (normalizeInput f B hB hf) a w x := by
  unfold actualBoundedAverage convolutionAverage
  rw [←intAverage_mul_left]
  congr 1; funext n
  unfold shiftedProduct
  have he : ∀ i:Fin k,f i (T (n • a i) x)=
      (B:ℂ)*((normalizeInput f B hB hf i (T (n • a i) x):ComplexDisk):ℂ) := by
    intro i
    change _=(B:ℂ)*(_/(B:ℂ))
    field_simp
  calc
    _ = ∏ i:Fin k,(B:ℂ)*((normalizeInput f B hB hf i (T (n • a i) x):ComplexDisk):ℂ) :=
      Finset.prod_congr rfl (fun i _=>he i)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem uniformTailCauchy_smul {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C:ℕ  →  Finset ℤ) (A:ℕ  →  ℤ  →  E) (c:ℂ) (h:UniformTailCauchy C A) :
    UniformTailCauchy C (fun N t=>c • A N t) := by
  intro ε hε
  obtain ⟨K,hK⟩ := h (ε/(‖c‖+1)) (by positivity)
  refine ⟨K,?_⟩
  intro N N' hN hN' t ht t' ht'
  have hh := hK N N' hN hN' t ht t' ht'
  change ‖c • A N t-c • A N' t'‖<ε
  rw [←smul_sub,norm_smul]
  have hmul := mul_lt_mul_of_pos_left hh (by positivity : 0<‖c‖+1)
  have hle := mul_le_mul_of_nonneg_right (show ‖c‖  ≤  ‖c‖+1 by linarith) (norm_nonneg (A N t-A N' t'))
  rw [mul_div_cancel₀ _ (by positivity : ‖c‖+1≠0)] at hmul
  exact hle.trans_lt hmul

variable (μ:Measure Ω) [IsProbabilityMeasure μ] (T:G  →  Ω  →  Ω)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hadd:∀ h k x,T (h+k) x=T h (T k x))

include hT hadd

/-- Theorem 10.1 for arbitrary bounded measurable complex inputs, expressed by
the true L² squared integral.  The fixed global constant B can be any common
positive bound, so finite independently bounded inputs are included. -/
theorem theorem10_1_bounded_actual (P:IntegerParameterLaw) (f:Fin k  →  Ω  →  ℂ)
    (hfm:∀ i,Measurable (f i)) (B:ℝ) (hB:0<B) (hfb:∀ i x,‖f i x‖  ≤  B) (a:Fin k  →  G) :
    ∀ᵐ u ∂parameterMeasure,∀ r ε,0<ε  →  ∃ K:ℕ,∀ N N':ℕ,K  ≤  N  →  K  ≤  N'  →  
      ∀ t∈P.terminals N,∀ t'∈P.terminals N',
        (∫ x,‖actualBoundedAverage T f a (P.sigma u r N t) x-
          actualBoundedAverage T f a (P.sigma u r N' t') x‖^2 ∂μ)<ε^2 := by
  let F:=normalizeInput f B hB hfb
  let hm:=normalizeInput_measurable f B hB hfb hfm
  filter_upwards [parameterized_convolution_L2_actual μ T F hT hm P a hadd] with u hu
  intro r ε hε
  have hc := uniformTailCauchy_smul P.terminals
    (fun N t=>convolutionAverageLp μ T F hT hm a (P.sigma u r N t)) ((B:ℂ)^k) (hu r)
  obtain ⟨K,hK⟩:=hc ε hε
  refine ⟨K,?_⟩
  intro N N' hN hN' t ht t' ht'
  let X:=convolutionAverageLp μ T F hT hm a (P.sigma u r N t)
  let Y:=convolutionAverageLp μ T F hT hm a (P.sigma u r N' t')
  let c:ℂ:=(B:ℂ)^k
  have he : (∫ x,‖actualBoundedAverage T f a (P.sigma u r N t) x-
      actualBoundedAverage T f a (P.sigma u r N' t') x‖^2 ∂μ)=‖c • X-c • Y‖^2 := by
    rw [parameterL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (c • X) (c • Y),Lp.coeFn_smul c X,Lp.coeFn_smul c Y,
      convolutionAverageLp_coe μ T F hT hm a (P.sigma u r N t),
      convolutionAverageLp_coe μ T F hT hm a (P.sigma u r N' t')] with x hx hX hY h1 h2
    simp only [hx,Pi.sub_apply,hX,hY,Pi.smul_apply,smul_eq_mul]
    rw [actualBoundedAverage_normalized T f a _ B hB hfb,actualBoundedAverage_normalized T f a _ B hB hfb]
    change ‖c*convolutionAverage T F a (P.sigma u r N t) x-
      c*convolutionAverage T F a (P.sigma u r N' t') x‖^2=‖c*X x-c*Y x‖^2
    rw [h1,h2]
  rw [he]
  have H : ‖c • X-c • Y‖<ε := hK N N' hN hN' t ht t' ht'
  nlinarith [norm_nonneg (c • X-c • Y)]

/-- Actual limit, independent of all terminal choices, of the path-parameter mixtures. -/
theorem theorem10_1_mixture_limit {Path:Type*} [MeasurableSpace Path]
    (Q:Measure Path) [IsProbabilityMeasure Q] (P:Path  →  IntegerParameterLaw)
    (C:ℕ  →  Finset ℤ) (hC:∀ p,(P p).terminals=C) (hne:∀ N,(C N).Nonempty)
    (hρ:∀ i n,Measurable (fun z:Path×ℝ=>((P z.1).rho z.2 i).coeff n))
    (hγ:∀ i n,Measurable (fun z:Path×ℝ=>((P z.1).gamma z.2 i).coeff n))
    (f:Fin k  →  Ω  →  ComplexDisk) (hf:∀ i,Measurable (f i))
    (a:Fin k  →  G) (r:ℕ) :
    ∃ g:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ N  ≥  K,∀ t∈C N,
      ‖(∫ p,∫ u,convolutionAverageLp μ T f hT hf a ((P p).sigma u r N t)
        ∂parameterMeasure ∂Q)-g‖<ε :=
  uniformTailCauchy_limit C hne _ (parameterized_convolution_path_actual μ T f hT hf Q P C hC hρ hγ a hadd r)

end PTZ.R564R566

namespace PTZ.R564R566
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
variable {Ω:Type*} [MeasurableSpace Ω] {G:Type} [AddCommGroup G] [Countable G] {k:ℕ}
variable (μ:Measure Ω) [IsProbabilityMeasure μ] (T : G  →  Ω  →  Ω) (f : Fin k  →  Ω  →  ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
variable (hadd:∀ h k x,T (h+k) x=T h (T k x))
include hadd

/-- Pointwise-in-parameter limit as an actual L² vector, uniformly over all terminals,
simultaneous for every starting index. -/
theorem theorem10_1_pointwise_limit (P:IntegerParameterLaw) (a:Fin k → G) :
    ∀ᵐ u ∂parameterMeasure,∀ r,∃ g:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ N ≥ K,∀ t∈P.terminals N,
      ‖convolutionAverageLp μ T f hT hf a (P.sigma u r N t)-g‖<ε := by
  filter_upwards [parameterized_convolution_L2_actual μ T f hT hf P a hadd] with u hu
  intro r
  exact uniformTailCauchy_limit P.terminals P.nonempty_terminal _ (hu r)

/-- The one-parameter averaged-in-u limit using exactly the uniform probability
measure on (0,1). -/
theorem theorem10_1_parameter_limit (P:IntegerParameterLaw) (a:Fin k → G)
    (hρ:∀ i n,Measurable (fun u=>(P.rho u i).coeff n))
    (hγ:∀ i n,Measurable (fun u=>(P.gamma u i).coeff n)) (r:ℕ) :
    ∃ g:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ N ≥ K,∀ t∈P.terminals N,
      ‖(∫ u,convolutionAverageLp μ T f hT hf a (P.sigma u r N t) ∂parameterMeasure)-g‖<ε := by
  let A:=fun u N t=>convolutionAverageLp μ T f hT hf a (P.sigma u r N t)
  have hm : ∀ N t,StronglyMeasurable (fun u=>A u N t) := fun N t=>
    convolutionAverageLp_stronglyMeasurable μ T f hT hf a _ (fun n=>
      finiteSigma_coefficient_measurable P.rho P.gamma hρ hγ r N t n)
  have hb : ∀ N t,∀ u,‖A u N t‖ ≤ 1 := fun N t u=>convolutionAverageLp_norm μ T f hT hf a _ (P.sigma_prob u r N t)
  have h : ∀ᵐ u ∂parameterMeasure,UniformTailCauchy P.terminals (A u) := by
    filter_upwards [parameterized_convolution_L2_actual μ T f hT hf P a hadd] with u hu
    exact hu r
  exact uniformTailCauchy_limit P.terminals P.nonempty_terminal _
    (uniformTailCauchy_integral parameterMeasure P.terminals A (fun N t=>(hm N t).aestronglyMeasurable)
      1 (fun N t=>ae_of_all _ (hb N t)) h)

end PTZ.R564R566
