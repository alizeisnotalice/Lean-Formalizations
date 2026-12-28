module
public import R564R566.ParameterPhase
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype I]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

/-- Exact dual sequences at arbitrary terminal choices and indices tending to infinity. -/
def parameterDualClusters (a:I → G) (last:G) (C:ℕ → Finset ℤ)
    (w:ℕ → ℤ → IntWeights) (hw:∀ N t,IsFiniteProb (w N t)) : Set (ParameterL2 μ) :=
  {R | ∃ (N:ℕ → ℕ) (t:ℕ → ℤ) (φ:ℕ → Ω → ComplexDisk)
      (hφ:∀ n,Measurable (φ n)),
      Tendsto N atTop atTop ∧ (∀ n,t n∈C (N n)) ∧
      WeakVectorTendsto (fun n=>lastDualLp μ T f hT hf a last (w (N n) (t n))
        (hw (N n) (t n)) (φ n) (hφ n)) R}

/-- Uniform L¹ decay on the orthogonal complement of all actual weak dual clusters. -/
theorem parameterDual_orthogonal_L1 [SeparableSpace (ParameterL2 μ)]
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I → G) (last:G) (C:ℕ → Finset ℤ)
    (w:ℕ → ℤ → IntWeights) (hw:∀ N t,IsFiniteProb (w N t))
    (g:ParameterL2 μ)
    (hOrth:∀ R∈parameterDualClusters μ T f hT hf a last C w hw,⟪R,g⟫_ℂ=0) :
    ∀ ε>0,∃ K:ℕ,∀ N≥K,∀ t∈C N,
      (∫ x,‖lastAverageOp μ T f hT hf a last (w N t) g x‖ ∂μ)< ε := by
  by_contra hn
  push_neg at hn
  obtain ⟨ε,hε,hbad⟩ := hn
  choose N hN t ht hineq using hbad
  let Ag : ℕ → ParameterL2 μ := fun n=>lastAverageOp μ T f hT hf a last (w (N n) (t n)) g
  let φ : ℕ → Ω → ComplexDisk := fun n x=>diskPhase (Ag n x)
  have hφ : ∀ n,Measurable (φ n) := fun n=>diskPhase_measurable.comp (Lp.stronglyMeasurable (Ag n)).measurable
  let Q : ℕ → ParameterL2 μ := fun n=>lastDualLp μ T f hT hf a last (w (N n) (t n))
    (hw (N n) (t n)) (φ n) (hφ n)
  have hQ : ∀ n,‖Q n‖ ≤ 1 := fun n=>lastDualLp_norm μ T f hT hf a last _ _ _ _
  obtain ⟨R,ψ,hψ,hR,hlim⟩ := weakVector_subsequence Q 1 hQ
  have hNt : Tendsto N atTop atTop := tendsto_atTop.mpr (fun K=>eventually_atTop.mpr ⟨K,fun n hn=>hn.trans (hN n)⟩)
  have hRmem : R∈parameterDualClusters μ T f hT hf a last C w hw := by
    exact ⟨N∘ψ,t∘ψ,φ∘ψ,fun n=>hφ (ψ n),hNt.comp hψ.tendsto_atTop,fun n=>ht _,hlim⟩
  have hz := hOrth R hRmem
  have hweak := hlim g
  rw [hz] at hweak
  have hbound : ∀ n, ε ≤ ‖⟪Q n,g⟫_ℂ‖ := by
    intro n
    change ε ≤ ‖⟪lastDualLp μ T f hT hf a last (w (N n) (t n))
      (hw (N n) (t n)) (φ n) (hφ n),g⟫_ℂ‖
    rw [lastDualPairing μ T f hT hf hzero hadd]
    change ε ≤ ‖⟪phaseLp μ (fun x=>diskPhase (Ag n x)) _,Ag n⟫_ℂ‖
    rw [phasePairing_integral_norm]
    have hcast : (∫ x,(‖Ag n x‖:ℂ) ∂μ) = ((∫ x,‖Ag n x‖ ∂μ):ℝ) := integral_complex_ofReal
    rw [hcast]
    have hI : 0 ≤ ∫ x,‖Ag n x‖ ∂μ := integral_nonneg fun _=>norm_nonneg _
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI] using hineq n
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hweak.norm
    (Eventually.of_forall (fun n=>hbound (ψ n)))
  simp at hle
  linarith

end PTZ.R564R566
