module
public import R564R566.DivergentPreservation
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
open Set Filter Topology Function MeasureTheory Finset
namespace PTZ.R564R566
variable {X:Type*} [MeasurableSpace X]
variable (μ:Measure X) [IsProbabilityMeasure μ]
variable (S T:ℕ → X → X) (r:ℕ → ℕ)

def threeEventAverage (A B C:Set X) (N:ℕ) : ℝ :=
  (∑ j∈range N, μ.real (A∩S (r j) ⁻¹' B∩T (r j) ⁻¹' C))/(N:ℝ)

def threeFunctionIntegral (f g h:X → ℂ) (n:ℕ) : ℂ :=
  ∫ x,f x*g (S n x)*h (T n x) ∂μ

def threeFunctionAverage (f g h:X → ℂ) (N:ℕ) : ℂ :=
  (∑ j∈range N,threeFunctionIntegral μ S T f g h (r j))/(N:ℂ)

theorem simple_complex_expansion (f:SimpleFunc X ℂ) (x:X) :
    f x=∑ a∈f.range, (f ⁻¹' {a}).indicator (fun _=>a) x := by
  classical
  rw [sum_eq_single (f x)]
  · simp
  · intro a ha hne
    simp [hne,Ne.symm hne]
  · intro h
    exact (h (SimpleFunc.mem_range_self f x)).elim

theorem triple_simple_integral (hS:∀ n,Measurable (S n)) (hT:∀ n,Measurable (T n))
    (f g h:SimpleFunc X ℂ) (n:ℕ) :
    threeFunctionIntegral μ S T f g h n =
    ∑ a∈f.range,∑ b∈g.range,∑ c∈h.range,
      (a*b*c)*((μ.real ((f ⁻¹' {a})∩S n ⁻¹' (g ⁻¹' {b})∩T n ⁻¹' (h ⁻¹' {c})):ℂ)) := by
  classical
  let E := fun (a b c:ℂ)=>(f ⁻¹' {a})∩S n ⁻¹' (g ⁻¹' {b})∩T n ⁻¹' (h ⁻¹' {c})
  have hE : ∀ a b c,MeasurableSet (E a b c) := fun a b c=>
    ((f.measurable (measurableSet_singleton a)).inter (hS n (g.measurable (measurableSet_singleton b)))).inter
      (hT n (h.measurable (measurableSet_singleton c)))
  have hTerm : ∀ a b c,Integrable ((E a b c).indicator (fun _=>a*b*c)) μ :=
    fun a b c=>(integrable_const _).indicator (hE a b c)
  have he : (fun x=>f x*g (S n x)*h (T n x))=
      fun x=>∑ a∈f.range,∑ b∈g.range,∑ c∈h.range,(E a b c).indicator (fun _=>a*b*c) x := by
    funext x
    rw [sum_eq_single (f x)]
    · rw [sum_eq_single (g (S n x))]
      · rw [sum_eq_single (h (T n x))]
        · simp [E]
        · intro c hc hne; simp [E,Ne.symm hne]
        · intro hn; exact (hn (SimpleFunc.mem_range_self h _)).elim
      · intro b hb hne; apply sum_eq_zero; intro c hc; simp [E,Ne.symm hne]
      · intro hn; exact (hn (SimpleFunc.mem_range_self g _)).elim
    · intro a ha hne; apply sum_eq_zero; intro b hb; apply sum_eq_zero; intro c hc; simp [E,Ne.symm hne]
    · intro hn; exact (hn (SimpleFunc.mem_range_self f _)).elim
  unfold threeFunctionIntegral
  rw [he,integral_finsetSum]
  · apply sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro b hb
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro c hc
        rw [integral_indicator (hE a b c),setIntegral_const,Complex.real_smul]
        simp [E,mul_comm]
      · exact fun c _=>hTerm a b c
    · exact fun b _=>integrable_finsetSum _ (fun c _=>hTerm a b c)
  · exact fun a _=>integrable_finsetSum _ (fun b _=>integrable_finsetSum _ (fun c _=>hTerm a b c))

theorem triple_simple_average (hS:∀ n,Measurable (S n)) (hT:∀ n,Measurable (T n))
    (f g h:SimpleFunc X ℂ) (N:ℕ) :
    threeFunctionAverage μ S T r f g h N =
    ∑ a∈f.range,∑ b∈g.range,∑ c∈h.range,
      (a*b*c)*(threeEventAverage μ S T r (f ⁻¹' {a}) (g ⁻¹' {b}) (h ⁻¹' {c}) N:ℂ) := by
  unfold threeFunctionAverage threeEventAverage
  simp_rw [triple_simple_integral μ S T hS hT]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_div,div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro j hj
  ring

theorem triple_simple_converges (hS:∀ n,Measurable (S n)) (hT:∀ n,Measurable (T n))
    (hAll:∀ A B C:Set X,MeasurableSet A → MeasurableSet B → MeasurableSet C →
       ∃ L:ℝ,Tendsto (threeEventAverage μ S T r A B C) atTop (𝓝 L))
    (f g h:SimpleFunc X ℂ) :
    ∃ L:ℂ,Tendsto (threeFunctionAverage μ S T r f g h) atTop (𝓝 L) := by
  classical
  choose L hL using hAll
  let ell := fun a b c=>L (f ⁻¹' {a}) (g ⁻¹' {b}) (h ⁻¹' {c})
    (f.measurable (measurableSet_singleton a)) (g.measurable (measurableSet_singleton b)) (h.measurable (measurableSet_singleton c))
  refine ⟨∑ a∈f.range,∑ b∈g.range,∑ c∈h.range,(a*b*c)*(ell a b c:ℂ),?_⟩
  change Tendsto (fun N=>threeFunctionAverage μ S T r f g h N) atTop _
  simp_rw [triple_simple_average μ S T r hS hT]
  apply tendsto_finsetSum
  intro a ha
  apply tendsto_finsetSum
  intro b hb
  apply tendsto_finsetSum
  intro c hc
  exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hL _ _ _ (f.measurable (measurableSet_singleton a)) (g.measurable (measurableSet_singleton b))
      (h.measurable (measurableSet_singleton c))))

end PTZ.R564R566
