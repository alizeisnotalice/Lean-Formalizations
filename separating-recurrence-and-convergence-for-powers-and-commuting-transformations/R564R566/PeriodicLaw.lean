module
public import R564R566.SymbolicLimit
public import R564R566.UniformConditioning
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction
open Finset MeasureTheory Set Filter Topology
namespace PTZ.R564R566

variable {I Y:Type*} [Fintype I] [Nonempty I] [MeasurableSpace Y]

def empiricalLaw (f:I→Y) : ProbabilityMeasure Y :=
  ⟨(Cslib.Probability.PMF.uniformOfFintype I).map f |>.toMeasure,by infer_instance⟩

theorem empiricalLaw_integral (f:I→Y) (g:Y→ℂ) (hg:Measurable g) :
    (∫ y,g y ∂(empiricalLaw f:Measure Y)) = (∑ i,g (f i))/Fintype.card I := by
  classical
  letI : MeasurableSpace I:=⊤
  have hm : Measurable f := measurable_from_top
  change (∫ y,g y ∂((Cslib.Probability.PMF.uniformOfFintype I).map f).toMeasure)=_
  rw [←PMF.toMeasure_map _ _ hm]
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  rw [PMF.integral_eq_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]
  rw [←smul_sum,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]

theorem empiricalLaw_integral_real (f:I→Y) (g:Y→ℝ) (hg:Measurable g) :
    (∫ y,g y ∂(empiricalLaw f:Measure Y)) = (∑ i,g (f i))/Fintype.card I := by
  have h:=empiricalLaw_integral f (fun y=>(g y:ℂ)) (Complex.continuous_ofReal.measurable.comp hg)
  rw [integral_complex_ofReal,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

theorem empiricalLaw_invariant {σ:Y→Y} (hσ:Measurable σ) (f:I→Y) (e:Equiv.Perm I)
    (he:∀i,σ (f i)=f (e i)) : (empiricalLaw f).map σ=empiricalLaw f := by
  apply Subtype.ext
  change Measure.map σ (((Cslib.Probability.PMF.uniformOfFintype I).map f).toMeasure)=((Cslib.Probability.PMF.uniformOfFintype I).map f).toMeasure
  rw [PMF.toMeasure_map _ _ hσ,PMF.map_comp]
  have hh : σ∘f=f∘e := funext he
  rw [hh,←PMF.map_comp,Cslib.Probability.PMF.uniformOfFintype_map_equiv]

def periodicLaw {K:Type*} [MeasurableSpace K] {m:ℕ} [NeZero m] (α:ZMod m×ZMod m→K) : ProbabilityMeasure (PlaneShiftSpace K) :=
  empiricalLaw (periodicConfiguration α)

theorem periodicLaw_invariant {K:Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {m:ℕ} [NeZero m] (α:ZMod m×ZMod m→K) (h:ℤ×ℤ) : (periodicLaw α).map (planeShift h)=periodicLaw α := by
  have hm : Measurable (planeShift (K:=K) h) := by
    apply measurable_pi_lambda; intro z; exact measurable_pi_apply (z+h)
  apply empiricalLaw_invariant hm _ (Equiv.addRight ((h.1:ZMod m),(h.2:ZMod m)))
  exact fun x=>periodicConfiguration_shift α x h

theorem periodicLaw_integral {K:Type*} [MeasurableSpace K] {m:ℕ} [NeZero m] (α:ZMod m×ZMod m→K) (g:PlaneShiftSpace K→ℂ) (hg:Measurable g) :
    (∫x,g x ∂(periodicLaw α:Measure (PlaneShiftSpace K)))=(∑ x:ZMod m×ZMod m,g (periodicConfiguration α x))/(m:ℂ)^2 := by
  unfold periodicLaw
  rw [empiricalLaw_integral _ _ hg]
  simp [Fintype.card_prod,ZMod.card, Nat.cast_mul,pow_two]

theorem periodicLaw_integral_real {K:Type*} [MeasurableSpace K] {m:ℕ} [NeZero m] (α:ZMod m×ZMod m→K) (g:PlaneShiftSpace K→ℝ) (hg:Measurable g) :
    (∫x,g x ∂(periodicLaw α:Measure (PlaneShiftSpace K)))=(∑ x:ZMod m×ZMod m,g (periodicConfiguration α x))/(m:ℝ)^2 := by
  unfold periodicLaw
  rw [empiricalLaw_integral_real _ _ hg]
  simp [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two]

end PTZ.R564R566
