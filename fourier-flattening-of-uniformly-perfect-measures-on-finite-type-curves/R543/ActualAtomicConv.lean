module

public import R543.ActualMassCompression
public import R543.FourierEnergy
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace R543.Actual

open MeasureTheory Finset R339.Actual R339.CSWZ Set
open scoped ENNReal BigOperators Pointwise Classical
noncomputable section
set_option maxHeartbeats 5000000

def atomLaw {G:Type*}[MeasurableSpace G] (A:Finset G)(u:G → ℝ) : Measure G :=
  ∑a∈A,ENNReal.ofReal (u a) • Measure.dirac a

instance atomLaw_finite {G:Type*}[MeasurableSpace G](A:Finset G)(u:G → ℝ) :
    IsFiniteMeasure (atomLaw A u) := by
  unfold atomLaw
  letI (x:G) : IsFiniteMeasure (ENNReal.ofReal (u x) • Measure.dirac x) :=
    (Measure.dirac x).smul_finite ENNReal.ofReal_ne_top
  infer_instance

theorem atomLaw_lintegral {G:Type*}[MeasurableSpace G](A:Finset G)(u:G → ℝ)
    (f:G → ℝ≥0∞)(hf:Measurable f) :
    ∫⁻ x,f x ∂atomLaw A u = ∑a∈A,ENNReal.ofReal (u a)*f a := by
  unfold atomLaw
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hf,smul_eq_mul]

theorem atomLaw_conv {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    (A B:Finset G)(u v:G → ℝ)(hu:∀x∈A,0 ≤ u x)(hv:∀x∈B,0 ≤ v x) :
    (atomLaw A u) ∗ (atomLaw B v) = atomLaw (A+B) (finiteConv A B u v) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf]
  have hinner (a:G) :
      ∫⁻ y,f (a+y) ∂atomLaw B v = ∑ b∈B,ENNReal.ofReal (v b)*f (a+b) :=
    atomLaw_lintegral B v _ (by fun_prop)
  simp_rw [hinner]
  rw [atomLaw_lintegral A u _ (by fun_prop),atomLaw_lintegral (A+B) _ f hf]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hshift (b:G) (hb:b∈B) :
      (∑ a∈A,ENNReal.ofReal (u a)*(ENNReal.ofReal (v b)*f (a+b))) =
      ∑z∈A+B,(if z-b∈A then ENNReal.ofReal (u (z-b)*v b)*f z else 0) := by
    let C := A.image (fun a=>a+b)
    have hC : C ⊆ A+B := by
      intro z hz
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩
    let g (z:G) := if z-b∈A then ENNReal.ofReal (u (z-b)*v b)*f z else 0
    have h0 : ∀z∈A+B,z∉C → g z=0 := by
      intro z hz hn
      have ha : z-b∉A := fun hh=>hn (Finset.mem_image.mpr ⟨z-b,hh,sub_add_cancel _ _⟩)
      simp [g,ha]
    change _ = ∑z∈A+B,g z
    rw [←Finset.sum_subset hC h0]
    unfold C
    rw [Finset.sum_image (fun x _ y _ he=>add_right_cancel he)]
    apply Finset.sum_congr rfl
    intro a ha
    simp [g,ha,ENNReal.ofReal_mul (hu a ha),mul_assoc]
  calc
    _ = ∑b∈B,∑z∈A+B,(if z-b∈A then ENNReal.ofReal (u (z-b)*v b)*f z else 0) :=
      Finset.sum_congr rfl hshift
    _ = ∑z∈A+B,∑b∈B,(if z-b∈A then ENNReal.ofReal (u (z-b)*v b)*f z else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      unfold finiteConv
      rw [ENNReal.ofReal_sum_of_nonneg]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        split <;> simp_all
      · intro b hb
        split
        · exact mul_nonneg (hu _ ‹_›) (hv b hb)
        · norm_num

/-- The actual additive measure convolution power, with its zero-th Dirac. -/
def measurePower {G:Type*}[AddCommGroup G][MeasurableSpace G](μ:Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 0
  | n+1 => measurePower μ n ∗ μ

instance measurePower_probability {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    (μ:Measure G)[IsProbabilityMeasure μ](n:ℕ) : IsProbabilityMeasure (measurePower μ n) := by
  induction n with
  | zero =>
    unfold measurePower
    infer_instance
  | succ n ih =>
    letI := ih
    unfold measurePower
    infer_instance

theorem measurePower_atomLaw {G:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    (B:Finset G)(v:G → ℝ)(hv:∀x∈B,0 ≤ v x) :
    ∀n,measurePower (atomLaw B v) n = atomLaw (powerCarrier B n) (powerWeight B v n) := by
  intro n
  induction n with
  | zero => simp [measurePower,powerCarrier,powerWeight,atomLaw]
  | succ n ih =>
    change measurePower (atomLaw B v) n ∗ atomLaw B v = _
    rw [ih,atomLaw_conv _ _ _ _ (fun x _=>powerWeight_nonneg B v hv _ x) hv]
    rfl

theorem measurePower_map_addHom {G H:Type*}[AddCommGroup G][MeasurableSpace G][MeasurableAdd₂ G]
    [AddCommGroup H][MeasurableSpace H][MeasurableAdd₂ H]
    (μ:Measure G)[IsProbabilityMeasure μ](f:G →+ H)(hf:Measurable f) :
    ∀n,(measurePower μ n).map f=measurePower (μ.map f) n := by
  intro n
  induction n with
  | zero => simp [measurePower,Measure.map_dirac' hf]
  | succ n ih =>
    change (measurePower μ n ∗ μ).map f=_
    rw [Measure.map_conv_addMonoidHom f hf,ih]
    rfl

end
end R543.Actual
