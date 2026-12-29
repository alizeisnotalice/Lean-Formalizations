module
public import R532.ActualCFJLZTreeStieltjes
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology Interval
set_option maxHeartbeats 1000000

def actualScaledPhase (φ:ℝ → ℝ)(ν S:ℝ):ℝ → ℝ:=
  fun ξ=>S^2*(φ (ν+ξ/S)-φ ν-deriv φ ν*ξ/S)

def actualScaledFrequency (h:ℝ → ℂ)(a b ν S:ℝ):ℝ → ℂ:=
  fun ξ=>(1/(S:ℂ))*(Ico a b).indicator h (ν+ξ/S)

theorem real_affine_frequency_integral {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (f:ℝ → E)(ν:ℝ){S:ℝ}(hS:0<S):
    (∫ξ,f (ν+ξ/S))=S•∫ξ,f ξ:=by
  calc
    _=S•(∫ξ,f (ν+ξ)):=by
      rw [Measure.integral_comp_div (fun x=>f (ν+x)) S,abs_of_pos hS]
    _=_:=by
      congr 1
      have H:=(measurePreserving_add_right (volume:Measure ℝ) ν).integral_comp (Homeomorph.addRight ν).measurableEmbedding f
      simpa [Function.comp_def,add_comm] using H

theorem actualScaledFrequency_measurable (h:ℝ → ℂ)(hh:Measurable h)(a b ν S:ℝ):
    Measurable (actualScaledFrequency h a b ν S):=
  measurable_const.mul ((hh.indicator measurableSet_Ico).comp (measurable_const.add (measurable_id.div_const _)))

theorem actualScaledFrequency_energy (h:ℝ → ℂ)(a b ν:ℝ){S:ℝ}(hS:0<S):
    (∫ξ,‖actualScaledFrequency h a b ν S ξ‖^2)=S⁻¹*(∫ξ in Ico a b,‖h ξ‖^2):=by
  have he:∀ξ,‖actualScaledFrequency h a b ν S ξ‖^2 =
      S⁻¹^2*((Ico a b).indicator (fun ξ=>‖h ξ‖^2) (ν+ξ/S)):=by
    intro ξ
    unfold actualScaledFrequency
    rw [norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hS.le,mul_pow,one_div]
    by_cases hx:ν+ξ/S ∈ Ico a b <;> simp [hx]
  simp_rw [he]
  rw [integral_const_mul,real_affine_frequency_integral _ ν hS,smul_eq_mul,integral_indicator measurableSet_Ico]
  field_simp [hS.ne']

theorem actualScaledFrequency_memLp (h:ℝ → ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (a b ν:ℝ){S:ℝ}(hS:0<S):
    MemLp (actualScaledFrequency h a b ν S) 2 volume:=by
  have h₁:Integrable (fun ξ=>‖(Ico a b).indicator h ξ‖^2):=
    ((hLp.indicator (measurableSet_Ico (a:=a) (b:=b)).nullMeasurableSet).integrable_norm_pow (by decide:2≠0))
  have h₂:Integrable (fun ξ=>‖(Ico a b).indicator h (ν+ξ)‖^2):=by
    have H:=(measurePreserving_add_right (volume:Measure ℝ) ν).integrable_comp_of_integrable h₁
    simpa [Function.comp_def,add_comm] using H
  have h₃:Integrable (fun ξ=>‖(Ico a b).indicator h (ν+ξ/S)‖^2):=
    (integrable_comp_div_iff (fun x=>‖(Ico a b).indicator h (ν+x)‖^2) hS.ne').2 h₂
  apply (memLp_two_iff_integrable_sq_norm (actualScaledFrequency_measurable h hh a b ν S).aestronglyMeasurable).mpr
  simp_rw [actualScaledFrequency,norm_mul,mul_pow]
  exact h₃.const_mul _

theorem actualScaledFrequency_support (h:ℝ → ℂ){a b ν S:ℝ}(hS:0<S)(hν:ν=(a+b)/2)
    (hWidth:S*(b-a) ≤ 1):
    Function.support (actualScaledFrequency h a b ν S)⊆Icc (-(1/2):ℝ) (1/2):=by
  intro ξ hξ
  have h:(ν+ξ/S) ∈ Ico a b:=by
    by_contra! he
    exact hξ (by simp [actualScaledFrequency,he])
  have h₁:(a-ν)*S ≤ ξ:=(le_div_iff₀ hS).mp (by linarith [h.1])
  have h₂:ξ ≤ (b-ν)*S:=(div_le_iff₀ hS).mp (by linarith [h.2.le])
  constructor
  · nlinarith only [h₁,hWidth,show (a-ν)*S= -(S*(b-a))/2 by rw [hν];ring]
  · nlinarith only [h₂,hWidth,show (b-ν)*S=(S*(b-a))/2 by rw [hν];ring]

/-- Literal affine change of variables for the selected dyadic interval,
including every rescaled smooth multiplier, exact phase and normalization. -/
theorem actualScaledFrequency_evolution (φ:ℝ → ℝ)(h:ℝ → ℂ)(a b ν:ℝ){S:ℝ}(hS:0<S)
    (z:Plane)(m:ℝ → ℂ):
    actualPhaseEvolution (actualScaledPhase φ ν S) (actualScaledFrequency h a b ν S) m
      (projectionMap (deriv φ ν) S z) =
      Complex.exp (-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ)))*
        (∫ξ in Ico a b,m (S*(ξ-ν))*physicalPhaseDensity φ h z ξ) :=by
  let v:=deriv φ ν
  let f:=fun ξ=>m (S*(ξ-ν))*physicalPhaseDensity φ h z ξ
  let q:=Complex.exp (-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ)))
  have hSc:(S:ℂ)≠0:=by exact_mod_cast hS.ne'
  have he:∀ξ,m ξ*physicalPhaseDensity (actualScaledPhase φ ν S) (actualScaledFrequency h a b ν S)
      (projectionMap v S z) ξ =
      (q/(S:ℂ))*((Ico a b).indicator f (ν+ξ/S)):=by
    intro ξ
    have hp:S*(ν+ξ/S-ν)=ξ:=by field_simp [hS.ne'];ring
    have hPhase:((projectionMap v S z).1*ξ+(projectionMap v S z).2*actualScaledPhase φ ν S ξ) =
      (z.1*(ν+ξ/S)+z.2*φ (ν+ξ/S))-(z.1*ν+z.2*φ ν):=by
      unfold actualScaledPhase projectionMap v
      dsimp
      field_simp [hS.ne'];ring
    unfold physicalPhaseDensity actualScaledFrequency f
    rw [hPhase]
    push_cast
    rw [mul_sub,Complex.exp_sub]
    by_cases hx:ν+ξ/S ∈ Ico a b
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,hp]
      unfold q physicalPhaseDensity
      rw [Complex.exp_neg]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]
      simp
  unfold actualPhaseEvolution
  change (∫ξ,m ξ*physicalPhaseDensity _ _ (projectionMap v S z) ξ)=_
  simp_rw [he]
  rw [integral_const_mul,real_affine_frequency_integral _ ν hS,integral_indicator measurableSet_Ico,Complex.real_smul]
  change q/(S:ℂ)*((S:ℂ)*(∫ξ in Ico a b,f ξ))=q*∫ξ in Ico a b,f ξ
  field_simp [hSc]

theorem actualScaledFrequency_amplitude (φ:ℝ → ℝ)(h:ℝ → ℂ)(a b ν:ℝ){S:ℝ}(hS:0<S)(z:Plane):
    ‖actualPhaseEvolution (actualScaledPhase φ ν S) (actualScaledFrequency h a b ν S) (fun _=>1)
      (projectionMap (deriv φ ν) S z)‖=physicalIntervalAmplitude φ h z a b:=by
  rw [actualScaledFrequency_evolution φ h a b ν hS z,norm_mul,Complex.norm_exp]
  have he:(-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ))).re=0:=by simp [Complex.mul_re]
  rw [he,Real.exp_zero,one_mul]
  simp [physicalIntervalAmplitude]

end R532.CFJLZSelection
