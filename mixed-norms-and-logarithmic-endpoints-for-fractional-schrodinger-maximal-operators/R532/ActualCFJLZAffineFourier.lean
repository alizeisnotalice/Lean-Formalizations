module
public import R532.ActualCFJLZWeightedTonelli
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact (finite positive) Lebesgue scaling of any invertible real
linear coordinate change; the common determinant factor cancels from
the decoupling estimate. -/
def planeFactor (A:Plane≃L[ℝ]Plane):ℝ≥0:=by
  letI:=A.isAddHaarMeasure_map (volume:Measure Plane)
  exact (Measure.map A volume).addHaarScalarFactor volume

theorem planeFactor_pos (A:Plane≃L[ℝ]Plane):0 <planeFactor A:=by
  letI:=A.isAddHaarMeasure_map (volume:Measure Plane)
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map A volume) volume

theorem planeFactor_map (A:Plane≃L[ℝ]Plane):
    Measure.map A (volume:Measure Plane)=(planeFactor A) • volume:=by
  letI:=A.isAddHaarMeasure_map (volume:Measure Plane)
  exact Measure.isAddLeftInvariant_eq_smul (Measure.map A volume) volume

theorem plane_integral_comp {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (A:Plane≃L[ℝ]Plane)(f:Plane→E):
    (∫x,f (A x))=(planeFactor A:ℝ) • ∫x,f x:=by
  have hh:=A.toHomeomorph.measurableEmbedding.integral_map (μ:=volume) f
  change (∫x,f x ∂Measure.map A volume)=∫x,f (A x) at hh
  rw [planeFactor_map,integral_smul_nnreal_measure] at hh
  exact hh.symm

theorem plane_lintegral_comp (A:Plane≃L[ℝ]Plane)(f:Plane→ℝ≥0∞):
    (∫⁻x,f (A x))=(planeFactor A:ℝ≥0∞)*∫⁻x,f x:=by
  have hh:=A.toHomeomorph.measurableEmbedding.lintegral_map (μ:=volume) f
  change (∫⁻x,f x ∂Measure.map A volume)=∫⁻x,f (A x) at hh
  rw [planeFactor_map,lintegral_smul_measure] at hh
  exact hh.symm

theorem plane_integral_add {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (b:Plane)(f:Plane→E):(∫x,f (x+b))=∫x,f x:=by
  exact (measurePreserving_add_right (volume:Measure Plane) b).integral_comp
    (Homeomorph.addRight b).measurableEmbedding f

theorem plane_integral_affine {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (A:Plane≃L[ℝ]Plane)(b:Plane)(f:Plane→E):
    (∫x,f (A x+b))=(planeFactor A:ℝ) • ∫x,f x:=by
  rw [plane_integral_comp A (fun y=>f (y+b)),plane_integral_add]

/-- The inverse-transpose dual used in the Fourier change of coordinates. -/
def dualInverse (A:Plane≃L[ℝ]Plane):Plane≃L[ℝ]Plane:=by
  let T:=A.symm.toContinuousLinearMap.adjoint
  let S:=A.toContinuousLinearMap.adjoint
  have hTS:T.comp S=ContinuousLinearMap.id ℝ Plane:=by
    unfold T S
    rw [←ContinuousLinearMap.adjoint_comp,show A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ Plane by ext x; simp,ContinuousLinearMap.adjoint_id]
  have hST:S.comp T=ContinuousLinearMap.id ℝ Plane:=by
    unfold T S
    rw [←ContinuousLinearMap.adjoint_comp,show A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ Plane by ext x; simp,ContinuousLinearMap.adjoint_id]
  let e:Plane≃ₗ[ℝ]Plane:=
    { T.toLinearMap with
      invFun:=S
      left_inv:=fun x=>congrArg (fun K:Plane→L[ℝ]Plane=>K x) hST
      right_inv:=fun x=>congrArg (fun K:Plane→L[ℝ]Plane=>K x) hTS }
  exact {e with continuous_toFun:=T.continuous,continuous_invFun:=S.continuous}

@[simp] theorem dualInverse_apply (A:Plane≃L[ℝ]Plane)(x:Plane):
    dualInverse A x=A.symm.toContinuousLinearMap.adjoint x:=rfl

theorem dualInverse_inner (A:Plane≃L[ℝ]Plane)(x y:Plane):
    inner ℝ (A x) (dualInverse A y)=inner ℝ x y:=by
  rw [dualInverse_apply,ContinuousLinearMap.adjoint_inner_right]
  simp

/-- Genuine normalized Schwartz packet defined directly on its Fourier
transform, avoiding any abstract claim about smooth modulated functions. -/
def affinePacket (A:Plane≃L[ℝ]Plane)(b:Plane)(f:Packet):Packet:=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ((𝓕 f:Packet).compSubConstCLM ℂ (-b)))

theorem affinePacket_fourier (A:Plane≃L[ℝ]Plane)(b:Plane)(f:Packet)(x:Plane):
    𝓕 (affinePacket A b f) x=𝓕 f (A x+b):=by simp [affinePacket,sub_neg_eq_add]

@[simp] theorem affinePacket_sum {ι:Type*}(s:Finset ι)(f:ι→Packet)
    (A:Plane≃L[ℝ]Plane)(b:Plane):
    affinePacket A b (∑i ∈ s,f i)=∑i ∈ s,affinePacket A b (f i):=by
  simp [affinePacket]

def planePhase (b x:Plane):ℂ:=Complex.exp ((↑(2*Real.pi*inner ℝ b x):ℂ)*Complex.I)

@[simp] theorem planePhase_norm (b x:Plane):‖planePhase b x‖=1:=by
  simp [planePhase,Complex.norm_exp]

theorem planePhase_add (a b x:Plane):
    planePhase (a+b) x=planePhase a x*planePhase b x:=by
  unfold planePhase
  rw [inner_add_left]
  push_cast
  rw [←Complex.exp_add]
  congr 1
  ring

theorem planePhase_dual (A:Plane≃L[ℝ]Plane)(x y:Plane):
    planePhase (A x) (dualInverse A y)=planePhase x y:=by unfold planePhase; rw [dualInverse_inner]

theorem affinePacket_apply (A:Plane≃L[ℝ]Plane)(b:Plane)(f:Packet)(x:Plane):
    affinePacket A b f x =
      (planeFactor A:ℝ) • (planePhase (-b) (dualInverse A x)*f (dualInverse A x)):=by
  rw [affinePacket,←SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,smul_eq_mul]
  change (∫y,planePhase y x*(𝓕 f:Packet) (A y+b))=_
  have eq(y:Plane):planePhase y x=
      planePhase (-b) (dualInverse A x)*planePhase (A y+b) (dualInverse A x):=by
    rw [←planePhase_add,show -b+(A y+b)=A y by abel,planePhase_dual]
  simp_rw [eq]
  simp only [mul_assoc]
  rw [integral_const_mul,plane_integral_affine A b (fun y=>planePhase y (dualInverse A x)*(𝓕 f:Packet) y)]
  have hf:(∫y,planePhase y (dualInverse A x)*(𝓕 f:Packet) y)=f (dualInverse A x):=by
    calc
      _ = (𝓕⁻ ((𝓕 f:Packet):Plane→ℂ)) (dualInverse A x):=by rw [Real.fourierInv_eq']; rfl
      _ = _:=by rw [SchwartzMap.fourierInv_coe,FourierTransform.fourierInv_fourier_eq]
  rw [hf]
  simp [Complex.real_smul]
  ring

/-- The exact common positive factor on the sixth-power energies. -/
def affineEnergyFactor (A:Plane≃L[ℝ]Plane):ℝ:=
  (planeFactor A:ℝ)^6*(planeFactor (dualInverse A):ℝ)

theorem affineEnergyFactor_pos (A:Plane≃L[ℝ]Plane):0 <affineEnergyFactor A:=by
  unfold affineEnergyFactor
  have h₁:0 <(planeFactor A:ℝ):=by exact_mod_cast planeFactor_pos A
  have h₂:0 <(planeFactor (dualInverse A):ℝ):=by exact_mod_cast planeFactor_pos (dualInverse A)
  positivity

theorem affinePacket_energy6 (A:Plane≃L[ℝ]Plane)(b:Plane)(f:Packet):
    energy6 (affinePacket A b f)=affineEnergyFactor A*energy6 f:=by
  unfold energy6 affineEnergyFactor
  simp only [affinePacket_apply,norm_smul,norm_mul,planePhase_norm,one_mul,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (planeFactor A:ℝ) by positivity),mul_pow]
  rw [integral_const_mul,plane_integral_comp (dualInverse A) (fun y=>‖f y‖^6)]
  simp [smul_eq_mul]
  ring

end
end R532.Decoupling
