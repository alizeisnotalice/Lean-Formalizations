module
public import R552.ActualCircleGeometry
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def weightedCircleFunctional (φ : CirclePoint→CirclePoint) (hφ : Continuous φ)
    (g : CirclePoint→ℝ) (hg : Continuous g) : C(CirclePoint,ℂ)→L[ℂ]ℂ := by
  let H (f : C(CirclePoint,ℂ)) (x : CirclePoint) := (g x:ℂ)*f (φ x)
  have hH (f : C(CirclePoint,ℂ)) : Integrable (H f) circleProbability :=
    ((Complex.continuous_ofReal.comp hg).mul (f.continuous.comp hφ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(CirclePoint,ℂ)→ₗ[ℂ]ℂ :=
    { toFun := fun f => ∫ x,H f x ∂circleProbability
      map_add' := by
        intro f k
        simp_rw [H,ContinuousMap.add_apply,mul_add]
        exact integral_add (hH f) (hH k)
      map_smul' := by
        intro c f
        simp only [H,ContinuousMap.smul_apply,smul_eq_mul]
        simp_rw [show ∀ x, (g x:ℂ)*(c*f (φ x))=c*((g x:ℂ)*f (φ x)) from fun _ => by ring]
        rw [integral_const_mul]
        rfl }
  refine L.mkContinuous (∫ x,‖g x‖ ∂circleProbability) ?_
  intro f
  change ‖∫ x,H f x ∂circleProbability‖≤_
  apply (norm_integral_le_integral_norm _).trans
  calc
    _≤∫ x,‖g x‖*‖f‖ ∂circleProbability := by
      apply integral_mono (hH f).norm ((hg.norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      intro x
      change ‖(g x:ℂ)*f (φ x)‖≤‖g x‖*‖f‖
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    _=_ := integral_mul_const _ _

@[simp] theorem weightedCircleFunctional_apply (φ : CirclePoint→CirclePoint) (hφ : Continuous φ)
    (g : CirclePoint→ℝ) (hg : Continuous g) (f : C(CirclePoint,ℂ)) :
    weightedCircleFunctional φ hφ g hg f=∫ x,(g x:ℂ)*f (φ x) ∂circleProbability := rfl

theorem circleFunctional_eq_of_fourier (L₁ L₂ : C(CirclePoint,ℂ)→L[ℂ]ℂ)
    (h : ∀ k : ℤ,L₁ (AddCircle.fourier k)=L₂ (AddCircle.fourier k)) : L₁=L₂ := by
  let D := L₁-L₂
  have hspan : Submodule.span ℂ (range (AddCircle.fourier (T:=2*Real.pi)))≤D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change D (AddCircle.fourier k)=0
    simp [D,h k]
  have hcl : (Submodule.span ℂ (range (AddCircle.fourier (T:=2*Real.pi)))).topologicalClosure≤D.ker :=
    Submodule.topologicalClosure_minimal _ hspan D.isClosed_ker
  rw [AddCircle.span_fourier_closure_eq_top,top_le_iff] at hcl
  have hn : D=0 := by
    ext f
    have hf : f∈D.ker := by rw [hcl]; trivial
    exact hf
  exact sub_eq_zero.mp hn

end R552
