module
public import R587.ActualCornerWordPhase
public import R587.ActualCornerToeplitzNorms
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {n k:ℕ}

/-- Fourier coefficient at t=0 of the actual bounded corner product,
taken in the ambient group algebra, without normalizing by the trace of Q. -/
def paperAmbientCoeff (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ)(g:PaperGroup n k):ℂ:=
  groupVNCoeffCLM g (paperWaveProduct (n:=n) D δ α β 0:PaperVN n k)

theorem paperCenteredTime_actual_coeff (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(c:ℕ)(g:PaperGroup n k)(t:ℝ):
    groupVNCoeffCLM g (paperWaveCenteredTime (n:=n) D δ α β c (Circle.exp t):PaperVN n k)=
      paperAmbientCoeff D δ α β g*toeplitzPhase ((((paperWordDegree g:ℤ)-(c:ℤ):ℤ):ℝ)*t):=by
  rw [paperWaveCenteredTime_angle D hδ hδ1]
  change groupVNCoeffCLM g (toeplitzPhase (-(c:ℝ)*t)•(paperWaveProduct (n:=n) D δ α β t:PaperVN n k))=_
  rw [map_smul,paperWaveProduct_coeff_actual_phase D hδ hδ1 α β t g]
  unfold paperAmbientCoeff
  rw [smul_eq_mul]
  have H:toeplitzPhase (-(c:ℝ)*t)*toeplitzPhase ((paperWordDegree g:ℝ)*t)=
      toeplitzPhase ((((paperWordDegree g:ℤ)-(c:ℤ):ℤ):ℝ)*t):=by
    rw [←toeplitzPhase_add]
    congr 1
    push_cast
    ring
  rw [←H]
  ring

/-- The actual physical Toeplitz matrix coefficients of the paper's
centered corner product, not coefficient assumptions about abstract matrices. -/
theorem physicalCornerToeplitz_coeff (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(c:ℕ)(S:Set ℝ)(hS:IsCompact S)(hs:S⊆Ico 0 (2*Real.pi))
    (i j:Fin k)(g:PaperGroup n k):
    groupVNCoeffCLM g ((physicalToeplitzMatrix S (paperWaveCenteredTime (n:=n) D δ α β c) i j:CornerType (paperProjection n D)):PaperVN n k)=
      paperAmbientCoeff D δ α β g*toeplitzScalarCoeff S ((i:ℤ)-(j:ℤ)-((paperWordDegree g:ℤ)-(c:ℤ))) :=by
  let f:=paperWaveCenteredTime (n:=n) D δ α β c
  let L:CornerType (paperProjection n D)→L[ℂ]ℂ:=
    (groupVNCoeffCLM g).comp (actualCornerValCLM (paperProjection n D))
  change L (physicalToeplitzMatrix S f i j)=_
  rw [physicalToeplitzMatrix_entry S hS hs]
  have hCont:Continuous (fun t:ℝ=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•f (Circle.exp t)):=
    (by unfold toeplitzPhase;fun_prop :Continuous (fun t:ℝ=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t))).smul (f.continuous.comp Circle.exp.continuous)
  have hI:=hCont.continuousOn.integrableOn_compact (μ:=volume) hS
  have hSmul:∀(b:ℝ)(X:CornerType (paperProjection n D)),L (b•X)=b•L X:=
    fun b X=>L.toLinearMap.map_smul_of_tower b X
  rw [hSmul,←L.integral_comp_comm hI]
  have hL:∀t:ℝ,L (f (Circle.exp t))=paperAmbientCoeff D δ α β g*
        toeplitzPhase ((((paperWordDegree g:ℤ)-(c:ℤ):ℤ):ℝ)*t):=by
    intro t
    change groupVNCoeffCLM g (paperWaveCenteredTime (n:=n) D δ α β c (Circle.exp t):PaperVN n k)=_
    exact paperCenteredTime_actual_coeff D hδ hδ1 α β c g t
  simp_rw [map_smul,hL]
  have H:∀t:ℝ,toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t) •
      (paperAmbientCoeff D δ α β g*toeplitzPhase ((((paperWordDegree g:ℤ)-(c:ℤ):ℤ):ℝ)*t))=
       paperAmbientCoeff D δ α β g*toeplitzPhase (-(((i:ℤ)-(j:ℤ)-((paperWordDegree g:ℤ)-(c:ℤ)):ℤ):ℝ)*t):=by
    intro t
    rw [smul_eq_mul,mul_left_comm,←toeplitzPhase_add]
    congr 1
    congr 1
    push_cast
    ring
  simp_rw [H]
  rw [integral_const_mul,toeplitzScalarCoeff]
  rw [Complex.real_smul,Complex.ofReal_inv]
  push_cast
  ring

end PaperGenerator
end R587
