module
public import R587.ActualMatrixTrace
public import R587.ActualAmplifiedNorm
public import R587.ActualGroupComplexTrace
@[expose] public section
noncomputable section
namespace R587
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {Γ:Type*}[Group Γ][DecidableEq Γ]{k:ℕ}

def ampEntries (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):Matrix (Fin k) (Fin k) (GroupOp Γ):=
  fun i j=>(X i j:GroupOp Γ)

theorem ampEntries_mul (X Y:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    ampEntries (X*Y)=ampEntries X*ampEntries Y:=by
  apply Matrix.ext
  intro i j
  simp only [ampEntries,CStarMatrix.mul_apply,Matrix.mul_apply]
  exact map_sum ((groupVN Γ).toStarSubalgebra.subtype) _ _

def ampTraceHom : CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)→⋆ₐ[ℂ]AmpOp Γ k where
  toFun X:=ampBlock (ampEntries X)
  map_one':=by
    rw [show ampEntries (1:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))=1 by
      ext i j;by_cases h:i=j <;> simp [ampEntries,CStarMatrix.one_apply,Matrix.one_apply,h]]
    exact ampBlock_one
  map_zero':=by
    apply ContinuousLinearMap.ext;intro x;apply PiLp.ext;intro i
    rw [ampBlock_apply]
    simp [ampEntries]
  map_add':=by
    intro X Y
    apply ContinuousLinearMap.ext;intro x;apply PiLp.ext;intro i
    simp only [ampBlock_apply,ampEntries,CStarMatrix.add_apply]
    change (∑ j:Fin k,((X i j:GroupOp Γ)+(Y i j:GroupOp Γ)) (x j))=_
    change (∑ j:Fin k,((X i j:GroupOp Γ)+(Y i j:GroupOp Γ)) (x j))=ampBlock (ampEntries X) x i+ampBlock (ampEntries Y) x i
    rw [ampBlock_apply,ampBlock_apply]
    simp only [_root_.add_apply,Finset.sum_add_distrib,ampEntries]
  map_mul':=by intro X Y;rw [ampEntries_mul,ampBlock_mul]
  commutes':=by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext;intro x;apply PiLp.ext;intro i
    rw [ampBlock_apply]
    simp only [ampEntries,CStarMatrix.smul_apply,CStarMatrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro b hb hbi;simp [Ne.symm hbi]
    · simp
  map_star':=by
    intro X
    rw [←ampBlock_star]
    rfl

theorem ampTraceHom_injective : Function.Injective (ampTraceHom (Γ:=Γ) (k:=k)):=by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have H:=congrArg (fun Z:AmpOp Γ k=>Z (ampInj j x) i) h
  exact (ampBlock_inj (ampEntries X) j i x).symm.trans (H.trans (ampBlock_inj (ampEntries Y) j i x))

theorem ampTraceHom_norm (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    ‖ampTraceHom X‖=‖X‖:=NonUnitalStarAlgHom.norm_map _ (ampTraceHom_injective (Γ:=Γ) (k:=k)) X

theorem ampTraceHom_continuous : Continuous (ampTraceHom (Γ:=Γ) (k:=k)):=
  (NonUnitalStarAlgHom.isometry _ (ampTraceHom_injective (Γ:=Γ) (k:=k))).continuous

theorem ampTraceHom_trace (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    ampVectorTrace (ampTraceHom X)=matrixComplexTrace groupVNComplexTrace k X:=by
  change ampVectorTrace (ampBlock (ampEntries X))=_
  rw [ampVectorTrace_block,matrixComplexTrace_apply]
  rfl

theorem ampTraceHom_Lp (hk:0<k)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)){p:ℝ}(hp:0<p):
    ampTracialLp p (ampEntries X)=freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=by
  letI : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)) IsSelfAdjoint :=
    (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))).toContinuousFunctionalCalculus
  unfold ampTracialLp freeTracialNorm freeMoment
  have h:(ampTraceHom (Γ:=Γ) (k:=k)) (cfc (fun t:ℝ=>t^(p/2)) (star X*X))=
      cfc (fun t:ℝ=>t^(p/2)) (star (ampTraceHom X)*ampTraceHom X):=by
    have H:=(ampTraceHom (Γ:=Γ) (k:=k)).map_cfc (fun t:ℝ=>t^(p/2)) (star X*X)
      (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn ampTraceHom_continuous (IsSelfAdjoint.star_mul_self X)
      (by rw [map_mul,map_star];exact IsSelfAdjoint.star_mul_self _)
    rw [map_mul,map_star] at H
    exact H
  change (ampVectorTrace (cfc (fun t:ℝ=>t^(p/2)) (star (ampTraceHom X)*ampTraceHom X))).re^(1/p)=_
  rw [←h,ampTraceHom_trace]
  rfl

end R587
