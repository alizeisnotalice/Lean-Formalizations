module
public import R587.ActualAmpScalarCompression
public import R587.ActualTracialSpectralInvariance
@[expose] public section
noncomputable section
namespace R587
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 400000
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {Γ:Type*}[Group Γ][DecidableEq Γ]{k:ℕ}

def ampScalarEmbed : CStarMatrix (Fin k) (Fin k) ℂ→⋆ₐ[ℂ]CStarMatrix (Fin k) (Fin k) (GroupVNType Γ) where
  toFun X:=ofMatrix (fun i j=>algebraMap ℂ (GroupVNType Γ) (X i j))
  map_one':=by
    apply CStarMatrix.ext;intro i j
    change algebraMap ℂ (GroupVNType Γ) ((1:CStarMatrix (Fin k) (Fin k) ℂ) i j)=_
    simp only [CStarMatrix.one_apply]
    split <;> simp
  map_zero':=by apply CStarMatrix.ext;intro i j;change algebraMap ℂ (GroupVNType Γ) 0=0;simp
  map_add':=by
    intro X Y;apply CStarMatrix.ext;intro i j
    change algebraMap ℂ (GroupVNType Γ) (X i j+Y i j)=_
    rw [map_add];rfl
  map_mul':=by
    intro X Y;apply CStarMatrix.ext;intro i j
    change algebraMap ℂ (GroupVNType Γ) ((X*Y) i j)=_
    rw [CStarMatrix.mul_apply,map_sum,CStarMatrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b hb;rw [map_mul];rfl
  commutes':=by
    intro z;apply CStarMatrix.ext;intro i j
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change algebraMap ℂ (GroupVNType Γ) (z* (1:CStarMatrix (Fin k) (Fin k) ℂ) i j)=_
    rw [map_mul,Algebra.algebraMap_eq_smul_one]
    simp only [CStarMatrix.smul_apply,CStarMatrix.one_apply]
    split <;> simp
  map_star':=by
    intro X;apply CStarMatrix.ext;intro i j
    simp only [CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply]
    change algebraMap ℂ (GroupVNType Γ) (star (X j i))=star (algebraMap ℂ (GroupVNType Γ) (X j i))
    simp [Algebra.algebraMap_eq_smul_one,star_smul]

theorem ampScalarEmbed_entry (X:CStarMatrix (Fin k) (Fin k) ℂ)(i j:Fin k):
    ampScalarEmbed (Γ:=Γ) X i j=X i j•(1:GroupVNType Γ):=by
  change algebraMap ℂ (GroupVNType Γ) (X i j)=_
  rw [Algebra.algebraMap_eq_smul_one]

theorem ampScalarEmbed_norm (X:CStarMatrix (Fin k) (Fin k) ℂ):
    ‖ampScalarEmbed (Γ:=Γ) X‖≤‖X‖:=
  NonUnitalStarAlgHom.norm_apply_le (ampScalarEmbed (Γ:=Γ) (k:=k)).toNonUnitalStarAlgHom X

def ampScalarExpectationLM : CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)→ₗ[ℂ]
    CStarMatrix (Fin k) (Fin k) (GroupVNType Γ) :=
  {toFun:=fun X=>ampScalarEmbed (ampScalarMatrix X)
   map_add':=by intro X Y;apply CStarMatrix.ext;intro i j;simp only [ampScalarEmbed_entry,CStarMatrix.add_apply];change groupVNComplexTrace.complexTrace (X i j+Y i j)•(1:GroupVNType Γ)=_;rw [map_add,add_smul];rfl
   map_smul':=by intro z X;apply CStarMatrix.ext;intro i j;simp only [ampScalarEmbed_entry,CStarMatrix.smul_apply];change groupVNComplexTrace.complexTrace (z•X i j)•(1:GroupVNType Γ)=_;rw [map_smul,smul_eq_mul,smul_smul];rfl}

theorem ampScalarExpectationLM_norm (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    ‖ampScalarExpectationLM X‖≤‖X‖:=
  (ampScalarEmbed_norm _).trans (ampScalarMatrix_norm X)

def ampBoundedCLM {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (L:CStarMatrix (Fin k) (Fin k) A→ₗ[ℂ]CStarMatrix (Fin k) (Fin k) A)
    (h:∀X,‖L X‖≤‖X‖):CStarMatrix (Fin k) (Fin k) A→L[ℂ]CStarMatrix (Fin k) (Fin k) A:=
  L.mkContinuous 1 (fun X=>by simpa only [one_mul] using h X)

def ampScalarExpectation : CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)→L[ℂ]
    CStarMatrix (Fin k) (Fin k) (GroupVNType Γ) :=
  ampBoundedCLM (ampScalarExpectationLM (Γ:=Γ) (k:=k)) (ampScalarExpectationLM_norm (Γ:=Γ) (k:=k))

theorem ampScalarExpectation_entry (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))(i j:Fin k):
    ampScalarExpectation X i j=groupVNComplexTrace.complexTrace (X i j)•(1:GroupVNType Γ):=
  ampScalarEmbed_entry (Γ:=Γ) (ampScalarMatrix X) i j

theorem ampScalarExpectation_norm (X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    ‖ampScalarExpectation X‖≤‖X‖:=ampScalarExpectationLM_norm X

theorem ampScalarExpectation_trace_adjoint (hk:0<k)(X Y:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    (matrixTracialState groupVNComplexTrace hk).complexTrace (ampScalarExpectation X*Y)=
      (matrixTracialState groupVNComplexTrace hk).complexTrace (X*ampScalarExpectation Y):=by
  change matrixComplexTrace groupVNComplexTrace k (ampScalarExpectation X*Y)=
    matrixComplexTrace groupVNComplexTrace k (X*ampScalarExpectation Y)
  simp only [matrixComplexTrace_apply,CStarMatrix.mul_apply,map_sum]
  congr 1
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  simp only [ampScalarExpectation_entry,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,map_smul,smul_eq_mul]
  exact mul_comm _ _

theorem ampScalarExpectation_Lp (hk:0<k)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)){p:ℝ}(hp:1<p):
    freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace (ampScalarExpectation X) p≤
      freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=
  actual_tracial_map_contraction
    (A:=CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))
    (B:=CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))
    (matrixTracialState (groupVNComplexTrace (Γ:=Γ)) hk)
    (matrixTracialState (groupVNComplexTrace (Γ:=Γ)) hk)
    (ampScalarExpectation (Γ:=Γ) (k:=k)) (ampScalarExpectation (Γ:=Γ) (k:=k))
    (ampScalarExpectation_norm (Γ:=Γ) (k:=k)) (ampScalarExpectation_norm (Γ:=Γ) (k:=k))
    (ampScalarExpectation_trace_adjoint (Γ:=Γ) hk) X hp

end R587
