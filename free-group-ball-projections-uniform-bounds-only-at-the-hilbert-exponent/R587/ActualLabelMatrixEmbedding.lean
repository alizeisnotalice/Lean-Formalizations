module
public import R587.ActualCornerTrace
public import R587.ActualMatrixTrace
public import R587.ActualTracialIdeal
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def labelCornerEmbed (Q:TracialProjection A):CornerType Q→⋆ₙₐ[ℂ]A where
  toFun:=Subtype.val
  map_zero':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
  map_smul' _ _:=rfl
  map_star' _:=rfl

def labelCornerMatrixEmbed (Q:TracialProjection A):
    CStarMatrix (Fin k) (Fin k) (CornerType Q)→⋆ₙₐ[ℂ]CStarMatrix (Fin k) (Fin k) A:=
  CStarMatrix.mapₙₐ (labelCornerEmbed Q)

theorem labelCornerMatrixEmbed_apply (Q:TracialProjection A)(X:CStarMatrix (Fin k) (Fin k) (CornerType Q))(i j:Fin k):
    labelCornerMatrixEmbed Q X i j=(X i j:A):=rfl

theorem labelCornerMatrixEmbed_norm (Q:TracialProjection A)(X:CStarMatrix (Fin k) (Fin k) (CornerType Q)):
    ‖labelCornerMatrixEmbed Q X‖=‖X‖:=
  (NonUnitalStarAlgHom.isometry _ (by
    intro Y Z h;apply CStarMatrix.ext;intro i j;apply Subtype.ext
    exact congrArg (fun W:CStarMatrix (Fin k) (Fin k) A=>W i j) h)).norm_map_of_map_zero (map_zero _) _

theorem labelCornerMatrixEmbed_trace (τ:ComplexTracialState A)(Q:TracialProjection A)
    (hQ:0<τ.realTrace Q.val)(hk:0<k)(X:CStarMatrix (Fin k) (Fin k) (CornerType Q)):
    (matrixTracialState τ hk).realTrace (labelCornerMatrixEmbed Q X)=
      τ.realTrace Q.val*(matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X:=by
  rw [←(matrixTracialState τ hk).re_eq,←(matrixTracialState (actualCornerTrace τ Q hQ) hk).re_eq]
  change (matrixComplexTrace τ k (labelCornerMatrixEmbed Q X)).re=
      τ.realTrace Q.val*(matrixComplexTrace (actualCornerTrace τ Q hQ) k X).re
  rw [matrixComplexTrace_re,matrixComplexTrace_re]
  simp only [labelCornerMatrixEmbed_apply]
  have H:∀i:Fin k,(actualCornerTrace τ Q hQ).realTrace (X i i)=(τ.realTrace Q.val)⁻¹*τ.realTrace (X i i:A):=by
    intro i
    rw [←(actualCornerTrace τ Q hQ).re_eq]
    change (actualCornerComplexTraceCLM τ Q (X i i)).re=_
    rw [actualCornerComplexTraceCLM_apply,Complex.smul_re,τ.re_eq,smul_eq_mul]
  simp_rw [H,←Finset.mul_sum]
  field_simp [hQ.ne']

theorem labelCornerMatrixEmbed_pnorm (τ:ComplexTracialState A)(Q:TracialProjection A)
    (hQ:0<τ.realTrace Q.val)(hk:0<k)(X:CStarMatrix (Fin k) (Fin k) (CornerType Q)){p:ℝ}(hp:0<p):
    freeTracialNorm (matrixTracialState τ hk).realTrace (labelCornerMatrixEmbed Q X) p=
      (τ.realTrace Q.val)^(1/p)*freeTracialNorm (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X p:=by
  letI : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) A) IsSelfAdjoint :=
    (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=CStarMatrix (Fin k) (Fin k) A)).toContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) (CornerType Q)) IsSelfAdjoint :=
    (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=CStarMatrix (Fin k) (Fin k) (CornerType Q))).toContinuousFunctionalCalculus
  let e:=labelCornerMatrixEmbed (k:=k) Q
  let f:=fun t:ℝ=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf₀:f 0=0:=Real.zero_rpow (by positivity: (p/2:ℝ)≠0)
  have he: e (cfc f (star X*X))=cfc f (star (e X)*e X):=by
    have H:=e.map_cfcₙ f (star X*X) hf.continuousOn hf₀ (by fun_prop)
      (IsSelfAdjoint.star_mul_self X) (by rw [map_mul,map_star];exact IsSelfAdjoint.star_mul_self _)
    rw [cfcₙ_eq_cfc (p:=IsSelfAdjoint) hf.continuousOn hf₀,cfcₙ_eq_cfc (p:=IsSelfAdjoint) hf.continuousOn hf₀,map_mul,map_star] at H
    exact H
  unfold freeTracialNorm freeMoment
  change ((matrixTracialState τ hk).realTrace (cfc f (star (e X)*e X)))^(1/p)=_
  rw [←he]
  change ((matrixTracialState τ hk).realTrace (labelCornerMatrixEmbed Q (cfc f (star X*X))))^(1/p)=_
  rw [labelCornerMatrixEmbed_trace τ Q hQ hk]
  exact Real.mul_rpow hQ.le (show 0≤freeMoment (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace (star X*X) (p/2) from freeMoment_nonneg _ (star_mul_self_nonneg X) (by positivity))

def labelSingleEntry (o:Fin k):A→⋆ₙₐ[ℂ]CStarMatrix (Fin k) (Fin k) A where
  toFun x:=ofMatrix (fun i j=>if i=o∧j=o then x else 0)
  map_zero':=by ext i j;change (if i=o∧j=o then (0:A) else 0)=0;simp
  map_add':=by
    intro x y;ext i j
    change (if i=o∧j=o then x+y else 0)=(if i=o∧j=o then x else 0)+(if i=o∧j=o then y else 0)
    split_ifs <;> simp
  map_smul':=by
    intro c x;ext i j
    change (if i=o∧j=o then c•x else 0)=c•(if i=o∧j=o then x else 0)
    split_ifs <;> simp
  map_star':=by
    intro x;ext i j
    change (if i=o∧j=o then star x else 0)=star (if j=o∧i=o then x else 0)
    by_cases hi:i=o <;> by_cases hj:j=o <;> simp [hi,hj]
  map_mul':=by
    intro x y;ext i j
    rw [CStarMatrix.mul_apply]
    change (if i=o∧j=o then x*y else 0)=∑l:Fin k,(if i=o∧l=o then x else 0)*(if l=o∧j=o then y else 0)
    rw [Finset.sum_eq_single o]
    · by_cases h:i=o <;> by_cases h':j=o <;> simp [h,h']
    · intro l hl hne;simp [hne]
    · simp

theorem labelSingleEntry_apply (o:Fin k)(x:A)(i j:Fin k):
    labelSingleEntry o x i j=if i=o∧j=o then x else 0:=rfl

theorem labelSingleEntry_norm (o:Fin k)(x:A):‖labelSingleEntry o x‖=‖x‖:=by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _)
  have H:=CStarMatrix.norm_entry_le_norm (M:=labelSingleEntry o x) (i:=o) (j:=o)
  simpa [labelSingleEntry_apply] using H

theorem labelSingleEntry_trace (τ:ComplexTracialState A)(hk:0<k)(o:Fin k)(x:A):
    (matrixTracialState τ hk).realTrace (labelSingleEntry o x)=(k:ℝ)⁻¹*τ.realTrace x:=by
  rw [←(matrixTracialState τ hk).re_eq]
  change (matrixComplexTrace τ k (labelSingleEntry o x)).re=_
  rw [matrixComplexTrace_re]
  congr 1
  rw [Finset.sum_eq_single o]
  · simp [labelSingleEntry_apply]
  · intro i hi hio;simp [labelSingleEntry_apply,hio]
  · simp

theorem labelSingleEntry_pnorm (τ:ComplexTracialState A)(hk:0<k)(o:Fin k)(x:A){p:ℝ}(hp:0<p):
    freeTracialNorm (matrixTracialState τ hk).realTrace (labelSingleEntry o x) p=
      ((k:ℝ)⁻¹)^(1/p)*freeTracialNorm τ.realTrace x p:=by
  letI : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) A) IsSelfAdjoint :=
    (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=CStarMatrix (Fin k) (Fin k) A)).toContinuousFunctionalCalculus
  let e:=labelSingleEntry (A:=A) o
  let f:=fun t:ℝ=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf₀:f 0=0:=Real.zero_rpow (by positivity: (p/2:ℝ)≠0)
  have he:e (cfc f (star x*x))=cfc f (star (e x)*e x):=by
    have H:=e.map_cfcₙ f (star x*x) hf.continuousOn hf₀ (by fun_prop)
      (IsSelfAdjoint.star_mul_self x) (by rw [map_mul,map_star];exact IsSelfAdjoint.star_mul_self _)
    rw [cfcₙ_eq_cfc (p:=IsSelfAdjoint) hf.continuousOn hf₀,cfcₙ_eq_cfc (p:=IsSelfAdjoint) hf.continuousOn hf₀,map_mul,map_star] at H
    exact H
  unfold freeTracialNorm freeMoment
  change ((matrixTracialState τ hk).realTrace (cfc f (star (e x)*e x)))^(1/p)=_
  rw [←he]
  change ((matrixTracialState τ hk).realTrace (labelSingleEntry o (cfc f (star x*x))))^(1/p)=_
  rw [labelSingleEntry_trace τ hk]
  exact Real.mul_rpow (show 0≤(k:ℝ)⁻¹ by positivity) (show 0≤freeMoment τ.realTrace (star x*x) (p/2) from freeMoment_nonneg _ (star_mul_self_nonneg x) (by positivity))

end R587
