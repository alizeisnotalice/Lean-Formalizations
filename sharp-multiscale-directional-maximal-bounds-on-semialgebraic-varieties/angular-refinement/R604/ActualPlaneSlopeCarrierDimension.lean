module
public import R604.ActualPlaneSlopeCarrierGraph
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def actualPlaneSlopeReverseFormula {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):SAExpr (k+n*n):=
  (actualPlaneSlopeFormula e s).subst (swapBlockSubst (n*n) k)

theorem actualPlaneSlopeReverseGraph_prefix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    wallPrefix '' (actualPlaneSlopeReverseFormula e s).denotation⊆actualSlopeCube k:=by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨z,x,rfl⟩:=actual_concat_decomp (a:=k) (b:=n*n) t
  rw [actual_concat_prefix]
  exact ((actualPlaneSlopeReverseFormula_exact e s x z).mp ht).1

theorem actualPlaneSlopeReverseGraph_suffix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    coordinateProjection (Fin.natAddEmb k (m:=n*n)) '' (actualPlaneSlopeReverseFormula e s).denotation=
      flattenPlane '' actualPlaneSlopeCarrier e s:=by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨z,y,rfl⟩:=actual_concat_decomp (a:=k) (b:=n*n) t
    rw [actual_concat_suffix]
    obtain ⟨hz,hP,hJ⟩:=(actualPlaneSlopeReverseFormula_exact e s y z).mp ht
    exact ⟨unflattenPlane y,⟨z,hz,hP,hJ⟩,flattenPlane_unflatten _⟩
  · rintro ⟨P,⟨z,hz,hP,hJ⟩,rfl⟩
    refine ⟨concatAmbient z (flattenPlane P),?_,actual_concat_suffix _ _⟩
    apply (actualPlaneSlopeReverseFormula_exact e s _ _).mpr
    rw [unflattenPlane_flatten]
    exact ⟨hz,hP,hJ⟩

theorem actualPlaneSlopeReverseGraph_finite {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    ∀z:Ambient k,Set.Finite {t∈(actualPlaneSlopeReverseFormula e s).denotation|wallPrefix t=z}:=by
  intro z
  apply Set.Subsingleton.finite
  intro t ht u hu
  obtain ⟨y,x,rfl⟩:=actual_concat_decomp (a:=k) (b:=n*n) t
  obtain ⟨y',x',rfl⟩:=actual_concat_decomp (a:=k) (b:=n*n) u
  have hy:y=z:=(actual_concat_prefix y x).symm.trans ht.2
  have hy':y'=z:=(actual_concat_prefix y' x').symm.trans hu.2
  subst y;subst y'
  obtain ⟨_,hP,hJ⟩:=(actualPlaneSlopeReverseFormula_exact e s x z).mp ht.1
  obtain ⟨_,hP',hJ'⟩:=(actualPlaneSlopeReverseFormula_exact e s x' z).mp hu.1
  have hPq:=actual_graph_projection_unique hP hP' hJ hJ'
  have hX:x=x':=by
    have H:=congrArg flattenPlane hPq
    simpa only [flattenPlane_unflatten] using H
  rw [hX]

theorem actualPlaneSlopeCarrier_dimension {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):
    realDimensionEq (flattenPlane '' actualPlaneSlopeCarrier e s) k:=by
  let Z:=flattenPlane '' actualPlaneSlopeCarrier e s
  let A:=actualPlaneSlopeReverseFormula e s
  let B:=actualPlaneSlopeFormula e s
  have hDim:realDimensionLE Z k:=by
    unfold Z
    rw [←actualPlaneSlopeReverseGraph_suffix e s]
    exact actual_sa_finite_fiber_suffix_dimension
      (D:=max A.size A.degree) ⟨A,le_max_left _ _,le_max_right _ _,rfl⟩
      (actualPlaneSlopeReverseGraph_finite e s) (actualPlaneSlopeReverseGraph_prefix e s)
      (realDimensionLE_ambient _ _)
  refine ⟨?_,hDim⟩
  by_cases hk:k=0
  · subst k
    obtain ⟨P,hP⟩:=actualPlaneSlopeCarrier_nonempty e s hs
    let f:Fin 0↪Fin (n*n):=Fin.castLEEmb (Nat.zero_le _)
    refine ⟨f,?_⟩
    have H:coordinateProjection f '' (flattenPlane '' actualPlaneSlopeCarrier e s)=Set.univ:=by
      apply eq_univ_iff_forall.mpr
      intro y
      refine ⟨flattenPlane P,⟨P,hP,rfl⟩,?_⟩
      ext i;exact Fin.elim0 i
    rw [H,interior_univ];exact Set.univ_nonempty
  · by_contra hI
    have hSmall:realDimensionLE Z (k-1):=by
      intro j hj hJ
      exact hI (actual_coordinate_interior_descend (by omega:k≤j) hJ)
    have hBase:wallPrefix '' B.denotation⊆Z:=(actualPlaneSlopeGraph_prefix e s).le
    have hProj:dimH B.denotation≤((k-1:ℕ):ℝ≥0∞):=
      actual_sa_finite_fiber_base_dimH
        (D:=max B.size B.degree) ⟨B,le_max_left _ _,le_max_right _ _,rfl⟩
        (actualPlaneSlopeGraph_finite e s hs) hBase hSmall
    have H:=((cadFreeCoordinateCLM (Fin.natAddEmb (n*n) (m:=k))).lipschitz.dimH_image_le B.denotation).trans hProj
    change dimH (coordinateProjection _ '' B.denotation)≤_ at H
    rw [actualPlaneSlopeGraph_suffix e s hs] at H
    have hInt:(interior (actualSlopeCube k)).Nonempty:=by rw [(actualSlopeCube_open k).interior_eq];exact actualSlopeCube_nonempty k
    rw [Real.dimH_of_nonempty_interior hInt,ambient_finrank] at H
    exact (show ¬k≤k-1 by omega) (by exact_mod_cast H)

theorem actualPlaneSlopeCarrier_semialgebraic {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    ∃D:ℕ,SemialgebraicComplexity D (flattenPlane '' actualPlaneSlopeCarrier e s):=by
  let A:=actualPlaneSlopeFormula e s
  let B:=max A.size A.degree
  obtain ⟨Q,hQS,hQD,hQ⟩:=actual_cad_quantitative_block_existential A (le_max_left _ _) (le_max_right _ _)
  refine ⟨_,Q,hQS,hQD,?_⟩
  rw [←actualPlaneSlopeGraph_prefix e s]
  ext x
  change Q.holds x↔_
  rw [hQ]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨concatAmbient x z,hz,actual_concat_prefix _ _⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨y,z,rfl⟩:=actual_concat_decomp (a:=n*n) (b:=k) t
    rw [actual_concat_prefix]
    exact ⟨z,ht⟩

theorem actual_plane_slope_carrier {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):
    ∃D:ℕ,PlaneCarrier d k D (actualPlaneSlopeCarrier e s):=by
  obtain ⟨D,hD⟩:=actualPlaneSlopeCarrier_semialgebraic e s
  exact ⟨D,fun P hP=>hP.choose_spec.2.1,hD,actualPlaneSlopeCarrier_dimension e s hs⟩
end
end R604
