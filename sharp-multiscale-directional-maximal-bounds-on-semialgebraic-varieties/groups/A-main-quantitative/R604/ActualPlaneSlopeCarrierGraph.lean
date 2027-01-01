module
public import R604.ActualPlaneSlopeFormula
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualPlaneSlopeCarrier {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):Set (PlaneMatrix n):=
  {P | ∃z∈actualSlopeCube k,IsPlaneProjection d P∧ActualPlaneGraphChart P e (actualSlopeMatrix e s z)}

theorem actualPlaneSlopeCarrier_member {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i) {z:Ambient k}(hz:z∈actualSlopeCube k):
    ∃P∈actualPlaneSlopeCarrier e s,IsPlaneProjection d P∧ActualPlaneGraphChart P e (actualSlopeMatrix e s z):=by
  obtain ⟨P,hP,hJ⟩:=actual_graph_projection_exists e (actualSlopeMatrix e s z)
    (actualSlopeMatrix_pivot e s hs z) (actualSlopeMatrix_bound e s hz)
  exact ⟨P,⟨z,hz,hP,hJ⟩,hP,hJ⟩

theorem actualPlaneSlopeCarrier_nonempty {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):(actualPlaneSlopeCarrier e s).Nonempty:=by
  obtain ⟨z,hz⟩:=actualSlopeCube_nonempty k
  obtain ⟨P,hP,_,_⟩:=actualPlaneSlopeCarrier_member e s hs hz
  exact ⟨P,hP⟩

theorem actual_concat_decomp {a b:ℕ}(t:Ambient (a+b)):
    ∃x:Ambient a,∃z:Ambient b,t=concatAmbient x z:=by
  obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=a) (k:=b) t
  exact ⟨x,WithLp.toLp 2 u,rfl⟩

theorem actual_concat_prefix {a b:ℕ}(x:Ambient a)(z:Ambient b):
    wallPrefix (concatAmbient x z)=x:=by
  ext i;simp [wallPrefix,concatAmbient]

theorem actual_concat_suffix {a b:ℕ}(x:Ambient a)(z:Ambient b):
    coordinateProjection (Fin.natAddEmb a (m:=b)) (concatAmbient x z)=z:=by
  ext i
  change concatAmbient x z (Fin.natAdd a i)=z i
  simp [concatAmbient]

theorem actualPlaneSlopeGraph_prefix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    wallPrefix '' (actualPlaneSlopeFormula e s).denotation=flattenPlane '' actualPlaneSlopeCarrier e s:=by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨y,z,rfl⟩:=actual_concat_decomp (a:=n*n) (b:=k) t
    obtain ⟨hz,hP,hJ⟩:=(actualPlaneSlopeFormula_exact e s y z).mp ht
    exact ⟨unflattenPlane y,⟨z,hz,hP,hJ⟩,by rw [flattenPlane_unflatten,actual_concat_prefix]⟩
  · rintro ⟨P,⟨z,hz,hP,hJ⟩,rfl⟩
    refine ⟨concatAmbient (flattenPlane P) z,?_,actual_concat_prefix _ _⟩
    apply (actualPlaneSlopeFormula_exact e s _ _).mpr
    rw [unflattenPlane_flatten]
    exact ⟨hz,hP,hJ⟩

theorem actualPlaneSlopeGraph_suffix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):
    coordinateProjection (Fin.natAddEmb (n*n) (m:=k)) '' (actualPlaneSlopeFormula e s).denotation=actualSlopeCube k:=by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,y,rfl⟩:=actual_concat_decomp (a:=n*n) (b:=k) t
    rw [actual_concat_suffix]
    exact ((actualPlaneSlopeFormula_exact e s x y).mp ht).1
  · intro hz
    obtain ⟨P,_,hP,hJ⟩:=actualPlaneSlopeCarrier_member e s hs hz
    refine ⟨concatAmbient (flattenPlane P) z,?_,actual_concat_suffix _ _⟩
    apply (actualPlaneSlopeFormula_exact e s _ _).mpr
    rw [unflattenPlane_flatten]
    exact ⟨hz,hP,hJ⟩

theorem actualPlaneSlopeGraph_finite {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):
    ∀x:Ambient (n*n),Set.Finite {t∈(actualPlaneSlopeFormula e s).denotation|wallPrefix t=x}:=by
  intro x
  apply Set.Subsingleton.finite
  intro t ht u hu
  obtain ⟨y,z,rfl⟩:=actual_concat_decomp (a:=n*n) (b:=k) t
  obtain ⟨y',z',rfl⟩:=actual_concat_decomp (a:=n*n) (b:=k) u
  have hy:y=x:=(actual_concat_prefix y z).symm.trans ht.2
  have hy':y'=x:=(actual_concat_prefix y' z').symm.trans hu.2
  subst y;subst y'
  obtain ⟨_,hP,hJ⟩:=(actualPlaneSlopeFormula_exact e s x z).mp ht.1
  obtain ⟨_,_,hJ'⟩:=(actualPlaneSlopeFormula_exact e s x z').mp hu.1
  have hZ:=actualSlopeMatrix_injective e s hs (actualGraphLinear_unique hP hJ hJ')
  rw [hZ]

end
end R604
