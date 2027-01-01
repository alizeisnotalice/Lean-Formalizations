module
public import R604.ActualAffineInverseGraph

@[expose] public section
namespace R604
open Set Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem cadUniqueInverseDomain_interval {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)
    (y:Ambient n)(hy:y∈V)(a c b:ℝ)(hSub:Ioo a c⊆S y)(hInj:InjOn (g y) (Ioo a c)):
    cadUniqueInverseDomain V S g (cadTuplePoint y ![a,c,b])=(g y) '' Ioo a c:=by
  ext z
  let P:=cadTuplePoint y ![a,c,b]
  change z∈cadUniqueInverseDomain V S g P↔_
  have hY:cadInverseBase P=y:=cadInverseBase_exact _ _
  have hA:cadInverseParam P 0=a:=cadInverseParam_exact _ _ _
  have hC:cadInverseParam P 1=c:=cadInverseParam_exact _ _ _
  change (cadInverseBase P∈V∧∃!t:ℝ,t∈S (cadInverseBase P)∧t∈Ioo (cadInverseParam P 0) (cadInverseParam P 1)∧g (cadInverseBase P) t=z)↔_
  rw [hY,hA,hC]
  constructor
  · rintro ⟨_,t,ht,_⟩
    exact ⟨t,ht.2.1,ht.2.2⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨hy,t,⟨hSub ht,ht,rfl⟩,?_⟩
    intro u hu
    exact hInj hu.2.1 ht hu.2.2

theorem cadUniqueInverse_interval_eq {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)
    (y:Ambient n)(hy:y∈V)(a c b:ℝ)(hSub:Ioo a c⊆S y)(hInj:InjOn (g y) (Ioo a c))
    (z:ℝ)(hz:z∈(g y) '' Ioo a c):
    cadUniqueInverse V S g (cadTuplePoint y ![a,c,b]) z=scalarIntervalInverse (g y) a c z:=by
  let P:=cadTuplePoint y ![a,c,b]
  have hZ:z∈cadUniqueInverseDomain V S g P:=by rw [cadUniqueInverseDomain_interval V S g y hy a c b hSub hInj];exact hz
  have H:=scalarIntervalInverse_spec hz
  apply cadUniqueInverse_eq V S g P z _ hZ
  rw [cadInverseBase_exact,cadInverseParam_exact,cadInverseParam_exact]
  exact ⟨hSub H.1,H.1,H.2⟩

theorem actual_affine_inverse_interval_derivative {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ)
    (y:Ambient n)(hy:y∈V)(a c b σ:ℝ)(hSub:Ioo a c⊆S y)
    (hg:∀t∈Ioo a c,HasDerivAt (g y) (deriv (g y) t) t)(hd:∀t∈Ioo a c,deriv (g y) t≠0)
    (hMono:StrictMonoOn (g y) (Ioo a c)∨StrictAntiOn (g y) (Ioo a c))(z:ℝ)(hz:z∈(g y) '' Ioo a c):
    HasDerivAt (cadAffineInverseFunction V S g σ (cadTuplePoint y ![a,c,b]))
      (σ*(deriv (g y) (scalarIntervalInverse (g y) a c z))⁻¹) z:=by
  have hInj:=hMono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hC:ContinuousOn (g y) (Ioo a c):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  have hOpen: IsOpen ((g y) '' Ioo a c):=(actual_scalar_inverse_geometry hC hMono).1
  have H:=actual_scalar_inverse_derivative hg hd hMono z hz
  have hD:HasDerivAt (fun z=>σ*scalarIntervalInverse (g y) a c z+b) (σ*(deriv (g y) (scalarIntervalInverse (g y) a c z))⁻¹) z:=(H.const_mul σ).add_const b
  have hE:(fun z=>σ*scalarIntervalInverse (g y) a c z+b)=ᶠ[𝓝 z]cadAffineInverseFunction V S g σ (cadTuplePoint y ![a,c,b]):=by
    filter_upwards [hOpen.mem_nhds hz] with w hw
    unfold cadAffineInverseFunction
    rw [cadUniqueInverse_interval_eq V S g y hy a c b hSub hInj w hw,cadInverseParam_exact]
    rfl
  exact hD.congr_of_eventuallyEq hE.symm

end
end R604
