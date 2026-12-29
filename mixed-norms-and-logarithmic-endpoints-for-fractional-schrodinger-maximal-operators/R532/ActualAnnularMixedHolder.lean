module
public import R532.ActualAnnularMixedFrequencySum
public import R532.ActualAnnularCubicAggregation

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

theorem mixed_mass_holder {ι:Type*}(P:Finset ι)(m v:ι→ℝ)(p A M V:ℝ)
    (hp:1<p)(hA:1-1/p≤A)(hm:∀i∈P,0≤m i)(hv:∀i∈P,0≤v i)
    (hM:∑i∈P,m i≤M)(hV:∑i∈P,v i≤V):
    ∑i∈P,(m i)^A*(v i)^(1/p)≤M^A*V^(1/p):=by
  let q:=p/(p-1)
  have hq:0<q:=div_pos (by linarith) (by linarith)
  have hqp:1<q:=by dsimp[q];apply (lt_div_iff₀ (by linarith:0<p-1)).mpr;linarith
  have hpc:0<p:=by linarith
  have hc:Real.HolderConjugate q p:=by
    rw[Real.holderConjugate_iff]
    refine ⟨hqp,?_⟩
    dsimp[q]
    field_simp
    ring
  have hM0:0≤M:=(Finset.sum_nonneg hm).trans hM
  have hV0:0≤V:=(Finset.sum_nonneg hv).trans hV
  have H:=Real.inner_le_Lp_mul_Lq_of_nonneg P (f:=fun i=>(m i)^A) (g:=fun i=>(v i)^(1/p))
    hc (fun i hi=>Real.rpow_nonneg (hm i hi) _) (fun i hi=>Real.rpow_nonneg (hv i hi) _)
  have he₁:(∑i∈P,((m i)^A)^q)=∑i∈P,(m i)^(A*q):=
    Finset.sum_congr rfl (fun i hi=>(Real.rpow_mul (hm i hi) _ _).symm)
  have he₂:(∑i∈P,((v i)^(1/p))^p)=∑i∈P,v i:=by
    apply Finset.sum_congr rfl
    intro i hi
    rw[←Real.rpow_mul (hv i hi),show (1/p)*p=1 by field_simp,Real.rpow_one]
  rw[he₁,he₂] at H
  have hAq:1≤A*q:=by
    have he:(1-1/p)*q=1:=by dsimp[q];field_simp
    linarith[mul_le_mul_of_nonneg_right hA hq.le]
  have Hm:∑i∈P,(m i)^(A*q)≤M^(A*q):=
    (Real.sum_rpow_le_rpow_sum P hm hAq).trans
      (Real.rpow_le_rpow (Finset.sum_nonneg hm) hM (by linarith))
  have Hm':=(Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (hm i hi) _)) Hm
      (show 0≤1/q from div_nonneg zero_le_one hq.le))
  rw[←Real.rpow_mul hM0,show (A*q)*(1/q)=A by field_simp] at Hm'
  exact H.trans (mul_le_mul Hm' (Real.rpow_le_rpow (Finset.sum_nonneg hv) hV (by positivity))
    (Real.rpow_nonneg (Finset.sum_nonneg hv) _) (Real.rpow_nonneg hM0 _))

end
end R532
