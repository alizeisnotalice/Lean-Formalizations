module
public import R532.ActualOtherEdgeGroupEnergy
@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory
open scoped Classical BigOperators Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdge_group_matrix {a b r:ℝ}(ha:0<a)(hb:0<b)(hr:0<r)(hRel:(a/(a+b))*r=2):
    ∃C≥0,∀(J K:Finset ℤ)(l:ℤ→ℤ)(c:ℤ→ℝ)(z:ℤ→ℝ→ℝ)(u:ℤ→ℤ→ℝ→ℝ)
      {B₀ B₁:ℝ},0≤B₀→0≤B₁→(∀k∈K,0≤c k)→
      (∀k∈K,∀x,0≤z k x)→(∀k∈K,Measurable (z k))→(∀k∈K,Integrable (fun x=>(z k x)^2))→
      (∀k∈K,(∫x,(z k x)^2)≤B₁^2)→
      (∀j∈J,∀k∈K,∀x,0≤u j k x)→(∀j∈J,∀k∈K,Measurable (u j k))→
      (∀j∈J,∀k∈K,∀x,u j k x≤2^(((j-l k:ℤ):ℝ)*a)*B₀*c k)→
      (∀j∈J,∀k∈K,∀x,u j k x≤2^(-((j-l k:ℤ):ℝ)*b)*c k*z k x)→
      let A:=Real.sqrt (∑d∈K.image l,(∑k∈K.filter (fun k=>l k=d),c k)^2)
      (∫x,(Real.sqrt (∑j∈J,(∑k∈K,u j k x)^2))^r)≤
        C*B₀^(b/(a+b)*r)*B₁^2*A^r:=by
  obtain ⟨D,hD,hMatrix⟩:=otherEdge_matrix_diagonal ha hb
  refine ⟨D^r,Real.rpow_nonneg hD _,?_⟩
  intro J K l c z u B₀ B₁ hB₀ hB₁ hc hz hm hI hEn hu huM hU hV
  let L:=K.image l
  let W:=fun d:ℤ=>∑k∈K.filter (fun k=>l k=d),c k
  let A:=Real.sqrt (∑d∈L,(W d)^2)
  let X:=fun d:ℤ=>B₀*W d
  let Y:=fun d:ℤ=>fun x:ℝ=>∑k∈K.filter (fun k=>l k=d),c k*z k x
  let U:=fun j d x=>∑k∈K.filter (fun k=>l k=d),u j k x
  let V:=fun x=>∑d∈L,(Y d x)^2
  have hA:0≤A:=Real.sqrt_nonneg _
  have hW(d:ℤ):0≤W d:=Finset.sum_nonneg fun k hk=>hc k (Finset.mem_filter.mp hk).1
  have hY(d:ℤ)(x:ℝ):0≤Y d x:=Finset.sum_nonneg fun k hk=>mul_nonneg (hc k (Finset.mem_filter.mp hk).1) (hz k (Finset.mem_filter.mp hk).1 x)
  have hYW(d:ℤ):Integrable (fun x=>(Y d x)^2)∧(∫x,(Y d x)^2)≤B₁^2*(W d)^2:=
    otherEdge_group_energy _ c z (fun k hk=>hc k (Finset.mem_filter.mp hk).1)
      (fun k hk=>hm k (Finset.mem_filter.mp hk).1) (fun k hk=>hI k (Finset.mem_filter.mp hk).1)
      hB₁ (fun k hk=>hEn k (Finset.mem_filter.mp hk).1)
  have hVI:Integrable V:=integrable_finsetSum _ fun d _=>(hYW d).1
  have hVE:(∫x,V x)≤B₁^2*A^2:=by
    unfold V A
    rw[integral_finsetSum _ (fun d _=>(hYW d).1),Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),Finset.mul_sum]
    exact Finset.sum_le_sum fun d _=>(hYW d).2
  have hXeq:Real.sqrt (∑d∈L,(X d)^2)=B₀*A:=by
    unfold X A
    simp_rw[mul_pow]
    rw[←Finset.mul_sum,Real.sqrt_mul (sq_nonneg B₀),Real.sqrt_sq hB₀]
  have hGroup(j:ℤ)(x:ℝ):(∑d∈L,U j d x)=∑k∈K,u j k x:=by
    unfold U L
    rw[Finset.sum_fiberwise_of_maps_to (fun k hk=>Finset.mem_image_of_mem l hk)]
  have hPoint(x:ℝ):
      (Real.sqrt (∑j∈J,(∑k∈K,u j k x)^2))^r≤
        D^r*(B₀*A)^(b/(a+b)*r)*V x:=by
    have H:=hMatrix J L (fun j d=>U j d x) X (fun d=>Y d x)
      (fun d _=>mul_nonneg hB₀ (hW d)) (fun d _=>hY d x)
      (fun j hj d hd=>Finset.sum_nonneg fun k hk=>hu j hj k (Finset.mem_filter.mp hk).1 x) ?_ ?_
    · simp_rw[hGroup] at H
      rw[hXeq] at H
      have hV:0≤V x:=Finset.sum_nonneg fun _ _=>sq_nonneg _
      have HP:=Real.rpow_le_rpow (Real.sqrt_nonneg _) H hr.le
      rw[Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hD (by positivity),
        ←Real.rpow_mul (by positivity),←Real.rpow_mul (Real.sqrt_nonneg _),hRel] at HP
      change _≤D^r*(B₀*A)^(b/(a+b)*r)*(Real.sqrt (V x))^2 at HP
      rw[Real.rpow_two,Real.sq_sqrt hV] at HP
      exact HP
    · intro j hj d hd
      unfold U X W
      rw[←mul_assoc,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hh:=Finset.mem_filter.mp hk
      rw[←hh.2]
      exact hU j hj k hh.1 x
    · intro j hj d hd
      unfold U Y
      rw[Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hh:=Finset.mem_filter.mp hk
      rw[←hh.2,←mul_assoc]
      exact hV j hj k hh.1 x
  have hK:0≤D^r*(B₀*A)^(b/(a+b)*r):=by positivity
  have hVI':Integrable (fun x=>D^r*(B₀*A)^(b/(a+b)*r)*V x):=hVI.const_mul _
  have hF:Integrable (fun x:ℝ=>(Real.sqrt (∑j∈J,(∑k∈K,u j k x)^2))^r):=by
    apply hVI'.mono'
    · have HM:Measurable (fun x:ℝ=>∑j∈J,(∑k∈K,u j k x)^2):=Finset.measurable_sum _ fun j hj=>
        (Finset.measurable_sum _ fun k hk=>huM j hj k hk).pow_const 2
      exact ((Real.continuous_sqrt.measurable.comp HM).pow_const r).aestronglyMeasurable
    · exact ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)];exact hPoint x
  calc
    _≤∫x,D^r*(B₀*A)^(b/(a+b)*r)*V x:=integral_mono_ae hF hVI' (ae_of_all _ hPoint)
    _≤D^r*(B₀*A)^(b/(a+b)*r)*(B₁^2*A^2):=by rw[integral_const_mul];exact mul_le_mul_of_nonneg_left hVE hK
    _=_:=by
      rw[Real.mul_rpow hB₀ hA]
      have hR:b/(a+b)*r+2=r:=by
        have H:a/(a+b)+b/(a+b)=1:=by field_simp <;> ring
        nlinarith only [congrArg (fun x:ℝ=>x*r) H,hRel]
      have HA:A^(b/(a+b)*r)*A^2=A^r:=by
        rw[←Real.rpow_two,←Real.rpow_add_of_nonneg hA (by positivity) (by norm_num),hR]
      rw[←HA]
      ring
end
end R532
