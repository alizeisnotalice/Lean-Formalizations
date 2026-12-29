module
public import R532.ActualOtherEdgeGeometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdge_matrix_diagonal {a b:ℝ}(ha:0<a)(hb:0<b):
    ∃C≥0,∀(J L:Finset ℤ)(u:ℤ→ℤ→ℝ)(X Y:ℤ→ℝ),
      (∀l∈L,0≤X l)→(∀l∈L,0≤Y l)→
      (∀j∈J,∀l∈L,0≤u j l)→
      (∀j∈J,∀l∈L,u j l≤2^(((j-l:ℤ):ℝ)*a)*X l)→
      (∀j∈J,∀l∈L,u j l≤2^(-((j-l:ℤ):ℝ)*b)*Y l)→
      Real.sqrt (∑j∈J,(∑l∈L,u j l)^2)≤
        C*(Real.sqrt (∑l∈L,(X l)^2))^(b/(a+b))*(Real.sqrt (∑l∈L,(Y l)^2))^(a/(a+b)):=by
  obtain ⟨C,hC,hMin⟩:=otherEdge_geometric_min ha hb
  refine ⟨C,hC,?_⟩
  intro J L u X Y hX hY hu hU hV
  let M:Finset ℤ:=(J.product L).image fun z=>z.1-z.2
  let V:ℤ→EuclideanSpace ℝ J:=fun m=>WithLp.toLp 2 (fun j:J=>if j.val-m∈L then u j.val (j.val-m) else 0)
  let W:EuclideanSpace ℝ J:=WithLp.toLp 2 (fun j:J=>∑l∈L,u j.val l)
  have hW:W=∑m∈M,V m:=by
    ext j
    change (∑l∈L,u j.val l)=(∑m∈M,V m) j
    change _=(WithLp.ofLp (∑m∈M,V m)) j
    rw[WithLp.ofLp_sum,Finset.sum_apply]
    change _=∑m∈M,(if j.val-m∈L then u j.val (j.val-m) else 0)
    rw[←Finset.sum_filter]
    let f:=fun l:ℤ=>j.val-l
    have hI:Set.InjOn f (L:Set ℤ):=by intro x hx y hy h;dsimp[f] at h;omega
    have hImg:L.image f=M.filter (fun m=>j.val-m∈L):=by
      ext m
      constructor
      · intro hm
        obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨(j.val,l),Finset.mem_product.mpr ⟨j.property,hl⟩,rfl⟩,?_⟩
        simpa [f] using hl
      · intro hm
        have H: j.val-m∈L:=(Finset.mem_filter.mp hm).2
        exact Finset.mem_image.mpr ⟨j.val-m,H,by dsimp[f];omega⟩
    rw[←hImg,Finset.sum_image hI]
    apply Finset.sum_congr rfl
    intro l hl
    simp[f]
  have hWN:‖W‖=Real.sqrt (∑j∈J,(∑l∈L,u j l)^2):=by
    rw[EuclideanSpace.norm_eq]
    congr 1
    change (∑j:J,‖∑l∈L,u j.val l‖^2)=_
    simp only[Real.norm_eq_abs,sq_abs]
    exact Finset.sum_attach J (fun j=> (∑l∈L,u j l)^2)
  have hVN(m:ℤ):‖V m‖^2=∑j∈J,(if j-m∈L then u j (j-m)^2 else 0):=by
    rw[EuclideanSpace.real_norm_sq_eq]
    change (∑j:J,(if j.val-m∈L then u j.val (j.val-m) else 0)^2)=_
    simp_rw[ite_pow,zero_pow (by norm_num:2≠0)]
    exact Finset.sum_attach J (fun j=>if j-m∈L then u j (j-m)^2 else 0)
  have hVBound(m:ℤ)(D:ℝ)(hD:0≤D)(Z:ℤ→ℝ)(hZ:∀l∈L,0≤Z l)
      (hD':∀j∈J,∀l∈L,j-l=m→u j l≤D*Z l):
      ‖V m‖≤D*Real.sqrt (∑l∈L,(Z l)^2):=by
    have H:‖V m‖^2≤D^2*(∑l∈L,(Z l)^2):=by
      rw[hVN,←Finset.sum_filter]
      let S:=J.filter (fun j=>j-m∈L)
      let f:=fun j:ℤ=>j-m
      have hI:Set.InjOn f (S:Set ℤ):=by intro x hx y hy h;dsimp[f] at h;omega
      have hSub:S.image f⊆L:=by
        intro l hl;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hl
        exact (Finset.mem_filter.mp hj).2
      calc
        _≤∑j∈S,D^2*(Z (j-m))^2:=by
          apply Finset.sum_le_sum
          intro j hj
          have hh:=Finset.mem_filter.mp hj
          have B:=hD' j hh.1 (j-m) hh.2 (by omega)
          rw[←mul_pow]
          exact pow_le_pow_left₀ (hu j hh.1 (j-m) hh.2) B 2
        _=D^2*∑l∈S.image f,(Z l)^2:=by rw[Finset.mul_sum,Finset.sum_image hI]
        _≤_:=by gcongr
    have hSum:0≤∑l∈L,(Z l)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hR:0≤D*Real.sqrt (∑l∈L,(Z l)^2):=by positivity
    apply le_of_sq_le_sq _ hR
    rw[mul_pow,Real.sq_sqrt hSum]
    exact H
  let A:=Real.sqrt (∑l∈L,(X l)^2)
  let B:=Real.sqrt (∑l∈L,(Y l)^2)
  rw[←hWN,hW]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm=>?_).trans (hMin M A B (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  apply le_min
  · exact hVBound m _ (by positivity) X hX (fun j hj l hl h=>by simpa only[h] using hU j hj l hl)
  · exact hVBound m _ (by positivity) Y hY (fun j hj l hl h=>by simpa only[h] using hV j hj l hl)
end
end R532
