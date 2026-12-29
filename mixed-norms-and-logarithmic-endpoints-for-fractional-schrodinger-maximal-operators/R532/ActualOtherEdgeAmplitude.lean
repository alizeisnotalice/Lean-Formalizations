module
public import R532.ActualOtherEdgeMatrix
@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdge_amplitude_sum (I:Finset ℤ)(k:ℤ)(hk:∀i∈I,i≤k):
    ∑i∈I,(2:ℝ)^(i:ℝ)≤2*(2:ℝ)^(k:ℝ):=by
  have he:∀i∈I,(2:ℝ)^(i:ℝ)=(2:ℝ)^(k:ℝ)*(1/2:ℝ)^(k-i).toNat:=by
    intro i hi
    rw[show (1/2:ℝ)=2^(-(1:ℝ)) by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),
      ←Real.rpow_add (by norm_num:0<(2:ℝ))]
    congr 1
    rw[show ((k-i).toNat:ℝ)=(k-i:ℤ) by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hk i hi))]
    push_cast;ring
  rw[Finset.sum_congr rfl he,←Finset.mul_sum]
  have H:=diagonalGeom_int_low I k (ρ:=1/2) (by norm_num) (by norm_num)
  rw[Finset.filter_true_of_mem hk] at H
  norm_num at H
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

theorem otherEdge_amplitude_group {r β:ℝ}(hr:0<r)(hβ:0<β)(he:r*β=1)
    (K:Finset ℤ)(l:ℤ→ℤ)(M:ℤ→ℝ)(hM:∀k∈K,(2:ℝ)^((l k:ℝ)-1)≤M k):
    let L:=K.image l
    let C:=fun j:ℤ=>(∑k∈K.filter (fun k=>l k=j),(2:ℝ)^(k:ℝ))*2^((j:ℝ)*β)
    (∑j∈L,(C j)^r)≤2^(r+1)*(∑k∈K,((2:ℝ)^(k:ℝ))^r*M k):=by
  dsimp only
  let C:=fun j:ℤ=>(∑k∈K.filter (fun k=>l k=j),(2:ℝ)^(k:ℝ))*2^((j:ℝ)*β)
  let W:=fun k:ℤ=>((2:ℝ)^(k:ℝ))^r*M k
  have hW:∀k∈K,0≤W k:=fun k hk=>mul_nonneg (by positivity) (le_trans (by positivity) (hM k hk))
  have hB(j:ℤ)(hj:j∈K.image l):C j^r≤2^(r+1)*(∑k∈K.filter (fun k=>l k=j),W k):=by
    let S:=K.filter (fun k=>l k=j)
    have hS:S.Nonempty:=by obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj;exact ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
    let k:=S.max' hS
    have hk:k∈S:=Finset.max'_mem _ _
    have hkl:l k=j:=(Finset.mem_filter.mp hk).2
    have H:=otherEdge_amplitude_sum S k (fun i hi=>Finset.le_max' _ _ hi)
    have HC:0≤C j:=by unfold C;positivity
    have HB:C j≤2*((2:ℝ)^(k:ℝ))*2^((j:ℝ)*β):=mul_le_mul_of_nonneg_right H (by positivity)
    have HP:=Real.rpow_le_rpow HC HB hr.le
    have hP:((2:ℝ)*2^(k:ℝ)*2^((j:ℝ)*β))^r=2^r*((2:ℝ)^(k:ℝ))^r*2^(j:ℝ):=by
      rw[Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num:0≤(2:ℝ)) (by positivity:0≤(2:ℝ)^(k:ℝ)),
        ←Real.rpow_mul (by norm_num:0≤(2:ℝ)) ((j:ℝ)*β) r,mul_assoc (j:ℝ) β r,mul_comm β r,he,mul_one]
    rw[hP] at HP
    have hm:(2:ℝ)^(j:ℝ)≤2*M k:=by
      have H:=hM k (Finset.mem_filter.mp hk).1
      rw[hkl,Real.rpow_sub (by norm_num:0<(2:ℝ)),Real.rpow_one] at H
      linarith
    calc
      _≤2^r*((2:ℝ)^(k:ℝ))^r*2^(j:ℝ):=HP
      _≤2^r*((2:ℝ)^(k:ℝ))^r*(2*M k):=mul_le_mul_of_nonneg_left hm (by positivity)
      _=2^(r+1)*W k:=by unfold W;rw[Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_one];ring
      _≤_:=mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i hi=>hW i (Finset.mem_filter.mp hi).1) hk) (by positivity)
  change (∑j∈K.image l,(C j)^r)≤_
  refine (Finset.sum_le_sum hB).trans ?_
  rw[←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to (fun k hk=>Finset.mem_image_of_mem l hk)]

theorem otherEdge_power_embedding {r:ℝ}(hr:0<r)(hr2:r≤2)(I:Finset ℤ)(C:ℤ→ℝ)(hC:∀i∈I,0≤C i):
    Real.sqrt (∑i∈I,(C i)^2)≤(∑i∈I,(C i)^r)^(1/r):=by
  let S:=∑i∈I,(C i)^r
  have hS:0≤S:=Finset.sum_nonneg fun i hi=>Real.rpow_nonneg (hC i hi) _
  let A:=S^(1/r)
  have hA:0≤A:=Real.rpow_nonneg hS _
  have HAr:A^r=S:=by unfold A;rw[←Real.rpow_mul hS,one_div_mul_cancel hr.ne',Real.rpow_one]
  have hCA:∀i∈I,C i≤A:=by
    intro i hi
    apply (Real.rpow_le_rpow_iff (hC i hi) hA hr).mp
    rw[HAr]
    exact Finset.single_le_sum (fun i hi=>Real.rpow_nonneg (hC i hi) _) hi
  have H:∑i∈I,(C i)^2≤A^2:=by
    calc
      _=∑i∈I,(C i)^r*(C i)^(2-r):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw[←Real.rpow_add_of_nonneg (hC i hi) hr.le (by linarith),add_sub_cancel,Real.rpow_two]
      _≤∑i∈I,(C i)^r*A^(2-r):=Finset.sum_le_sum fun i hi=>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hC i hi) (hCA i hi) (by linarith)) (Real.rpow_nonneg (hC i hi) _)
      _=A^2:=by
        rw[←Finset.sum_mul,show ∑i∈I,(C i)^r=S from rfl,←HAr,←Real.rpow_add_of_nonneg hA hr.le (by linarith),
          add_sub_cancel,Real.rpow_two]
  exact (Real.sqrt_le_iff.mpr ⟨hA,H⟩)
end
end R532
