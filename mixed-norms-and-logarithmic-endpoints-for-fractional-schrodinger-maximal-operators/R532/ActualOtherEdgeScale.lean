module
public import R532.ActualOtherEdgeGroupMatrix
@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory
open scoped Classical BigOperators Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

def otherEdge_massIndex (m:ℝ):ℤ:=⌊Real.log m/Real.log 2⌋+1

theorem otherEdge_massIndex_bounds {m:ℝ}(hm:0<m):
    (2:ℝ)^((otherEdge_massIndex m:ℝ)-1)≤m∧m≤(2:ℝ)^(otherEdge_massIndex m:ℝ):=by
  let t:=Real.log m/Real.log 2
  have ht:(2:ℝ)^t=m:=by
    rw[Real.rpow_def_of_pos (by norm_num)];unfold t
    rw[show Real.log 2*(Real.log m/Real.log 2)=Real.log m by field_simp[(Real.log_pos (by norm_num:1<(2:ℝ))).ne'],Real.exp_log hm]
  have hl:((otherEdge_massIndex m:ℝ)-1)≤t:=by unfold otherEdge_massIndex;push_cast;linarith [Int.floor_le t]
  have hh:t≤(otherEdge_massIndex m:ℝ):=by unfold otherEdge_massIndex;push_cast;exact (Int.lt_floor_add_one t).le
  exact ⟨(Real.rpow_le_rpow_of_exponent_le (by norm_num) hl).trans_eq ht,ht.symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hh)⟩

theorem otherEdge_rank_bound {v:ℝ}(hv:1/4<v)(hv1:v<1/2):
    ∃C≥0,∀(J K:Finset ℤ)(M:ℤ→ℝ)(F:ℤ→ℤ→ℝ→ℂ)
      {B₀ B₁:ℝ},0≤B₀→0≤B₁→(∀k∈K,0<M k)→
      (∀j∈J,∀k∈K,Measurable (F j k))→
      (∀j∈J,∀k∈K,∀x,‖F j k x‖≤B₀*(2:ℝ)^((j:ℝ)/2)*(M k)^(1/2:ℝ))→
      (∀j∈J,∀k∈K,Integrable (fun x=>‖F j k x‖^2))→
      (∀k∈K,(∑j∈J,(2:ℝ)^(-(j:ℝ)/2)*(∫x,‖F j k x‖^2))≤B₁^2*(M k)^(3/2:ℝ))→
      let r:=1/(1-2*v)
      let q:=1/(1-v)
      (∫x,(Real.sqrt (∑j∈J,((2:ℝ)^(-(j:ℝ)*v)*‖∑k∈K,((2:ℝ)^(k:ℝ):ℝ)•F j k x‖)^2))^r)≤
        C*B₀^((1-(2/r))*r)*B₁^2*(∑k∈K,((2:ℝ)^(k:ℝ))^q*M k)^(r/q):=by
  let a:=1/2-v
  let b:=v-1/4
  let r:=1/(1-2*v)
  let q:=1/(1-v)
  have ha:0<a:=by dsimp[a];linarith
  have hb:0<b:=by dsimp[b];linarith
  have hr:0<r:=one_div_pos.mpr (by linarith)
  have hq:0<q:=one_div_pos.mpr (by linarith)
  have hq2:q≤2:=by unfold q;apply (div_le_iff₀ (by linarith)).mpr;linarith
  have hRel:a/(a+b)*r=2:=by
    unfold a b r
    field_simp [show 1-2*v≠0 by linarith] <;> ring
  have hRelq:q*(1-v)=1:=by unfold q;field_simp [show 1-v≠0 by linarith]
  obtain ⟨C,hC,hG⟩:=otherEdge_group_matrix ha hb hr hRel
  refine ⟨C*(2^(q+1))^(r/q),by positivity,?_⟩
  intro J K M F B₀ B₁ hB₀ hB₁ hM hFm hB hFI hEn
  let l:=fun k=>otherEdge_massIndex (M k)
  let c:=fun k:ℤ=>(2:ℝ)^(k:ℝ)*2^((l k:ℝ)*(1-v))
  let Z:=fun k x=>Real.sqrt (∑j∈J,(2:ℝ)^(-(j:ℝ)/2)*‖F j k x‖^2)
  let z:=fun k x=>Z k x/2^((l k:ℝ)*(3/4))
  let u:=fun (j k:ℤ) (x:ℝ)=>(2:ℝ)^(-(j:ℝ)*v)*((2:ℝ)^(k:ℝ)*‖F j k x‖)
  let W:=fun k:ℤ=>((2:ℝ)^(k:ℝ))^q*M k
  let A:=Real.sqrt (∑d∈K.image l,(∑k∈K.filter (fun k=>l k=d),c k)^2)
  have hl(k:ℤ)(hk:k∈K): (2:ℝ)^((l k:ℝ)-1)≤M k∧M k≤2^(l k:ℝ):=otherEdge_massIndex_bounds (hM k hk)
  have hc(k:ℤ):0≤c k:=by dsimp[c];positivity
  have hz(k:ℤ)(x:ℝ):0≤z k x:=div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hm(k:ℤ)(hk:k∈K):Measurable (z k):=
    (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j hj=>((hFm j hj k hk).norm.pow_const 2).const_mul _)).div_const _
  have hzsq(k:ℤ)(x:ℝ):(z k x)^2=(∑j∈J,(2:ℝ)^(-(j:ℝ)/2)*‖F j k x‖^2)/2^((l k:ℝ)*(3/2)):=by
    unfold z Z
    rw[div_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>by positivity),
      ←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    norm_num
    ring
  have hzI(k:ℤ)(hk:k∈K):Integrable (fun x=>(z k x)^2):=by
    simp_rw[hzsq]
    exact (integrable_finsetSum _ fun j hj=>(hFI j hj k hk).const_mul _).div_const _
  have hzE(k:ℤ)(hk:k∈K):(∫x,(z k x)^2)≤B₁^2:=by
    simp_rw[hzsq]
    rw[integral_div,integral_finsetSum _ (fun j hj=>(hFI j hj k hk).const_mul _)]
    simp_rw[integral_const_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (hEn k hk).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw[Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    exact Real.rpow_le_rpow (le_of_lt (hM k hk)) (hl k hk).2 (by norm_num)
  have hU(j:ℤ)(hj:j∈J)(k:ℤ)(hk:k∈K)(x:ℝ):
      u j k x≤2^(((j-l k:ℤ):ℝ)*a)*B₀*c k:=by
    have H:‖F j k x‖≤B₀*(2:ℝ)^((j:ℝ)/2)*2^((l k:ℝ)/2):=(hB j hj k hk x).trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw[show (l k:ℝ)/2=(l k:ℝ)*(1/2) by ring,Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      exact Real.rpow_le_rpow (le_of_lt (hM k hk)) (hl k hk).2 (by norm_num))
    unfold u c a
    calc
      _≤(2:ℝ)^(-(j:ℝ)*v)*(2^(k:ℝ)*(B₀*2^((j:ℝ)/2)*2^((l k:ℝ)/2))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) (by positivity)
      _=_:=by
        push_cast
        rw[show (2:ℝ)^(-(j:ℝ)*v)*(2^(k:ℝ)*(B₀*2^((j:ℝ)/2)*2^((l k:ℝ)/2)))=
          B₀*(2:ℝ)^(-(j:ℝ)*v)*2^(k:ℝ)*2^((j:ℝ)/2)*2^((l k:ℝ)/2) by ring,
          show (2:ℝ)^((j-l k:ℝ)*(1/2-v))*B₀*(2^(k:ℝ)*2^((l k:ℝ)*(1-v)))=
          B₀*2^((j-l k:ℝ)*(1/2-v))*2^(k:ℝ)*2^((l k:ℝ)*(1-v)) by ring]
        simp_rw[mul_assoc,←Real.rpow_add (by norm_num:0<(2:ℝ))]
        congr 2
        ring
  have hV(j:ℤ)(hj:j∈J)(k:ℤ)(hk:k∈K)(x:ℝ):
      u j k x≤2^(-((j-l k:ℤ):ℝ)*b)*c k*z k x:=by
    have H:(2:ℝ)^(-(j:ℝ)/4)*‖F j k x‖≤Z k x:=by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw[mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>by positivity),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),
        show (-(j:ℝ)/4)*((2:ℕ):ℝ)=-(j:ℝ)/2 by norm_num <;> ring]
      exact Finset.single_le_sum (f:=fun i:ℤ=>(2:ℝ)^(-(i:ℝ)/2)*‖F i k x‖^2) (fun _ _=>by positivity) hj
    have H':‖F j k x‖≤(2:ℝ)^((j:ℝ)/4)*Z k x:=by
      have HH:=mul_le_mul_of_nonneg_left H (show 0≤(2:ℝ)^((j:ℝ)/4) by positivity)
      rw[←mul_assoc,←Real.rpow_add (by norm_num:0<(2:ℝ)),show (j:ℝ)/4+(-(j:ℝ)/4)=0 by ring,Real.rpow_zero,one_mul] at HH
      exact HH
    unfold u c z b
    calc
      _≤(2:ℝ)^(-(j:ℝ)*v)*(2^(k:ℝ)*(2^((j:ℝ)/4)*Z k x)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H' (by positivity)) (by positivity)
      _=_:=by
        push_cast
        rw[show (2:ℝ)^(-(j:ℝ)*v)*(2^(k:ℝ)*(2^((j:ℝ)/4)*Z k x))=
          (2:ℝ)^(-(j:ℝ)*v+k+(j:ℝ)/4)*Z k x by rw[Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_add (by norm_num:0<(2:ℝ))];ring,
          show (2:ℝ)^(-(j-l k:ℝ)*(v-1/4))*(2^(k:ℝ)*2^((l k:ℝ)*(1-v)))*(Z k x/2^((l k:ℝ)*(3/4)))=
          ((2:ℝ)^(-(j-l k:ℝ)*(v-1/4)+k+(l k:ℝ)*(1-v))/2^((l k:ℝ)*(3/4)))*Z k x by rw[Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_add (by norm_num:0<(2:ℝ))];ring,
          ←Real.rpow_sub (by norm_num:0<(2:ℝ))]
        congr 2
        ring
  have HG:=hG J K l c z u hB₀ hB₁ (fun k _=>hc k) (fun k _=>hz k) hm hzI hzE
    (fun j _ k _ x=>by dsimp[u];positivity)
    (fun j hj k hk=>((hFm j hj k hk).norm.const_mul _).const_mul _) hU hV
  have hA:0≤A:=Real.sqrt_nonneg _
  have Hq:=otherEdge_amplitude_group hq (by linarith:0<1-v) hRelq K l M (fun k hk=>(hl k hk).1)
  have hAq:A≤(2^(q+1)*(∑k∈K,W k))^(1/q):=by
    have HA:=otherEdge_power_embedding hq hq2 (K.image l) (fun d=>∑k∈K.filter (fun k=>l k=d),(2:ℝ)^(k:ℝ)*2^((d:ℝ)*(1-v))) (fun d _=>Finset.sum_nonneg fun _ _=>by positivity)
    have he:∀d:ℤ,(∑k∈K.filter (fun k=>l k=d),c k)=(∑k∈K.filter (fun k=>l k=d),(2:ℝ)^(k:ℝ))*2^((d:ℝ)*(1-v)):=by
      intro d;rw[Finset.sum_mul];apply Finset.sum_congr rfl
      intro k hk;unfold c;rw[(Finset.mem_filter.mp hk).2]
    unfold A
    simp_rw[he]
    simp_rw[Finset.sum_mul] at Hq ⊢
    exact HA.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _=>by positivity) Hq (by positivity))
  -- actual finite sum norm triangle and integral comparison are checked in the receiver below
  have hW:0≤∑k∈K,W k:=Finset.sum_nonneg fun k hk=>mul_nonneg (by positivity) (le_of_lt (hM k hk))
  have hR:b/(a+b)*r=(1-2/r)*r:=by
    have HH:a/(a+b)+b/(a+b)=1:=by field_simp <;> ring
    have HH':(1-2/r)*r=r-2:=by field_simp[hr.ne'] <;> ring
    rw[HH']
    nlinarith only[congrArg (fun x:ℝ=>x*r) HH,hRel]
  let G:=fun x=>Real.sqrt (∑j∈J,((2:ℝ)^(-(j:ℝ)*v)*‖∑k∈K,((2:ℝ)^(k:ℝ):ℝ)•F j k x‖)^2)
  let G':=fun x=>Real.sqrt (∑j∈J,(∑k∈K,u j k x)^2)
  have hGG(x:ℝ):G x≤G' x:=by
    unfold G G'
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro j hj
    apply pow_le_pow_left₀ (by positivity)
    unfold u
    rw[←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro k hk
    rw[norm_smul,Real.norm_of_nonneg (by positivity)]
  have Hpow(x:ℝ):(G x)^r≤(G' x)^r:=Real.rpow_le_rpow (Real.sqrt_nonneg _) (hGG x) hr.le
  have hr2:2≤r:=by unfold r;apply (le_div_iff₀ (by linarith)).mpr;linarith
  let U:=fun j k:ℤ=>(2:ℝ)^(-(j:ℝ)*v)*((2:ℝ)^(k:ℝ)*(B₀*(2:ℝ)^((j:ℝ)/2)*(M k)^(1/2:ℝ)))
  let B:=1+Real.sqrt (∑j∈J,(∑k∈K,U j k)^2)
  have hBpos:0<B:=by dsimp[B];positivity
  have hGB(x:ℝ):G' x≤B:=by
    unfold G' B
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j hj=>?_)).trans (by linarith)
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun k hk=>by dsimp[u];positivity)
    apply Finset.sum_le_sum
    intro k hk
    unfold u U
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB j hj k hk x) (by positivity)) (by positivity)
  have hGsq:Integrable (fun x=>(G' x)^2):=by
    have hIu(j:ℤ)(hj:j∈J)(k:ℤ)(hk:k∈K):Integrable (fun x=>(u j k x)^2):=by
      unfold u
      simp_rw[mul_pow]
      exact ((hFI j hj k hk).const_mul _).const_mul _
    let S:=fun x:ℝ=>∑j∈J,(K.card:ℝ)*∑k∈K,(u j k x)^2
    have hS:Integrable S:=integrable_finsetSum _ fun j hj=>(integrable_finsetSum _ fun k hk=>hIu j hj k hk).const_mul _
    apply hS.mono'
    · exact ((Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j hj=>
        (Finset.measurable_sum _ fun k hk=>((hFm j hj k hk).norm.const_mul _).const_mul _).pow_const 2)).pow_const 2).aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw[Real.norm_of_nonneg (sq_nonneg _)]
        unfold G' S
        rw[Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
        apply Finset.sum_le_sum
        intro j hj
        simpa using otherEdge_weighted_square K (fun _=>1) (fun k=>u j k x) (fun _ _=>by norm_num)
  have hG'm:Measurable G':=Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j hj=>
    (Finset.measurable_sum _ fun k hk=>((hFm j hj k hk).norm.const_mul _).const_mul _).pow_const 2)
  have hG'r:Integrable (fun x=>(G' x)^r):=by
    apply (hGsq.mul_const (B^(r-2))).mono'
    · exact (hG'm.pow_const r).aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw[Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
        calc
          _=(G' x)^2*(G' x)^(r-2):=by rw[←Real.rpow_two,←Real.rpow_add_of_nonneg (Real.sqrt_nonneg _) (by norm_num:0≤(2:ℝ)) (by linarith),add_sub_cancel]
          _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hGB x) (by linarith)) (sq_nonneg _)
  have hGm:Measurable G:=Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j hj=>
    (show Measurable (fun x:ℝ=>((2:ℝ)^(-(j:ℝ)*v)*‖∑k∈K,((2:ℝ)^(k:ℝ):ℝ)•F j k x‖)^2) from by
      have hsum:Measurable (fun x=>∑k∈K,((2:ℝ)^(k:ℝ):ℝ)•F j k x):=by
        apply Finset.measurable_sum
        intro k hk
        exact (hFm j hj k hk).const_smul ((2:ℝ)^(k:ℝ))
      exact (hsum.norm.const_mul _).pow_const 2))
  have hGr:Integrable (fun x=>(G x)^r):=by
    apply hG'r.mono'
    · exact (hGm.pow_const r).aestronglyMeasurable
    · exact ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)];exact Hpow x
  have hAr:A^r≤(2^(q+1))^(r/q)*(∑k∈K,W k)^(r/q):=by
    have H:=Real.rpow_le_rpow hA hAq hr.le
    rw[←Real.rpow_mul (by positivity),one_div_mul_eq_div,Real.mul_rpow (by positivity) hW] at H
    exact H
  change (∫x,(G' x)^r)≤C*B₀^(b/(a+b)*r)*B₁^2*A^r at HG
  change (∫x,(G x)^r)≤_
  refine (integral_mono hGr hG'r Hpow).trans (HG.trans ?_)
  rw[hR]
  calc
    _≤C*B₀^((1-2/r)*r)*B₁^2*((2^(q+1))^(r/q)*(∑k∈K,W k)^(r/q)):=mul_le_mul_of_nonneg_left hAr (by positivity)
    _=_:=by ring
end
end R532
