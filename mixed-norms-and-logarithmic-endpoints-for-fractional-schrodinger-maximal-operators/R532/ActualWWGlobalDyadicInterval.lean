module
public import R532.ActualWWGlobalDyadicPrune

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem wwGlobal_dyadic_width_select (N:ℕ){r:ℝ}(hr:delta N≤r)(hr1:r≤1):
    ∃k≤N,r≤delta N*(2:ℝ)^k∧delta N*(2:ℝ)^k≤2*r:=by
  let F:=(Finset.range (N+1)).filter (fun k=>r≤delta N*(2:ℝ)^k)
  have hN:N∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [delta_mul_pow]⟩
  let k:=F.min' ⟨N,hN⟩
  have hk:k∈F:=Finset.min'_mem _ _
  obtain ⟨hkN,hkr⟩:=Finset.mem_filter.mp hk
  have hkN':k≤N:=by exact Nat.le_of_lt_succ (Finset.mem_range.mp hkN)
  refine ⟨k,hkN',hkr,?_⟩
  by_cases hk0:k=0
  · rw [hk0,pow_zero,mul_one];linarith [delta_pos N]
  · have hk1:1≤k:=by omega
    have hh:¬r≤delta N*(2:ℝ)^(k-1):=by
      intro H
      have H':k-1∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),H⟩
      have :=Finset.min'_le F _ H'
      change k≤k-1 at this
      omega
    calc
      _=2*(delta N*(2:ℝ)^(k-1)):=by
        conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ]
        ring
      _≤_:=by linarith [lt_of_not_ge hh]

theorem wwGlobal_dyadic_interval_count (N:ℕ)(W:Finset ℕ)(hBox:W⊆Finset.range (2^N))
    {β A M:ℝ}(hβ:0≤β)(hβ1:β≤1)(hA:0≤A)(hM:0≤M)
    (hFloor:1≤A*M*(delta N)^β)
    (hCap:∀k≤N,∀q<2^(N-k),((W∩wwGlobalDyadicCell k q).card:ℝ)≤A*M*(delta (N-k))^β+1):
    ∀a r:ℝ,delta N≤r→((W.filter (fun i:ℕ=>|delta N*(i:ℝ)-a|≤r)).card:ℝ)≤28*A*M*r^β:=by
  intro a r hr
  have hd:0<delta N:=delta_pos _
  have hr0:0<r:=hd.trans_le hr
  have hOne:1≤A*M:=by
    have hβD:(delta N)^β≤1:=Real.rpow_le_one hd.le (delta_le_one _) hβ
    have H:=mul_le_mul_of_nonneg_left hβD (mul_nonneg hA hM)
    linarith
  by_cases hr1:r≤1
  · obtain ⟨k,hk,hkr,hkr2⟩:=wwGlobal_dyadic_width_select N hr hr1
    let B:ℝ:=delta N*(2:ℝ)^k
    have hB:0<B:=by unfold B;positivity
    have hB1:B=delta (N-k):=wwGlobalDyadicWidth hk
    let V:=W.filter (fun i:ℕ=>|delta N*(i:ℝ)-a|≤r)
    let J:=V.image (fun i:ℕ=>i/2^k)
    have hJbox:∀q∈J,q<2^(N-k):=by
      intro q hq
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
      have hi':i<2^N:=Finset.mem_range.mp (hBox (Finset.mem_filter.mp hi).1)
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rwa [←pow_add,show N-k+k=N by omega]
    have hJnear:∀q∈J,a-r-B≤B*(q:ℝ)∧B*(q:ℝ)≤a+r:=by
      intro q hq
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
      have hiA: -r≤delta N*(i:ℝ)-a∧delta N*(i:ℝ)-a≤r:=abs_le.mp (Finset.mem_filter.mp hi).2
      let q:=i/2^k
      have hiCell:i∈wwGlobalDyadicCell k q:=(wwGlobalDyadicCell_mem _ _ _).mpr rfl
      obtain ⟨hi1,hi2⟩:=Finset.mem_Ico.mp hiCell
      have hx:((q*2^k:ℕ):ℝ)≤(i:ℝ):=by exact_mod_cast hi1
      have hy:(i:ℝ)<(((q+1)*2^k:ℕ):ℝ):=by exact_mod_cast hi2
      have Hx:=mul_le_mul_of_nonneg_left hx hd.le
      have Hy:=mul_lt_mul_of_pos_left hy hd
      push_cast at Hx Hy
      change a-r-B≤B*(q:ℝ)∧B*(q:ℝ)≤a+r
      constructor <;> dsimp [B] <;> nlinarith
    have hJcard:J.card≤7:=by
      by_cases hJ0:J.Nonempty
      · obtain ⟨q,hq⟩:=hJ0
        have hMaps:Set.MapsTo (fun j:ℕ=>(j:ℤ)) (↑J:Set ℕ) (↑(Finset.Icc ((q:ℤ)-3) ((q:ℤ)+3)):Set ℤ):=by
          intro j hj
          have H1:=hJnear q hq
          have H2:=hJnear j hj
          have h1:(j:ℝ)≤(q:ℝ)+3:=by
            apply (le_of_mul_le_mul_left ?_ hB)
            nlinarith [show r≤B from hkr]
          have h2:(q:ℝ)-3≤(j:ℝ):=by
            apply (le_of_mul_le_mul_left ?_ hB)
            nlinarith [show r≤B from hkr]
          exact Finset.mem_Icc.mpr ⟨by change (q:ℤ)-3≤(j:ℤ);exact_mod_cast h2,by change (j:ℤ)≤(q:ℤ)+3;exact_mod_cast h1⟩
        have H:=Finset.card_le_card_of_injOn (fun j:ℕ=>(j:ℤ)) hMaps (fun j _ k _ h=>by change (j:ℤ)=(k:ℤ) at h;exact_mod_cast h)
        exact H.trans (by simp [Int.card_Icc];omega)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hJ0]
    have hVC:V.card≤∑q∈J,(W∩wwGlobalDyadicCell k q).card:=by
      rw [Finset.card_eq_sum_card_image (fun i:ℕ=>i/2^k) V]
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hiV,hiQ⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hiV).1,(wwGlobalDyadicCell_mem _ _ _).mpr hiQ⟩
    have hFloorB:1≤A*M*B^β:=hFloor.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le (hr.trans hkr) hβ) (mul_nonneg hA hM))
    have hPow:B^β≤2*r^β:=by
      calc
        _≤(2*r)^β:=Real.rpow_le_rpow hB.le hkr2 hβ
        _≤_:=by
          rw [Real.mul_rpow (by norm_num) hr0.le]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) hβ1
          rwa [Real.rpow_one] at H
    have hVreal: (V.card:ℝ)≤(J.card:ℝ)*(A*M*B^β+1):=by
      calc
        _≤∑q∈J,((W∩wwGlobalDyadicCell k q).card:ℝ):=by exact_mod_cast hVC
        _≤∑q∈J,(A*M*B^β+1):=Finset.sum_le_sum (fun q hq=>by rw [hB1];exact hCap k hk q (hJbox q hq))
        _=_:=by simp;ring
    have hJreal:(J.card:ℝ)≤7:=by exact_mod_cast hJcard
    calc
      (V.card:ℝ)≤7*(A*M*B^β+1):=hVreal.trans (mul_le_mul_of_nonneg_right hJreal (by positivity))
      _≤14*A*M*B^β:=by linarith
      _≤28*A*M*r^β:=by nlinarith [mul_le_mul_of_nonneg_left hPow (show 0≤14*A*M by positivity)]
  · have hrge:1≤r:=le_of_not_ge hr1
    have hPow:1≤r^β:=Real.one_le_rpow hrge hβ
    have hWhole:W∩wwGlobalDyadicCell N 0=W:=by
      ext i;constructor
      · exact fun h=>(Finset.mem_inter.mp h).1
      · intro hi
        refine Finset.mem_inter.mpr ⟨hi,?_⟩
        unfold wwGlobalDyadicCell
        exact Finset.mem_Ico.mpr ⟨by simp,by simpa using Finset.mem_range.mp (hBox hi)⟩
    have H:=hCap N le_rfl 0 (by simp)
    rw [hWhole,Nat.sub_self] at H
    have hD:delta 0=1:=by norm_num [delta]
    rw [hD,Real.one_rpow,mul_one] at H
    calc
      _≤(W.card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
      _≤A*M+1:=H
      _≤2*A*M:=by linarith
      _≤28*A*M*r^β:=by nlinarith [mul_le_mul_of_nonneg_left hPow (mul_nonneg hA hM)]

/-- Complete hereditary selection: actual integer cells, all physical
horizontal radii, and a common size up to one. -/
theorem wwGlobal_hereditary_interval_prune (N:ℕ)(S:Finset ℕ)(hBox:S⊆Finset.range (2^N))
    {β A M:ℝ}(hβ:0≤β)(hβ1:β≤1)(hA:0<A)(hM:0<M)(hFloor:1≤A*M*(delta N)^β)
    (hHer:∀I:List (ℝ×ℝ),(∀z∈I,delta N≤z.2∧z.2≤1)→
      (I.map (fun z=>z.2^β)).sum≤1/A→
      M≤((S.filter (fun i:ℕ=>∀z∈I,z.2< |delta N*(i:ℝ)-z.1|)).card:ℝ)):
    ∃W⊆S,M≤(W.card:ℝ)∧(W.card:ℝ)≤M+1∧
      ∀a r:ℝ,delta N≤r→((W.filter (fun i:ℕ=>|delta N*(i:ℝ)-a|≤r)).card:ℝ)≤28*A*M*r^β:=by
  obtain ⟨W,hW,hWM,hCap⟩:=wwGlobal_hereditary_dyadic_prune N S hβ hA hM hHer
  have hCeil:⌈M⌉₊≤W.card:=Nat.ceil_le.mpr hWM
  obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq hCeil
  have hVsub:V⊆S:=hV.trans hW
  refine ⟨V,hVsub,by rw [hVc];exact Nat.le_ceil _,by rw [hVc];exact (Nat.ceil_lt_add_one hM.le).le,?_⟩
  apply wwGlobal_dyadic_interval_count N V (hVsub.trans hBox) hβ hβ1 hA.le hM.le hFloor
  intro k hk q hq
  exact (by exact_mod_cast Finset.card_le_card (show V∩wwGlobalDyadicCell k q⊆W∩wwGlobalDyadicCell k q from fun i hi=>Finset.mem_inter.mpr ⟨hV (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩) : (_:ℝ)≤_).trans (hCap k hk q hq)

end
end R532.OS29
