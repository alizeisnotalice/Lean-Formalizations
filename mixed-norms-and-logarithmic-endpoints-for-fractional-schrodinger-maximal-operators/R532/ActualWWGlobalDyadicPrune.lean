module
public import R532.ActualWWGlobalLaminarPrune
public import R532.OS29.ScaleChart

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

def wwGlobalDyadicCell (k q:ℕ):Finset ℕ:=Finset.Ico (q*2^k) ((q+1)*2^k)
def wwGlobalDyadicNodes (N:ℕ):Finset (ℕ×ℕ):=(Finset.range (N+1)).biUnion (fun k=>(Finset.range (2^(N-k))).image (fun q=>(k,q)))
def wwGlobalDyadicFamily (N:ℕ):Finset (Finset ℕ):=(wwGlobalDyadicNodes N).image (fun p=>wwGlobalDyadicCell p.1 p.2)

theorem wwGlobalDyadicCell_card (k q:ℕ):(wwGlobalDyadicCell k q).card=2^k:=by
  unfold wwGlobalDyadicCell
  rw [Nat.card_Ico]
  have H:(q+1)*2^k=q*2^k+2^k:=by ring
  rw [H]
  exact Nat.add_sub_cancel_left _ _

theorem wwGlobalDyadicCell_mem (k q x:ℕ):x∈wwGlobalDyadicCell k q↔x/2^k=q:=by
  rw [wwGlobalDyadicCell,Finset.mem_Ico]
  constructor
  · intro H
    have hh:q≤x/2^k:=(Nat.le_div_iff_mul_le (by positivity)).mpr H.1
    have h':x/2^k<q+1:=(Nat.div_lt_iff_lt_mul (by positivity)).mpr H.2
    omega
  · intro H
    exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mp (by omega),(Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)⟩

theorem wwGlobalDyadicCell_ancestor {k j q:ℕ}(hkj:k≤j):
    wwGlobalDyadicCell k q⊆wwGlobalDyadicCell j (q/2^(j-k)):=by
  intro x hx
  have H: x/2^k=q:=(wwGlobalDyadicCell_mem k q x).mp hx
  apply (wwGlobalDyadicCell_mem _ _ _).mpr
  rw [←H,Nat.div_div_eq_div_mul,←pow_add]
  congr
  omega

theorem wwGlobalDyadicCell_disjoint {k q q':ℕ}(hne:q≠q'):
    Disjoint (wwGlobalDyadicCell k q) (wwGlobalDyadicCell k q'):=by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne (((wwGlobalDyadicCell_mem _ _ _).mp hx).symm.trans ((wwGlobalDyadicCell_mem _ _ _).mp hy))

theorem wwGlobalDyadicFamily_laminar (N:ℕ):
    ∀B∈wwGlobalDyadicFamily N,∀C∈wwGlobalDyadicFamily N,B⊆C∨C⊆B∨Disjoint B C:=by
  intro B hB C hC
  obtain ⟨⟨k,q⟩,hk,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨⟨j,p⟩,hj,rfl⟩:=Finset.mem_image.mp hC
  by_cases h:k≤j
  · by_cases hq:q/2^(j-k)=p
    · exact Or.inl (hq ▸ wwGlobalDyadicCell_ancestor h)
    · exact Or.inr (Or.inr ((wwGlobalDyadicCell_disjoint hq).mono_left (wwGlobalDyadicCell_ancestor h)))
  · have h':j≤k:=by omega
    by_cases hp:p/2^(k-j)=q
    · exact Or.inr (Or.inl (hp ▸ wwGlobalDyadicCell_ancestor h'))
    · exact Or.inr (Or.inr ((wwGlobalDyadicCell_disjoint hp).mono_left (wwGlobalDyadicCell_ancestor h')).symm)

theorem wwGlobalDyadicFamily_member {N k q:ℕ}(hk:k≤N)(hq:q<2^(N-k)):
    wwGlobalDyadicCell k q∈wwGlobalDyadicFamily N:=by
  apply Finset.mem_image.mpr
  refine ⟨(k,q),Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨q,Finset.mem_range.mpr hq,rfl⟩⟩,rfl⟩

theorem wwGlobalDyadicFamily_decompose {N:ℕ}{B:Finset ℕ}(hB:B∈wwGlobalDyadicFamily N):
    ∃k≤N,∃q<2^(N-k),B=wwGlobalDyadicCell k q:=by
  obtain ⟨⟨k,q⟩,h,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨k',hk',h⟩:=Finset.mem_biUnion.mp h
  obtain ⟨q',hq',he⟩:=Finset.mem_image.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨he1,he2⟩:=he
  subst k';subst q'
  exact ⟨k,by simpa using (Nat.le_of_lt_succ (Finset.mem_range.mp hk')),q,Finset.mem_range.mp hq',rfl⟩

theorem wwGlobalDyadicWidth {N k:ℕ}(hk:k≤N):
    delta N*(2:ℝ)^k=delta (N-k):=by
  conv_lhs=>rw [show N=N-k+k by omega,delta_add,mul_assoc,delta_mul_pow,mul_one]

/-- True dyadic cell-family pruning from a hereditary lower on the
actual horizontal indices after deleting ordinary closed intervals.
Each dyadic cell is enclosed in a closed interval of its exact dyadic
width. No all-scale gamma comparison is assumed. -/
theorem wwGlobal_hereditary_dyadic_prune (N:ℕ)(S:Finset ℕ){β A M:ℝ}(hβ:0≤β)(hA:0<A)(hM:0<M)
    (hHer:∀I:List (ℝ×ℝ),(∀z∈I,delta N≤z.2∧z.2≤1)→
      (I.map (fun z=>z.2^β)).sum≤1/A→
      M≤((S.filter (fun i:ℕ=>∀z∈I, z.2< |delta N*(i:ℝ)-z.1|)).card:ℝ)):
    ∃W⊆S,M≤(W.card:ℝ)∧
      ∀k≤N,∀q<2^(N-k),((W∩wwGlobalDyadicCell k q).card:ℝ)≤A*M*(delta (N-k))^β+1:=by
  let F:=wwGlobalDyadicFamily N
  let w:=fun B:Finset ℕ=>(delta N*B.card)^β
  have hw:∀B∈F,0≤w B:=fun _ _=>Real.rpow_nonneg (mul_nonneg (delta_pos _).le (Nat.cast_nonneg _)) _
  have hRect:∀B∈F,∃z:ℝ×ℝ,delta N≤z.2∧z.2≤1∧z.2^β=w B∧
      ∀i∈B,|delta N*(i:ℝ)-z.1|≤z.2:=by
    intro B hB
    obtain ⟨k,hk,q,hq,rfl⟩:=wwGlobalDyadicFamily_decompose hB
    let z:ℝ×ℝ:=(delta N*((q*2^k:ℕ):ℝ),delta (N-k))
    have hW:=wwGlobalDyadicWidth hk
    have hLow:delta N≤z.2:=by
      change delta N≤delta (N-k)
      conv_lhs =>rw [show N=N-k+k by omega]
      exact delta_add_le_left _ _
    refine ⟨z,hLow,delta_le_one _,?_,?_⟩
    · unfold w z
      rw [wwGlobalDyadicCell_card,Nat.cast_pow,Nat.cast_ofNat,hW]
    · intro i hi
      obtain ⟨hi1,hi2⟩:=Finset.mem_Ico.mp hi
      have h1:((q*2^k:ℕ):ℝ)≤ (i:ℝ):=by exact_mod_cast hi1
      have h2:(i:ℝ)<(((q+1)*2^k:ℕ):ℝ):=by exact_mod_cast hi2
      change |delta N*(i:ℝ)-delta N*((q*2^k:ℕ):ℝ)|≤delta (N-k)
      rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h1 (delta_pos _).le))]
      have H:(((q+1)*2^k:ℕ):ℝ)=((q*2^k:ℕ):ℝ)+(2:ℝ)^k:=by push_cast;ring
      rw [H] at h2
      have HH:=mul_lt_mul_of_pos_left h2 (delta_pos N)
      rw [mul_add,hW] at HH
      linarith
  have hRectAll:∀B:Finset ℕ,∃z:ℝ×ℝ,B∈F→delta N≤z.2∧z.2≤1∧z.2^β=w B∧
      ∀i∈B,|delta N*(i:ℝ)-z.1|≤z.2:=by
    intro B
    by_cases h:B∈F
    · obtain ⟨z,hz⟩:=hRect B h
      exact ⟨z,fun _=>hz⟩
    · exact ⟨(0,1),fun hb=>False.elim (h hb)⟩
  choose z hz using hRectAll
  have hH:∀J⊆F,(∑B∈J,w B)≤1/A→M≤((S\(J.biUnion id)).card:ℝ):=by
    intro J hJ hCost
    let I:=J.toList.map z
    have hI:∀a∈I,delta N≤a.2∧a.2≤1:=by
      intro a ha
      obtain ⟨B,hB,rfl⟩:=List.mem_map.mp ha
      exact ⟨(hz B (hJ (Finset.mem_toList.mp hB))).1,(hz B (hJ (Finset.mem_toList.mp hB))).2.1⟩
    have hSum:(I.map (fun a=>a.2^β)).sum=∑B∈J,w B:=by
      dsimp [I]
      rw [List.map_map]
      rw [Finset.sum_map_toList]
      exact Finset.sum_congr rfl (fun B hB=>(hz B (hJ hB)).2.2.1)
    have hS:=hHer I hI (hSum.le.trans hCost)
    have hSub:S.filter (fun i:ℕ=>∀a∈I,a.2< |delta N*(i:ℝ)-a.1|)⊆S\(J.biUnion id):=by
      intro i hi
      obtain ⟨hiS,hiI⟩:=Finset.mem_filter.mp hi
      refine Finset.mem_sdiff.mpr ⟨hiS,?_⟩
      intro hiJ
      obtain ⟨B,hB,hiB⟩:=Finset.mem_biUnion.mp hiJ
      have H:= (hz B (hJ hB)).2.2.2 i hiB
      exact (not_lt_of_ge H) (hiI (z B) (List.mem_map.mpr ⟨B,Finset.mem_toList.mpr hB,rfl⟩))
    exact hS.trans (by exact_mod_cast Finset.card_le_card hSub)
  obtain ⟨W,hW,hWM,hCap⟩:=wwGlobal_hereditary_prune S F w A M hA hM hw (wwGlobalDyadicFamily_laminar N) hH
  refine ⟨W,hW,hWM,?_⟩
  intro k hk q hq
  have H:=hCap _ (wwGlobalDyadicFamily_member hk hq)
  unfold w at H
  rw [wwGlobalDyadicCell_card,Nat.cast_pow,Nat.cast_ofNat,wwGlobalDyadicWidth hk] at H
  exact H

end
end R532.OS29
