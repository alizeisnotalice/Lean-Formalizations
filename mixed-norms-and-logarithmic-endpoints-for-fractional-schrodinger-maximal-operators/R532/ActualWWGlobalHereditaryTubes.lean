module
public import R532.ActualWWGlobalDyadicInterval
public import R532.ActualWWGlobalCoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem wwGlobal_horizontal_coord (T:TubeLabel)(hT:0≤T.1):
    ((T.1.toNat:ℕ):ℝ)=(T.1:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hT

theorem wwGlobal_horizontal_fiber_count (N:ℕ){C:ℝ}(hC:0≤C)(p:GridPoint)(K:Finset TubeLabel)
    (hX:∀T∈K,0≤T.1)(hInc:∀T∈K,incidence (delta N) C p T):
    ∀i∈K.image (fun T=>T.1.toNat),((K.filter (fun T=>T.1.toNat=i)).card:ℝ)≤2*C+1:=by
  intro i hi
  have H:K.filter (fun T=>T.1.toNat=i)=K.filter (fun T=>T.1=(i:ℤ)):=by
    ext T; simp only [Finset.mem_filter];constructor
    · rintro ⟨hT,he⟩
      have h':(T.1.toNat:ℤ)=T.1:=Int.toNat_of_nonneg (hX T hT)
      exact ⟨hT,by omega⟩
    · rintro ⟨hT,he⟩;exact ⟨hT,by rw [he,Int.toNat_natCast]⟩
  rw [H]
  exact tube_intercept_count (delta_pos N) hC p (i:ℤ) K hInc

/-- Actual horizontal projection of the thickened local carrier.
Every lost intercept multiplicity is bounded by the true near-line
condition. The hereditary lower is transferred to the physical
horizontal labels, then actual dyadic saturation supplies all-scale
gamma and a common-mass subfamily. -/
theorem wwGlobal_hereditary_tubes (N:ℕ){C A M θ:ℝ}(hC:0≤C)(hA:0<A)(hM:0<M)(hθ:0≤θ)(hθ1:θ≤1)
    (p:GridPoint)(K:Finset TubeLabel)
    (hX:∀T∈K,0≤T.1∧T.1<gridBase N)
    (hInc:∀T∈K,incidence (delta N) C p T)
    (hFloor:1≤A*M*(delta N)^θ)
    (hHer:∀I:List (ℝ×ℝ),(∀z∈I,delta N≤z.2∧z.2≤1)→
      (I.map (fun z=>z.2^θ)).sum≤1/A→
      M≤((K.filter (fun T=>∀z∈I,z.2< |gridX (delta N) T-z.1|)).card:ℝ)):
    ∃V⊆K, M/(2*C+1)≤(V.card:ℝ)∧(V.card:ℝ)≤M/(2*C+1)+1∧
       Set.InjOn Prod.fst (↑V:Set TubeLabel)∧
       ∀a r:ℝ,delta N≤r→((V.filter (fun T=>|gridX (delta N) T-a|≤r)).card:ℝ)≤28*A*M*r^θ:=by
  let L:=2*C+1
  have hL:1≤L:=by unfold L;linarith
  have hLp:0<L:=by linarith
  let M':=M/L
  let A':=A*L
  have hM':0<M':=div_pos hM hLp
  have hA':0<A':=mul_pos hA hLp
  have hProd:A'*M'=A*M:=by unfold A' M';field_simp [hLp.ne']
  let f:TubeLabel→ℕ:=fun T=>T.1.toNat
  let S:=K.image f
  have hBox:S⊆Finset.range (2^N):=by
    intro i hi
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
    have H:T.1<((2^N:ℕ):ℤ):=by simpa [gridBase] using (hX T hT).2
    exact Finset.mem_range.mpr (by change T.1.toNat<2^N; have Ht:((T.1.toNat:ℕ):ℤ)=T.1:=Int.toNat_of_nonneg (hX T hT).1; exact_mod_cast (Ht ▸ H : ((T.1.toNat:ℕ):ℤ)<((2^N:ℕ):ℤ)))
  have hCoord:∀T∈K,gridX (delta N) T=delta N*(f T:ℝ):=by
    intro T hT
    unfold gridX f
    rw [wwGlobal_horizontal_coord T (hX T hT).1]
  have hHer':∀I:List (ℝ×ℝ),(∀z∈I,delta N≤z.2∧z.2≤1)→
      (I.map (fun z=>z.2^θ)).sum≤1/A'→
      M'≤((S.filter (fun i:ℕ=>∀z∈I,z.2< |delta N*(i:ℝ)-z.1|)).card:ℝ):=by
    intro I hI hBudget
    have hAinv:1/A'≤1/A:=one_div_le_one_div_of_le hA (by unfold A';exact le_mul_of_one_le_right hA.le hL)
    let R:=K.filter (fun T=>∀z∈I,z.2< |gridX (delta N) T-z.1|)
    have hRMass:M≤(R.card:ℝ):=hHer I hI (hBudget.trans hAinv)
    have hRsub:R.image f⊆S.filter (fun i:ℕ=>∀z∈I,z.2< |delta N*(i:ℝ)-z.1|):=by
      intro i hi
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨hTK,hTI⟩:=Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hTK,fun z hz=>by rw [←hCoord T hTK];exact hTI z hz⟩
    have hCount:(R.card:ℝ)≤L*(R.image f).card:=by
      rw [Finset.card_eq_sum_card_image f R,Nat.cast_sum]
      calc
        _≤∑i∈R.image f,L:=by
          apply Finset.sum_le_sum
          intro i hi
          have hI':i∈S:=Finset.image_subset_image (Finset.filter_subset _ _) hi
          exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun T=>f T=i) (Finset.filter_subset _ _)) :
            (_:ℝ)≤_).trans (wwGlobal_horizontal_fiber_count N hC p K (fun T hT=>(hX T hT).1) hInc i hI')
        _=_:=by simp [mul_comm]
    exact (div_le_iff₀ hLp).mpr (hRMass.trans (hCount.trans (by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hRsub) hLp.le)))
  obtain ⟨W,hW,hWmass,hWmax,hWkt⟩:=wwGlobal_hereditary_interval_prune N S hBox hθ hθ1 hA' hM'
    (by rwa [hProd]) hHer'
  have hChoose:∀i∈W,∃T∈K,f T=i:=fun i hi=>Finset.mem_image.mp (hW hi)
  let g:ℕ→TubeLabel:=fun i=>if hi:i∈W then Classical.choose (hChoose i hi) else (0,0)
  have hg:∀i∈W,g i∈K∧f (g i)=i:=by
    intro i hi;unfold g;rw [dif_pos hi];exact Classical.choose_spec (hChoose i hi)
  let V:=W.image g
  have hV:V⊆K:=by
    intro T hT;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT;exact (hg i hi).1
  have hGinj:Set.InjOn g (↑W:Set ℕ):=by
    intro i hi j hj he
    rw [←(hg i hi).2,←(hg j hj).2,he]
  have hVcard:V.card=W.card:=Finset.card_image_of_injOn hGinj
  have hVinj:Set.InjOn f (↑V:Set TubeLabel):=by
    intro T hT U hU hEq
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hU
    rw [(hg i hi).2,(hg j hj).2] at hEq
    rw [hEq]
  refine ⟨V,hV,by rwa [hVcard],by rwa [hVcard],fun T hT U hU he=>hVinj hT hU (congrArg Int.toNat he),?_⟩
  intro a r hr
  let Z:=V.filter (fun T=>|gridX (delta N) T-a|≤r)
  have hSub:Z.image f⊆W.filter (fun i:ℕ=>|delta N*(i:ℝ)-a|≤r):=by
    intro i hi
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hTV,hTr⟩:=Finset.mem_filter.mp hT
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hTV
    refine Finset.mem_filter.mpr ⟨(hg j hj).2.symm ▸ hj,?_⟩
    rwa [←hCoord (g j) (hg j hj).1]
  have hCard:(Z.image f).card=Z.card:=Finset.card_image_of_injOn (fun _ hi _ hj he=>hVinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he)
  calc
    (Z.card:ℝ)≤((W.filter (fun i:ℕ=>|delta N*(i:ℝ)-a|≤r)).card:ℝ):=by rw [←hCard];exact_mod_cast Finset.card_le_card hSub
    _≤28*A'*M'*r^θ:=hWkt a r hr
    _=_:=by rw [mul_assoc 28 A' M',hProd];ring

end
end R532.OS29
