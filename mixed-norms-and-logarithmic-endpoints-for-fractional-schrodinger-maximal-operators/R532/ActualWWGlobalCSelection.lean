module
public import R532.ActualWWGlobalCBlock

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact weighted finite pigeonholing on a prescribed range. -/
theorem ww_weighted_range_select {X:Type*}[DecidableEq X](S:Finset X)(f w:X → ℕ)(N:ℕ)(hN:0 < N)
    (hf:∀x∈S,f x < N):
    ∃u < N,(∑x∈S,w x) ≤ N*∑x∈S.filter (fun x=>f x=u),w x:=by
  let W:=fun u=>∑x∈S.filter (fun x=>f x=u),w x
  have he:∑u∈Finset.range N,W u=∑x∈S,w x:=Finset.sum_fiberwise_of_maps_to
    (fun x hx=>Finset.mem_range.mpr (hf x hx)) w
  obtain ⟨u,hu,hM⟩:=ww_weighted_pigeonhole (Finset.range N) (Finset.nonempty_range_iff.mpr hN.ne') W
  rw[he,Finset.card_range] at hM
  exact ⟨u,Finset.mem_range.mp hu,hM⟩

theorem ww_actual_caseC_suffix {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(hN:0 < N)
    (I:Finset (WWBroadIndex G B))(hI:∀i∈I,(H.F i).tag=2):
    ∃u < N,∃I'⊆I,(∑i∈I,H.weight i) ≤ (N:ℝ)*∑i∈I',H.weight i ∧
       (∀i∈I',(H.F i).suffix=u) ∧ (I'.Nonempty  →  Real.sqrt η*(N:ℝ) ≤ (N-u:ℕ)):=by
  let f:=fun i:WWBroadIndex G B=>(H.F i).suffix
  let w:=fun i:WWBroadIndex G B=>(H.F i).prep.R.D.P.card*(H.F i).prep.R.k'
  obtain ⟨u,hu,hM⟩:=ww_weighted_range_select I f w N hN (fun i hi=>((H.F i).caseC (hI i hi)).1)
  let I':=I.filter (fun i=>f i=u)
  refine ⟨u,hu,I',Finset.filter_subset _ _,?_,fun i hi=>(Finset.mem_filter.mp hi).2,?_⟩
  · exact_mod_cast hM
  · intro h
    obtain ⟨i,hi⟩:=h
    have H':=((H.F i).caseC (hI i (Finset.mem_filter.mp hi).1)).2.1
    have he:(H.F i).suffix=u:=(Finset.mem_filter.mp hi).2
    rwa[he] at H'

/-- At an occupied retained row/cell pair of a fixed true suffix,
the genuine local C block is available. No choice of a different
physical line or independent fine carrier is made. -/
theorem ww_actual_caseC_cell {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t g:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)
    (hw:3  ≤  w)(hTotal:n+w=w*N)(hC:0  ≤  C)(hs:0  ≤  s)(hs1:s  ≤  1)(ht:0  ≤  t)(ht2:t  ≤  2)
    (hη:0 < η)(hc:0 < c)(hν:0 < ν)
    (hBox:∀p∈P,inBox (l+n) p)
    (hInc:∀p∈P,∀T∈Y p,incidence (delta (l+n)) C p T∧|gridX (delta (l+n)) T| ≤ 1)
    (u:ℕ)(I:Finset (WWBroadIndex G B))(hI:∀i∈I,(H.F i).tag=2)(hU:∀i∈I,(H.F i).suffix=u)
    (hGain:∀i∈I,g  ≤  c/(32*(2*((C+2)*(2:ℝ)^w+4)+1)*((Nat.log 2 (H.F i).prep.R.k':ℝ)+1))*
        (delta (w*(N-u)))^(-1+ν/4)*(H.F i).prep.R.k')
    (p:GridPoint)(Q:TubeLabel)(hQ:Q∈(H.rows I p).image (coarseLabel n)):
    Nonempty (WWPhysicalCBlock l n (wwActualCDepth n w N u) Q p (P.biUnion Y) ((C+2)*(2:ℝ)^w+11)
      (448*(2*((C+2)*(2:ℝ)^w+4)+1)*(4*(delta (n+w))^(-η))) (min s (min t (2-t))) g):=by
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hQ
  obtain ⟨i,hi,hTi⟩:=Finset.mem_biUnion.mp hT
  have hQ':coarseLabel n T=i.1.val.val:=(H.lift_mem i hTi).2.2
  rw[hQ']
  have H':=ww_actual_caseC_block H hw hTotal hC hs hs1 ht ht2 hη hc hν hBox hInc i (hI i hi) p T hTi
  dsimp only at H'
  rw[hU i hi] at H'
  obtain ⟨C₁⟩:=H'
  refine ⟨⟨C₁.W,C₁.b,C₁.b_pos,C₁.W_pos,(hGain i hi).trans C₁.prod_lower,
    C₁.parent,?_,C₁.dense,C₁.localNC⟩⟩
  have he:(C+2)*(2:ℝ)^w+11=(C+2)*(2:ℝ)^w+4+7:=by ring
  rw[he]
  exact C₁.near

/-- Select one dyadic size of the *actual* restored C blocks
without discarding the measured fine incidence mass indiscriminately.
The resulting rows have literal original fine support, a common
coarse depth, and a common density and local growth constant. -/
theorem ww_actual_C_global_select {l n j M:ℕ}{P:Finset GridPoint}{V:GridPoint → Finset TubeLabel}
    {U:Finset TubeLabel}{C A θ g:ℝ}(hg:0 < g)(hA:0 ≤ A)
    (hV:∀p∈P,V p⊆U)(hM:∀p∈P,((V p).card:ℝ) ≤ M)
    (hBlock:∀p∈P,∀Q∈(V p).image (coarseLabel n),Nonempty (WWPhysicalCBlock l n j Q p U C A θ g)):
    ∃W:GridPoint → TubeLabel → Finset TubeLabel,∃Y:GridPoint → Finset TubeLabel,∃d:ℕ,
      0 < d∧(∀p∈P,Y p⊆V p)∧
      (∑p∈P,((V p).card:ℝ)) ≤ ((Nat.log 2 (U.card:ℕ):ℝ)+1)*∑p∈P,((Y p).card:ℝ)∧
      ∀p∈P,∀Q∈(Y p).image (coarseLabel n),
        (d:ℝ) ≤ (W p Q).card∧((W p Q).card:ℝ) ≤ 2*d ∧
        (∀v∈W p Q,coarseLabel (n-j) v=Q) ∧
        (∀v∈W p Q,incidence (delta (l+(n-j))) C (coarseLabel j p) v∧|gridX (delta (l+(n-j))) v| ≤ 1)∧
        (∀v∈W p Q,g/(2*d) ≤ ((tubeFiber j U v).card:ℝ)) ∧
        ∀x r:ℝ,delta (l+(n-j)) ≤ r → 
        ((W p Q).filter (fun v=>|gridX (delta (l+(n-j))) v-x| ≤ r)).card ≤ A*(2*d)*(r/delta l)^θ:=by
  classical
  let S:=P.biUnion (fun p=>((V p).image (coarseLabel n)).image (fun q=>(p,q)))
  have hS:∀pq∈S,pq.1∈P∧pq.2∈(V pq.1).image (coarseLabel n):=by
    intro pq hpq
    obtain ⟨p,hp,hpq⟩:=Finset.mem_biUnion.mp hpq
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hpq
    exact ⟨hp,hq⟩
  let B:=fun pq:S=>(hBlock pq.val.1 (hS pq.val pq.property).1 pq.val.2 (hS pq.val pq.property).2).some
  let count:=fun pq:S=>(B pq).W.card
  let weight:=fun pq:S=>(wwPhysicalCellRow n V pq.val.2 pq.val.1).card
  have hMax:∀pq:S,count pq ≤ U.card:=by
    intro pq
    let C₁:=B pq
    have hSub:C₁.W⊆U.image (coarseLabel j):=by
      intro v hv
      have hD:=C₁.dense v hv
      obtain ⟨T,hT⟩:=Finset.card_pos.mp (C₁.b_pos.trans_le hD)
      obtain ⟨hTU,he⟩:=Finset.mem_filter.mp hT
      exact Finset.mem_image.mpr ⟨T,hTU,he⟩
    exact (Finset.card_le_card hSub).trans Finset.card_image_le
  let f:=fun pq:S=>Nat.log 2 (count pq)
  obtain ⟨u,hu,hSum⟩:=ww_weighted_range_select (Finset.univ :Finset S) f weight (Nat.log 2 U.card+1) (by omega)
    (fun pq hpq=>Nat.lt_succ_of_le (Nat.log_mono_right (hMax pq)))
  let d:=2^u
  have hd:0 < d:=by dsimp[d];positivity
  let Z:=S.filter (fun pq=>if h:pq∈S then f ⟨pq,h⟩=u else False)
  let W:=fun p q=>if h:(p,q)∈S then (B ⟨(p,q),h⟩).W else ∅
  let Y:=fun p=>(V p).filter (fun T=>(p,coarseLabel n T)∈Z)
  have hY:∀p∈P,Y p⊆V p:=fun _ _=>Finset.filter_subset _ _
  have hMassEq:∀(V':GridPoint → Finset TubeLabel), (∀p∈P,V' p⊆V p) → 
      ∑p∈P,(V' p).card=∑pq∈S,(wwPhysicalCellRow n V' pq.2 pq.1).card:=by
    intro V' hV'
    have h1:∀p∈P,(V' p).card=∑q∈(V p).image (coarseLabel n),(wwPhysicalCellRow n V' q p).card:=by
      intro p hp
      simpa only [wwPhysicalCellRow,Finset.sum_const_nat,mul_one] using
        (Finset.sum_fiberwise_of_maps_to (fun T hT=>Finset.mem_image_of_mem (coarseLabel n) (hV' p hp hT)) (fun _=>1:TubeLabel → ℕ)).symm
    rw[Finset.sum_congr rfl h1]
    unfold S
    rw[Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      exact (Finset.sum_image (g:=fun q=>(p,q)) (f:=fun pq=> (wwPhysicalCellRow n V' pq.2 pq.1).card) (fun q hq q' hq' he=>congrArg Prod.snd he)).symm
    · intro p hp q hq he
      change Disjoint (((V p).image (coarseLabel n)).image (fun q=>(p,q))) (((V q).image (coarseLabel n)).image (fun a=>(q,a)))
      rw[Finset.disjoint_left]
      intro pq hpq hqq
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hpq
      obtain ⟨y,hy,h⟩:=Finset.mem_image.mp hqq
      exact he (congrArg Prod.fst h).symm
  have hFineMass:∑p∈P,(Y p).card=∑pq∈(Finset.univ :Finset S).filter (fun pq=>f pq=u),weight pq:=by
    rw[hMassEq Y hY,←Finset.sum_attach S]
    have he:∀pq:S,(wwPhysicalCellRow n Y pq.val.2 pq.val.1).card=if f pq=u then weight pq else 0:=by
      intro pq
      have hZ: pq.val∈Z↔f pq=u:=by simp[Z,pq.property]
      have hEq:wwPhysicalCellRow n Y pq.val.2 pq.val.1=if f pq=u then wwPhysicalCellRow n V pq.val.2 pq.val.1 else ∅:=by
        by_cases h:f pq=u
        · rw[if_pos h];ext T
          simp only [wwPhysicalCellRow,Y,Finset.mem_filter]
          exact ⟨fun hT=>⟨hT.1.1,hT.2⟩,fun hT=>⟨⟨hT.1,by rw[hT.2];exact hZ.mpr h⟩,hT.2⟩⟩
        · rw[if_neg h]
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro T hT
          obtain ⟨hY,hTQ⟩:=Finset.mem_filter.mp hT
          have hSel: (pq.val.1,coarseLabel n T)∈Z:=(Finset.mem_filter.mp hY).2
          rw[hTQ] at hSel
          exact h (hZ.mp (by simpa using hSel))
      rw[hEq];by_cases h:f pq=u <;> simp[h,weight]
    change (∑pq:S,(wwPhysicalCellRow n Y pq.val.2 pq.val.1).card)=_
    rw[Finset.sum_congr rfl (fun pq hp=>he pq),←Finset.sum_filter]
  have hOrigMass:∑p∈P,(V p).card=∑pq:S,weight pq:=by
    rw[hMassEq V (fun _ _=>Finset.Subset.rfl),←Finset.sum_attach S]
    rfl
  refine ⟨W,Y,d,hd,hY,?_,?_⟩
  · rw[←Nat.cast_sum,←Nat.cast_sum,hOrigMass,hFineMass]
    have HH:((∑pq:S,weight pq):ℝ) ≤ ((Nat.log 2 U.card:ℝ)+1)*((∑pq∈(Finset.univ :Finset S).filter (fun pq=>f pq=u),weight pq):ℝ):=by exact_mod_cast hSum
    simpa only [Nat.cast_sum] using HH
  · intro p hp Q hQ
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hQ
    have hTZ:(p,coarseLabel n T)∈Z:=(Finset.mem_filter.mp hT).2
    have hTS:(p,coarseLabel n T)∈S:=(Finset.mem_filter.mp hTZ).1
    let pq:S:=⟨(p,coarseLabel n T),hTS⟩
    have hF:f pq=u:=by simpa only [dif_pos hTS] using (Finset.mem_filter.mp hTZ).2
    have hPos:0 < count pq:=Finset.card_pos.mpr (B pq).W_pos
    have hLo:d ≤ count pq:=by dsimp[f] at hF;dsimp[d];rw[←hF];exact Nat.pow_log_le_self 2 hPos.ne'
    have hHi:count pq < 2*d:=by
      dsimp[f] at hF
      dsimp[d]
      rw[←hF]
      simpa [d,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (count pq)
    have hWW:W p (coarseLabel n T)=(B pq).W:=by dsimp[W,pq];rw[dif_pos hTS]
    rw[hWW]
    refine ⟨by exact_mod_cast hLo,by exact_mod_cast hHi.le,(B pq).parent,(B pq).near,?_,?_⟩
    · intro v hv
      have hD:(g:ℝ) ≤ ((B pq).b:ℝ)*((B pq).W.card:ℝ):=(B pq).prod_lower
      have hBnd:((B pq).b:ℝ)*((B pq).W.card:ℝ) ≤ ((B pq).b:ℝ)*(2*d):=mul_le_mul_of_nonneg_left (by exact_mod_cast hHi.le) (Nat.cast_nonneg _)
      exact ((div_le_iff₀ (show 0 < 2*(d:ℝ) by positivity)).mpr ((hD.trans hBnd).trans_eq (by ring))).trans (by exact_mod_cast (B pq).dense v hv)
    · intro x r hr
      exact ((B pq).localNC x r hr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hHi.le) hA) (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _))

end
end R532.OS29
