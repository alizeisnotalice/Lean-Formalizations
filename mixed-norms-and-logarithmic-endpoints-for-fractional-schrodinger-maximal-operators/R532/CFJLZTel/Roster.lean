module
public import R532.ActualCFJLZTreeDeletion
public import R532.ActualCFJLZTelescopingTerms
public import R532.ActualCFJLZUncappedPath

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def telTree (T:BetaFrequencyTree):R532.Decoupling.CFJLZTree:=
  ⟨T.branching,T.branching_ge,T.depth⟩

def telDescRoster (T:BetaFrequencyTree):ℕ → ℕ → List FrequencyNode
  | 0,k=>[(0,k)]
  | r+1,k=>(r+1,k)::(List.range T.branching).flatMap (fun j=>telDescRoster T r (T.child k j))

def telParentAt (T:BetaFrequencyTree)(I:FrequencyNode)(r:ℕ):FrequencyNode:=
  (r,I.2/T.branching^(r-I.1))

theorem telParentAt_ancestor (T:BetaFrequencyTree)(I:FrequencyNode){r:ℕ}(hr:I.1≤r):
    T.ancestor I (telParentAt T I r):=⟨hr,rfl⟩

theorem telParentAt_eq (T:BetaFrequencyTree){I J:FrequencyNode}(h:T.ancestor I J):
    telParentAt T I J.1=J:=Prod.ext rfl h.2

theorem telChild_ancestor (T:BetaFrequencyTree)(r k j:ℕ)(hj:j<T.branching):
    T.ancestor (r,T.child k j) (r+1,k):=by
  have hp:0<T.branching:=by have:=T.branching_ge;omega
  refine ⟨by simp,?_⟩
  change (T.branching*k+j)/T.branching^((r+1)-r)=k
  rw [show r+1-r=1 by omega,pow_one,Nat.mul_add_div hp,Nat.div_eq_of_lt hj,add_zero]

theorem tel_child_factor (T:BetaFrequencyTree){I:FrequencyNode}{r k:ℕ}
    (h:T.ancestor I (r+1,k))(hi:I.1≤r):
    ∃j<T.branching,T.ancestor I (r,T.child k j):=by
  let q:=I.2/T.branching^(r-I.1)
  have hp:0<T.branching:=by have:=T.branching_ge;omega
  have hq:q/T.branching=k:=by
    dsimp [q]
    rw [Nat.div_div_eq_div_mul,←pow_succ,show r-I.1+1=r+1-I.1 by omega]
    exact h.2
  refine ⟨q%T.branching,Nat.mod_lt _ hp,hi,?_⟩
  change q=T.branching*k+q%T.branching
  have H:=Nat.mod_add_div q T.branching
  rw [hq] at H
  omega

theorem tel_desc_mem (T:BetaFrequencyTree)(I:FrequencyNode):
    ∀r k,I∈telDescRoster T r k ↔ T.ancestor I (r,k):=by
  intro r
  induction r with
  | zero=>
    intro k
    constructor
    · intro h
      have he:I=(0,k):=by simpa [telDescRoster] using h
      rw [he]; exact T.ancestor_refl _
    · intro h
      have hr:I.1=0:=by have:=h.1;omega
      have hk:I.2=k:=by simpa [hr] using h.2
      have he:I=(0,k):=Prod.ext hr hk
      simp [telDescRoster,he]
  | succ r ih=>
    intro k
    simp only [telDescRoster,List.mem_cons,List.mem_flatMap,List.mem_range]
    simp_rw [ih]
    constructor
    · rintro (rfl|⟨j,hj,h⟩)
      · exact T.ancestor_refl _
      · exact T.ancestor_trans h (telChild_ancestor T r k j hj)
    · intro h
      by_cases hI:I.1=r+1
      · left
        have hq:I.2=k:=by simpa [hI] using h.2
        exact Prod.ext hI hq
      · right
        exact tel_child_factor T h (by have:=h.1;omega)

theorem telChild_unique (T:BetaFrequencyTree){r k j l:ℕ}
    {I:FrequencyNode}(hI:T.ancestor I (r,T.child k j))(hJ:T.ancestor I (r,T.child k l)):
    j=l:=by
  have he:=hI.2.symm.trans hJ.2
  change T.branching*k+j=T.branching*k+l at he
  omega

theorem tel_desc_nodup (T:BetaFrequencyTree):∀r k,(telDescRoster T r k).Nodup:=by
  intro r
  induction r with
  | zero=>intro k;simp [telDescRoster]
  | succ r ih=>
    intro k
    rw [telDescRoster,List.nodup_cons,List.nodup_flatMap]
    refine ⟨?_,fun j _=>ih _,?_⟩
    · simp only [List.mem_flatMap,List.mem_range,not_exists,not_and]
      intro j hj h
      have H:=((tel_desc_mem T (r+1,k) r (T.child k j)).mp h).1
      omega
    · apply (List.nodup_range).imp
      intro j l hne
      intro I hI hJ
      exact hne (telChild_unique T ((tel_desc_mem T I r (T.child k j)).mp hI)
        ((tel_desc_mem T I r (T.child k l)).mp hJ))

theorem tel_list_sum_le (xs:List ℕ)(f:ℕ→ℕ)(B:ℕ)(h:∀j∈xs,f j≤B):
    (xs.map f).sum≤xs.length*B:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have h1:=h x (by simp)
    have h2:=ih (fun j hj=>h j (by simp [hj]))
    omega

theorem tel_desc_len (T:BetaFrequencyTree):∀r k,(telDescRoster T r k).length+1≤2*T.branching^r:=by
  intro r
  induction r with
  | zero=>intro k;simp [telDescRoster]
  | succ r ih=>
    intro k
    rw [telDescRoster,List.length_cons,List.length_flatMap,pow_succ]
    have hp:1≤T.branching:=by have:=T.branching_ge;omega
    have H:∀j∈List.range T.branching,(telDescRoster T r (T.child k j)).length≤2*T.branching^r-1:=
      fun j _=>by have:=ih (T.child k j);omega
    have hSum:((List.range T.branching).map
      (fun j=>(telDescRoster T r (T.child k j)).length)).sum≤T.branching*(2*T.branching^r-1):=by
      simpa using tel_list_sum_le (List.range T.branching) _ _ H
    have hpow:1≤T.branching^r:=Nat.one_le_pow _ _ hp
    have he:T.branching*(2*T.branching^r-1)+T.branching=T.branching*(2*T.branching^r):=by
      calc
        _=T.branching*(2*T.branching^r-1)+T.branching*1:=by simp
        _=_:=by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have hB:=T.branching_ge
    nlinarith only [hSum,he,hB]

/-- Root-first ordered actual strict ancestor path. -/
def telAncLevels (T:BetaFrequencyTree)(P:FrequencyNode):List ℕ:=
  (List.range' (P.1+1) (T.depth-P.1)).reverse

def telAncRoster (T:BetaFrequencyTree)(P:FrequencyNode):List FrequencyNode:=
  (telAncLevels T P).map (telParentAt T P)

def telAncTriples (T:BetaFrequencyTree)(P:FrequencyNode)(χ:ℕ → ℕ → ℂ):List (ℕ × ℕ × ℂ):=
  (telAncRoster T P).map (fun I=>(I.1,I.2,χ I.1 I.2))

theorem telAncLevels_mem (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)(r:ℕ):
    r∈telAncLevels T P ↔ P.1<r ∧ r≤T.depth:=by
  simp only [telAncLevels,List.mem_reverse,List.mem_range'_1]
  have:=hP.1
  omega

theorem telAncRoster_mem (T:BetaFrequencyTree)(P I:FrequencyNode)(hP:T.validNode P):
    I∈telAncRoster T P ↔ T.validNode I ∧ P≠I ∧ T.ancestor P I:=by
  simp only [telAncRoster,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    have hR:=(telAncLevels_mem T P hP r).mp hr
    have hA:=telParentAt_ancestor T P hR.1.le
    refine ⟨T.ancestor_valid hP hR.2 hA,?_,hA⟩
    intro he
    have H:=congrArg Prod.fst he
    change P.1=r at H
    omega
  · rintro ⟨hI,hn,h⟩
    refine ⟨I.1,(telAncLevels_mem T P hP I.1).mpr ⟨?_,hI.1⟩,telParentAt_eq T h⟩
    by_contra! he
    have h1:P.1=I.1:=le_antisymm h.1 he
    apply hn
    apply Prod.ext h1
    have hh:I.1-P.1=0:=by omega
    simpa [hh] using h.2

theorem telAncRoster_nodup (T:BetaFrequencyTree)(P:FrequencyNode):
    (telAncRoster T P).Nodup:=by
  unfold telAncRoster telAncLevels
  apply List.Nodup.map (f:=telParentAt T P)
  · intro x y h
    exact congrArg Prod.fst h
  · simpa only [List.nodup_reverse] using List.nodup_range' (s:=P.1+1) (n:=T.depth-P.1)

theorem telAncRoster_order (T:BetaFrequencyTree)(P:FrequencyNode):
    (telAncRoster T P).Pairwise (fun I J=>J.1<I.1):=by
  unfold telAncRoster telAncLevels
  simp only [List.pairwise_map,List.pairwise_reverse,telParentAt]
  exact List.pairwise_lt_range'

theorem tel_desc_nodes (T:BetaFrequencyTree)(F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    ∀r k,(R532.Decoupling.descendantTerms (telTree T) F χ r k).map
      R532.Decoupling.TreeErrorTerm.node=telDescRoster T r k:=by
  intro r
  induction r with
  | zero=>intro k;rfl
  | succ r ih=>
    intro k
    simp only [R532.Decoupling.descendantTerms,telDescRoster,List.map_cons,List.map_flatMap,List.map_map,
      Function.comp_def,telTree,R532.Decoupling.CFJLZTree.child]
    congr 1
    apply congrArg (fun g=> (List.range T.branching).flatMap g)
    funext j
    exact ih (T.branching*k+j)

theorem tel_anc_nodes (a:ℂ)(xs:List (ℕ × ℕ × ℂ)):
    (R532.Decoupling.ancestorTerms a xs).map R532.Decoupling.TreeErrorTerm.node=
      xs.map (fun x=>(x.1,x.2.1)):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    obtain ⟨r,k,c⟩:=x
    simp only [R532.Decoupling.ancestorTerms,List.map_cons,List.map_map,Function.comp_def,ih]

theorem tel_full_nodes (T:BetaFrequencyTree)(P:FrequencyNode)(F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    (R532.Decoupling.fullTreeTerms (telTree T) F χ P.1 P.2 (telAncTriples T P χ)).map
      R532.Decoupling.TreeErrorTerm.node=telDescRoster T P.1 P.2++telAncRoster T P:=by
  rw [R532.Decoupling.fullTreeTerms,List.map_append,tel_anc_nodes]
  simp only [List.map_map,Function.comp_def,telAncTriples,List.map_id_fun,Prod.mk.eta]
  rw [←tel_desc_nodes T F χ P.1 P.2]
  simp

theorem tel_desc_valid (T:BetaFrequencyTree){I P:FrequencyNode}
    (hP:T.validNode P)(hA:T.ancestor I P):T.validNode I:=by
  refine ⟨hA.1.trans hP.1,?_⟩
  have hp:0<T.branching^ (P.1-I.1):=pow_pos (by have:=T.branching_ge;omega) _
  have hLt:I.2<(P.2+1)*T.branching^(P.1-I.1):=(Nat.div_lt_iff_lt_mul hp).mp (by rw [hA.2];omega)
  have he:T.nodeCount I.1=T.nodeCount P.1*T.branching^(P.1-I.1):=by
    unfold BetaFrequencyTree.nodeCount
    rw [←pow_add]
    congr 1
    have:=hA.1
    have:=hP.1
    omega
  rw [he]
  exact hLt.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hP.2))

theorem tel_fullRoster_nodup (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P):
    (telDescRoster T P.1 P.2++telAncRoster T P).Nodup:=by
  rw [List.nodup_append]
  refine ⟨tel_desc_nodup T _ _,telAncRoster_nodup T P,?_⟩
  intro I hI J hJ he
  subst J
  have hd:=(tel_desc_mem T I _ _).mp hI
  have ha:=(telAncRoster_mem T P I hP).mp hJ
  exact ha.2.1 (T.ancestor_antisymm ha.2.2 hd)

theorem tel_fullRoster_mem (T:BetaFrequencyTree)(P I:FrequencyNode)(hP:T.validNode P):
    I∈telDescRoster T P.1 P.2++telAncRoster T P ↔
      T.validNode I ∧ (T.nodeInterval I∩T.nodeInterval P).Nonempty:=by
  rw [List.mem_append,tel_desc_mem,telAncRoster_mem T P I hP]
  constructor
  · rintro (h|⟨hI,hn,h⟩)
    · exact ⟨tel_desc_valid T hP h,⟨T.center I.1 I.2,T.center_mem_interval _ _,T.ancestor_interval h hP.1 (T.center_mem_interval _ _)⟩⟩
    · exact ⟨hI,⟨T.center P.1 P.2,T.ancestor_interval h hI.1 (T.center_mem_interval _ _),T.center_mem_interval _ _⟩⟩
  · rintro ⟨hI,hInt⟩
    rcases T.node_laminar hI.1 hP.1 with h|h|h
    · exact Or.inl h
    · by_cases he:P=I
      · exact Or.inl (he ▸ T.ancestor_refl P)
      · exact Or.inr ⟨hI,he,h⟩
    · obtain ⟨x,hx⟩:=hInt
      exact (Set.disjoint_left.mp h hx.1 hx.2).elim

theorem tel_root_ancestor (T:BetaFrequencyTree){I:FrequencyNode}(hI:T.validNode I):
    T.ancestor I (T.depth,0):=by
  refine ⟨hI.1,Nat.div_eq_of_lt ?_⟩
  exact hI.2

theorem tel_fullRoster_len (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P):
    (telDescRoster T P.1 P.2++telAncRoster T P).length≤2*T.Hnat:=by
  let xs:=telDescRoster T P.1 P.2++telAncRoster T P
  let ys:=telDescRoster T T.depth 0
  have hsub:xs.toFinset⊆ys.toFinset:=by
    intro I hI
    rw [List.mem_toFinset] at hI ⊢
    exact (tel_desc_mem T I _ _).mpr (tel_root_ancestor T ((tel_fullRoster_mem T P I hP).mp hI).1)
  have hCard:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (tel_fullRoster_nodup T P hP),
      List.toFinset_card_of_nodup (tel_desc_nodup T _ _)] at hCard
  exact hCard.trans (Nat.le_of_succ_le (tel_desc_len T _ _))

end
end R532.CFJLZSelection
