module
public import R532.CFJLZTel.TermData

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset R532.Decoupling
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def telLevels (a b:ℕ):List ℕ:=(List.range' (a+1) (b-a)).reverse

theorem telLevels_mem {a b q:ℕ}(hab:a≤b):q∈telLevels a b↔a<q∧q≤b:=by
  simp only [telLevels,List.mem_reverse,List.mem_range'_1]
  omega

theorem telLevels_split {a b c:ℕ}(hab:a≤b)(hbc:b≤c):
    telLevels a c=telLevels b c++telLevels a b:=by
  unfold telLevels
  have h:=List.range'_append_1 (s:=a+1) (m:=b-a) (n:=c-b)
  rw [show a+1+(b-a)=b+1 by omega,show b-a+(c-b)=c-a by omega] at h
  rw [←h,List.reverse_append]

theorem telLevels_one (r:ℕ):telLevels r (r+1)=[r+1]:=by simp [telLevels]

def telPath (T:BetaFrequencyTree)(χ:ℕ → ℕ → ℂ)(I:FrequencyNode)(a b:ℕ):List ℂ:=
    (telLevels a b).map (telCut T χ I)

theorem telPath_split (T:BetaFrequencyTree)(χ:ℕ → ℕ → ℂ)(I:FrequencyNode){a b c:ℕ}
    (hab:a≤b)(hbc:b≤c):telPath T χ I a c=telPath T χ I b c++telPath T χ I a b:=by
  simp only [telPath,telLevels_split hab hbc,List.map_append]

theorem telPath_ident (T:BetaFrequencyTree)(χ:ℕ → ℕ → ℂ){I J:FrequencyNode}{a b:ℕ}
    (h:T.ancestor I J)(ha:J.1≤a)(hab:a≤b):
    telPath T χ I a b=telPath T χ J a b:=by
  unfold telPath
  apply List.map_congr_left
  intro r hr
  exact telCut_consistent T χ h (ha.trans ((telLevels_mem hab).mp hr).1.le)

theorem tel_desc_exact_path (T:BetaFrequencyTree)(F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    ∀r k (e:TreeErrorTerm),e∈descendantTerms (telTree T) F χ r k →
      e.strictAncestors=telPath T χ e.node e.node.1 r:=by
  intro r
  induction r with
  | zero=>
    intro k e he
    have h:e=⟨(0,k),χ 0 k,[],F k⟩:=by simpa only [descendantTerms,List.mem_singleton] using he
    subst e
    simp [telPath,telLevels]
  | succ r ih=>
    intro k e he
    simp only [descendantTerms,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_map] at he
    rcases he with he|⟨j,hj,e',he',rfl⟩
    · subst e
      simp [telPath,telLevels]
    · change j<T.branching at hj
      have h:=tel_desc_term_data T F χ r (T.child k j) e' he'
      have ha:=T.ancestor_trans h.1 (telChild_ancestor T r k j hj)
      have hI:e'.node.1≤r:=h.1.1
      change χ (r+1) k::e'.strictAncestors=telPath T χ e'.node e'.node.1 (r+1)
      rw [telPath_split T χ e'.node hI (Nat.le_succ _)]
      simp only [telPath,telLevels_one,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
      congr 1
      · exact (telCut_parent T χ ha).symm
      · exact ih (T.child k j) e' he'

theorem telAncTriples_levels (T:BetaFrequencyTree)(P:FrequencyNode)(χ:ℕ → ℕ → ℂ):
    telAncTriples T P χ=(telLevels P.1 T.depth).map
      (fun r=>(r,(telParentAt T P r).2,telCut T χ P r)):=by simp [telAncTriples,telAncRoster,telAncLevels,telLevels,telCut,telParentAt,List.map_map,Function.comp_def]

theorem telAncTriples_cutoffs (T:BetaFrequencyTree)(P:FrequencyNode)(χ:ℕ → ℕ → ℂ):
    (telAncTriples T P χ).map (fun x=>x.2.2)=telPath T χ P P.1 T.depth:=by
  simp only [telAncTriples_levels,telPath,List.map_map,Function.comp_def]

theorem telAncTriples_filter_high (T:BetaFrequencyTree)(P:FrequencyNode)(χ:ℕ → ℕ → ℂ)
    {q:ℕ}(hq:P.1≤q)(hq':q≤T.depth):
    (telAncTriples T P χ).filter (fun x=>decide (q<x.1)) =
      (telLevels q T.depth).map (fun r=>(r,(telParentAt T P r).2,telCut T χ P r)):=by
  rw [telAncTriples_levels,telLevels_split hq hq',List.map_append,List.filter_append]
  have hHigh:((telLevels q T.depth).map (fun r=>(r,(telParentAt T P r).2,telCut T χ P r))).filter
      (fun x=>decide (q<x.1))=(telLevels q T.depth).map
        (fun r=>(r,(telParentAt T P r).2,telCut T χ P r)):=by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hx
    exact decide_eq_true ((telLevels_mem hq').mp hr).1
  have hLow:((telLevels P.1 q).map (fun r=>(r,(telParentAt T P r).2,telCut T χ P r))).filter
      (fun x=>decide (q<x.1))=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hx
    simp only [decide_eq_true_eq]
    exact not_lt_of_ge ((telLevels_mem hq).mp hr).2
  rw [hHigh,hLow,List.append_nil]

theorem telAncTerm_exact_path (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (χ:ℕ → ℕ → ℂ)(a:ℂ)(e:TreeErrorTerm)(he:e∈ancestorTerms a (telAncTriples T P χ)):
    e.strictAncestors=telPath T χ e.node e.node.1 T.depth:=by
  obtain ⟨ys,zs,x,hEq,hNode,hCut,hValue,hPath⟩:=tel_anc_term_prefix _ _ _ he
  have hx:x∈telAncTriples T P χ:=by rw [hEq];simp
  obtain ⟨hV',hn,hA,hχ⟩:=(telAncTriples_mem T P hP χ x).mp hx
  have hA':T.ancestor P e.node:=hNode ▸ hA
  have hOrd:=telAncTriples_order T P χ
  have hF:(telAncTriples T P χ).filter (fun y=>decide (x.1<y.1))=ys:=by
    rw [hEq,List.filter_append,List.filter_cons]
    have hY:ys.filter (fun y=>decide (x.1<y.1))=ys:=by
      apply List.filter_eq_self.mpr
      intro y hy
      exact decide_eq_true (tel_prefix_higher _ _ _ _ _ hEq hOrd hy)
    have hZ:zs.filter (fun y=>decide (x.1<y.1))=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      rw [hEq] at hOrd
      have hy':y.1<x.1:=(List.pairwise_cons.mp (List.pairwise_append.mp hOrd).2.1).1 y hy
      simp only [decide_eq_true_eq]
      omega
    simp [hY,hZ]
  have hY:=telAncTriples_filter_high T P χ hA.1 hV'.1
  rw [hF] at hY
  rw [hPath,hY,List.map_map]
  change telPath T χ P x.1 T.depth=telPath T χ e.node e.node.1 T.depth
  rw [show x.1=e.node.1 by rw [hNode]]
  exact telPath_ident T χ hA' le_rfl (by simpa [hNode] using hV'.1)

theorem telFullTerms_exact_path (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ)(e:TreeErrorTerm)(he:e∈telFullTerms T P F χ):
    e.strictAncestors=telPath T χ e.node e.node.1 T.depth:=by
  simp only [telFullTerms,fullTreeTerms,List.mem_append,List.mem_map] at he
  rcases he with ⟨e',he',rfl⟩|he
  · have h:=tel_desc_term_data T F χ P.1 P.2 e' he'
    change (telAncTriples T P χ).map (fun x=>x.2.2)++e'.strictAncestors=_
    rw [telAncTriples_cutoffs,tel_desc_exact_path T F χ _ _ _ he',
      telPath_split T χ e'.node h.1.1 hP.1,
      telPath_ident T χ h.1 le_rfl hP.1]
  · exact telAncTerm_exact_path T P hP χ _ e he

end
end R532.CFJLZSelection
