module
public import R532.CFJLZTel.PathExact
public import R532.ActualCFJLZFirstHeavy

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset R532.Decoupling Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem tel_list_sum_le_real {α:Type*}(xs:List α)(f g:α → ℝ)(h:∀x∈xs,f x≤g x):
    (xs.map f).sum≤(xs.map g).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))

def telIntersectRaw (T:BetaFrequencyTree)(P I:FrequencyNode)(F:ℕ → ℂ):ℂ:=
    if T.ancestor I P then rawTree (telTree T) F I.1 I.2 else rawTree (telTree T) F P.1 P.2

theorem telFullTerms_nodup (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    ((telFullTerms T P F χ).map TreeErrorTerm.node).Nodup:=by
  rw [telFullTerms,tel_full_nodes]
  exact tel_fullRoster_nodup T P hP

theorem telFullTerms_length (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    (telFullTerms T P F χ).length≤2*T.Hnat:=by
  rw [←List.length_map (f:=TreeErrorTerm.node) (as:=telFullTerms T P F χ),telFullTerms,tel_full_nodes]
  exact tel_fullRoster_len T P hP

theorem telFullTerms_finset (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    ((telFullTerms T P F χ).map TreeErrorTerm.node).toFinset =
      T.nodes.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty):=by
  rw [telFullTerms,tel_full_nodes]
  ext I
  simp only [List.mem_toFinset,Finset.mem_filter,T.nodes_mem_iff]
  exact tel_fullRoster_mem T P I hP

/-- Original term coefficient and exact intersected descendant sum;
not just arbitrary coefficients satisfying a bound. -/
theorem telActualSummand (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ)(e:TreeErrorTerm)(he:e∈telFullTerms T P F χ):
    e.contribution=(1-χ e.node.1 e.node.2)*
       (telPath T χ e.node e.node.1 T.depth).prod*telIntersectRaw T P e.node F:=by
  have h:=telFullTerms_data T P hP F χ e he
  rw [TreeErrorTerm.contribution,TreeErrorTerm.coefficient,h.2.2.1,
    telFullTerms_exact_path T P hP F χ e he,h.2.2.2.1]
  rfl

/-- Actual equation (2.27), with exactly the valid node family meeting P
and the exact product over strict ancestors. -/
theorem actual_telescoping_227 (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    rawTree (telTree T) F P.1 P.2=
      (telPath T χ P P.1 T.depth).prod*cutoffTree (telTree T) F χ P.1 P.2+
      ∑I∈T.nodes.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),
        (1-χ I.1 I.2)*(telPath T χ I I.1 T.depth).prod*telIntersectRaw T P I F:=by
  have H:=actual_full_telescoping_terms (telTree T) F χ P.1 P.2 (telAncTriples T P χ)
  rw [telAncTriples_cutoffs] at H
  change rawTree (telTree T) F P.1 P.2=_+((telFullTerms T P F χ).map TreeErrorTerm.contribution).sum at H
  rw [H]
  congr 1
  let f:=fun I:FrequencyNode=>(1-χ I.1 I.2)*(telPath T χ I I.1 T.depth).prod*telIntersectRaw T P I F
  rw [←telFullTerms_finset T P hP F χ,List.sum_toFinset f (telFullTerms_nodup T P hP F χ),List.map_map]
  congr 1
  exact List.map_congr_left (fun e he=>telActualSummand T P hP F χ e he)

theorem telSelectedSum (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ)(D:Finset FrequencyNode)(score:FrequencyNode → ℝ)
    (hPos:∀I∈D,0≤score I)
    (hScore:∀I∈D,T.validNode I→(T.nodeInterval I∩T.nodeInterval P).Nonempty→
        ‖telIntersectRaw T P I F‖≤score I):
    (((telFullTerms T P F χ).filter (fun e=>e.node∈D)).map (fun e=>‖e.value‖)).sum≤
      ∑I∈D.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),score I:=by
  let xs:List TreeErrorTerm:=(telFullTerms T P F χ).filter (fun e=>e.node∈D)
  let ns:=xs.map TreeErrorTerm.node
  have hN:ns.Nodup:=(telFullTerms_nodup T P hP F χ).sublist ((show xs.Sublist (telFullTerms T P F χ) from List.filter_sublist).map _)
  have hsub:ns.toFinset⊆D.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty):=by
    intro I hI
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hI)
    have hd:=List.mem_filter.mp he
    have H:=telFullTerms_data T P hP F χ e hd.1
    exact Finset.mem_filter.mpr ⟨by simpa using hd.2,H.2.1⟩
  change (xs.map (fun e=>‖e.value‖)).sum≤_
  calc
    _≤(xs.map (fun e=>score e.node)).sum:=by
      apply tel_list_sum_le_real
      intro e he
      have hd:=List.mem_filter.mp he
      have H:=telFullTerms_data T P hP F χ e hd.1
      rw [H.2.2.2.1]
      exact hScore e.node (by simpa using hd.2) H.1 H.2.1
    _=∑I∈ns.toFinset,score I:=by rw [List.sum_toFinset score hN];simp [ns,List.map_map,Function.comp_def]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _=>hPos x (Finset.mem_filter.mp hx).1)

theorem tel_nonselected_coeff {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι → ℕ)
    (e:ι → X → ℝ)(β Λ θ:ℝ)(z:X)(χ:ℕ → ℕ → ℂ)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(t:TreeErrorTerm)(ht:t∈telFullTerms T P F χ)(hNot:t.node∉firstHeavyNodes T S leaf e β Λ θ z)
    (δ:ℝ)
    (hHigh:∀I,T.validNode I→betaTreeCap T β Λ I.1≤betaTreeMass T S leaf e β Λ I.1 I.2 z→‖χ I.1 I.2‖≤δ)
    (hLow:∀I,T.validNode I→betaTreeMass T S leaf e β Λ I.1 I.2 z≤θ*betaTreeCap T β Λ I.1→‖1-χ I.1 I.2‖≤δ):
    ‖1-t.cutoff‖≤δ∨∃a∈t.strictAncestors,‖a‖≤δ:=by
  have hd:=telFullTerms_data T P hP F χ t ht
  by_cases hL:betaTreeMass T S leaf e β Λ t.node.1 t.node.2 z≤θ*betaTreeCap T β Λ t.node.1
  · exact Or.inl (hd.2.2.1 ▸ hLow t.node hd.1 hL)
  · right
    have hA:∃J∈T.nodes,t.node≠J∧T.ancestor t.node J∧
        betaTreeCap T β Λ J.1≤betaTreeMass T S leaf e β Λ J.1 J.2 z:=by
      by_contra! hn
      apply hNot
      apply Finset.mem_filter.mpr
      refine ⟨(T.nodes_mem_iff _).mpr hd.1,lt_of_not_ge hL,?_⟩
      intro J hJ hne hAnc
      exact hn J hJ hne hAnc
    obtain ⟨J,hJ,hne,hAnc,hMass⟩:=hA
    have hv:=(T.nodes_mem_iff _).mp hJ
    have hl:t.node.1<J.1:=by
      by_contra! hl
      have he:t.node.1=J.1:=le_antisymm hAnc.1 hl
      apply hne
      have h2:J.1-t.node.1=0:=by omega
      exact Prod.ext he (by simpa [h2] using hAnc.2)
    refine ⟨telCut T χ t.node J.1,hd.2.2.2.2.2 J.1 hl hv.1,?_⟩
    rw [telCut_parent T χ hAnc]
    exact hHigh J hv hMass

/-- The full physical cutoff remainder: every nonselected term is
tiny for a literal first-heavy path, and selected intersections are
summed once each. -/
theorem actual_tel_error_227 {ι X:Type*}(T:BetaFrequencyTree)(S:Finset ι)(leaf:ι → ℕ)
    (e:ι → X → ℝ)(β Λ θ:ℝ)(z:X)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ)(δ B:ℝ)(hδ:0≤δ)(hB:0≤B)
    (hχ:∀I,T.validNode I→‖χ I.1 I.2‖≤1∧‖1-χ I.1 I.2‖≤1)
    (hHigh:∀I,T.validNode I→betaTreeCap T β Λ I.1≤betaTreeMass T S leaf e β Λ I.1 I.2 z→‖χ I.1 I.2‖≤δ)
    (hLow:∀I,T.validNode I→betaTreeMass T S leaf e β Λ I.1 I.2 z≤θ*betaTreeCap T β Λ I.1→‖1-χ I.1 I.2‖≤δ)
    (hRaw:∀I,T.validNode I→‖rawTree (telTree T) F I.1 I.2‖≤B)
    (score:FrequencyNode → ℝ)
    (hPos:∀I∈firstHeavyNodes T S leaf e β Λ θ z,0≤score I)
    (hScore:∀I∈firstHeavyNodes T S leaf e β Λ θ z,T.validNode I→
        (T.nodeInterval I∩T.nodeInterval P).Nonempty→‖telIntersectRaw T P I F‖≤score I):
    ‖rawTree (telTree T) F P.1 P.2-
      (telPath T χ P P.1 T.depth).prod*cutoffTree (telTree T) F χ P.1 P.2‖≤
      (2*T.H)*(δ*B)+
      ∑I∈(firstHeavyNodes T S leaf e β Λ θ z).filter
        (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),score I:=by
  let D:=firstHeavyNodes T S leaf e β Λ θ z
  have hN:∀t∈telFullTerms T P F χ,‖1-t.cutoff‖≤1∧∀a∈t.strictAncestors,‖a‖≤1:=by
    intro t ht
    have hd:=telFullTerms_data T P hP F χ t ht
    refine ⟨hd.2.2.1 ▸ (hχ t.node hd.1).2,?_⟩
    intro a ha
    obtain ⟨q,hq,hq',rfl⟩:=hd.2.2.2.2.1 a ha
    let I:=telParentAt T t.node q
    have hA:=telParentAt_ancestor T t.node hq.le
    exact (hχ I (T.ancestor_valid hd.1 hq' hA)).1
  have hSmall:∀t∈telFullTerms T P F χ,t.node∉D→
      ‖1-t.cutoff‖≤δ∨∃a∈t.strictAncestors,‖a‖≤δ:=by
    intro t ht hn
    exact tel_nonselected_coeff T S leaf e β Λ θ z χ P hP F t ht hn δ hHigh hLow
  have hV:∀t∈telFullTerms T P F χ,‖t.value‖≤B:=by
    intro t ht
    have hd:=telFullTerms_data T P hP F χ t ht
    rw [hd.2.2.2.1]
    split_ifs
    · exact hRaw _ hd.1
    · exact hRaw _ hP
  have H:=actual_tree_terms_error (telTree T) F χ P.1 P.2 (telAncTriples T P χ)
    (fun t=>t.node∈D) hδ hB hN hSmall hV
  rw [telAncTriples_cutoffs] at H
  change _≤((telFullTerms T P F χ).length:ℝ)*(δ*B)+_ at H
  have hFilt:List.filter (fun t:TreeErrorTerm=>@decide (t.node∈D) (Classical.propDecidable _)) (telFullTerms T P F χ)=
      List.filter (fun t:TreeErrorTerm=>decide (t.node∈D)) (telFullTerms T P F χ):=by
    congr 1
    funext t
    by_cases h:t.node∈D <;> simp [h]
  change _≤((telFullTerms T P F χ).length:ℝ)*(δ*B)+
    ((List.filter (fun t:TreeErrorTerm=>@decide (t.node∈D) (Classical.propDecidable _)) (telFullTerms T P F χ)).map (fun t=>‖t.value‖)).sum at H
  rw [hFilt] at H
  apply H.trans
  apply add_le_add _ (telSelectedSum T P hP F χ D score hPos hScore)
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ hB)
  have hLen:=telFullTerms_length T P hP F χ
  rw [←T.Hnat_cast]
  exact_mod_cast hLen

end
end R532.CFJLZSelection
