module
public import R532.ActualCFJLZDeleteGroups

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

theorem nonneg_sum_union_le {ι:Type*}[DecidableEq ι](A B:Finset ι)(f:ι → ℝ)(hf:∀i,0 ≤ f i):
    ∑i∈A∪B,f i ≤ (∑i∈A,f i)+(∑i∈B,f i) :=by
  have hEq:(A\B)∪B=A∪B:=by ext i; simp
  have hDis:Disjoint (A\B) B:=Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 hj)
  rw [←hEq,Finset.sum_union hDis]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _=>hf i)) le_rfl

theorem nonneg_sum_biUnion_le {ι ρ:Type*}[DecidableEq ι][DecidableEq ρ](G:Finset ρ)(A:ρ → Finset ι)(f:ι → ℝ)(hf:∀i,0 ≤ f i):
    ∑i∈G.biUnion A,f i  ≤  ∑g∈G,∑i∈A g,f i :=by
  induction G using Finset.induction_on with
  |empty=>simp
  |insert a G ha ih=>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (nonneg_sum_union_le _ _ f hf).trans (add_le_add le_rfl ih)

theorem nonneg_list_toFinset_sum_le {ι:Type*}[DecidableEq ι](l:List ι)(f:ι → ℝ)(hf:∀i,0 ≤ f i):
    ∑i∈l.toFinset,f i  ≤  (l.map f).sum :=by
  induction l with
  |nil=>simp
  |cons a l ih=>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h:a∈l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (by linarith [hf a])
    · rw [Finset.sum_insert h]
      exact add_le_add le_rfl ih

theorem list_sum_levels {ρ:Type*}(l:List ρ)(level:ρ → ℕ)(N:ℕ)(hL:∀j∈l,level j<N)
    (w:ℕ → ℝ):
    (l.map (fun j=>w (level j))).sum=
      ∑r∈Finset.range N,(heavyCount (fun j=>level j=r) l:ℝ)*w r :=by
  induction l with
  |nil=>simp [heavyCount]
  |cons a l ih=>
    have hA:level a∈Finset.range N:=Finset.mem_range.mpr (hL a List.mem_cons_self)
    have hL':∀j∈l,level j<N:=fun j hj=>hL j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons,List.sum_cons,ih hL']
    have hSplit:∀r:ℕ, (heavyCount (fun j=>level j=r) (a::l):ℝ)*w r=
      ((if level a=r then 1 else 0):ℝ)*w r+(heavyCount (fun j=>level j=r) l:ℝ)*w r :=by
      intro r
      by_cases h:level a=r <;> simp [heavyCount,h,add_mul]
    simp_rw [hSplit,Finset.sum_add_distrib]
    congr 1
    rw [show (∑r∈Finset.range N,(if level a=r then 1 else 0:ℝ)*w r)=
      ∑r∈Finset.range N,if r=level a then w (level a) else 0 by
        apply Finset.sum_congr rfl
        intro r hr
        by_cases h:r=level a <;> simp [h,eq_comm]]
    simp [hA]

theorem BetaFrequencyTree.nodeDecode_injective (T:BetaFrequencyTree):Function.Injective T.nodeDecode:=by
  intro x y h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change x/(T.Hnat+1)=y/(T.Hnat+1) at h1
  change x%(T.Hnat+1)=y%(T.Hnat+1) at h2
  calc
    x=x%(T.Hnat+1)+(T.Hnat+1)*(x/(T.Hnat+1)):=(Nat.mod_add_div _ _).symm
    _=y%(T.Hnat+1)+(T.Hnat+1)*(y/(T.Hnat+1)):=by rw [h1,h2]
    _=y:=Nat.mod_add_div _ _

/-- Sum over actual distinct maximal records is bounded by the sum
over their original lists, keeping all multiplicities on the upper
side. -/
theorem actualMaximalRecords_sum_le (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(J:ℕ)
    (D:Finset FrequencyNode)(A:FrequencyNode → ℝ)(q:ℝ)(w:ℕ → ℝ)(hw:∀r,0 ≤ w r):
    ∑I∈actualMaximalRecords T (θ:=θ) (η:=η) hK J D A q,w I.1  ≤ 
      ∑g∈T.groupRoster J, ∑r∈Finset.range (T.depth+1),
        (heavyCount (fun j=>(T.nodeDecode j).1=r)
          (T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)).1:ℝ)*w r :=by
  let B:=actualGroupRecords T (θ:=θ) (η:=η) hK J D A q
  calc
    _ ≤ ∑I∈B,w I.1:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun I _ _=>hw I.1)
    _ ≤ ∑g∈T.groupRoster J,∑I∈((T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)).1.toFinset).image T.nodeDecode,w I.1:=
      by
        unfold B actualGroupRecords
        exact nonneg_sum_biUnion_le (T.groupRoster J) (fun g=>((T.deleteGroup (θ:=θ) (η:=η) hK (actualFrequencyGroup D A q g)).1.toFinset).image T.nodeDecode) (fun I:FrequencyNode=>w I.1) (fun I=>hw I.1)
    _ ≤ _:=by
      apply Finset.sum_le_sum
      intro g hg
      let G:=actualFrequencyGroup D A q g
      let l:List ℕ:=(T.deleteGroup (θ:=θ) (η:=η) hK G).1
      have hL:∀j∈l,(T.nodeDecode j).1<T.depth+1:=by
        intro j hj
        have HH:=heavyDelete_spec T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (T.recordThreshold_nonneg hK) G
        have hR:=T.nodeCodes_valid (HH.2.1 j hj)
        exact Nat.lt_succ_of_le hR.1
      change ∑I∈l.toFinset.image T.nodeDecode,w I.1 ≤ _
      rw [Finset.sum_image (fun a _ b _ h=>T.nodeDecode_injective h)]
      exact (nonneg_list_toFinset_sum_le (ι:=ℕ) l (fun j=>w (T.nodeDecode j).1) (fun j=>hw _)).trans_eq
        (list_sum_levels l (fun j=>(T.nodeDecode j).1) (T.depth+1) hL w)

theorem actualMaximalRecords_budget (T:BetaFrequencyTree){K θ η γ:ℝ}(hK:2 ≤ K)
    (hHK:T.H ≤ K)(hθ:0 ≤ θ)(hη:0<η)(hγ:η<γ)
    (J:ℕ)(D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)(A:FrequencyNode → ℝ)(q:ℝ):
    let F:=actualMaximalRecords T (θ:=θ) (η:=η) (show 0<K by linarith) J D A q
    let B:=25*((T.depth+1:ℕ):ℝ)^2*J*(1+Real.log T.H)
    (F.card:ℝ)  ≤  B*K^η ∧
      ∑I∈F,(1/T.scale I.1)^γ ≤ B*K^(-θ*γ/η) :=by
  dsimp
  let hK0:0<K:=by linarith
  let F:=actualMaximalRecords T (θ:=θ) (η:=η) hK0 J D A q
  let B:=25*((T.depth+1:ℕ):ℝ)^2*J*(1+Real.log T.H)
  have hCard:((T.groupRoster J).card:ℝ)=25*(T.depth+1:ℕ)*J:=by
    simp [BetaFrequencyTree.groupRoster,Finset.card_product,Finset.card_range]
    ring
  have hG (g:GroupIndex):∀I∈actualFrequencyGroup D A q g,T.validNode I ∧ I.1=g.1:=
    fun I hi=>⟨hD I (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩
  have hSum (w:ℕ → ℝ)(hw:∀r,0 ≤ w r)(C:ℝ)
      (hC:∀g r,(heavyCount (fun j=>(T.nodeDecode j).1=r)
        (T.deleteGroup (θ:=θ) (η:=η) hK0 (actualFrequencyGroup D A q g)).1:ℝ)*w r  ≤  C):
      ∑I∈F,w I.1  ≤  (T.groupRoster J).card*(T.depth+1:ℕ)*C:=by
    apply (actualMaximalRecords_sum_le T hK0 J D A q w hw).trans
    calc
      _ ≤ ∑g∈T.groupRoster J,∑r∈Finset.range (T.depth+1), C:=
        Finset.sum_le_sum (fun g hg=>Finset.sum_le_sum (fun r hr=>hC g r))
      _=_:=by simp [nsmul_eq_mul];ring
  constructor
  · have H:=hSum (fun _=>1) (by norm_num) ((1+Real.log T.H)*K^η)
      (fun g r=>by simpa only [mul_one] using
        (T.deleteGroup_perScale_budget hK hHK hθ hη hγ (actualFrequencyGroup D A q g) g.1 (hG g) r).1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,hCard] at H
    apply H.trans_eq
    ring
  · have H:=hSum (fun r=>(1/T.scale r)^γ) (fun r=>Real.rpow_nonneg (div_nonneg (by norm_num) (T.scale_pos r).le) _)
      ((1+Real.log T.H)*K^(-θ*γ/η))
      (fun g r=>(T.deleteGroup_perScale_budget hK hHK hθ hη hγ (actualFrequencyGroup D A q g) g.1 (hG g) r).2)
    apply H.trans_eq
    rw [hCard]
    ring

end R532.CFJLZSelection
