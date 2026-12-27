module

public import R339.ActualRetained
public import R339.CSWZLiteralProjection

/-! ## R339.FrostmanTreeCore -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

abbrev Node(D:ℕ):=Σn:ℕ,Fin n→Word D
def nodeOf {D:ℕ}(ω:Paths D)(n:ℕ):Node D:=⟨n,fun i=>ω i.val⟩
def nodeExtend {D:ℕ}(v:Node D):Paths D:=pathExtend v.2
def nodeCylinder {D:ℕ}(v:Node D):Set (Paths D):=
  {ω|∀i:Fin v.1,ω i.val=v.2 i}
def Ancestor {D:ℕ}(u v:Node D):Prop:=
  ∃h:u.1≤v.1,∀i:Fin u.1,u.2 i=v.2 ⟨i.val,i.isLt.trans_le h⟩
def StrictAncestor {D:ℕ}(u v:Node D):Prop:=Ancestor u v∧u.1<v.1

lemma nodeExtend_mem {D:ℕ}(v:Node D):nodeExtend v∈nodeCylinder v:=by
  intro i
  simp [nodeExtend,pathExtend,i.isLt]
lemma nodeOf_mem {D:ℕ}(ω:Paths D)(n:ℕ):ω∈nodeCylinder (nodeOf ω n):=fun _=>rfl
lemma nodeOf_eq_of_mem {D:ℕ}{v:Node D}{ω:Paths D}(h:ω∈nodeCylinder v):
    nodeOf ω v.1=v:=by
  cases v with | mk n w =>
  change (⟨n,fun i:Fin n=>ω i.val⟩:Node D)=⟨n,w⟩
  congr 1
  exact funext h
lemma nodeCylinder_prefix {D:ℕ}(v:Node D):
    nodeCylinder v=prefixCylinder v.1 (nodeExtend v):=by
  ext ω
  constructor
  · intro h j hj
    have H:=h ⟨j,hj⟩
    simpa [nodeExtend,pathExtend,hj] using H
  · intro h i
    have H:=h i.val i.isLt
    simpa [nodeExtend,pathExtend,i.isLt] using H
lemma nodeCylinder_open {D:ℕ}(v:Node D):IsOpen (nodeCylinder v):=by rw [nodeCylinder_prefix];exact prefixCylinder_open _ _
lemma nodeCylinder_closed {D:ℕ}(v:Node D):IsClosed (nodeCylinder v):=by
  have H:nodeCylinder v=⋂i:Fin v.1,{ω:Paths D|ω i.val=v.2 i}:=by ext ω;simp [nodeCylinder]
  rw [H]
  exact isClosed_iInter fun i=>isClosed_eq (continuous_apply i.val) continuous_const
lemma nodeCylinder_measurable {D:ℕ}(v:Node D):MeasurableSet (nodeCylinder v):=(nodeCylinder_closed v).measurableSet
lemma ancestor_subset {D:ℕ}{u v:Node D}(h:Ancestor u v):nodeCylinder v⊆nodeCylinder u:=by
  obtain ⟨hle,hEq⟩:=h
  intro ω hω i
  exact (hω ⟨i.val,i.isLt.trans_le hle⟩).trans (hEq i).symm
lemma ancestor_of_common {D:ℕ}{u v:Node D}{ω:Paths D}(hu:ω∈nodeCylinder u)(hv:ω∈nodeCylinder v)
    (hle:u.1≤v.1):Ancestor u v:=⟨hle,fun i=>(hu i).symm.trans (hv ⟨i.val,i.isLt.trans_le hle⟩)⟩
lemma ancestor_refl {D:ℕ}(v:Node D):Ancestor v v:=ancestor_of_common (nodeExtend_mem v) (nodeExtend_mem v) le_rfl
lemma ancestor_trans {D:ℕ}{u v w:Node D}(hu:Ancestor u v)(hv:Ancestor v w):Ancestor u w:=
  ancestor_of_common (ancestor_subset hu (ancestor_subset hv (nodeExtend_mem w))) (nodeExtend_mem w)
    (hu.choose.trans hv.choose)
lemma ancestor_eq_of_len {D:ℕ}{u v:Node D}(h:Ancestor u v)(he:u.1=v.1):u=v:=by
  have hu:=nodeOf_eq_of_mem (ancestor_subset h (nodeExtend_mem v))
  have hv:=nodeOf_eq_of_mem (nodeExtend_mem v)
  rw [he] at hu
  exact hu.symm.trans hv
lemma ancestors_finite {D:ℕ}(v:Node D):{u:Node D|Ancestor u v}.Finite:=by
  refine ((Finset.range (v.1+1)).image (nodeOf (nodeExtend v))).finite_toSet.subset ?_
  intro u hu
  exact Finset.mem_image.mpr ⟨u.1,Finset.mem_range.mpr (Nat.lt_succ_of_le hu.choose),
    nodeOf_eq_of_mem (ancestor_subset hu (nodeExtend_mem v))⟩
lemma strictAncestor_trans {D:ℕ}{u v w:Node D}(hu:StrictAncestor u v)(hv:Ancestor v w):StrictAncestor u w:=
  ⟨ancestor_trans hu.1 hv,hu.2.trans_le hv.choose⟩

def rootNode (D:ℕ):Node D:=⟨0,Fin.elim0⟩
lemma rootCylinder (D:ℕ):nodeCylinder (rootNode D)=univ:=by ext ω;simp [nodeCylinder,rootNode]
lemma root_ancestor {D:ℕ}(v:Node D):Ancestor (rootNode D) v:=⟨Nat.zero_le _,fun i=>Fin.elim0 i⟩

def coverSet {D:ℕ}(T:Set (Node D)):Set (Paths D):=⋃v∈T,nodeCylinder v
lemma coverSet_open {D:ℕ}(T:Set (Node D)):IsOpen (coverSet T):=
  isOpen_biUnion fun v _=>nodeCylinder_open v
lemma coverSet_mono {D:ℕ}{T U:Set (Node D)}(h:T⊆U):coverSet T⊆coverSet U:=by
  intro ω hω
  obtain ⟨v,hv⟩:=mem_iUnion.mp hω
  obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨h hvT,hvω⟩⟩
lemma coverSet_union {D:ℕ}(T U:Set (Node D)):coverSet (T∪U)=coverSet T∪coverSet U:=by
  ext ω
  simp only [coverSet,Set.mem_union,Set.mem_iUnion]
  constructor
  · rintro ⟨v,hv,hω⟩
    rcases hv with h|h
    · exact Or.inl ⟨v,h,hω⟩
    · exact Or.inr ⟨v,h,hω⟩
  · rintro (⟨v,hv,hω⟩|⟨v,hv,hω⟩)
    · exact ⟨v,Or.inl hv,hω⟩
    · exact ⟨v,Or.inr hv,hω⟩

def minimalCover {D:ℕ}(T:Set (Node D)):Set (Node D):={v∈T|¬∃u∈T,StrictAncestor u v}
lemma minimalCover_subset {D:ℕ}(T:Set (Node D)):minimalCover T⊆T:=fun _ h=>h.1
lemma minimalCover_ancestor {D:ℕ}(T:Set (Node D)){v:Node D}(hv:v∈T):
    ∃u∈minimalCover T,Ancestor u v:=by
  let L:ℕ→Prop:=fun l=>∃u∈T,u.1=l∧Ancestor u v
  have he:∃l,L l:=⟨v.1,v,hv,rfl,ancestor_refl v⟩
  obtain ⟨u,hu,huLen,huA⟩:=Nat.find_spec he
  refine ⟨u,⟨hu,?_⟩,huA⟩
  rintro ⟨w,hw,hA⟩
  have H: L w.1:=⟨w,hw,rfl,ancestor_trans hA.1 huA⟩
  exact not_le_of_gt (hA.2.trans_eq huLen) (Nat.find_min' he H)
lemma minimalCover_cover {D:ℕ}(T:Set (Node D)):coverSet (minimalCover T)=coverSet T:=by
  refine subset_antisymm (coverSet_mono (minimalCover_subset T)) ?_
  intro ω hω
  obtain ⟨v,hv⟩:=mem_iUnion.mp hω
  obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
  obtain ⟨u,hu,hA⟩:=minimalCover_ancestor T hvT
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,ancestor_subset hA hvω⟩⟩
lemma minimalCover_antichain {D:ℕ}(T:Set (Node D)){u v:Node D}(hu:u∈minimalCover T)(hv:v∈minimalCover T)
    (hA:Ancestor u v):u=v:=by
  apply ancestor_eq_of_len hA
  apply le_antisymm hA.choose
  by_contra! h
  exact hv.2 ⟨u,hu.1,hA,h⟩

def coverCost {D:ℕ}(q:ℝ≥0∞)(T:Set (Node D)):ℝ≥0∞:=∑'v:Node D,if v∈T then q^v.1 else 0
lemma coverCost_mono {D:ℕ}(q:ℝ≥0∞){T U:Set (Node D)}(h:T⊆U):coverCost q T≤coverCost q U:=by
  apply ENNReal.tsum_le_tsum
  intro v
  by_cases hv:v∈T
  · simp [hv,h hv]
  · simp [hv]
lemma coverCost_singleton {D:ℕ}(q:ℝ≥0∞)(v:Node D):coverCost q {v}=q^v.1:=by
  unfold coverCost
  simp only [Set.mem_singleton_iff]
  rw [tsum_eq_single v]
  · simp
  · intro w hw;simp [hw]
lemma coverCost_empty {D:ℕ}(q:ℝ≥0∞):coverCost (D:=D) q ∅=0:=by simp [coverCost]
lemma coverCost_union_inter {D:ℕ}(q:ℝ≥0∞)(T U:Set (Node D)):
    coverCost q (T∪U)+coverCost q (T∩U)=coverCost q T+coverCost q U:=by
  unfold coverCost
  rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
  apply tsum_congr
  intro v
  by_cases ht:v∈T <;> by_cases hu:v∈U <;> simp [ht,hu]
def capacity {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):ℝ≥0∞:=⨅ (T:Set (Node D)) (_:E⊆coverSet T),coverCost q T
lemma capacity_le_coverCost {D:ℕ}(q:ℝ≥0∞){E:Set (Paths D)}{T:Set (Node D)}(h:E⊆coverSet T):
    capacity q E≤coverCost q T:=iInf_le_of_le T (iInf_le _ h)
lemma capacity_mono {D:ℕ}(q:ℝ≥0∞){E F:Set (Paths D)}(h:E⊆F):capacity q E≤capacity q F:=by
  exact le_iInf fun T=>le_iInf fun hT=>capacity_le_coverCost q (h.trans hT)
lemma capacity_le_one {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):capacity q E≤1:=by
  have H:E⊆coverSet ({rootNode D}:Set (Node D)):=by
    intro ω _
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨rfl,rootCylinder D ▸ mem_univ _⟩⟩
  exact (capacity_le_coverCost q H).trans_eq (by rw [coverCost_singleton];exact pow_zero q)
lemma capacity_finite {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):capacity q E≠⊤:=ne_top_of_le_ne_top (by simp) (capacity_le_one q E)
lemma capacity_empty {D:ℕ}(q:ℝ≥0∞):capacity (D:=D) q ∅=0:=le_antisymm
  ((capacity_le_coverCost q (T:=∅) (empty_subset _)).trans_eq (coverCost_empty q)) (zero_le)
lemma capacity_exists_cover {D:ℕ}(q:ℝ≥0∞){E:Set (Paths D)}{a:ℝ≥0∞}(h:capacity q E<a):
    ∃T:Set (Node D),E⊆coverSet T∧coverCost q T<a:=by
  unfold capacity at h
  simpa only [iInf_lt_iff,exists_prop] using h
end
end R339.Frostman

end

/-! ## R339.FrostmanCapacitySubmodular -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma coverCost_union_disjoint {D:ℕ}(q:ℝ≥0∞){T U:Set (Node D)}(h:Disjoint T U):
    coverCost q (T∪U)=coverCost q T+coverCost q U:=by
  have H:=coverCost_union_inter q T U
  rw [Set.disjoint_iff_inter_eq_empty.mp h,coverCost_empty,add_zero] at H
  exact H
lemma capacity_outer_approx {D:ℕ}(q:ℝ≥0∞){E:Set (Paths D)}{a:ℝ≥0∞}(h:capacity q E<a):
    ∃U:Set (Paths D),IsOpen U∧E⊆U∧capacity q U<a:=by
  obtain ⟨T,hT,hcost⟩:=capacity_exists_cover q h
  exact ⟨coverSet T,coverSet_open T,hT,(capacity_le_coverCost q le_rfl).trans_lt hcost⟩

def intersectionCover {D:ℕ}(T U:Set (Node D)):Set (Node D):=
  ((T∪U)\minimalCover (T∪U))∪(T∩U)
lemma intersectionCover_covers {D:ℕ}(T U:Set (Node D)):
    coverSet T∩coverSet U⊆coverSet (intersectionCover T U):=by
  intro ω hω
  obtain ⟨u,hu⟩:=mem_iUnion.mp hω.1
  obtain ⟨huT,huω⟩:=mem_iUnion.mp hu
  obtain ⟨v,hv⟩:=mem_iUnion.mp hω.2
  obtain ⟨hvU,hvω⟩:=mem_iUnion.mp hv
  by_cases hL:u.1≤v.1
  · have hA:=ancestor_of_common huω hvω hL
    refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨?_ ,hvω⟩⟩
    by_cases he:u.1=v.1
    · exact Or.inr ⟨ancestor_eq_of_len hA he ▸ huT,hvU⟩
    · refine Or.inl ⟨Or.inr hvU,?_⟩
      intro hvM
      exact hvM.2 ⟨u,Or.inl huT,hA,lt_of_le_of_ne hL he⟩
  · have hA:=ancestor_of_common hvω huω (le_of_not_ge hL)
    refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨?_ ,huω⟩⟩
    refine Or.inl ⟨Or.inl huT,?_⟩
    intro huM
    exact huM.2 ⟨v,Or.inr hvU,hA,lt_of_not_ge hL⟩

lemma coverCost_submodular {D:ℕ}(q:ℝ≥0∞)(T U:Set (Node D)):
    coverCost q (minimalCover (T∪U)) + coverCost q (intersectionCover T U)≤
      coverCost q T+coverCost q U:=by
  unfold coverCost
  rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro v
  have hM:=minimalCover_subset (T∪U) (a:=v)
  by_cases ht:v∈T <;> by_cases hu:v∈U <;> by_cases hm:v∈minimalCover (T∪U)
  all_goals simp [intersectionCover,ht,hu,hm] at hM ⊢

/-- Genuine strongly subadditive cylinder content. No assumptions on
the sets (including analyticity or measurability) are needed. -/
theorem capacity_strong_subadditive {D:ℕ}(q:ℝ≥0∞)(E F:Set (Paths D)):
    capacity q (E∪F)+capacity q (E∩F)≤capacity q E+capacity q F:=by
  have hAux:∀T:Set (Node D),E⊆coverSet T→∀U:Set (Node D),F⊆coverSet U→
    capacity q (E∪F)+capacity q (E∩F)≤coverCost q T+coverCost q U:=by
    intro T hT U hU
    have h1:E∪F⊆coverSet (minimalCover (T∪U)):=by
      rw [minimalCover_cover,coverSet_union]
      exact union_subset_union hT hU
    have h2:E∩F⊆coverSet (intersectionCover T U):=(inter_subset_inter hT hU).trans (intersectionCover_covers T U)
    exact (add_le_add (capacity_le_coverCost q h1) (capacity_le_coverCost q h2)).trans (coverCost_submodular q T U)
  have hInner:∀T:Set (Node D),E⊆coverSet T→capacity q (E∪F)+capacity q (E∩F) ≤ coverCost q T+capacity q F:=by
    intro T hT
    change capacity q (E∪F)+capacity q (E∩F)≤coverCost q T+(⨅ (U:Set (Node D)) (_:F⊆coverSet U),coverCost q U)
    -- expose only the right-hand infima
    simp_rw [ENNReal.add_iInf]
    exact le_iInf fun U=>le_iInf fun hU=>hAux T hT U hU
  rw [add_comm (capacity q E) (capacity q F)]
  -- asymmetric infimum separation
  change capacity q (E∪F)+capacity q (E∩F)≤capacity q F+(⨅ (T:Set (Node D)) (_:E⊆coverSet T),coverCost q T)
  simp_rw [ENNReal.add_iInf]
  exact le_iInf fun T=>le_iInf fun hT=>by simpa [add_comm] using hInner T hT
end
end R339.Frostman

end

/-! ## R339.FrostmanCylinderReplacement -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def uniformWeight (D:ℕ):ℝ≥0∞:=((2:ℝ≥0∞)^D)⁻¹
lemma uniformWeight_pos (D:ℕ):0<uniformWeight D:=ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))
lemma uniformWeight_ne_top (D:ℕ):uniformWeight D≠⊤:=ENNReal.inv_ne_top.mpr (pow_ne_zero D (by norm_num))
lemma uniform_cylinder_mass {D:ℕ}(v:Node D):pathMeasure D (nodeCylinder v)=uniformWeight D^v.1:=by
  rw [nodeCylinder_prefix,prefixCylinder_mass]
  rfl

def subtreeCover {D:ℕ}(v:Node D)(T:Set (Node D)):Set (Node D):={w∈T|Ancestor v w}
lemma subtreeCover_subset {D:ℕ}(v:Node D)(T:Set (Node D)):subtreeCover v T⊆T:=fun _ h=>h.1
lemma subtreeCover_covers {D:ℕ}(v:Node D)(T:Set (Node D))(h:nodeCylinder v⊆coverSet T)
    (hn:¬∃u∈T,Ancestor u v):nodeCylinder v⊆coverSet (subtreeCover v T):=by
  intro ω hω
  obtain ⟨u,hu⟩:=mem_iUnion.mp (h hω)
  obtain ⟨huT,huω⟩:=mem_iUnion.mp hu
  have hL:v.1≤u.1:=by
    apply le_of_not_gt
    intro hL'
    exact hn ⟨u,huT,ancestor_of_common huω hω hL'.le⟩
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨⟨huT,ancestor_of_common hω huω hL⟩,huω⟩⟩

/-- Every descendant cover of a whole cylinder costs at least the
cylinder itself when the total weight of its children is no smaller
than its own. Proof uses actual uniform product measure. -/
lemma subtreeCover_cost_lower {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(v:Node D)(T:Set (Node D))
    (hT:∀w∈T,Ancestor v w)(hCover:nodeCylinder v⊆coverSet T):
    q^v.1 ≤ coverCost q T:=by
  let p:=uniformWeight D
  have hp0:p≠0:=(uniformWeight_pos D).ne'
  have hpT:p≠⊤:=uniformWeight_ne_top D
  have hpPow0:p^v.1≠0:=pow_ne_zero _ hp0
  have hpPowT:p^v.1≠⊤:=ENNReal.pow_ne_top hpT
  have hMass: p^v.1 ≤ (∑' w:Node D,if w∈T then p^w.1 else 0):=by
    rw [←uniform_cylinder_mass]
    let U:Node D→Set (Paths D):=fun w=>if w∈T then nodeCylinder w else ∅
    have he:coverSet T=⋃w,U w:=by
      ext ω
      simp [coverSet,U,Set.mem_iUnion,apply_ite]
    unfold p
    refine (measure_mono hCover).trans ?_
    rw [he]
    refine (measure_iUnion_le U).trans_eq ?_
    apply tsum_congr fun w=>?_
    by_cases hw:w∈T <;> simp [U,hw,uniform_cylinder_mass]
  have hWeighted:q^v.1*p^v.1≤q^v.1*(∑'w:Node D,if w∈T then p^w.1 else 0):=mul_le_mul_right hMass _
  have hSum:q^v.1*(∑'w:Node D,if w∈T then p^w.1 else 0)≤p^v.1*coverCost q T:=by
    unfold coverCost
    rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro w
    by_cases hw:w∈T
    · simp only [hw,if_true]
      have hA:=hT w hw
      have he:w.1=v.1+(w.1-v.1):=(Nat.add_sub_of_le hA.choose).symm
      rw [he,pow_add,pow_add]
      have H:p^(w.1-v.1)≤q^(w.1-v.1):=pow_le_pow_left' hq _
      calc
        q^v.1*(p^v.1*p^(w.1-v.1))≤q^v.1*(p^v.1*q^(w.1-v.1)):=
          mul_le_mul_right (mul_le_mul_right H _) _
        _=_:=by ring
    · simp [hw]
  apply (ENNReal.mul_le_mul_iff_left hpPow0 hpPowT).mp
  rw [mul_comm (coverCost q T) (p^v.1)]
  exact hWeighted.trans hSum

def ancestorSatisfied {D:ℕ}(T:Set (Node D))(v:Node D):Prop:=∃u∈T,Ancestor u v

/-- Replace all descendants of v in a cover by v itself if v has no
covering ancestor. Both covered sets and previously satisfied
ancestor requirements persist, while cost does not increase. -/
lemma satisfy_one_ancestor {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D))(v:Node D)
    (hCover:nodeCylinder v⊆coverSet T):
    ∃U:Set (Node D),coverSet T⊆coverSet U∧coverCost q U≤coverCost q T∧
      ancestorSatisfied U v∧(∀w,ancestorSatisfied T w→ancestorSatisfied U w):=by
  by_cases h:ancestorSatisfied T v
  · exact ⟨T,le_rfl,le_rfl,h,fun _ H=>H⟩
  · let A:=subtreeCover v T
    let U: Set (Node D):=(T\A)∪{v}
    have hA:=subtreeCover_cost_lower hq v A (fun w hw=>hw.2) (subtreeCover_covers v T hCover h)
    have hT:coverCost q T=coverCost q (T\A)+coverCost q A:=by
      rw [←coverCost_union_disjoint q (Set.disjoint_sdiff_left)]
      congr 1
      exact (Set.diff_union_of_subset (subtreeCover_subset v T)).symm
    refine ⟨U,?_ ,?_ ,⟨v,Or.inr rfl,ancestor_refl _⟩,?_⟩
    · intro ω hω
      obtain ⟨u,hu⟩:=mem_iUnion.mp hω
      obtain ⟨huT,huω⟩:=mem_iUnion.mp hu
      by_cases h:u∈A
      · exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Or.inr rfl,ancestor_subset h.2 huω⟩⟩
      · exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨Or.inl ⟨huT,h⟩,huω⟩⟩
    · unfold U
      have H:=coverCost_union_inter q (T\A) {v}
      rw [coverCost_singleton] at H
      have H1:coverCost q ((T\A)∪{v})≤coverCost q (T\A)+q^v.1:=by rw [←H];exact le_self_add
      exact H1.trans ((add_le_add_right hA _).trans_eq hT.symm)
    · intro w hw
      obtain ⟨u,hu,huw⟩:=hw
      by_cases h:u∈A
      · exact ⟨v,Or.inr rfl,ancestor_trans h.2 huw⟩
      · exact ⟨u,Or.inl ⟨hu,h⟩,huw⟩

lemma satisfy_finite_ancestors {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D))(V:Finset (Node D))
    (hCover:∀v∈V,nodeCylinder v⊆coverSet T):
    ∃U:Set (Node D),coverSet T⊆coverSet U∧coverCost q U≤coverCost q T∧
      ∀v∈V,ancestorSatisfied U v:=by
  induction V using Finset.induction_on with
  | empty => exact ⟨T,le_rfl,le_rfl,by simp⟩
  | @insert v V hv ih =>
    obtain ⟨U,hU,hCost,hDone⟩:=ih (fun w hw=>hCover w (Finset.mem_insert_of_mem hw))
    obtain ⟨W,hW,hWcost,hvW,hPreserve⟩:=satisfy_one_ancestor hq U v
      ((hCover v (Finset.mem_insert_self _ _)).trans hU)
    refine ⟨W,hU.trans hW,hWcost.trans hCost,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hvW
    · exact hPreserve w (hDone w hw)
end
end R339.Frostman

end

/-! ## R339.FrostmanOpenCapacity -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

abbrev Selection (D:ℕ):=Node D→Bool
def selected {D:ℕ}(a:Selection D):Set (Node D):={v|a v=true}
def asSelection {D:ℕ}(T:Set (Node D)):Selection D:=fun v=>decide (v∈T)
lemma selected_asSelection {D:ℕ}(T:Set (Node D)):selected (asSelection T)=T:=by ext v;simp [selected,asSelection]
def selectionBudget {D:ℕ}(q r:ℝ≥0∞):Set (Selection D):={a|coverCost q (selected a)≤r}
lemma selectionBudget_closed {D:ℕ}(q r:ℝ≥0∞):IsClosed (selectionBudget (D:=D) q r):=by
  have H:selectionBudget (D:=D) q r=⋂F:Finset (Node D),
    {a:Selection D|∑v∈F,(if a v=true then q^v.1 else 0)≤r}:=by
    ext a
    simp only [selectionBudget,coverCost,selected,mem_setOf_eq,Set.mem_iInter]
    rw [ENNReal.tsum_eq_iSup_sum,iSup_le_iff]
  rw [H]
  apply isClosed_iInter
  intro F
  have hc:Continuous (fun a:Selection D=>∑v∈F,if a v=true then q^v.1 else 0):=
    continuous_finsetSum _ (fun v _=>
      (show Continuous (fun x:Bool=>if x=true then q^v.1 else 0) from continuous_of_discreteTopology).comp (continuous_apply v))
  exact isClosed_le hc continuous_const
def selectionRequirement {D:ℕ}(v:Node D):Set (Selection D):={a|ancestorSatisfied (selected a) v}
lemma selectionRequirement_closed {D:ℕ}(v:Node D):IsClosed (selectionRequirement v):=by
  have H:selectionRequirement v=⋃u∈(ancestors_finite v).toFinset,{a:Selection D|a u=true}:=by
    ext a
    simp only [selectionRequirement,ancestorSatisfied,selected,mem_setOf_eq,Set.mem_iUnion,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨u,ha,hu⟩
      exact ⟨u,hu,ha⟩
    · rintro ⟨u,hu,ha⟩
      exact ⟨u,ha,hu⟩
  rw [H]
  exact (ancestors_finite v).toFinset.finite_toSet.isClosed_biUnion
    (fun u _=>isClosed_eq (continuous_apply u) continuous_const)

/-- True compact cutset limit: if all finite subfamilies of cylinders
can be covered at cost <r, then the entire union can be covered at
cost ≤r. The limit is a genuine infinite cover, not a formal
assumption of finite-to-infinite compactness. -/
theorem compact_cutset_limit {D:ℕ}{q r:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D))
    (h:∀V:Finset (Node D),(↑V:Set (Node D))⊆T→capacity q (coverSet (↑V:Set (Node D)))<r):
    capacity q (coverSet T)≤r:=by
  let B:=selectionBudget (D:=D) q r
  have hB:IsCompact B:=(selectionBudget_closed _ _).isCompact
  let Req: T→Set (Selection D):=fun v=>selectionRequirement v.val
  have hReq:∀v,IsClosed (Req v):=fun v=>selectionRequirement_closed _
  have hFinite:∀V:Finset T,(B∩⋂v∈V,Req v).Nonempty:=by
    intro V
    let W:=V.image Subtype.val
    have hW:(W:Set (Node D))⊆T:=by
      intro w hw
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
      exact v.property
    obtain ⟨U,hU,hCost⟩:=capacity_exists_cover q (h W hW)
    have hWCover:∀v∈W,nodeCylinder v⊆coverSet U:=fun v hv ω hω=>
      hU (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,hω⟩⟩)
    obtain ⟨Z,hZ,hZCost,hDone⟩:=satisfy_finite_ancestors hq U W hWCover
    refine ⟨asSelection Z,?_ ,?_⟩
    · change coverCost q (selected (asSelection Z))≤r
      rw [selected_asSelection]
      exact hZCost.trans hCost.le
    · apply mem_iInter.mpr
      intro v
      apply mem_iInter.mpr
      intro hv
      change ancestorSatisfied (selected (asSelection Z)) v.val
      rw [selected_asSelection]
      exact hDone _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  obtain ⟨a,haB,haReq⟩:=hB.inter_iInter_nonempty Req hReq hFinite
  have hSub:coverSet T⊆coverSet (selected a):=by
    intro ω hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    have H:ancestorSatisfied (selected a) v:=mem_iInter.mp haReq ⟨v,hvT⟩
    obtain ⟨u,hu,hA⟩:=H
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,ancestor_subset hA hvω⟩⟩
  exact (capacity_le_coverCost q hSub).trans haB

lemma capacity_coverSet_finite {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D)):
    capacity q (coverSet T)=⨆ (V:Finset (Node D)) (_:(↑V:Set (Node D))⊆T),capacity q (coverSet (↑V:Set (Node D))):=by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨r,hrlo,hrhi⟩:=exists_between h
    have hAll:∀V:Finset (Node D),(↑V:Set (Node D))⊆T→capacity q (coverSet (↑V:Set (Node D)))<r:=fun V hV=>
      (le_iSup_of_le V (le_iSup (fun _ : (↑V:Set (Node D))⊆T=>capacity q (coverSet (↑V:Set (Node D)))) hV)).trans_lt hrlo
    exact not_le_of_gt hrhi (compact_cutset_limit hq T hAll)
  · exact iSup_le fun V=>iSup_le fun hV=>capacity_mono q (coverSet_mono hV)

lemma nodeCylinder_basis {D:ℕ}(U:Set (Paths D))(hU:IsOpen U){ω:Paths D}(hω:ω∈U):
    ∃n:ℕ,nodeCylinder (nodeOf ω n)⊆U:=by
  have H:U∈nhds ω:=hU.mem_nhds hω
  rw [nhds_pi,Filter.mem_pi'] at H
  obtain ⟨I,V,hV,hSub⟩:=H
  obtain ⟨n,hn⟩:=I.exists_nat_subset_range
  refine ⟨n,?_⟩
  intro ξ hξ
  apply hSub
  intro i hi
  have hh:i<n:=Finset.mem_range.mp (hn (by simpa using hi))
  have hEq:ξ i=ω i:=hξ ⟨i,hh⟩
  rw [hEq]
  exact mem_of_mem_nhds (hV i)

lemma open_eq_coverSet {D:ℕ}(U:Set (Paths D))(hU:IsOpen U):
    U=coverSet {v:Node D|nodeCylinder v⊆U}:=by
  apply subset_antisymm
  · intro ω hω
    obtain ⟨n,hn⟩:=nodeCylinder_basis U hU hω
    exact mem_iUnion.mpr ⟨nodeOf ω n,mem_iUnion.mpr ⟨hn,nodeOf_mem ω n⟩⟩
  · intro ω hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω
    obtain ⟨hvU,hvω⟩:=mem_iUnion.mp hv
    exact hvU hvω

lemma finite_coverSet_compact {D:ℕ}(V:Finset (Node D)):IsCompact (coverSet (↑V:Set (Node D))):=
  V.finite_toSet.isCompact_biUnion (fun v _=>(nodeCylinder_closed v).isCompact)

theorem capacity_open_increasing {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)
    (U:ℕ→Set (Paths D))(hU:Monotone U)(hOpen:∀n,IsOpen (U n)):
    capacity q (⋃n,U n)=⨆n,capacity q (U n):=by
  apply le_antisymm
  · let T:Set (Node D):={v|nodeCylinder v⊆⋃n,U n}
    have hEq:(⋃n,U n)=coverSet T:=open_eq_coverSet _ (isOpen_iUnion hOpen)
    rw [hEq,capacity_coverSet_finite hq]
    refine iSup_le fun V=>iSup_le fun hV=>?_
    have hC:coverSet (↑V:Set (Node D))⊆⋃n,U n:=by
      rw [hEq]
      exact coverSet_mono hV
    obtain ⟨I,hI⟩:=(finite_coverSet_compact V).elim_finite_subcover U hOpen hC
    let N:=I.sup id
    have hN:∀i∈I,i≤N:=fun i hi=>Finset.le_sup (f:=id) hi
    have hCN:coverSet (↑V:Set (Node D))⊆U N:=hI.trans (by
      intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      obtain ⟨hiI,hix⟩:=mem_iUnion.mp hi
      exact hU (hN i hiI) hix)
    exact (capacity_mono q hCN).trans (le_iSup (fun n=>capacity q (U n)) N)
  · exact iSup_le fun n=>capacity_mono q (subset_iUnion _ n)
end
end R339.Frostman

end

/-! ## R339.FrostmanChoquetCapacity -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def realCapacity {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):ℝ:=(capacity q E).toReal
lemma realCapacity_nonneg {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):0≤realCapacity q E:=ENNReal.toReal_nonneg
lemma realCapacity_mono {D:ℕ}(q:ℝ≥0∞){E F:Set (Paths D)}(h:E⊆F):
    realCapacity q E≤realCapacity q F:=ENNReal.toReal_mono (capacity_finite q F) (capacity_mono q h)
lemma realCapacity_submodular {D:ℕ}(q:ℝ≥0∞)(E F:Set (Paths D)):
    realCapacity q (E∪F)+realCapacity q (E∩F)≤realCapacity q E+realCapacity q F:=by
  unfold realCapacity
  rw [←ENNReal.toReal_add (capacity_finite q _) (capacity_finite q _),
    ←ENNReal.toReal_add (capacity_finite q _) (capacity_finite q _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨capacity_finite q _,capacity_finite q _⟩)
    (capacity_strong_subadditive q E F)
lemma realCapacity_outer_approx {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)){δ:ℝ}(hδ:0<δ):
    ∃U:Set (Paths D),IsOpen U∧E⊆U∧realCapacity q U<realCapacity q E+δ:=by
  have hCap:capacity q E<capacity q E+ENNReal.ofReal δ:=
    ENNReal.lt_add_right (capacity_finite q E) (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨U,hOpen,hSub,hU⟩:=capacity_outer_approx q hCap
  have H:=ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨capacity_finite q _,ENNReal.ofReal_ne_top⟩) hU
  rw [ENNReal.toReal_add (capacity_finite q _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at H
  exact ⟨U,hOpen,hSub,H⟩

def cumulativeUnion {X:Type*}(U:ℕ→Set X):ℕ→Set X
  | 0 =>U 0
  | n+1 =>cumulativeUnion U n∪U (n+1)
lemma cumulativeUnion_mono {X:Type*}(U:ℕ→Set X):Monotone (cumulativeUnion U):=
  monotone_nat_of_le_succ (fun n=>subset_union_left)
lemma cumulativeUnion_contains {X:Type*}(U:ℕ→Set X)(n:ℕ):U n⊆cumulativeUnion U n:=by
  cases n
  · exact le_rfl
  · exact subset_union_right
lemma cumulativeUnion_open {X:Type*}[TopologicalSpace X](U:ℕ→Set X)(h:∀n,IsOpen (U n)):∀n,IsOpen (cumulativeUnion U n)
  | 0 =>h 0
  | n+1 =>(cumulativeUnion_open U h n).union (h (n+1))

lemma dyadicError_sum (a:ℝ)(ha:0≤a)(n:ℕ):
    ∑j∈Finset.range (n+1),a*dyScale (j+1)≤a:=by
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ?_ ha).trans_eq (mul_one _)
  have H:Summable (fun j:ℕ=>dyScale (j+1)):=by
    simp only [dyScale,pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).mul_right _
  refine (H.sum_le_tsum _ (fun j _=>(dyScale_pos _).le)).trans_eq ?_
  simp only [dyScale,pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)]
  norm_num

/-- Increasing continuity for *all* sets, by actual strong
subadditivity and outer open approximations, and the compact cutset
proof for increasing opens. -/
theorem capacity_increasing {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)
    (E:ℕ→Set (Paths D))(hE:Monotone E):
    capacity q (⋃n,E n)=⨆n,capacity q (E n):=by
  refine le_antisymm ?_ (iSup_le fun n=>capacity_mono q (subset_iUnion _ n))
  apply ENNReal.le_of_forall_pos_le_add
  intro r hr hTop
  let e:ℕ→ℝ:=fun n=>(r:ℝ)*dyScale (n+1)
  have he:∀n,0<e n:=fun n=>mul_pos (by exact_mod_cast hr) (dyScale_pos _)
  choose U hOpen hSub hCost using fun n=>realCapacity_outer_approx q (E n) (he n)
  let V:=cumulativeUnion U
  have hVopen:∀n,IsOpen (V n):=cumulativeUnion_open U hOpen
  have hVmono:Monotone V:=cumulativeUnion_mono U
  have hEV:∀n,E n⊆V n:=fun n=>(hSub n).trans (cumulativeUnion_contains U n)
  have hBound:∀n,realCapacity q (V n)≤realCapacity q (E n)+∑j∈Finset.range (n+1),e j:=by
    intro n
    induction n with
    | zero =>
      change realCapacity q (U 0)≤_
      simpa using (hCost 0).le
    | succ n ih =>
      have H:=realCapacity_submodular q (V n) (U (n+1))
      have H1:E n⊆V n∩U (n+1):=subset_inter (hEV n) ((hE (Nat.le_succ n)).trans (hSub (n+1)))
      have H2:=realCapacity_mono q H1
      change realCapacity q (V (n+1))+realCapacity q (V n∩U (n+1))≤_ at H
      rw [Finset.sum_range_succ]
      linarith [H, H2, ih, hCost (n+1)]
  have hCapSup:(⨆n,capacity q (E n))≠⊤:=ne_top_of_le_ne_top (by norm_num) (iSup_le fun n=>capacity_le_one q (E n))
  have hCapBound:∀n,capacity q (V n)≤(⨆j,capacity q (E j))+(r:ℝ≥0∞):=by
    intro n
    apply (ENNReal.toReal_le_toReal (capacity_finite q _) (ENNReal.add_ne_top.mpr ⟨hCapSup,ENNReal.coe_ne_top⟩)).mp
    rw [ENNReal.toReal_add hCapSup ENNReal.coe_ne_top,ENNReal.coe_toReal]
    have H1:=ENNReal.toReal_mono hCapSup (le_iSup (fun j=>capacity q (E j)) n)
    have H2:=dyadicError_sum (r:ℝ) r.coe_nonneg n
    exact (hBound n).trans (add_le_add H1 H2)
  have hUnion:(⋃n,E n)⊆⋃n,V n:=iUnion_mono hEV
  -- apply increasing-open bound directly on the right side
  exact (capacity_mono q hUnion).trans (by rw [capacity_open_increasing hq V hVmono hVopen];exact iSup_le hCapBound)

/-- Decreasing continuity on compacta follows from actual compact
intersection and the outer open approximation. -/
theorem capacity_decreasing_compacts {D:ℕ}(q:ℝ≥0∞)
    (K:ℕ→Set (Paths D))(hK:Antitone K)(hComp:∀n,IsCompact (K n)):
    capacity q (⋂n,K n)=⨅n,capacity q (K n):=by
  refine le_antisymm (le_iInf fun n=>capacity_mono q (iInter_subset _ n)) ?_
  apply le_of_not_gt
  intro h
  obtain ⟨U,hOpen,hSub,hCap⟩:=capacity_outer_approx q h
  have hExt:∃n:ℕ,K n⊆U:=by
    by_contra! hAll
    let F:ℕ→Set (Paths D):=fun n=>K n∩Uᶜ
    have hNon:∀n,(F n).Nonempty:=fun n=>by
      have H:=Set.not_subset.mp (hAll n)
      exact ⟨H.choose,H.choose_spec.1,H.choose_spec.2⟩
    have hFc:∀n,IsCompact (F n):=fun n=>(hComp n).inter_right hOpen.isClosed_compl
    have hClosed:∀n,IsClosed (F n):=fun n=>(hFc n).isClosed
    have hAnti:Antitone F:=fun i j h=>inter_subset_inter_left _ (hK h)
    obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n=>hAnti (Nat.le_succ n)) hNon (hFc 0) hClosed
    have hxK:x∈⋂n,K n:=mem_iInter.mpr fun n=>(mem_iInter.mp hx n).1
    exact (mem_iInter.mp hx 0).2 (hSub hxK)
  obtain ⟨n,hn⟩:=hExt
  exact not_le_of_gt hCap ((iInf_le (fun n=>capacity q (K n)) n).trans (capacity_mono q hn))
end
end R339.Frostman

end

/-! ## R339.FrostmanAnalyticPruning -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def BaireDomain {n:ℕ}(w:Fin n→ℕ):Set (ℕ→ℕ):=
  {α|∀i:Fin n,α i.val≤w i}
lemma baireDomain_empty (w:Fin 0→ℕ):BaireDomain w=univ:=by ext α;simp [BaireDomain]
lemma baireDomain_snoc {n:ℕ}(w:Fin n→ℕ)(b:ℕ):
    BaireDomain (Fin.snoc w b)=BaireDomain w∩{α:ℕ→ℕ|α n≤b}:=by
  ext α
  simp only [BaireDomain,Set.mem_setOf_eq,Set.mem_inter_iff,Fin.lastCases]
  constructor
  · intro h
    exact ⟨fun i=>by simpa only [Fin.coe_castSucc,Fin.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.val_last,Fin.snoc_last] using h (Fin.last n)⟩
  · intro h i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [Fin.snoc_last] using h.2
    · simpa only [Fin.coe_castSucc,Fin.snoc_castSucc] using h.1 j
lemma baireDomain_snoc_mono {n:ℕ}(w:Fin n→ℕ):Monotone fun b=>BaireDomain (Fin.snoc w b):=by
  intro a b hab
  change BaireDomain (Fin.snoc w a)⊆BaireDomain (Fin.snoc w b)
  rw [baireDomain_snoc,baireDomain_snoc]
  exact inter_subset_inter_right _ (fun α h=>h.trans hab)
lemma baireDomain_iUnion_snoc {n:ℕ}(w:Fin n→ℕ):
    (⋃b:ℕ,BaireDomain (Fin.snoc w b))=BaireDomain w:=by
  simp_rw [baireDomain_snoc]
  ext α
  simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
  exact ⟨fun ⟨_,h,_⟩=>h,fun h=>⟨α n,h,le_rfl⟩⟩

structure PrunedStage {D:ℕ}(q a:ℝ≥0∞)(f:(ℕ→ℕ)→Paths D)(n:ℕ) where
  bound:Fin n→ℕ
  good:a<capacity q (f '' BaireDomain bound)

lemma has_pruned_next {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)
    (f:(ℕ→ℕ)→Paths D){n:ℕ}(s:PrunedStage q a f n):
    ∃b:ℕ,a<capacity q (f '' BaireDomain (Fin.snoc s.bound b)):=by
  have H:=capacity_increasing hq (fun b=>f '' BaireDomain (Fin.snoc s.bound b))
    (fun i j h=>Set.image_mono (baireDomain_snoc_mono s.bound h))
  rw [←Set.image_iUnion,baireDomain_iUnion_snoc] at H
  have h:=s.good
  rw [H] at h
  simpa only [lt_iSup_iff] using h
def prunedNext {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q){f:(ℕ→ℕ)→Paths D}
    {n:ℕ}(s:PrunedStage q a f n):PrunedStage q a f (n+1):=
    ⟨Fin.snoc s.bound (has_pruned_next hq f s).choose,(has_pruned_next hq f s).choose_spec⟩
def prunedStages {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f)):∀n,PrunedStage q a f n
  | 0 =>⟨Fin.elim0,by simpa only [baireDomain_empty,image_univ] using hGood⟩
  | n+1=>prunedNext hq (prunedStages hq f hGood n)

lemma prunedStages_coherent {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f))(n:ℕ)(i:Fin n):
    (prunedStages hq f hGood (n+1)).bound i.castSucc=(prunedStages hq f hGood n).bound i:=by
  simp [prunedStages,prunedNext,Fin.snoc_castSucc]
lemma prunedStages_domain_antitone {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f)):
    Antitone (fun n=>BaireDomain (prunedStages hq f hGood n).bound):=by
  apply antitone_nat_of_succ_le
  intro n
  change BaireDomain (Fin.snoc (prunedStages hq f hGood n).bound
    (has_pruned_next hq f (prunedStages hq f hGood n)).choose)⊆_
  rw [baireDomain_snoc]
  exact inter_subset_left

def infiniteBounds {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f))(i:ℕ):ℕ:=(prunedStages hq f hGood (i+1)).bound (Fin.last i)

lemma infiniteBounds_agreement {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f))(n:ℕ)(i:Fin n):
    (prunedStages hq f hGood n).bound i=infiniteBounds hq f hGood i.val:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · rw [prunedStages_coherent]
      exact ih j

def baireCyl {n:ℕ}(w:Fin n→ℕ):Set (ℕ→ℕ):={α|∀i:Fin n,α i.val=w i}
def finiteBaireWords (B:ℕ→ℕ)(n:ℕ):Finset (Fin n→ℕ):=
  Finset.univ.image (fun w:(∀i:Fin n,Fin (B i.val+1))=>fun i=>(w i).val)
lemma finiteBaireWords_mem {B:ℕ→ℕ}{n:ℕ}{w:Fin n→ℕ}:
    w∈finiteBaireWords B n↔∀i:Fin n,w i≤B i.val:=by
  constructor
  · rintro h i
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Nat.lt_succ_iff.mp (v i).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨w i,Nat.lt_succ_iff.mpr (h i)⟩,Finset.mem_univ _,rfl⟩
lemma baireDomain_as_cylinders {B:ℕ→ℕ}(n:ℕ):
    BaireDomain (fun i:Fin n=>B i.val)=⋃w∈finiteBaireWords B n,baireCyl w:=by
  ext α
  constructor
  · intro h
    let w:Fin n→ℕ:=fun i=>α i.val
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨finiteBaireWords_mem.mpr h,fun _=>rfl⟩⟩
  · intro h i
    obtain ⟨w,hw⟩:=mem_iUnion.mp h
    obtain ⟨hwF,hwα⟩:=mem_iUnion.mp hw
    exact (hwα i).trans_le (finiteBaireWords_mem.mp hwF i)

end
end R339.Frostman

end

/-! ## R339.FrostmanAnalyticCompact -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

def boundedBaire (B:ℕ→ℕ):Set (ℕ→ℕ):={α|∀i,α i≤B i}
lemma boundedBaire_compact (B:ℕ→ℕ):IsCompact (boundedBaire B):=by
  have H:boundedBaire B=Set.pi univ (fun i=>Set.Icc 0 (B i)):=by ext α;simp [boundedBaire,Set.mem_pi,Pi.le_def]
  rw [H]
  exact isCompact_univ_pi fun i=>(Set.finite_Icc 0 (B i)).isCompact
lemma boundedBaire_extend {n:ℕ}{B:ℕ→ℕ}{w:Fin n→ℕ}(hw:w∈finiteBaireWords B n):
    ∃α∈boundedBaire B,α∈baireCyl w:=by
  let α:ℕ→ℕ:=fun i=>if h:i<n then w ⟨i,h⟩ else 0
  refine ⟨α,?_ ,?_⟩
  · intro i
    by_cases h:i<n
    · simpa [α,h] using finiteBaireWords_mem.mp hw ⟨i,h⟩
    · simp [α,h]
  · intro i
    simp [α,i.isLt]

lemma baireCyl_open {n:ℕ}(w:Fin n→ℕ):IsOpen (baireCyl w):=by
  have H:baireCyl w=⋂i:Fin n,{α:ℕ→ℕ|α i.val=w i}:=by ext α;simp [baireCyl]
  rw [H]
  apply isOpen_iInter_of_finite
  intro i
  change IsOpen ((fun α:ℕ→ℕ=>α i.val) ⁻¹' ({w i}:Set ℕ))
  exact (isOpen_discrete _).preimage (continuous_apply i.val)
lemma baireCyl_basis (U:Set (ℕ→ℕ))(hU:IsOpen U){α:ℕ→ℕ}(hα:α∈U):
    ∃n:ℕ,baireCyl (fun i:Fin n=>α i.val)⊆U:=by
  have H:U∈nhds α:=hU.mem_nhds hα
  rw [nhds_pi,Filter.mem_pi'] at H
  obtain ⟨I,V,hV,hSub⟩:=H
  obtain ⟨n,hn⟩:=I.exists_nat_subset_range
  refine ⟨n,?_⟩
  intro β hβ
  apply hSub
  intro i hi
  have hh:i<n:=Finset.mem_range.mp (hn (by simpa using hi))
  have hEq:β i=α i:=hβ ⟨i,hh⟩
  rw [hEq]
  exact mem_of_mem_nhds (hV i)

def goodBairePrefix {D:ℕ}(f:(ℕ→ℕ)→Paths D)(x:Paths D)(n:ℕ):Set (ℕ→ℕ):=
  {α|x∈closure (f '' baireCyl (fun i:Fin n=>α i.val))}
lemma goodBairePrefix_closed {D:ℕ}(f:(ℕ→ℕ)→Paths D)(x:Paths D)(n:ℕ):
    IsClosed (goodBairePrefix f x n):=by
  apply isOpen_compl_iff.mp
  have H:(goodBairePrefix f x n)ᶜ=
    ⋃α∈(goodBairePrefix f x n)ᶜ,baireCyl (fun i:Fin n=>α i.val):=by
    ext β
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨β,mem_iUnion.mpr ⟨h,fun _=>rfl⟩⟩
    · intro h
      obtain ⟨α,hα⟩:=mem_iUnion.mp h
      obtain ⟨hαBad,hβα⟩:=mem_iUnion.mp hα
      have he:(fun i:Fin n=>β i.val)=(fun i=>α i.val):=funext hβα
      exact fun hg=>hαBad (by change x∈closure (f '' baireCyl (fun i:Fin n=>α i.val));rw [←he];exact hg)
  rw [H]
  exact isOpen_biUnion fun α _=>baireCyl_open _
lemma goodBairePrefix_anti {D:ℕ}(f:(ℕ→ℕ)→Paths D)(x:Paths D):
    Antitone (goodBairePrefix f x):=by
  intro i j hij α hα
  have H:baireCyl (fun k:Fin j=>α k.val)⊆baireCyl (fun k:Fin i=>α k.val):=fun β hβ k=>hβ ⟨k.val,k.isLt.trans_le hij⟩
  exact closure_mono (Set.image_mono H) hα

lemma pruned_closure_subset_range {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hf:Continuous f)(hGood:a<capacity q (range f)):
    (⋂n,closure (f '' BaireDomain (prunedStages hq f hGood n).bound))⊆range f:=by
  intro x hx
  let B:=infiniteBounds hq f hGood
  let P:=boundedBaire B
  have hP:IsCompact P:=boundedBaire_compact B
  let F:ℕ→Set (ℕ→ℕ):=fun n=>P∩goodBairePrefix f x n
  have hFc:∀n,IsCompact (F n):=fun n=>hP.inter_right (goodBairePrefix_closed f x n)
  have hFcl:∀n,IsClosed (F n):=fun n=>(hFc n).isClosed
  have hFanti:Antitone F:=fun i j hij=>inter_subset_inter_right P (goodBairePrefix_anti f x hij)
  have hFnon:∀n,(F n).Nonempty:=by
    intro n
    have hX:=mem_iInter.mp hx n
    have he:(prunedStages hq f hGood n).bound=(fun i:Fin n=>B i.val):=funext (infiniteBounds_agreement hq f hGood n)
    rw [he,baireDomain_as_cylinders,Set.image_iUnion] at hX
    simp_rw [Set.image_iUnion] at hX
    rw [Finset.closure_biUnion] at hX
    obtain ⟨w,hw⟩:=mem_iUnion.mp hX
    obtain ⟨hwFin,hwX⟩:=mem_iUnion.mp hw
    obtain ⟨α,hαP,hαw⟩:=boundedBaire_extend hwFin
    refine ⟨α,hαP,?_⟩
    change x∈closure (f '' baireCyl (fun i:Fin n=>α i.val))
    rw [show (fun i:Fin n=>α i.val)=w from funext hαw]
    exact hwX
  obtain ⟨α,hα⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n=>hFanti (Nat.le_succ n)) hFnon (hFc 0) hFcl
  refine ⟨α,?_⟩
  by_contra! h
  obtain ⟨U,V,hU,hV,hfα,hxV,hDis⟩:=t2_separation h
  obtain ⟨n,hn⟩:=baireCyl_basis (f⁻¹' U) (hU.preimage hf) hfα
  have hαGood:x∈closure (f '' baireCyl (fun i:Fin n=>α i.val)):=(mem_iInter.mp hα n).2
  have hSub:f '' baireCyl (fun i:Fin n=>α i.val)⊆Vᶜ:=by
    rintro y ⟨β,hβ,rfl⟩ hyV
    exact (Set.disjoint_left.mp hDis (hn hβ)) hyV
  exact (closure_minimal hSub hV.isClosed_compl hαGood) hxV

/-- Actual Choquet capacitability of analytic sets for this genuine
dyadic capacity, proved by progressively finite Baire-coordinate
pruning and a compactness argument on the actual bounded Baire
space, not assumed from an external compact approximation lemma. -/
theorem analytic_capacity_compact {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)
    (E:Set (Paths D))(hE:AnalyticSet E){a:ℝ≥0∞}(ha:a<capacity q E):
    ∃K⊆E,IsCompact K∧a≤capacity q K:=by
  have hE' : E=∅ ∨ ∃ f:(ℕ→ℕ)→Paths D,Continuous f ∧ range f=E := by
    obtain ⟨Y,t,hPol,g,hg,hRange⟩:=analyticSet_iff_exists_polishSpace_range.mp hE
    letI : TopologicalSpace Y := t
    letI : PolishSpace Y := hPol
    rcases isEmpty_or_nonempty Y with hY|hY
    · letI : IsEmpty Y := hY
      left
      rw [←hRange]
      exact range_eq_empty _
    · letI : Nonempty Y := hY
      obtain ⟨f,hf,hs⟩:=PolishSpace.exists_nat_nat_continuous_surjective Y
      right
      exact ⟨g∘f,hg.comp hf,by rw [hs.range_comp,hRange]⟩
  rcases hE' with he|⟨f,hf,hRange⟩
  · rw [he,capacity_empty] at ha
    exact (not_lt_of_ge (zero_le)) ha |>.elim
  · have hGood:a<capacity q (range f):=hRange.symm ▸ ha
    let P:=prunedStages hq f hGood
    let K:ℕ→Set (Paths D):=fun n=>closure (f '' BaireDomain (P n).bound)
    have hAnti:Antitone K:=fun i j hij=>closure_mono (Set.image_mono (prunedStages_domain_antitone hq f hGood hij))
    have hComp:∀n,IsCompact (K n):=fun n=>isClosed_closure.isCompact
    refine ⟨⋂n,K n,?_ ,isClosed_iInter (fun _=>isClosed_closure) |>.isCompact,?_⟩
    · rw [←hRange]
      exact pruned_closure_subset_range hq f hf hGood
    · rw [capacity_decreasing_compacts q K hAnti hComp]
      exact le_iInf fun n=>(P n).good.le.trans (capacity_mono q subset_closure)
end
end R339.Frostman

end

/-! ## R339.FrostmanFlow -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def nodeCapacity {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):ℝ≥0∞:=capacity q (K∩nodeCylinder v)
def childNode {D:ℕ}(v:Node D)(i:Word D):Node D:=⟨v.1+1,Fin.snoc v.2 i⟩
lemma childNode_ancestor {D:ℕ}(v:Node D)(i:Word D):Ancestor v (childNode v i):=by
  refine ⟨Nat.le_succ _,?_⟩
  intro j
  change v.2 j=(@Fin.snoc v.1 (fun _=>Word D) v.2 i) j.castSucc
  simp
lemma childNode_cylinder_union {D:ℕ}(v:Node D):
    nodeCylinder v=⋃i:Word D,nodeCylinder (childNode v i):=by
  ext ω
  constructor
  · intro h
    refine mem_iUnion.mpr ⟨ω v.1,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [childNode]
    · simpa only [childNode,Fin.coe_castSucc,Fin.snoc_castSucc] using h k
  · intro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact ancestor_subset (childNode_ancestor v i) hi
lemma nodeCapacity_le_weight {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    nodeCapacity q K v≤ q^v.1:=by
  have H:K∩nodeCylinder v⊆coverSet ({v}:Set (Node D)):=by
    intro ω hω
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨rfl,hω.2⟩⟩
  exact (capacity_le_coverCost q H).trans_eq (coverCost_singleton q v)
lemma nodeCapacity_finite {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):nodeCapacity q K v≠⊤:=
  capacity_finite q _
lemma capacity_union_le {D:ℕ}(q:ℝ≥0∞)(A B:Set (Paths D)):
    capacity q (A∪B)≤capacity q A+capacity q B:=
  le_trans le_self_add (capacity_strong_subadditive q A B)
lemma capacity_finset_union_le {D:ℕ}{ι:Type*}(q:ℝ≥0∞)(V:Finset ι)(S:ι→Set (Paths D)):
    capacity q (⋃i∈V,S i)≤∑i∈V,capacity q (S i):=by
  classical
  induction V using Finset.induction_on with
  | empty => simp [capacity_empty]
  | @insert i V hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    exact (capacity_union_le _ _ _).trans (add_le_add_right ih _)
lemma nodeCapacity_child_sum {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    nodeCapacity q K v≤∑i:Word D,nodeCapacity q K (childNode v i):=by
  unfold nodeCapacity
  rw [childNode_cylinder_union,Set.inter_iUnion]
  simpa only [Finset.mem_univ,Set.iUnion_true] using
    capacity_finset_union_le q (Finset.univ:Finset (Word D)) (fun i=>K∩nodeCylinder (childNode v i))
def childCapacitySum {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):ℝ≥0∞:=
    ∑i:Word D,nodeCapacity q K (childNode v i)
lemma childCapacitySum_finite {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):childCapacitySum q K v≠⊤:=
    ENNReal.sum_ne_top.mpr (fun i _=>nodeCapacity_finite q K (childNode v i))

def levelMass {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):∀n:ℕ,(Fin n→Word D)→ℝ≥0∞
  | 0,_=>capacity q K
  | n+1,w=>
    let v:Node D:=⟨n,Fin.init w⟩
    levelMass q K n v.2*(nodeCapacity q K ⟨n+1,w⟩/childCapacitySum q K v)

lemma levelMass_snoc {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ)(w:Fin n→Word D)(i:Word D):
    levelMass q K (n+1) (Fin.snoc w i)=levelMass q K n w*
      (nodeCapacity q K (childNode ⟨n,w⟩ i)/childCapacitySum q K ⟨n,w⟩):=by
  simp [levelMass,childNode,Fin.init_snoc]
lemma levelMass_le_cap {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):
    ∀n (w:Fin n→Word D),levelMass q K n w≤ nodeCapacity q K ⟨n,w⟩:=by
  intro n
  induction n with
  | zero =>
    intro w
    have he:(⟨0,w⟩:Node D)=rootNode D:=by congr 1;exact Subsingleton.elim _ _
    rw [he,nodeCapacity,rootCylinder,inter_univ]
    exact le_rfl
  | succ n ih =>
    intro w
    let v:Node D:=⟨n,Fin.init w⟩
    let S:=childCapacitySum q K v
    have hM:levelMass q K n v.2≤ S:=(ih _).trans (nodeCapacity_child_sum q K v)
    have hS: S≠⊤:=childCapacitySum_finite q K v
    change levelMass q K n v.2*(nodeCapacity q K ⟨n+1,w⟩/S)≤_
    by_cases hzero:S=0
    · have hM0:levelMass q K n v.2=0:=le_antisymm (hM.trans_eq hzero) (zero_le)
      simp [hM0]
    · exact (mul_le_mul_left hM _).trans_eq (ENNReal.mul_div_cancel hzero hS)
lemma levelMass_child_sum {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ)(w:Fin n→Word D):
    (∑i:Word D,levelMass q K (n+1) (Fin.snoc w i))=levelMass q K n w:=by
  let v:Node D:=⟨n,w⟩
  let S:=childCapacitySum q K v
  have hS:S≠⊤:=childCapacitySum_finite q K v
  have hM:levelMass q K n w≤ S:=(levelMass_le_cap q K n w).trans (nodeCapacity_child_sum q K v)
  simp_rw [levelMass_snoc]
  rw [←Finset.mul_sum]
  by_cases h0:S=0
  · have hM0:=le_antisymm (hM.trans_eq h0) (zero_le)
    simp [hM0]
  · simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul]
    change levelMass q K n w*(S*S⁻¹)=levelMass q K n w
    rw [ENNReal.mul_inv_cancel h0 hS,mul_one]
lemma levelMass_zero_if_empty {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ)(w:Fin n→Word D)
    (h:Disjoint K (nodeCylinder ⟨n,w⟩)):levelMass q K n w=0:=by
  apply le_antisymm (le_trans (levelMass_le_cap q K n w) _) (zero_le)
  unfold nodeCapacity
  rw [Set.disjoint_iff_inter_eq_empty.mp h,capacity_empty]

def initLastEquiv {D:ℕ}(n:ℕ): (Fin (n+1)→Word D) ≃ (Fin n→Word D)×Word D where
  toFun w:=(Fin.init w,w (Fin.last n))
  invFun p:=Fin.snoc p.1 p.2
  left_inv:=Fin.snoc_init_self
  right_inv:=fun p=>by simp
lemma levelMass_total {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ):
    (∑w:Fin n→Word D,levelMass q K n w)=capacity q K:=by
  induction n with
  | zero =>
    change (∑w:Fin 0→Word D,capacity q K)=capacity q K
    simp
  | succ n ih =>
    have H:(∑w:Fin (n+1)→Word D,levelMass q K (n+1) w)=
      ∑p:(Fin n→Word D)×Word D,levelMass q K (n+1) (Fin.snoc p.1 p.2):=by
      apply Fintype.sum_equiv (initLastEquiv n)
      intro x
      simp [initLastEquiv,Fin.snoc_init_self]
    rw [H,Fintype.sum_prod_type]
    simp_rw [levelMass_child_sum]
    exact ih
end
end R339.Frostman

end

/-! ## R339.FrostmanBinaryCoding -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def bitR (b:Bool):ℝ:=if b then 1 else 0
def bitZ (b:Bool):ℤ:=if b then 1 else 0
lemma bitR_bounds (b:Bool):0≤bitR b∧bitR b≤1:=by cases b <;> norm_num [bitR]
lemma bitR_eq_cast (b:Bool):bitR b=(bitZ b:ℝ):=by cases b <;> norm_num [bitR,bitZ]
lemma bitZ_bounds (b:Bool):0≤bitZ b∧bitZ b≤1:=by cases b <;> norm_num [bitZ]
lemma bitZ_inj:Function.Injective bitZ:=by intro a b h;cases a <;> cases b <;> simp_all [bitZ]

def binaryTerm {D:ℕ}(ω:Paths D)(i:Fin D)(n:ℕ):ℝ:=bitR (ω n i)*dyScale (n+1)
def binaryPoint {D:ℕ}(ω:Paths D):Param D:=fun i=>∑'n,binaryTerm ω i n
def binaryPrefix {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):ℝ:=∑n∈Finset.range N,binaryTerm ω i n
def binaryTail {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):ℝ:=∑'n,binaryTerm ω i (N+n)
lemma dyScale_summable : Summable (fun n:ℕ=>dyScale (n+1)):=by
  simp only [dyScale,pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).mul_right _
lemma dyScale_tsum : ∑'n:ℕ,dyScale (n+1)=1:=by
  simp only [dyScale,pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)]
  norm_num
lemma binaryTerm_bounds {D:ℕ}(ω:Paths D)(i:Fin D)(n:ℕ):0≤binaryTerm ω i n∧binaryTerm ω i n≤dyScale (n+1):=
  ⟨mul_nonneg (bitR_bounds _).1 (dyScale_pos _).le,mul_le_of_le_one_left (dyScale_pos _).le (bitR_bounds _).2⟩
lemma binaryTerm_summable {D:ℕ}(ω:Paths D)(i:Fin D):Summable (binaryTerm ω i):=
  Summable.of_nonneg_of_le (fun n=>(binaryTerm_bounds ω i n).1) (fun n=>(binaryTerm_bounds ω i n).2) dyScale_summable
lemma binaryPoint_continuous {D:ℕ}:Continuous (binaryPoint (D:=D)):=by
  apply continuous_pi
  intro i
  change Continuous (fun ω:Paths D=>∑'n,binaryTerm ω i n)
  have hCont:∀n:ℕ,Continuous (fun ω:Paths D=>binaryTerm ω i n):=by
    intro n
    unfold binaryTerm
    exact ((continuous_of_discreteTopology : Continuous bitR).comp ((continuous_apply i).comp (continuous_apply n))).mul continuous_const
  apply continuous_tsum hCont dyScale_summable
  intro n ω
  rw [Real.norm_eq_abs,abs_of_nonneg (binaryTerm_bounds ω i n).1]
  exact (binaryTerm_bounds ω i n).2
lemma binaryPoint_split {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):binaryPoint ω i=binaryPrefix ω i N+binaryTail ω i N:=by
  simpa [binaryPoint,binaryPrefix,binaryTail,Nat.add_comm] using ((binaryTerm_summable ω i).sum_add_tsum_nat_add N).symm
lemma binaryTail_bounds {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):0≤binaryTail ω i N∧binaryTail ω i N≤dyScale N:=by
  unfold binaryTail
  constructor
  · exact tsum_nonneg fun n=>(binaryTerm_bounds ω i (N+n)).1
  · have hs:Summable (fun n=>binaryTerm ω i (N+n)):=(binaryTerm_summable ω i).comp_injective (fun _ _ h=>Nat.add_left_cancel h)
    have hU:Summable (fun n:ℕ=>dyScale N *dyScale (n+1)):=dyScale_summable.mul_left _
    calc
      _≤∑'n:ℕ,dyScale N*dyScale (n+1):= hs.tsum_le_tsum (fun n=>by rw [←dyScale_mul,←Nat.add_assoc];exact (binaryTerm_bounds ω i _).2) hU
      _=dyScale N:=by rw [tsum_mul_left,dyScale_tsum,mul_one]
lemma binaryPoint_cube {D:ℕ}(ω:Paths D):binaryPoint ω∈unitCube D:=by
  intro i
  rw [binaryPoint_split ω i 0]
  simpa [binaryPrefix,dyScale] using binaryTail_bounds ω i 0

def binaryResidual (x:ℝ):ℕ→ℝ
  | 0 =>x
  | n+1 =>if 1/2≤binaryResidual x n then 2*binaryResidual x n-1 else 2*binaryResidual x n
lemma residual_bounds {x:ℝ}(hx:0≤x∧x≤1)(n:ℕ):0≤binaryResidual x n∧binaryResidual x n≤1:=by
  induction n with
  |zero=>exact hx
  |succ n ih=>
    rw [binaryResidual]
    split <;> constructor <;> linarith [ih.1,ih.2]
def greedyPath {D:ℕ}(x:Param D):Paths D:=fun n i=>decide (1/2≤binaryResidual (x i) n)
lemma greedyPrefix_split {D:ℕ}(x:Param D)(i:Fin D)(N:ℕ):
    x i=binaryPrefix (greedyPath x) i N+dyScale N*binaryResidual (x i) N:=by
  induction N with
  |zero=>simp [binaryPrefix,dyScale,binaryResidual]
  |succ N ih=>
    rw [binaryPrefix,Finset.sum_range_succ,binaryTerm,greedyPath,binaryResidual]
    have h0:dyScale N=2*dyScale (N+1):=dyScale_succ_eq N
    change _=binaryPrefix (greedyPath x) i N+_+_
    by_cases h:1/2≤binaryResidual (x i) N
    · simp only [h,if_true,decide_true,bitR]
      calc
        _=binaryPrefix (greedyPath x) i N+dyScale N*binaryResidual (x i) N:=ih
        _=_:=by rw [h0];ring
    · simp only [h,if_false,decide_false,bitR,Bool.false_eq_true,ite_false]
      calc
        _=binaryPrefix (greedyPath x) i N+dyScale N*binaryResidual (x i) N:=ih
        _=_:=by rw [h0];ring
lemma binaryPoint_surj {D:ℕ}{x:Param D}(hx:x∈unitCube D):∃ω:Paths D,binaryPoint ω=x:=by
  refine ⟨greedyPath x,funext fun i=>?_⟩
  have H:∀N:ℕ,|binaryPoint (greedyPath x) i-x i|≤dyScale N:=by
    intro N
    have h1:=binaryPoint_split (greedyPath x) i N
    have h2:=greedyPrefix_split x i N
    have h3:=binaryTail_bounds (greedyPath x) i N
    have h4:=residual_bounds (hx i) N
    rw [h1,h2]
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (dyScale_pos N).le h4.1,mul_le_mul_of_nonneg_left h4.2 (dyScale_pos N).le]
  have ht:Tendsto dyScale atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hZ:=ge_of_tendsto ht (Eventually.of_forall H)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hZ)

def levelCode {D:ℕ}: (n:ℕ)→(Fin n→Word D)→Lattice D
  | 0, _ =>0
  | n+1, w =>fun i=>2*levelCode n (Fin.init w) i+bitZ (w (Fin.last n) i)
def binaryCode {D:ℕ}(v:Node D):Lattice D:=levelCode v.1 v.2
lemma levelCode_injective {D:ℕ}(n:ℕ):Function.Injective (levelCode (D:=D) n):=by
  induction n with
  |zero=>intro w z h;exact Subsingleton.elim w z
  |succ n ih=>
    intro w z h
    have H:∀i,2*levelCode n (Fin.init w) i+bitZ (w (Fin.last n) i)=2*levelCode n (Fin.init z) i+bitZ (z (Fin.last n) i):=congrFun h
    have hLast:w (Fin.last n)=z (Fin.last n):=by
      funext i
      apply bitZ_inj
      have hW:=bitZ_bounds (w (Fin.last n) i)
      have hZ:=bitZ_bounds (z (Fin.last n) i)
      have he:=H i
      omega
    have hInit:Fin.init w=Fin.init z:=ih (funext fun i=>by rw [hLast] at H;have he:=H i;omega)
    rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,hInit,hLast]
lemma levelCode_prefix {D:ℕ}(ω:Paths D)(N:ℕ)(i:Fin D):
    binaryPrefix ω i N=(levelCode N (fun j:Fin N=>ω j.val) i:ℝ)*dyScale N:=by
  induction N with
  |zero=>simp [binaryPrefix,levelCode]
  |succ N ih=>
    rw [binaryPrefix,Finset.sum_range_succ]
    change binaryPrefix ω i N+binaryTerm ω i N=_
    rw [ih,levelCode,binaryTerm,bitR_eq_cast]
    have he:Fin.init (fun j:Fin (N+1)=>ω j.val)=(fun j:Fin N=>ω j.val):=rfl
    rw [he]
    simp only [Fin.val_last,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    rw [dyScale_succ_eq N]
    ring
lemma binaryPoint_cell {D:ℕ}{ω:Paths D}{v:Node D}(hω:ω∈nodeCylinder v)(i:Fin D):
    0≤binaryPoint ω i-gridCenter (dyScale v.1) (binaryCode v) i ∧
    binaryPoint ω i-gridCenter (dyScale v.1) (binaryCode v) i≤dyScale v.1:=by
  have he:(fun j:Fin v.1=>ω j.val)=v.2:=funext hω
  rw [binaryPoint_split ω i v.1,levelCode_prefix,he]
  simpa [gridCenter,binaryCode] using binaryTail_bounds ω i v.1
lemma binaryPoint_dist_center {D:ℕ}{ω:Paths D}{v:Node D}(hω:ω∈nodeCylinder v):
    dist (binaryPoint ω) (gridCenter (dyScale v.1) (binaryCode v))≤dyScale v.1:=by
  apply (dist_pi_le_iff (dyScale_pos _).le).mpr
  intro i
  rw [Real.dist_eq,abs_of_nonneg (binaryPoint_cell hω i).1]
  exact (binaryPoint_cell hω i).2
lemma binaryCylinder_diam {D:ℕ}(v:Node D):Metric.ediam (binaryPoint '' nodeCylinder v)≤ENNReal.ofReal (dyScale v.1):=by
  apply Metric.ediam_le_iff.mpr
  rintro _ ⟨ω,hω,rfl⟩ _ ⟨ξ,hξ,rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply (dist_pi_le_iff (dyScale_pos _).le).mpr
  intro i
  rw [Real.dist_eq]
  have h1:=binaryPoint_cell hω i
  have h2:=binaryPoint_cell hξ i
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
end
end R339.Frostman

end

/-! ## R339.FrostmanPositiveCapacity -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def frostWeight (t:NNReal):ℝ≥0∞:=(ENNReal.ofReal ((2:ℝ)⁻¹))^(t:ℝ)
lemma frostWeight_pos (t:NNReal):0<frostWeight t:=
  ENNReal.rpow_pos (by norm_num) (by simp)
lemma frostWeight_lt_one {t:NNReal}(ht:0<t):frostWeight t<1:=by
  unfold frostWeight
  calc
    _ < (ENNReal.ofReal ((2:ℝ)⁻¹))^(0:ℝ):=ENNReal.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by exact_mod_cast ht)
    _=1:=ENNReal.rpow_zero
lemma weight_uniform_le {D:ℕ}{t:NNReal}(ht:(t:ℝ≥0∞)≤D):uniformWeight D≤frostWeight t:=by
  have htR:(t:ℝ)≤(D:ℝ):=by exact_mod_cast ht
  have H:uniformWeight D=(ENNReal.ofReal ((2:ℝ)⁻¹))^(D:ℝ):=by
    rw [uniformWeight,ENNReal.rpow_natCast,ENNReal.inv_pow]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num :0<(2:ℝ))]
    norm_num
  rw [H,frostWeight]
  exact ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) htR
lemma frostWeight_pow (t:NNReal)(n:ℕ):frostWeight t^n=(ENNReal.ofReal (dyScale n))^(t:ℝ):=(dyScale_rpow n _).symm

/-- Positive Hausdorff dimension above t forces positive actual
binary tree content, including arbitrary nonmeasurable sets. No
analytic compact approximation invoked in this step. -/
theorem binary_preimage_capacity_pos {D:ℕ}{E:Set (Param D)}(hE:E⊆unitCube D)
    {t:NNReal}(ht:0<t)(hDim:(t:ℝ≥0∞)<dimH E):
    0<capacity (frostWeight t) (binaryPoint ⁻¹' E):=by
  let q:=frostWeight t
  have hq0:0<q:=frostWeight_pos t
  have hq1:q<1:=frostWeight_lt_one ht
  have htR:0<(t:ℝ):=by exact_mod_cast ht
  by_contra! h
  have h0:capacity q (binaryPoint ⁻¹' E)=0:=le_antisymm h (zero_le)
  have hChoose:∀n:ℕ,∃T:Set (Node D),binaryPoint ⁻¹' E⊆coverSet T∧coverCost q T<q^n:=by
    intro n
    exact capacity_exists_cover q (by rw [h0];exact ENNReal.pow_pos hq0 _)
  choose T hCov hCost using hChoose
  let I:=fun n:ℕ=>↥(T n)
  let S:∀n:ℕ,I n→Set (Param D):=fun _ v=>binaryPoint '' nodeCylinder v.val
  let rad:ℕ→ℝ≥0∞:=fun n=>ENNReal.ofReal (dyScale n)
  have hDepth:∀n:ℕ,∀v∈T n,n≤v.1:=by
    intro n v hv
    have H:q^v.1≤coverCost q (T n):=by
      have H:=ENNReal.le_tsum v (f:=fun w:Node D=>if w∈T n then q^w.1 else 0)
      simpa [coverCost,hv] using H
    apply le_of_not_gt
    intro hn
    have hPow:q^n≤q^v.1:=by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_natCast]
      exact ENNReal.rpow_le_rpow_of_exponent_ge hq1.le (by exact_mod_cast hn.le)
    exact not_le_of_gt (hCost n) (hPow.trans H)
  have hTend:Tendsto rad atTop (𝓝 0):=by
    have H:Tendsto dyScale atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [rad] using ENNReal.tendsto_ofReal H
  have hDiam:∀ᶠ n in atTop,∀v:I n,Metric.ediam (S n v)≤rad n:=Eventually.of_forall fun n v=>
    (binaryCylinder_diam v.val).trans (ENNReal.ofReal_le_ofReal (dyScale_le n v.val.1 (hDepth n _ v.property)))
  have hCover:∀ᶠ n in atTop,E⊆⋃v:I n,S n v:=Eventually.of_forall fun n x hx=>by
    obtain ⟨ω,hω⟩:=binaryPoint_surj (hE hx)
    have hωE:ω∈binaryPoint ⁻¹' E:=by change binaryPoint ω∈E; rwa [hω]
    obtain ⟨v,hv⟩:=mem_iUnion.mp (hCov n hωE)
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v,hvT⟩,⟨ω,hvω,hω⟩⟩
  have hHaus:=Measure.hausdorffMeasure_le_liminf_tsum (t:ℝ) E rad hTend S hDiam hCover
  have hBudget:∀n:ℕ,(∑'v:I n,(Metric.ediam (S n v))^(t:ℝ))≤q^n:=by
    intro n
    calc
      _≤∑'v:I n,q^v.val.1:=ENNReal.tsum_le_tsum fun v=>by
        rw [frostWeight_pow]
        exact ENNReal.rpow_le_rpow (binaryCylinder_diam v.val) htR.le
      _=coverCost q (T n):=by
        unfold coverCost
        change (∑'v:↥(T n),q^(v.val:Node D).1)=_
        rw [_root_.tsum_subtype (T n) (fun v:Node D=>q^v.1)]
        rfl
      _≤q^n:=(hCost n).le
  have hLim:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hBudget)
  rw [(ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1).liminf_eq] at hLim
  have hZero:μH[(t:ℝ)] E=0:=le_antisymm (hHaus.trans hLim) (zero_le)
  rw [hausdorffMeasure_of_lt_dimH hDim] at hZero
  exact ENNReal.top_ne_zero hZero
end
end R339.Frostman

end

/-! ## R339.FrostmanClopenMass -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def LevelUnion {D:ℕ}(E:Set (Paths D))(n:ℕ):Prop:=
  ∀ω∈E,nodeCylinder (nodeOf ω n)⊆E
lemma levelUnion_mono_depth {D:ℕ}{E:Set (Paths D)}{n m:ℕ}(h:LevelUnion E n)(hnm:n ≤ m):LevelUnion E m:=by
  intro ω hω
  exact (ancestor_subset (ancestor_of_common (nodeOf_mem ω n) (nodeOf_mem ω m) hnm)).trans (h ω hω)
lemma clopen_levelUnion {D:ℕ}{E:Set (Paths D)}(hE:IsClopen E):∃n,LevelUnion E n:=by
  let T:Set (Node D):={v|nodeCylinder v⊆E}
  have hEq:E=coverSet T:=open_eq_coverSet E hE.2
  have hComp:IsCompact E:=hE.1.isCompact
  have hCover:E⊆⋃v:T,nodeCylinder v.val:=by
    intro ω hω
    have hω':ω∈coverSet T:=hEq ▸ hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω'
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v,hvT⟩,hvω⟩
  obtain ⟨V,hV⟩:=hComp.elim_finite_subcover (fun v:T=>nodeCylinder v.val) (fun v=>nodeCylinder_open _) hCover
  let n:=V.sup (fun v:T=>v.val.1)
  refine ⟨n,?_⟩
  intro ω hω
  obtain ⟨v,hv⟩:=mem_iUnion.mp (hV hω)
  obtain ⟨hvV,hvω⟩:=mem_iUnion.mp hv
  exact (ancestor_subset (ancestor_of_common hvω (nodeOf_mem ω n) (Finset.le_sup (f:=fun v:T=>v.val.1) hvV))).trans v.property

def depthMass {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D))(n:ℕ):ℝ≥0∞:=
  ∑w:Fin n→Word D,if nodeCylinder ⟨n,w⟩⊆E then levelMass q K n w else 0
lemma cylChild_subset_iff {D:ℕ}{E:Set (Paths D)}{n:ℕ}(hE:LevelUnion E n)
    (w:Fin n→Word D)(i:Word D):
    nodeCylinder ⟨n+1,Fin.snoc w i⟩⊆E↔nodeCylinder ⟨n,w⟩⊆E:=by
  constructor
  · intro h
    let α:=nodeExtend (childNode ⟨n,w⟩ i)
    have hα:=nodeExtend_mem (childNode ⟨n,w⟩ i)
    have hαE:=h hα
    have hαw:=ancestor_subset (childNode_ancestor ⟨n,w⟩ i) hα
    have H:=hE α hαE
    have he:nodeOf α n=(⟨n,w⟩:Node D):=nodeOf_eq_of_mem hαw
    rwa [he] at H
  · exact fun h=>(ancestor_subset (childNode_ancestor ⟨n,w⟩ i)).trans h
lemma depthMass_succ {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)){n:ℕ}(hE:LevelUnion E n):
    depthMass q K E (n+1)=depthMass q K E n:=by
  unfold depthMass
  have H:(∑w:Fin (n+1)→Word D,if nodeCylinder ⟨n+1,w⟩⊆E then levelMass q K (n+1) w else 0)=
    ∑p:(Fin n→Word D)×Word D,if nodeCylinder ⟨n+1,Fin.snoc p.1 p.2⟩⊆E then levelMass q K (n+1) (Fin.snoc p.1 p.2) else 0:=by
    apply Fintype.sum_equiv (initLastEquiv n)
    intro w
    simp [initLastEquiv,Fin.snoc_init_self]
  rw [H,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [cylChild_subset_iff hE w]
  by_cases h:nodeCylinder (⟨n,w⟩:Node D)⊆E
  · simp only [h,if_true]
    exact levelMass_child_sum q K n w
  · simp [h]
lemma depthMass_eq_of_le {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)){n m:ℕ}(hE:LevelUnion E n)(hnm:n ≤ m):
    depthMass q K E m=depthMass q K E n:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hnm
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Nat.add_succ,depthMass_succ q K E (levelUnion_mono_depth hE (Nat.le_add_right _ _)),ih (Nat.le_add_right _ _)]

def clopenWeight {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)):ℝ≥0∞:=
  if h:IsClopen E then depthMass q K E (Nat.find (clopen_levelUnion h)) else 0
lemma clopenWeight_eq {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D))(hE:IsClopen E){n:ℕ}(hN:LevelUnion E n):
    clopenWeight q K E=depthMass q K E n:=by
  rw [clopenWeight,dif_pos hE]
  exact (depthMass_eq_of_le q K E (Nat.find_spec (clopen_levelUnion hE)) (Nat.find_min' _ hN)).symm
lemma clopenWeight_empty {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):clopenWeight q K ∅=0:=by
  rw [clopenWeight_eq q K ∅ isClopen_empty (n:=0) (fun ω h=>h.elim)]
  unfold depthMass
  apply Finset.sum_eq_zero
  intro w _
  have H:¬nodeCylinder (⟨0,w⟩:Node D)⊆∅:=fun h=>h (nodeExtend_mem _)
  simp [H]
lemma clopenWeight_cylinder {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    clopenWeight q K (nodeCylinder v)=levelMass q K v.1 v.2:=by
  have hU:LevelUnion (nodeCylinder v) v.1:=by
    intro ω hω
    rw [nodeOf_eq_of_mem hω]
  rw [clopenWeight_eq q K _ ⟨nodeCylinder_closed v,nodeCylinder_open v⟩ hU]
  unfold depthMass
  have H:∀w:Fin v.1→Word D,nodeCylinder ⟨v.1,w⟩⊆nodeCylinder v↔w=v.2:=by
    intro w
    constructor
    · intro h
      have h₁:=nodeOf_eq_of_mem (nodeExtend_mem (⟨v.1,w⟩:Node D))
      have h₂:=nodeOf_eq_of_mem (h (nodeExtend_mem _))
      have he:(⟨v.1,w⟩:Node D)=v:=h₁.symm.trans h₂
      cases v
      simp_all
    · intro h
      subst w
      cases v
      exact le_rfl
  simp_rw [H]
  simp

lemma clopenWeight_union {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)){E F:Set (Paths D)}
    (hE:IsClopen E)(hF:IsClopen F)(hDis:Disjoint E F):
    clopenWeight q K (E∪F)=clopenWeight q K E+clopenWeight q K F:=by
  obtain ⟨n,hn⟩:=clopen_levelUnion hE
  obtain ⟨m,hm⟩:=clopen_levelUnion hF
  let N:=max n m
  have hEN:LevelUnion E N:=levelUnion_mono_depth hn (le_max_left n m)
  have hFN:LevelUnion F N:=levelUnion_mono_depth hm (le_max_right n m)
  have hEF:LevelUnion (E∪F) N:=by
    intro ω hω
    rcases hω with h|h
    · exact (hEN ω h).trans subset_union_left
    · exact (hFN ω h).trans subset_union_right
  rw [clopenWeight_eq q K _ (hE.union hF) hEF,clopenWeight_eq q K _ hE hEN,
    clopenWeight_eq q K _ hF hFN]
  unfold depthMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  let v:Node D:=⟨N,w⟩
  have H:nodeCylinder v⊆E∪F↔nodeCylinder v⊆E∨nodeCylinder v⊆F:=by
    constructor
    · intro h
      let α:=nodeExtend v
      have hα:=nodeExtend_mem v
      rcases h hα with h|h
      · exact Or.inl (nodeOf_eq_of_mem hα ▸ hEN α h)
      · exact Or.inr (nodeOf_eq_of_mem hα ▸ hFN α h)
    · rintro (h|h)
      · exact h.trans subset_union_left
      · exact h.trans subset_union_right
  have hNE:¬(nodeCylinder v⊆E∧nodeCylinder v⊆F):=fun h=>
    (Set.disjoint_left.mp hDis (h.1 (nodeExtend_mem v))) (h.2 (nodeExtend_mem v))
  change (if nodeCylinder v⊆E∪F then _ else _) = (if nodeCylinder v⊆E then _ else _)+(if nodeCylinder v⊆F then _ else _)
  rw [H]
  by_cases h1:nodeCylinder v⊆E
  · have h2:¬nodeCylinder v⊆F:=fun h=>hNE ⟨h1,h⟩
    simp [h1,h2]
  · by_cases h2:nodeCylinder v⊆F <;> simp [h1,h2]

end
end R339.Frostman

end

/-! ## R339.FrostmanTreeMeasure -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def clopenSets (D:ℕ):Set (Set (Paths D)):= {S|IsClopen S}
lemma clopenSets_ring (D:ℕ):IsSetRing (clopenSets D):=
  ⟨isClopen_empty,fun _ _ hs ht=>hs.union ht,fun _ _ hs ht=>hs.diff ht⟩
def flowContent {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):AddContent ℝ≥0∞ (clopenSets D):=
  IsSetRing.addContent_of_union (clopenWeight q K) (clopenSets_ring D)
    (clopenWeight_empty q K) (fun hE hF hDis=>clopenWeight_union q K hE hF hDis)
lemma flowContent_apply {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)):
    flowContent q K E=clopenWeight q K E:=rfl

lemma clopenSets_generate (D:ℕ):
    (inferInstance : MeasurableSpace (Paths D))=MeasurableSpace.generateFrom (clopenSets D):=by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (X:=Paths D)]
    apply MeasurableSpace.generateFrom_le
    intro U hU
    rw [open_eq_coverSet U hU]
    unfold coverSet
    apply MeasurableSet.iUnion
    intro v
    apply MeasurableSet.iUnion
    intro hv
    exact MeasurableSpace.measurableSet_generateFrom (show nodeCylinder v∈clopenSets D from ⟨nodeCylinder_closed v,nodeCylinder_open v⟩)
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    exact hU.1.measurableSet

lemma flowContent_sigmaSubadditive {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):
    (flowContent q K).IsSigmaSubadditive:=by
  intro f hf hUnion
  have hComp:IsCompact (⋃i,f i):=hUnion.1.isCompact
  have hCover:(⋃i,f i)⊆⋃i,f i:=le_rfl
  obtain ⟨V,hV⟩:=hComp.elim_finite_subcover f (fun i=>(hf i).2) hCover
  have hRev:(⋃i∈V,f i)⊆⋃i,f i:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(mem_iUnion.mp hi).2⟩
  have he:(⋃i,f i)=⋃i∈V,f i:=subset_antisymm hV hRev
  rw [he]
  exact (addContent_biUnion_le (clopenSets_ring D) (m:=flowContent q K) (fun i hi=>hf i)).trans
    (ENNReal.sum_le_tsum V)

def treeFlowMeasure {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):Measure (Paths D):=
  (flowContent q K).measure (clopenSets_ring D).isSetSemiring (clopenSets_generate D).le
    (flowContent_sigmaSubadditive q K)
lemma treeFlowMeasure_cylinder {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    treeFlowMeasure q K (nodeCylinder v)=levelMass q K v.1 v.2:=by
  rw [treeFlowMeasure,AddContent.measure_eq _ _ (clopenSets_generate D) _ 
    (show nodeCylinder v∈clopenSets D from ⟨nodeCylinder_closed v,nodeCylinder_open v⟩),
    flowContent_apply,clopenWeight_cylinder]
lemma treeFlowMeasure_mass {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):
    treeFlowMeasure q K univ=capacity q K:=by
  rw [←rootCylinder D,treeFlowMeasure_cylinder]
  rfl
lemma treeFlowMeasure_finite {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):IsFiniteMeasure (treeFlowMeasure q K):=
  ⟨by rw [treeFlowMeasure_mass];exact (capacity_le_one q K).trans_lt (by norm_num)⟩
lemma treeFlowMeasure_cylinder_bound {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    treeFlowMeasure q K (nodeCylinder v)≤q^v.1:=
  (treeFlowMeasure_cylinder q K v).le.trans ((levelMass_le_cap q K _ _).trans (nodeCapacity_le_weight q K v))
lemma treeFlowMeasure_conull {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(hK:IsClosed K):
    treeFlowMeasure q K Kᶜ=0:=by
  let T:Set (Node D):={v|nodeCylinder v⊆Kᶜ}
  rw [open_eq_coverSet Kᶜ hK.isOpen_compl]
  unfold coverSet
  apply measure_iUnion_null
  intro v
  apply measure_iUnion_null
  intro hv
  rw [treeFlowMeasure_cylinder]
  apply levelMass_zero_if_empty
  exact Set.disjoint_left.mpr (fun x hxK hxC=>hv hxC hxK)

/-- A genuine countably additive measure from positive compact
capacity. The finite consistent flow is extended on the algebra
of actual clopen sets by Mathlib's additive-content measure
construction. It is not an assumed projective family. -/
theorem actual_compact_tree_frostman {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(hK:IsCompact K)
    (hCap:0<capacity q K):
    ∃ν:Measure (Paths D),IsProbabilityMeasure ν∧ν Kᶜ=0∧
      ∃C:ℝ≥0∞,C≠⊤∧∀v:Node D,ν (nodeCylinder v)≤C*q^v.1:=by
  let μ:=treeFlowMeasure q K
  let c:= (capacity q K)⁻¹
  let ν:=c•μ
  have hc:c≠⊤:=ENNReal.inv_ne_top.mpr hCap.ne'
  have hν:IsProbabilityMeasure ν:=⟨by
    unfold ν μ c
    rw [Measure.smul_apply,smul_eq_mul,treeFlowMeasure_mass,ENNReal.inv_mul_cancel hCap.ne' (capacity_finite q K)]⟩
  refine ⟨ν,hν,?_,c,hc,?_⟩
  · unfold ν μ
    rw [Measure.smul_apply,smul_eq_mul,treeFlowMeasure_conull q K hK.isClosed,mul_zero]
  · intro v
    unfold ν μ
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (treeFlowMeasure_cylinder_bound q K v) _
end
end R339.Frostman

end

/-! ## R339.FrostmanEuclideanMeasure -/

@[expose] public section
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma gridIndex_center {D:ℕ}{δ:ℝ}(hδ:0<δ)(p:Lattice D):gridIndex δ (gridCenter δ p)=p:=by
  apply (gridCell_iff hδ _ _).mp
  intro i
  change (p i:ℝ)*δ≤(p i:ℝ)*δ∧(p i:ℝ)*δ<((p i:ℝ)+1)*δ
  exact ⟨le_rfl,by linarith⟩
lemma binaryCode_near {D:ℕ}{ω:Paths D}{v:Node D}(hω:ω∈nodeCylinder v)
    {x:Param D}{r:ℝ}(hx:binaryPoint ω∈ball x r)(hr:r≤dyScale v.1):
    binaryCode v∈gridNeighbors 3 (gridIndex (dyScale v.1) x):=by
  have H:dist (gridCenter (dyScale v.1) (binaryCode v)) x≤(2:ℕ)*dyScale v.1:=by
    have H1:=binaryPoint_dist_center hω
    have H2:dist (binaryPoint ω) x<r:=hx
    have H3:=dist_triangle (gridCenter (dyScale v.1) (binaryCode v)) (binaryPoint ω) x
    rw [dist_comm (gridCenter (dyScale v.1) (binaryCode v)) (binaryPoint ω)] at H3
    norm_num
    linarith
  have hIndex:=gridIndex_near (dyScale_pos v.1) _ x 2 H
  rw [gridIndex_center (dyScale_pos v.1)] at hIndex
  exact gridNeighbors_mem (by simpa using hIndex)

lemma nearLevelCard {D:ℕ}(N:ℕ)(x:Param D):
    (Finset.univ.filter (fun w:Fin N→Word D=>levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x))).card≤7^D:=by
  let F:=Finset.univ.filter (fun w:Fin N→Word D=>levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x))
  have hSub:F.image (levelCode N)⊆gridNeighbors 3 (gridIndex (dyScale N) x):=by
    intro p hp
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hw).2
  change F.card≤_
  rw [←Finset.card_image_of_injective F (levelCode_injective N)]
  exact (Finset.card_le_card hSub).trans_eq (by rw [gridNeighbors_card (by norm_num:0≤(3:ℤ))];rfl)

lemma binary_pushforward_ball {D:ℕ}(ν:Measure (Paths D))[IsProbabilityMeasure ν]
    (t:NNReal)(C:ℝ≥0∞)(hC:C≠⊤)(hCyl:∀v:Node D,ν (nodeCylinder v)≤C*frostWeight t^v.1):
    Frostman (ν.map binaryPoint) t:=by
  let A:ℝ≥0∞:=1+C*(7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ)
  refine ⟨A,ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (by norm_num)))
    (ENNReal.rpow_ne_top_of_nonneg t.coe_nonneg (by norm_num))⟩,?_⟩
  intro x r hr
  have hAone:1≤A:=le_self_add
  haveI:IsProbabilityMeasure (ν.map binaryPoint):=(Measure.isProbabilityMeasure_map_iff binaryPoint_continuous.measurable.aemeasurable).mpr inferInstance
  by_cases hr1:1≤r
  · have hR:1≤ENNReal.ofReal (r^(t:ℝ)):=by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr1 t.coe_nonneg)
    calc
      _≤1:=prob_le_one
      _≤A*ENNReal.ofReal (r^(t:ℝ)):=by simpa using mul_le_mul' hAone hR
  · have hrL:r<1:=lt_of_not_ge hr1
    obtain ⟨N,hlo,hhi⟩:=exists_power_bracket (q:=((2:ℝ)⁻¹)) (r:=r) (by norm_num) (by norm_num) hr hrL
    change dyScale (N+1)<r at hlo
    change r≤dyScale N at hhi
    let F:=Finset.univ.filter (fun w:Fin N→Word D=>levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x))
    have hSub:binaryPoint ⁻¹' ball x r⊆⋃w∈F,nodeCylinder (⟨N,w⟩:Node D):=by
      intro ω hω
      let w : Fin N→Word D:=fun i=>ω i.val
      have H:=binaryCode_near (nodeOf_mem ω N) hω hhi
      change levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x) at H
      have hw:w∈F:=by
        unfold F
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _,H⟩
      exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,nodeOf_mem ω N⟩⟩
    have hδr:dyScale N≤2*r:=by linarith [dyScale_succ_eq N]
    have hP:frostWeight t^N≤(2:ℝ≥0∞)^(t:ℝ)*ENNReal.ofReal (r^(t:ℝ)):=by
      rw [frostWeight_pow,ENNReal.ofReal_rpow_of_nonneg (dyScale_pos N).le t.coe_nonneg]
      calc
        _≤ENNReal.ofReal ((2*r)^(t:ℝ)):=ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (dyScale_pos N).le hδr t.coe_nonneg)
        _=_:=by rw [Real.mul_rpow (by norm_num) hr.le,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_nonneg (by norm_num) t.coe_nonneg];norm_num
    rw [Measure.map_apply binaryPoint_continuous.measurable measurableSet_ball]
    calc
      _≤ν (⋃w∈F,nodeCylinder (⟨N,w⟩:Node D)):=measure_mono hSub
      _≤∑w∈F,ν (nodeCylinder (⟨N,w⟩:Node D)):=measure_biUnion_finset_le _ _
      _≤∑w∈F,C*frostWeight t^N:=Finset.sum_le_sum fun w hw=>hCyl _
      _=(F.card:ℝ≥0∞)*(C*frostWeight t^N):=by simp [nsmul_eq_mul]
      _≤(7:ℝ≥0∞)^D*(C*frostWeight t^N):=mul_le_mul_left (by exact_mod_cast nearLevelCard N x) _
      _≤(7:ℝ≥0∞)^D*(C*((2:ℝ≥0∞)^(t:ℝ)*ENNReal.ofReal (r^(t:ℝ)))):=mul_le_mul_right (mul_le_mul_right hP C) _
      _≤A*ENNReal.ofReal (r^(t:ℝ)):=by
        have H:C*(7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ)≤ A:=le_add_self
        convert mul_le_mul_left H (ENNReal.ofReal (r^(t:ℝ))) using 1 <;> ring

/-- Full analytic-set Frostman on the unit cube. The compact piece,
true countably additive probability and all ball tests are constructed
in the dyadic path space and then transported by the actual binary map. -/
theorem unitCube_analytic_frostman {D:ℕ}(E:Set (Param D))(hE:AnalyticSet E)(hCube:E⊆unitCube D)
    (t:NNReal)(ht:0<t)(hDim:(t:ℝ≥0∞)<dimH E):
    ∃K⊆E,IsCompact K∧∃σ:Measure (Param D),IsProbabilityMeasure σ∧σ Kᶜ=0∧Frostman σ t:=by
  let A:=binaryPoint ⁻¹' E
  have hA:AnalyticSet A:=hE.preimage binaryPoint_continuous
  have hD:(t:ℝ≥0∞)≤D:=hDim.le.trans ((dimH_mono (subset_univ E)).trans_eq (Real.dimH_univ_pi_fin D))
  have hPos:0<capacity (frostWeight t) A:=binary_preimage_capacity_pos hCube ht hDim
  obtain ⟨a,ha,haCap⟩:=exists_between hPos
  obtain ⟨L,hL,hLComp,hLcap⟩:=analytic_capacity_compact (weight_uniform_le hD) A hA haCap
  obtain ⟨ν,hν,hConull,C,hC,hCyl⟩:=actual_compact_tree_frostman _ L hLComp (ha.trans_le hLcap)
  letI:IsProbabilityMeasure ν:=hν
  let σ:=ν.map binaryPoint
  let K:=binaryPoint '' L
  have hK:IsCompact K:=hLComp.image binaryPoint_continuous
  refine ⟨K,image_subset_iff.mpr hL,hK,σ,(Measure.isProbabilityMeasure_map_iff binaryPoint_continuous.measurable.aemeasurable).mpr inferInstance,?_,binary_pushforward_ball ν t C hC hCyl⟩
  rw [Measure.map_apply binaryPoint_continuous.measurable hK.measurableSet.compl]
  apply measure_mono_null (t:=Lᶜ) _ hConull
  intro ω hω
  change binaryPoint ω ∉ K at hω
  exact fun hωL=>hω ⟨ω,hωL,rfl⟩
end
end R339.Frostman

end

/-! ## R339.CSWZSnapGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def snap {d:ℕ}(δ:ℝ)(x:Param d):Param d:= gridCenter δ (gridIndex δ x)
def GridPoints {d:ℕ}(δ:ℝ)(P:Finset (Param d)):Prop:=∀p∈P,∃u:Lattice d,p=gridCenter δ u
lemma snap_dist {d:ℕ}{δ:ℝ}(hδ:0<δ)(x:Param d):dist x (snap δ x)≤δ:=
  grid_dist_center hδ ((gridCell_iff hδ _ _).mpr rfl)
lemma snap_injOn {d:ℕ}{δ:ℝ}(hδ:0<δ){P:Finset (Param d)}(hSep:Separated P δ):Set.InjOn (snap δ) (P:Set (Param d)):=
  fun x hx y hy h=>separated_gridIndex_inj hδ hSep hx hy (gridCenter_injective hδ h)
lemma snap_unit {d:ℕ}{δ:ℝ}(hδ:0<δ){x:Param d}(hx:x∈unitCube d):snap δ x∈unitCube d:=by
  intro i
  have hxi:=hx i
  have hGrid:x∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr rfl
  have hZ:0≤gridIndex δ x i:=Int.le_floor.mpr (by simpa [Int.cast_zero] using div_nonneg hxi.1 hδ.le)
  exact ⟨mul_nonneg (by exact_mod_cast hZ) hδ.le,(hGrid i).1.trans hxi.2⟩
lemma snap_grid {d:ℕ}(δ:ℝ)(P:Finset (Param d)):GridPoints δ (P.image (snap δ)):=by
  intro p hp
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  exact ⟨gridIndex δ x,rfl⟩
lemma gridPoint_card {d:ℕ}{δ:ℝ}(hδ:0<δ){P:Finset (Param d)}(hP:GridPoints δ P):
    projectionCoverCount δ P=P.card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain ⟨u,rfl⟩:=hP x hx
  obtain ⟨v,rfl⟩:=hP y hy
  rw [R339.Frostman.gridIndex_center hδ,R339.Frostman.gridIndex_center hδ] at he
  rw [he]
lemma gridPoint_subset {d:ℕ}{δ:ℝ}{P Q:Finset (Param d)}(hP:GridPoints δ P)(hQ:Q⊆P):GridPoints δ Q:=
  fun x hx=>hP x (hQ hx)
lemma snap_filter_bound {d:ℕ}{δ r t C:ℝ}(hδ:0<δ)(hr:δ≤r){P:Finset (Param d)}(hSep:Separated P δ)
    (hF:DiscreteFrostman P δ t C)(u:Lattice d):
    (((P.image (snap δ)).filter fun x=>x∈gridCell r u).card:ℝ)≤C*(4*r)^t*(P.card:ℝ):=by
  have hr0:0<r:=hδ.trans_le hr
  let Q:=P.filter (fun x=>x∈ball (gridCenter r u) (4*r))
  have hSub:((P.image (snap δ)).filter fun x=>x∈gridCell r u)⊆Q.image (snap δ):=by
    intro z hz
    obtain ⟨hzP,hzC⟩:=Finset.mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hzP
    have H1:=snap_dist hδ x
    have H2:=grid_dist_center hr0 hzC
    have H3:=dist_triangle x (snap δ x) (gridCenter r u)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by change dist x _<4*r;linarith⟩,rfl⟩
  have H:(((P.image (snap δ)).filter fun x=>x∈gridCell r u).card:ℝ)≤Q.card:=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  exact H.trans (hF (gridCenter r u) (4*r) (by linarith))

lemma snap_literal_frostman {d B N:ℕ}{P:Finset (Param d)}{t C:ℝ}
    (hSep:Separated P (baseScale B N))(hDF:DiscreteFrostman P (baseScale B N) t C):
    LiteralGridFrostman (baseScale B N) t (C*(4:ℝ)^t) (B*N) (P.image (snap (baseScale B N))):=by
  intro i hi u
  let δ:=baseScale B N
  let r:=dyScale i
  have hδ:0<δ:=baseScale_pos B N
  have hr:0<r:=dyScale_pos i
  rw [gridPoint_card hδ (snap_grid δ P),Finset.card_image_of_injOn (snap_injOn hδ hSep),
    gridPoint_card hδ (gridPoint_subset (snap_grid δ P) (Finset.filter_subset _ _))]
  refine (snap_filter_bound hδ (dyScale_le i (B*N) hi) hSep hDF u).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hr.le]
  ring

def directionCenter {D:ℕ}(B N:ℕ)(g:Fin D→ℕ):Param D:=fun i=>(g i:ℝ)*baseScale B N
lemma directionCenter_mem {D B N:ℕ}(g:Fin D→ℕ):directionCenter B N g∈baseCell (2^B) N g:=by
  intro i
  change (g i:ℝ)*(baseInv (2^B))^N≤(g i:ℝ)*baseScale B N∧(g i:ℝ)*baseScale B N<((g i:ℝ)+1)*(baseInv (2^B))^N
  rw [←dyScale_eq_base B N]
  change (g i:ℝ)*baseScale B N≤(g i:ℝ)*baseScale B N∧(g i:ℝ)*baseScale B N<((g i:ℝ)+1)*baseScale B N
  exact ⟨le_rfl,by linarith [baseScale_pos B N]⟩
lemma directionCenter_unit {D B N:ℕ}{F:Finset (Fin D→ℕ)}(hF:cellUnion (2^B) N F⊆unitCube D)
    {g:Fin D→ℕ}(hg:g∈F):directionCenter B N g∈unitCube D:=
  hF (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,directionCenter_mem g⟩⟩)
lemma directionCenter_dist {D B N:ℕ}{g:Fin D→ℕ}{θ:Param D}(hθ:θ∈baseCell (2^B) N g):
    dist θ (directionCenter B N g)≤baseScale B N:=by
  apply (dist_pi_le_iff (baseScale_pos B N).le).mpr
  intro i
  rw [directionCenter,Real.dist_eq]
  have H:=hθ i
  change (g i:ℝ)*(baseInv (2^B))^N≤θ i∧θ i<((g i:ℝ)+1)*(baseInv (2^B))^N at H
  rw [←dyScale_eq_base B N] at H
  change (g i:ℝ)*baseScale B N≤θ i∧θ i<((g i:ℝ)+1)*baseScale B N at H
  exact abs_le.mpr ⟨by linarith [H.1,baseScale_pos B N],by linarith [H.2]⟩

/-- Replacement of points by their actual dyadic grid origins and
parameters by their actual cell origins costs only a dimensional
covering constant. -/
theorem snap_projection_bound {B N k m:ℕ}{g:Fin (k*m)→ℕ}{θ:Param (k*m)}
    (hθ:θ∈baseCell (2^B) N g)(hθU:θ∈unitCube (k*m))
    (Q:Finset (Param (k+m)))(hQU:∀x∈Q,x∈unitCube (k+m)):
    projectionCoverCount (baseScale B N) ((Q.image (snap (baseScale B N))).image (coordinateProjection (directionCenter B N g)))≤
      projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ))*(4*m+5)^k:=by
  let δ:=baseScale B N
  let w:=directionCenter B N g
  let F:Finset (Lattice k):=(Q.image (coordinateProjection θ)).image (gridIndex δ)
  have hδ:=baseScale_pos B N
  have hSub:(((Q.image (snap δ)).image (coordinateProjection w)).image (gridIndex δ))⊆gridExpand ((2*m+2:ℕ):ℤ) F:=by
    intro p hp
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    have hSnapU:=snap_unit hδ (hQU x hx)
    have H1:=coordinateProjection_dist_input hθU (snap δ x) x
    have H2:=coordinateProjection_dist_parameter hSnapU w θ
    have hClose:dist (coordinateProjection w (snap δ x)) (coordinateProjection θ x)≤((2*m+1:ℕ):ℝ)*δ:=by
      have h1:=snap_dist hδ x
      rw [dist_comm] at h1
      have h2:=directionCenter_dist hθ
      rw [dist_comm] at h2
      calc
        _≤dist (coordinateProjection w (snap δ x)) (coordinateProjection θ (snap δ x))+dist (coordinateProjection θ (snap δ x)) (coordinateProjection θ x):=dist_triangle _ _ _
        _≤(m:ℝ)*δ+((m:ℝ)+1)*δ:=add_le_add (H2.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (H1.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
        _=_:=by push_cast;ring
    have hNear:=gridIndex_near hδ _ _ (2*m+1) hClose
    have hw:gridIndex δ (coordinateProjection θ x)∈F:=Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨_,hw,gridNeighbors_mem ?_⟩
    intro i
    exact (hNear i).trans_eq (by push_cast;ring)
  change _≤F.card*(4*m+5)^k
  refine (Finset.card_le_card hSub).trans ((gridExpand_card (by positivity) F).trans_eq ?_)
  congr 2
  omega
end
end R339.CSWZ

end

/-! ## R339.CSWZCubeEncoding -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

abbrev CubeAlphabet (B d:ℕ):=Fin d→Fin (2^B)
def cubeAddress {B d:ℕ}:(n:ℕ)→TreeWords (CubeAlphabet B d) n→Fin d→ℕ
  | 0,_ => 0
  | n+1,w => fun i=>2^B*cubeAddress n (Fin.init w) i+(w (Fin.last n) i).val
lemma cubeAddress_lt {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n)(i:Fin d):cubeAddress n w i<(2^B)^n:=by
  induction n with
  |zero=>simp [cubeAddress,Pi.zero_apply]
  |succ n ih=>
    rw [cubeAddress,pow_succ]
    change 2^B*cubeAddress n (Fin.init w) i+(w (Fin.last n) i).val<(2^B)^n*2^B
    have h1:=ih (Fin.init w)
    have h2: (w (Fin.last n) i).val<2^B:=(w (Fin.last n) i).isLt
    have h3:cubeAddress n (Fin.init w) i+1≤(2^B)^n:=Nat.succ_le_of_lt h1
    calc
      _<2^B*(cubeAddress n (Fin.init w) i+1):=by rw [Nat.mul_add,Nat.mul_one];omega
      _≤_:=by rw [Nat.mul_comm ((2:ℕ)^B)];exact Nat.mul_le_mul_right _ h3
lemma cubeAddress_inj {B d:ℕ}(n:ℕ):Function.Injective (cubeAddress (B:=B) (d:=d) n):=by
  induction n with
  |zero=>intro w z h;exact Subsingleton.elim w z
  |succ n ih=>
    intro w z h
    have H:∀i:Fin d,2^B*cubeAddress n (Fin.init w) i+(w (Fin.last n) i).val=2^B*cubeAddress n (Fin.init z) i+(z (Fin.last n) i).val:=congrFun h
    have hLast:w (Fin.last n)=z (Fin.last n):=by
      funext i
      apply Fin.ext
      have he:=congrArg (fun q:ℕ=>q % 2^B) (H i)
      simpa [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt (w (Fin.last n) i).isLt,Nat.mod_eq_of_lt (z (Fin.last n) i).isLt] using he
    have hInit:Fin.init w=Fin.init z:=ih (funext fun i=>by
      have he:=H i
      rw [hLast] at he
      exact Nat.eq_of_mul_eq_mul_left (by positivity:0<2^B) (Nat.add_right_cancel he))
    rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,hInit,hLast]
lemma cubeAddress_surj {B d:ℕ}(n:ℕ)(u:Fin d→ℕ)(hu:∀i,u i<(2^B)^n):
    ∃w:TreeWords (CubeAlphabet B d) n,cubeAddress n w=u:=by
  induction n generalizing u with
  |zero=>
    refine ⟨Fin.elim0,funext fun i=>?_⟩
    have H:=hu i
    simpa [cubeAddress,Pi.zero_apply] using (show 0=u i by simp at H;omega)
  |succ n ih=>
    let v:Fin d→ℕ:=fun i=>u i/2^B
    have hv:∀i,v i<(2^B)^n:=fun i=> (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ] using hu i)
    obtain ⟨w,hw⟩:=ih v hv
    let a:CubeAlphabet B d:=fun i=>⟨u i % 2^B,Nat.mod_lt _ (by positivity)⟩
    refine ⟨Fin.snoc w a,funext fun i=>?_⟩
    rw [cubeAddress,Fin.init_snoc,Fin.snoc_last,hw]
    change 2^B*(u i/2^B)+u i%2^B=u i
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _

def cubePoint {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n):Param d:=fun i=>(cubeAddress n w i:ℝ)*baseScale B n
lemma cubePoint_inj {B d:ℕ}(n:ℕ):Function.Injective (cubePoint (B:=B) (d:=d) n):=by
  intro w z h
  apply cubeAddress_inj n
  funext i
  have hi:=congrFun h i
  change (cubeAddress n w i:ℝ)*baseScale B n=(cubeAddress n z i:ℝ)*baseScale B n at hi
  exact_mod_cast mul_right_cancel₀ (baseScale_pos B n).ne' hi
lemma baseScale_succ_mul (B n:ℕ):(2:ℝ)^B*baseScale B (n+1)=baseScale B n:=by
  rw [baseScale_eq_pow,baseScale_eq_pow,pow_succ]
  have H:(2:ℝ)^B*dyScale B=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  calc
    _=(dyScale B)^n*((2:ℝ)^B*dyScale B):=by ring
    _=_:=by rw [H,mul_one]
lemma baseScale_product (B n:ℕ):((2:ℝ)^B)^n*baseScale B n=1:=by
  rw [baseScale_eq_pow,←mul_pow]
  have H:(2:ℝ)^B*dyScale B=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  rw [H,one_pow]
lemma cubePoint_grid_parent {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) (n+1)):
    snap (baseScale B n) (cubePoint (B:=B) (d:=d) (n+1) w)=cubePoint n (Fin.init w):=by
  let u:Lattice d:=fun i=>cubeAddress n (Fin.init w) i
  have hCell:cubePoint (n+1) w∈gridCell (baseScale B n) u:=by
    intro i
    change ((cubeAddress n (Fin.init w) i:ℕ):ℝ)*baseScale B n≤(cubeAddress (n+1) w i:ℝ)*baseScale B (n+1)∧
      (cubeAddress (n+1) w i:ℝ)*baseScale B (n+1)<((cubeAddress n (Fin.init w) i:ℝ)+1)*baseScale B n
    rw [cubeAddress]
    push_cast
    have H:=baseScale_succ_mul B n
    have hD:=baseScale_pos B (n+1)
    have hDigit:((w (Fin.last n) i).val:ℝ)<(2:ℝ)^B:=by exact_mod_cast (w (Fin.last n) i).isLt
    have hDigit0:0≤((w (Fin.last n) i).val:ℝ):=by positivity
    rw [←H]
    constructor
    · nlinarith [mul_nonneg hDigit0 hD.le]
    · nlinarith [mul_lt_mul_of_pos_right hDigit hD]
  rw [snap,(gridCell_iff (baseScale_pos B n) _ _).mp hCell]
  rfl
lemma cubePoint_grid {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n):
    ∃u:Lattice d,cubePoint n w=gridCenter (baseScale B n) u:=⟨fun i=>cubeAddress n w i,rfl⟩
lemma cubePoint_half {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n):∀i,0≤cubePoint n w i∧cubePoint n w i<1:=by
  intro i
  have H:((cubeAddress n w i:ℕ):ℝ)<((2:ℝ)^B)^n:=by exact_mod_cast cubeAddress_lt n w i
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (baseScale_pos B n).le,?_⟩
  change (cubeAddress n w i:ℝ)*baseScale B n<1
  exact (mul_lt_mul_of_pos_right H (baseScale_pos B n)).trans_eq (baseScale_product B n)
lemma cubePoint_surj {B d:ℕ}(n:ℕ)(x:Param d)(hx:∃u:Lattice d,x=gridCenter (baseScale B n) u)
    (hHalf:∀i,0≤x i∧x i<1):∃w:TreeWords (CubeAlphabet B d) n,cubePoint n w=x:=by
  obtain ⟨u,rfl⟩:=hx
  let v:Fin d→ℕ:=fun i=>(u i).toNat
  have hu0:∀i,0≤u i:=fun i=>by
    have H:0≤(u i:ℝ)*baseScale B n:=(hHalf i).1
    exact_mod_cast (nonneg_of_mul_nonneg_left H (baseScale_pos B n))
  have hv:∀i,v i<(2^B)^n:=by
    intro i
    have H: (u i:ℝ)*baseScale B n<1:=(hHalf i).2
    rw [←baseScale_product B n] at H
    have H':(u i:ℝ)<((2:ℝ)^B)^n:=lt_of_mul_lt_mul_right H (baseScale_pos B n).le
    have hNat:(u i:ℝ)=(v i:ℝ):=by dsimp [v];exact_mod_cast (Int.toNat_of_nonneg (hu0 i)).symm
    rw [hNat] at H'
    exact_mod_cast H'
  obtain ⟨w,hw⟩:=cubeAddress_surj n v hv
  refine ⟨w,funext fun i=>?_⟩
  rw [cubePoint,hw,gridCenter]
  have he:((v i:ℕ):ℝ)=(u i:ℝ):=by dsimp [v];exact_mod_cast Int.toNat_of_nonneg (hu0 i)
  rw [he]
end
end R339.CSWZ

end

/-! ## R339.CSWZCubeUniform -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def cubeParent {d:ℕ}(B n:ℕ)(P:Finset (Param d)):Finset (Param d):=P.image (snap (baseScale B n))
def cubeChildren {d:ℕ}(B n:ℕ)(P:Finset (Param d))(u:Param d):Finset (Param d):=P.filter fun x=>snap (baseScale B n) x=u

def CubeUniform {d:ℕ}(B:ℕ):(n:ℕ)→Finset (Param d)→Prop
  | 0,P => P.Nonempty
  | n+1,P => ∃b:ℕ,0<b∧CubeUniform B n (cubeParent B n P)∧∀u∈cubeParent B n P,(cubeChildren B n P u).card=b
lemma cubeParent_image_eq {B d n:ℕ}(P:Finset (TreeWords (CubeAlphabet B d) (n+1))):
    cubeParent B n (P.image (cubePoint (n+1)))=(parentWords P).image (cubePoint n):=by
  unfold cubeParent parentWords
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr (fun w _=>cubePoint_grid_parent n w)
lemma cubeChildren_image_eq {B d n:ℕ}(P:Finset (TreeWords (CubeAlphabet B d) (n+1)))(u:TreeWords (CubeAlphabet B d) n):
    cubeChildren B n (P.image (cubePoint (n+1))) (cubePoint n u)=(wordFiber P u).image (cubePoint (n+1)):=by
  unfold cubeChildren wordFiber
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,h⟩
    refine ⟨w,⟨hw,?_⟩,rfl⟩
    apply cubePoint_inj n
    rwa [cubePoint_grid_parent] at h
  · rintro ⟨w,⟨hw,hw'⟩,rfl⟩
    exact ⟨⟨w,hw,rfl⟩,by rw [cubePoint_grid_parent,hw']⟩
lemma cubeUniform_of_uniformTree {B d n:ℕ}{P:Finset (TreeWords (CubeAlphabet B d) n)}
    (hP:UniformTree n P):CubeUniform B n (P.image (cubePoint n)):=by
  induction n with
  |zero=>exact (uniformTree_nonempty hP).image _
  |succ n ih=>
    obtain ⟨b,hb,hParent,hFib⟩:=hP
    refine ⟨b,hb,?_,?_⟩
    · rw [cubeParent_image_eq]
      exact ih hParent
    · rw [cubeParent_image_eq]
      intro x hx
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
      rw [cubeChildren_image_eq,Finset.card_image_of_injective _ (cubePoint_inj _),hFib u hu]

/-- Actual dyadic uniform extraction for Euclidean grid sets in
[0,1)^d, with explicit loss at most 2(dB+1) per block and all occupied
parent-cube branching counts uniform. This instantiates the finite
rooted-tree extraction with real b-adic grid geometry, not abstract
branching data alone. -/
theorem cube_uniform_extract {B d:ℕ}(n:ℕ)(P:Finset (Param d))(hP:P.Nonempty)
    (hPg:GridPoints (baseScale B n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∃Q⊆P,CubeUniform B n Q∧P.card≤(2*(B*d+1))^n*Q.card:=by
  let W:Finset (TreeWords (CubeAlphabet B d) n):=Finset.univ.filter fun w=>cubePoint n w∈P
  have hW:W.image (cubePoint n)=P:=by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj n x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  have hWn:W.Nonempty:=by apply Finset.Nonempty.of_image (f:=cubePoint n);rwa [hW]
  have hWcard:W.card=P.card:=by rw [←hW,Finset.card_image_of_injective _ (cubePoint_inj n)]
  obtain ⟨V,hV,hVunif,hVcard⟩:=uniform_tree_extract n W hWn
  let Q:=V.image (cubePoint n)
  refine ⟨Q,?_,cubeUniform_of_uniformTree hVunif,?_⟩
  · rw [←hW]
    exact Finset.image_subset_image hV
  · have hAlphabet:Fintype.card (CubeAlphabet B d)=(2:ℕ)^(B*d):=by simp [CubeAlphabet,Fintype.card_fun,←pow_mul]
    have hConst:Nat.log 2 (Fintype.card (CubeAlphabet B d))=B*d:=by rw [hAlphabet,Nat.log_pow (by norm_num)]
    rw [hConst,hWcard] at hVcard
    change P.card≤_* (V.image (cubePoint n)).card
    rwa [Finset.card_image_of_injective _ (cubePoint_inj n)]
end
end R339.CSWZ

end

/-! ## R339.CSWZCubeHierarchy -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma dyScale_ratio {i j:ℕ}(h:i≤j):dyScale i=(2:ℝ)^(j-i)*dyScale j:=by
  have H:j=i+(j-i):=Nat.add_sub_of_le h |>.symm
  have hEq:dyScale j=dyScale i*dyScale (j-i):=by conv_lhs=>rw [H];exact dyScale_mul _ _
  have he:dyScale (j-i)*(2:ℝ)^(j-i)=1:=by unfold dyScale;rw [inv_pow,inv_mul_cancel₀ (by positivity)]
  rw [hEq]
  calc
    _=dyScale i*1:=by ring
    _=dyScale i*(dyScale (j-i)*(2:ℝ)^(j-i)):=by rw [he]
    _=_:=by ring

lemma snap_nested {d i j:ℕ}(h:i≤j)(x:Param d):snap (dyScale i) (snap (dyScale j) x)=snap (dyScale i) x:=by
  let r:=dyScale i
  let δ:=dyScale j
  let u:=gridIndex r x
  let v:=gridIndex δ x
  let K:ℤ:=(2:ℤ)^(j-i)
  have hr:=dyScale_pos i
  have hδ:=dyScale_pos j
  have hR:r=(K:ℝ)*δ:=by dsimp [r,δ,K];push_cast;exact dyScale_ratio h
  have hxU:x∈gridCell r u:=(gridCell_iff hr _ _).mpr rfl
  have hxV:x∈gridCell δ v:=(gridCell_iff hδ _ _).mpr rfl
  have hCell:snap δ x∈gridCell r u:=by
    intro l
    have H1:(u l:ℝ)*r≤x l:=(hxU l).1
    have H2:x l<((u l:ℝ)+1)*r:=(hxU l).2
    have H3:(v l:ℝ)*δ≤x l:=(hxV l).1
    have H4:x l<((v l:ℝ)+1)*δ:=(hxV l).2
    have hLo:u l*K≤v l:=by
      by_contra! h
      have hZ:v l+1≤u l*K:=h
      have hZr:(v l:ℝ)+1≤(u l:ℝ)*(K:ℝ):=by exact_mod_cast hZ
      rw [hR] at H1
      nlinarith [mul_le_mul_of_nonneg_right hZr hδ.le]
    have hHi:v l<(u l+1)*K:=by
      by_contra! h
      have hZ:((u l:ℝ)+1)*(K:ℝ)≤(v l:ℝ):=by exact_mod_cast h
      rw [hR] at H2
      nlinarith [mul_le_mul_of_nonneg_right hZ hδ.le]
    have hLoR:(u l:ℝ)*(K:ℝ)≤(v l:ℝ):=by exact_mod_cast hLo
    have hHiR:(v l:ℝ)<((u l:ℝ)+1)*(K:ℝ):=by exact_mod_cast hHi
    change (u l:ℝ)*r≤(v l:ℝ)*δ∧(v l:ℝ)*δ<((u l:ℝ)+1)*r
    rw [hR]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hLoR hδ.le],by nlinarith [mul_lt_mul_of_pos_right hHiR hδ]⟩
  change gridCenter r (gridIndex r (snap δ x))=gridCenter r u
  rw [(gridCell_iff hr _ _).mp hCell]
lemma snap_base_nested {d B i j:ℕ}(h:i≤j)(x:Param d):snap (baseScale B i) (snap (baseScale B j) x)=snap (baseScale B i) x:=
  snap_nested (Nat.mul_le_mul_left B h) x
lemma cubeParent_nested {d B i j:ℕ}(h:i≤j)(P:Finset (Param d)):
    cubeParent B i (cubeParent B j P)=cubeParent B i P:=by
  unfold cubeParent
  rw [Finset.image_image]
  exact Finset.image_congr (fun x _=>snap_base_nested h x)
lemma snap_id_grid {d:ℕ}{r:ℝ}(hr:0<r)(x:Param d)(hx:∃u:Lattice d,x=gridCenter r u):snap r x=x:=by
  obtain ⟨u,rfl⟩:=hx
  unfold snap
  rw [R339.Frostman.gridIndex_center hr]
lemma cubeParent_id {d B n:ℕ}{P:Finset (Param d)}(hP:GridPoints (baseScale B n) P):
    cubeParent B n P=P:=by
  unfold cubeParent
  have H:∀x∈P,snap (baseScale B n) x=id x:=fun x hx=>snap_id_grid (baseScale_pos B n) x (hP x hx)
  rw [Finset.image_congr H,Finset.image_id]
lemma cubeParent_grid {d:ℕ}(B n:ℕ)(P:Finset (Param d)):GridPoints (baseScale B n) (cubeParent B n P):=snap_grid _ _
lemma cubeChildren_card_sum {d:ℕ}(B n:ℕ)(P:Finset (Param d)):
    P.card=∑v∈cubeParent B n P,(cubeChildren B n P v).card:=Finset.card_eq_sum_card_fiberwise fun w hw=>Finset.mem_image_of_mem _ hw
lemma cubeUniform_nonempty {d B n:ℕ}{P:Finset (Param d)}(hP:CubeUniform B n P):P.Nonempty:=by
  induction n generalizing P with
  |zero=>exact hP
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=hP
    obtain ⟨v,hv⟩:=ih hPar
    obtain ⟨w,hw,_⟩:=Finset.mem_image.mp hv
    exact ⟨w,hw⟩

/-- Uniformity of every actual coarse level, and exact common
branching cardinal in the adjacent real b-adic grids. -/
theorem cubeUniform_levels {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hPU:CubeUniform B n P):
    (∀i≤n,CubeUniform B i (cubeParent B i P))∧
    (∀i<n,∃b:ℕ,0<b∧∀u∈cubeParent B i P,(cubeChildren B i (cubeParent B (i+1) P) u).card=b):=by
  induction n generalizing P with
  |zero=>
    refine ⟨fun i hi=>?_,?_⟩
    · have hi:i=0:=by omega
      subst i
      rwa [cubeParent_id hPg]
    · intro i hi;omega
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=hPU
    obtain ⟨hLevels,hBranch⟩:=ih (cubeParent_grid B n P) hPar
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases hn:i=n+1
      · subst i
        rw [cubeParent_id hPg]
        exact ⟨b,hb,hPar,hFib⟩
      · have hi':i≤n:=by omega
        have H:=hLevels i hi'
        rwa [cubeParent_nested hi'] at H
    · intro i hi
      by_cases hn:i=n
      · subst i
        refine ⟨b,hb,?_⟩
        rw [cubeParent_id hPg]
        exact hFib
      · have hi':i<n:=by omega
        obtain ⟨b',hb',hF'⟩:=hBranch i hi'
        refine ⟨b',hb',?_⟩
        rw [cubeParent_nested (by omega:i≤n),cubeParent_nested (by omega:i+1≤n)] at hF'
        exact hF'
end
end R339.CSWZ

end
