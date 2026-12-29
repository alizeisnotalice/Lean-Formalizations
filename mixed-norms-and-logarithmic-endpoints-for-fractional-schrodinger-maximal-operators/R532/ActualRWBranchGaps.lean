module
public import R532.ActualRWBranchEnvelope

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

/-- True connected components of the open gap set, expressed by their two
adjacent contact endpoints. -/
def rwBranchGap (K:Set ℝ) (p:ℝ×ℝ) : Prop :=
  p.1 < p.2 ∧ p.1∈K ∧ p.2∈K ∧ Disjoint (Ioo p.1 p.2) K

theorem rwBranchGap_at {K:Set ℝ}(hK:IsCompact K)
    {a b x:ℝ}(ha:a∈K) (hb:b∈K) (hax:a < x) (hxb:x < b) (hx:x∉K) :
    ∃ p:ℝ×ℝ,rwBranchGap K p ∧ x∈Ioo p.1 p.2:=by
  let L:=K∩Iic x
  let R:=K∩Ici x
  have hL:IsCompact L:=hK.inter_right isClosed_Iic
  have hR:IsCompact R:=hK.inter_right isClosed_Ici
  have hLn:L.Nonempty:=⟨a,ha,hax.le⟩
  have hRn:R.Nonempty:=⟨b,hb,hxb.le⟩
  have hl:=hL.sSup_mem hLn
  have hr:=hR.sInf_mem hRn
  have hlx:sSup L < x:=lt_of_le_of_ne hl.2 (fun H=>hx (H ▸ hl.1))
  have hxr:x < sInf R:=lt_of_le_of_ne hr.2 (fun H=>hx (H ▸ hr.1))
  refine ⟨(sSup L,sInf R),⟨hlx.trans hxr,hl.1,hr.1,?_⟩,hlx,hxr⟩
  apply Set.disjoint_left.mpr
  intro z hz hzK
  rcases le_total z x with hzx|hxz
  · exact (not_le_of_gt hz.1) (le_csSup hL.bddAbove ⟨hzK,hzx⟩)
  · exact (not_le_of_gt hz.2) (csInf_le hR.bddBelow ⟨hzK,hxz⟩)

theorem rwBranchGap_disjoint {K:Set ℝ}{p q:ℝ×ℝ}
    (hp:rwBranchGap K p) (hq:rwBranchGap K q) (hne:p≠q) :
    Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hleft:p.1=q.1:=by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact False.elim (Set.disjoint_left.mp hp.2.2.2 ⟨h,hy.1.trans hx.2⟩ hq.2.1)
    · exact h
    · exact False.elim (Set.disjoint_left.mp hq.2.2.2 ⟨h,hx.1.trans hy.2⟩ hp.2.1)
  have hright:p.2=q.2:=by
    rcases lt_trichotomy p.2 q.2 with h|h|h
    · exact False.elim (Set.disjoint_left.mp hq.2.2.2 ⟨hy.1.trans hx.2,h⟩ hp.2.2.1)
    · exact h
    · exact False.elim (Set.disjoint_left.mp hp.2.2.2 ⟨hx.1.trans hy.2,h⟩ hq.2.2.1)
  exact hne (Prod.ext hleft hright)

theorem rwBranchGap_countable (K:Set ℝ):
    {p:ℝ×ℝ|rwBranchGap K p}.Countable:=by
  apply Set.PairwiseDisjoint.countable_of_nonempty_interior
    (s:=fun p:ℝ×ℝ=>Ioo p.1 p.2)
  · intro p hp q hq hne
    exact rwBranchGap_disjoint hp hq hne
  · intro p hp
    rw [isOpen_Ioo.interior_eq]
    exact nonempty_Ioo.mpr hp.1

theorem rwBranchGap_cover {K:Set ℝ}(hK:IsCompact K)
    {a b:ℝ}(ha:a∈K) (hb:b∈K):
    Ioo a b\K⊆⋃p∈{q:ℝ×ℝ|rwBranchGap K q},Ioo p.1 p.2:=by
  intro x hx
  obtain ⟨p,hp,hx'⟩:=rwBranchGap_at hK ha hb hx.1.1 hx.1.2 hx.2
  exact Set.mem_iUnion₂.mpr ⟨p,hp,hx'⟩

theorem rwBranchGap_endpoints_in_unit {K:Set ℝ}(hK:K⊆Icc 0 1)
    {p:ℝ×ℝ}(hp:rwBranchGap K p):p.1∈Icc 0 1∧p.2∈Icc 0 1:=
  ⟨hK hp.2.1,hK hp.2.2.1⟩

theorem rwBranchGap_subunit {K:Set ℝ}(hK:K⊆Icc 0 1)
    {p:ℝ×ℝ}(hp:rwBranchGap K p):Ioo p.1 p.2⊆Icc 0 1:=
  fun _ hx=>⟨(hK hp.2.1).1.trans hx.1.le,hx.2.le.trans (hK hp.2.2.1).2⟩

/-- All but an arbitrarily small gap-set measure is covered by finitely many
genuine disjoint gap intervals. No assumption of finitely many components. -/
theorem rwBranchGap_finite_cover {K:Set ℝ}(hK:K⊆Icc 0 1)
    {e:ℝ≥0∞}(he:0 < e):
    ∃ F:Finset (ℝ×ℝ),(∀p∈F,rwBranchGap K p)∧
      volume ((⋃p∈{q:ℝ×ℝ|rwBranchGap K q},Ioo p.1 p.2)\⋃p∈F,Ioo p.1 p.2) < e:=by
  let A := {p:ℝ×ℝ|rwBranchGap K p}
  have hCount:A.Countable:=rwBranchGap_countable K
  let μ:Measure ℝ:=volume
  let G:ℝ×ℝ→Set ℝ:=fun p=>Ioo p.1 p.2
  have hG:∀ p∈A,MeasurableSet (G p):=fun _ _=>measurableSet_Ioo
  have hDisj:A.PairwiseDisjoint G:=fun _ hp _ hq hn=>rwBranchGap_disjoint hp hq hn
  have hFin:μ (⋃p∈A,G p)≠⊤:=ne_top_of_le_ne_top (by simp [μ] : μ (Icc (0:ℝ) 1)≠⊤)
    (measure_mono (by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p,hp,hxp⟩
      exact rwBranchGap_subunit hK hp hxp))
  have hFinSum:=hFin
  rw [measure_biUnion hCount hDisj hG] at hFinSum
  -- Finite partial sums of the actual lengths exhaust their countable sum.
  have hS:Summable (fun p:A=>μ (G p.val)):=ENNReal.summable
  have hTail:Tendsto (fun F:Finset A=>∑ p∈F,μ (G p.val)) atTop (𝓝 (∑'p:A,μ (G p.val))):=
    hS.hasSum
  have hTend:Tendsto (fun F:Finset A=>(∑'p:A,μ (G p.val))-∑ p∈F,μ (G p.val))
    atTop (𝓝 0):=by
    have := (ENNReal.continuous_sub_left hFinSum).continuousAt.tendsto.comp hTail
    rw [tsub_self] at this
    convert this using 1
    funext F
    simp only [Function.comp_apply]
  obtain ⟨F,hF⟩:= (hTend.eventually (gt_mem_nhds he)).exists
  let F':Finset (ℝ×ℝ):=F.image Subtype.val
  refine ⟨F',?_,?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q,hq,rfl⟩
    exact q.property
  have hEq:(⋃p∈F',G p)=(⋃p∈F,G p.val):=by
    ext x
    simp only [Set.mem_iUnion, F', Finset.mem_image]
    constructor
    · rintro ⟨p,⟨q,hq,rfl⟩,hx⟩
      exact ⟨q,hq,hx⟩
    · rintro ⟨p,hp,hx⟩
      exact ⟨p.val,⟨p,hp,rfl⟩,hx⟩
  have hSub:(⋃p∈F,G p.val)⊆⋃p∈A,G p:=by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨p,hp,hxp⟩
    exact Set.mem_iUnion₂.mpr ⟨p.val,p.property,hxp⟩
  have hFm:MeasurableSet (⋃p∈F,G p.val):=F.finite_toSet.measurableSet_biUnion (fun p _=>hG p.val p.property)
  have hFsum:μ (⋃p∈F,G p.val)=∑p∈F,μ (G p.val):=
    measure_biUnion_finset (fun p hp q hq hn=>hDisj p.property q.property (fun h=>hn (Subtype.ext h))) (fun p _=>hG p.val p.property)
  change μ ((⋃p∈A,G p)\⋃p∈F',G p) < e
  rw [hEq,measure_sdiff hSub hFm.nullMeasurableSet (ne_top_of_le_ne_top hFin (measure_mono hSub)),measure_biUnion hCount hDisj hG,hFsum]
  exact hF

end
end R532
