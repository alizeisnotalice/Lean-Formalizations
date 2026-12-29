module
public import R532.ActualRWBranchLocalLinear
public import R532.ActualRWBranchVitali

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchGood (f:ℝ→ℝ) (s u e:ℝ) (p:ℝ×ℝ):Prop :=
  p.1 < p.2 ∧ p.1∈Icc 0 1 ∧ p.2∈Icc 0 1 ∧
  s ≤ rwBranchSlope f p.1 p.2 ∧ rwBranchSlope f p.1 p.2 ≤ u ∧
  (rwBranchLinear f e p.1 p.2 ∨ rwBranchTent f s u e p.1 p.2)

theorem rwBranchGap_widen {s u η e:ℝ}{f:ℝ→ℝ}
    (hsu:s ≤ u) (hη:0 ≤ η) (he:η ≤ e)
    (hf:ContinuousOn f (Icc (0:ℝ) 1)){p:ℝ×ℝ}
    (hp:rwBranchGap (rwBranchContacts s u f) p):
    rwBranchGood f (s-η) (u+η) e p:=by
  obtain ⟨h1,h2,hT⟩:=rwBranchGap_tent hsu hf hp
  refine ⟨hp.1,hp.2.1.1,hp.2.2.1.1,by linarith,by linarith,Or.inr ⟨?_,?_⟩⟩
  · intro z hz
    have H:=hT.1 z hz
    simp only [zero_mul,sub_zero] at H
    have he':0 ≤ e*(p.2-p.1):=mul_nonneg (hη.trans he) (sub_nonneg.mpr hp.1.le)
    linarith
  · intro z hz
    have H:=hT.2 z hz
    simp only [zero_mul,sub_zero] at H
    have hA:=mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hz.1)
    have hB:=mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hz.2)
    have hC:=mul_le_mul_of_nonneg_left (show z-p.1 ≤ p.2-p.1 by linarith [hz.2]) hη
    have hD:=mul_le_mul_of_nonneg_left (show p.2-z ≤ p.2-p.1 by linarith [hz.1]) hη
    have hE:=mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hp.1.le)
    rcases min_cases (f p.1+u*(z-p.1)) (f p.2-s*(p.2-z)) with h|h
    · rw [h.1] at H
      exact (sub_le_sub_right (min_le_left _ _) _).trans (by nlinarith only [H,hC,hE])
    · rw [h.1] at H
      exact (sub_le_sub_right (min_le_right _ _) _).trans (by nlinarith only [H,hD,hE])

/-- For each genuine Lipschitz scale profile, a finite disjoint family of
regular affine or tent blocks covers all but the explicit end loss and
arbitrarily small further length. -/
theorem rwBranch_partition_one {s t u e η E:ℝ}{f:ℝ→ℝ}
    (hs:0 ≤ s) (hst:s < t) (htu:t < u) (hu:u ≤ 2)
    (hη:0 < η) (he:η ≤ e) (hE:0 < E)
    (hf:LipschitzWith 2 f) (h0:f 0=0)
    (hlo:∀x∈Icc (0:ℝ) 1,t*x-E ≤ f x) (hhi:f 1 ≤ t+E)
    {ρ:ℝ≥0∞}(hρ:0 < ρ):
    ∃ F:Finset (ℝ×ℝ),
      (∀p∈F,rwBranchGood f (s-η) (u+η) e p)∧
      (↑F:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
      volume (Icc (0:ℝ) 1\⋃p∈F,Icc p.1 p.2) ≤
        ENNReal.ofReal (E/(t-s)+2*E/(u-t))+2*ρ:=by
  let K:=rwBranchContacts s u f
  have hK:IsCompact K:=rwBranchContacts_compact hs (hst.trans htu).le hu hf.continuous
  have hKu:K⊆Icc (0:ℝ) 1:=inter_subset_left
  have hKn:K.Nonempty:=rwBranchContacts_nonempty hf.continuous.continuousOn
  let a:=sInf K
  let b:=sSup K
  have ha:a∈K:=hK.sInf_mem hKn
  have hb:b∈K:=hK.sSup_mem hKn
  obtain ⟨⟨a',ha',hA⟩,⟨b',hb',hB⟩⟩:=
    rwBranchContacts_near_ends hst htu hf.continuous.continuousOn h0 hlo hhi
  have haL:a ≤ E/(t-s):=(csInf_le hK.bddBelow ha').trans hA
  have hbL:1-2*E/(u-t) ≤ b:=hB.trans (le_csSup hK.bddAbove hb')
  have hab:a ≤ b:=csInf_le hK.bddBelow hb
  obtain ⟨G,hG,hGap⟩:=rwBranchGap_finite_cover hKu hρ
  let B: Set ℝ:=⋃p∈G,Icc p.1 p.2
  have hBc:IsClosed B:=G.finite_toSet.isClosed_biUnion (fun p _=>isClosed_Icc)
  let S:=(K∩Ioo (0:ℝ) 1∩{x | DifferentiableAt ℝ f x}) \ B
  have hK_S:volume (K\S)=0:=by
    have hDiff:volume {x | ¬DifferentiableAt ℝ f x}=0:=ae_iff.mp hf.ae_differentiableAt_real
    have hEnds:volume ({0,1}:Set ℝ)=0:=((Set.finite_singleton _).insert _).measure_zero _
    have hGB:volume (K∩B)=0:=by
      rw [show K∩B=⋃p∈G,K∩Icc p.1 p.2 by
        ext x
        change (x∈K ∧ x∈⋃p∈G,Icc p.1 p.2) ↔ x∈⋃p∈G,K∩Icc p.1 p.2
        constructor
        · rintro ⟨hx,hU⟩
          obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hU
          exact Set.mem_iUnion₂.mpr ⟨p,hp,hx,hxp⟩
        · intro hx
          obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
          exact ⟨hxp.1,Set.mem_iUnion₂.mpr ⟨p,hp,hxp.2⟩⟩]
      apply (measure_biUnion_null_iff G.countable_toSet).2
      intro p hp
      apply measure_mono_null (t:=({p.1,p.2}:Set ℝ)) _ (((Set.finite_singleton _).insert _).measure_zero _)
      intro x hx
      have H:=hG p hp
      have hN:¬x∈Ioo p.1 p.2:=fun h=>Set.disjoint_left.mp H.2.2.2 h hx.1
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rcases eq_or_lt_of_le hx.2.1 with h|h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hx.2.2 (le_of_not_gt (fun h'=>hN ⟨h,h'⟩)))
    apply measure_mono_null (t:=({0,1}:Set ℝ)∪{x | ¬DifferentiableAt ℝ f x}∪(K∩B))
    · intro x hx
      have hxu:=hKu hx.1
      by_cases h1:x∈Ioo (0:ℝ) 1
      · by_cases h2:DifferentiableAt ℝ f x
        · by_cases h3:x∈B
          · exact Or.inr ⟨hx.1,h3⟩
          · exact False.elim (hx.2 ⟨⟨⟨hx.1,h1⟩,h2⟩,h3⟩)
        · exact Or.inl (Or.inr h2)
      · left;left
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rcases eq_or_lt_of_le hxu.1 with h|h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm hxu.2 (le_of_not_gt (fun H=>h1 ⟨h,H⟩)))
    · rw [measure_union_null_iff,measure_union_null_iff]
      exact ⟨⟨hEnds,hDiff⟩,hGB⟩
  let Good:ℝ×ℝ→Prop:=fun p=>rwBranchGood f (s-η) (u+η) e p ∧ Disjoint (Icc p.1 p.2) B
  have hFine:∀x∈S,∀ε:ℝ,0 < ε → ∃r:ℝ,0 < r ∧ r ≤ ε∧Good (x-r,x+r):=by
    intro x hx ε hε
    have hxK:x∈K:=hx.1.1.1
    have hxI:x∈Ioo (0:ℝ) 1:=hx.1.1.2
    have hxD:DifferentiableAt ℝ f x:=hx.1.2
    obtain ⟨r₀,hr₀,hR⟩:=rwBranchContact_local_linear (hst.trans htu).le (hη.trans_le he) hη
      hf.continuous.continuousOn hxK hxI.1 hxI.2 hxD.hasDerivAt
    obtain ⟨r₁,hr₁,hSub⟩:=Metric.isOpen_iff.mp hBc.isOpen_compl x hx.2
    let r:=min (r₀/2) (min (r₁/2) ε)
    have hr:0 < r:=lt_min (by positivity) (lt_min (by positivity) hε)
    have hr0:r < r₀:=(min_le_left _ _).trans_lt (by linarith)
    have hr1:r < r₁:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    obtain ⟨hU,hsl,hsu,hLin⟩:=hR r hr hr0
    refine ⟨r,hr,(min_le_right _ _).trans (min_le_right _ _),⟨?_,?_⟩⟩
    · exact ⟨by linarith,hU (by constructor <;> linarith),hU (by constructor <;> linarith),
        hsl,hsu,Or.inl hLin⟩
    · apply Set.disjoint_left.mpr
      intro y hy hyB
      have hDist:dist y x < r₁:=by
        rw [Real.dist_eq]
        exact (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩).trans_lt hr1
      exact (hSub hDist) hyB
  obtain ⟨V,hV,hVDisj,hVcover⟩:=rwBranch_vitali_finite S Good hFine
    (fun p hp z hz=>⟨hp.1.2.1.1.trans hz.1,hz.2.trans hp.1.2.2.1.2⟩) hρ
  let F:=G∪V
  have hGu:(⋃p∈G,Icc p.1 p.2)⊆⋃p∈F,Icc p.1 p.2:=fun x hx=>by
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_union_left _ hp,hxp⟩
  have hVu:(⋃p∈V,Icc p.1 p.2)⊆⋃p∈F,Icc p.1 p.2:=fun x hx=>by
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_union_right _ hp,hxp⟩
  refine ⟨F,?_,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact rwBranchGap_widen (hst.trans htu).le hη.le he hf.continuous.continuousOn (hG p h)
    · exact (hV p h).2.1
  · intro p hp q hq hn
    change Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact rwBranchGap_disjoint (hG p hp) (hG q hq) hn
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hB:x∈B:=Set.mem_iUnion₂.mpr ⟨p,hp,hx.1.le,hx.2.le⟩
      exact Set.disjoint_left.mp (hV q hq).2.2 ⟨hy.1.le,hy.2.le⟩ hB
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hB:x∈B:=Set.mem_iUnion₂.mpr ⟨q,hq,hy.1.le,hy.2.le⟩
      exact Set.disjoint_left.mp (hV p hp).2.2 ⟨hx.1.le,hx.2.le⟩ hB
    · apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (hVDisj hp hq hn) ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
  let U: Set ℝ:=⋃p∈F,Icc p.1 p.2
  let V' : Set ℝ:=⋃p∈V,Icc p.1 p.2
  let G' : Set ℝ:=(⋃p∈{q:ℝ×ℝ | rwBranchGap K q},Ioo p.1 p.2)\⋃p∈G,Ioo p.1 p.2
  have hSdiff:volume (K\V') ≤ ρ:=by
    calc
      _ ≤ volume ((K\S)∪(S\V')):=measure_mono (by
        intro x hx
        by_cases h:x∈S
        · exact Or.inr ⟨h,hx.2⟩
        · exact Or.inl ⟨hx.1,h⟩)
      _ ≤ volume (K\S)+volume (S\V'):=measure_union_le _ _
      _ ≤ ρ:=by rw [hK_S,zero_add];exact hVcover.le
  have hCover:Icc (0:ℝ) 1\U⊆(Icc 0 a ∪ Icc b 1)∪((K\V')∪G'):=by
    intro x hx
    by_cases hax:x ≤ a
    · exact Or.inl (Or.inl ⟨hx.1.1,hax⟩)
    by_cases hbx:b ≤ x
    · exact Or.inl (Or.inr ⟨hbx,hx.1.2⟩)
    right
    by_cases hKx:x∈K
    · exact Or.inl ⟨hKx,fun H=>hx.2 (hVu H)⟩
    · right
      refine ⟨rwBranchGap_cover hK ha hb ⟨⟨lt_of_not_ge hax,lt_of_not_ge hbx⟩,hKx⟩,?_⟩
      intro H
      obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp H
      exact hx.2 (hGu (Set.mem_iUnion₂.mpr ⟨p,hp,hxp.1.le,hxp.2.le⟩))
  have htEnds:volume (Icc (0:ℝ) a∪Icc b 1) ≤ ENNReal.ofReal (E/(t-s)+2*E/(u-t)):=by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc,Real.volume_Icc,sub_zero,←ENNReal.ofReal_add (hKu ha).1 (sub_nonneg.mpr (hKu hb).2)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  change volume (Icc (0:ℝ) 1\U) ≤ _
  calc
    _ ≤ volume ((Icc 0 a∪Icc b 1)∪((K\V')∪G')):=measure_mono hCover
    _ ≤ volume (Icc 0 a∪Icc b 1)+volume ((K\V')∪G'):=measure_union_le _ _
    _ ≤ ENNReal.ofReal (E/(t-s)+2*E/(u-t))+(ρ+ρ):=
      add_le_add htEnds ((measure_union_le _ _).trans (add_le_add hSdiff hGap.le))
    _ = _:=by rw [show (2:ℝ≥0∞)*ρ=ρ+ρ by rw [two_mul]]

end
end R532
