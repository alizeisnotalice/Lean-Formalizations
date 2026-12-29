module
public import R532.ActualRWBranchRoundInterval

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchRound (p:ℝ×ℝ):ℕ×ℕ := (⌈p.1⌉₊,⌊p.2⌋₊)

theorem rwBranch_family_card {m τ:ℝ}(hm:0 < m) (hτ:0 < τ)
    (F:Finset (ℝ×ℝ))
    (hF:∀p∈F,p.1∈Icc 0 m∧p.2∈Icc 0 m∧τ*m ≤ p.2-p.1)
    (hDisj:(↑F:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (F.card:ℝ) ≤ 1/τ:=by
  have hV:volume (⋃p∈F,Ioo p.1 p.2) ≤ ENNReal.ofReal m:=by
    rw [←sub_zero m,←Real.volume_Icc]
    exact measure_mono (fun x hx=>by
      obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
      exact ⟨(hF p hp).1.1.trans hxp.1.le,hxp.2.le.trans (hF p hp).2.1.2⟩)
  rw [measure_biUnion_finset hDisj (fun _ _=>measurableSet_Ioo)] at hV
  simp only [Real.volume_Ioo] at hV
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p hp=>(mul_nonneg hτ.le hm.le).trans (hF p hp).2.2)] at hV
  have hSum:∑p∈F,(p.2-p.1) ≤ m:=(ENNReal.ofReal_le_ofReal_iff hm.le).mp hV
  have H:(F.card:ℝ)*(τ*m) ≤ m:=by
    calc
      _ = ∑p∈F,τ*m := by simp
      _ ≤ ∑p∈F,(p.2-p.1) := Finset.sum_le_sum (fun p hp=>(hF p hp).2.2)
      _ ≤ m := hSum
  apply (le_div_iff₀ hτ).2
  exact (mul_le_mul_iff_of_pos_right hm).mp (by nlinarith only [H])

theorem rwBranchRound_bounds {m:ℝ}{p:ℝ×ℝ}(ha:p.1∈Icc 0 m) (hb:p.2∈Icc 0 m):
    p.1 ≤ ((rwBranchRound p).1:ℝ) ∧ ((rwBranchRound p).1:ℝ)-p.1 ≤ 1 ∧
    ((rwBranchRound p).2:ℝ) ≤ p.2 ∧ p.2-((rwBranchRound p).2:ℝ) ≤ 1:=by
  refine ⟨Nat.le_ceil _,?_,Nat.floor_le hb.1,?_⟩
  · have H:=Nat.ceil_lt_add_one ha.1
    unfold rwBranchRound;dsimp;linarith
  · have H:=Nat.sub_one_lt_floor p.2
    unfold rwBranchRound;dsimp;linarith

theorem rwBranchRound_cover_loss {m:ℝ}(F:Finset (ℝ×ℝ))
    (hF:∀p∈F,p.1∈Icc 0 m∧p.2∈Icc 0 m)
    (hLen:∀p∈F,0 < ((rwBranchRound p).2:ℝ)-((rwBranchRound p).1:ℝ)):
    volume (Icc (0:ℝ) m\⋃q∈F.image rwBranchRound,Icc (q.1:ℝ) q.2) ≤
      volume (Icc (0:ℝ) m\⋃p∈F,Icc p.1 p.2)+ENNReal.ofReal (2*(F.card:ℝ)):=by
  let Q:=F.image rwBranchRound
  let G:ℝ×ℝ→Set ℝ:=fun p=>Icc p.1 p.2\Icc ((rwBranchRound p).1:ℝ) (rwBranchRound p).2
  have hSub:Icc (0:ℝ) m\⋃q∈Q,Icc (q.1:ℝ) q.2⊆
      (Icc (0:ℝ) m\⋃p∈F,Icc p.1 p.2) ∪ ⋃p∈F,G p:=by
    intro x hx
    by_cases h:x∈⋃p∈F,Icc p.1 p.2
    · right
      obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp h
      refine Set.mem_iUnion₂.mpr ⟨p,hp,hxp,?_⟩
      intro h
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨rwBranchRound p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,h⟩)
    · exact Or.inl ⟨hx.1,h⟩
  have hG:∀p∈F,volume (G p) ≤ ENNReal.ofReal 2:=by
    intro p hp
    obtain ⟨hA,hC,hB,hD⟩:=rwBranchRound_bounds (hF p hp).1 (hF p hp).2
    let c:ℝ:=(rwBranchRound p).1
    let d:ℝ:=(rwBranchRound p).2
    have hS:G p⊆Icc p.1 c∪Icc d p.2:=by
      intro x hx
      by_cases h:x ≤ c
      · exact Or.inl ⟨hx.1.1,h⟩
      · exact Or.inr ⟨le_of_not_ge (fun hy=>hx.2 ⟨(lt_of_not_ge h).le,hy⟩),hx.1.2⟩
    refine (measure_mono hS).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc,Real.volume_Icc,←ENNReal.ofReal_add (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
    apply ENNReal.ofReal_le_ofReal
    change c-p.1+(p.2-d) ≤ 2
    linarith
  have hSum:volume (⋃p∈F,G p) ≤ ENNReal.ofReal (2*(F.card:ℝ)):=by
    refine (measure_biUnion_finset_le F G).trans ?_
    have H:(∑ _p∈F,(2:ℝ))=2*(F.card:ℝ):=by simp [mul_comm]
    rw [←H,ENNReal.ofReal_sum_of_nonneg (fun _ _=>by norm_num)]
    exact Finset.sum_le_sum hG
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hSum))

/-- The exact natural-level interval family used for the discrete branching
function. The original global superlinearity tolerance can be chosen small
after the desired local error; all rounding losses are paid explicitly. -/
theorem rw_actual_prop64_integer {s t u ε:ℝ}(hs:0 < s) (hst:s < t) (htu:t < u)
    (hu:u ≤ 2) (hε:0 < ε):
    ∃η τ:ℝ,0 < η ∧ 0 < τ ∧ ∃m₀:ℕ,∀m:ℕ,m₀ ≤ m→
      ∀f:ℝ→ℝ,LipschitzOnWith 2 f (Icc 0 (m:ℝ))→f 0=0→
      (∀x∈Icc 0 (m:ℝ),t*x-η^2*m ≤ f x)→f m ≤ (t+η^2)*m→
      ∃F:Finset (ℕ×ℕ),
        (∀p∈F,p.1 < p.2 ∧ p.2 ≤ m∧
          rwBranchGoodOn f s u ε m ((p.1:ℝ),(p.2:ℝ))∧τ*m ≤ (p.2:ℝ)-p.1)∧
        (↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Ioo (p.1:ℝ) (p.2:ℝ))∧
        volume (Icc (0:ℝ) m\⋃p∈F,Icc (p.1:ℝ) (p.2:ℝ)) ≤
          ENNReal.ofReal ((4/(t-s)+8/(u-t)+3)*ε^2*m):=by
  let η:=min (ε/16) (min ((t-s)/4) ((u-t)/4))
  have hη:0 < η:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηε:η ≤ ε/16:=min_le_left _ _
  have hηs:η ≤ (t-s)/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hηu:η ≤ (u-t)/4:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨τ,hτ,hU⟩:=rw_actual_prop64 (s:=s+η) (t:=t) (u:=u-η) (ε:=η)
    (by linarith) (by linarith) (by linarith) (by linarith) hη
  let B:=max (4/τ) (max (16/(τ*η)) (2/(τ*ε^2)))
  let m₀:=⌈B⌉₊
  refine ⟨η,τ/2,hη,by positivity,m₀,?_⟩
  intro m hm f hf h0 hlo hhi
  have hB:B ≤ (m:ℝ):=(Nat.le_ceil B).trans (by exact_mod_cast hm)
  have hM1:4/τ ≤ (m:ℝ):=(le_max_left _ _).trans hB
  have hM2:16/(τ*η) ≤ (m:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hM3:2/(τ*ε^2) ≤ (m:ℝ):=(le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hM0:0 < (m:ℝ):=(show 0 < 4/τ by positivity).trans_le hM1
  have hM1':4 ≤ τ*m:=by nlinarith only [(div_le_iff₀ hτ).1 hM1]
  have hM2':16 ≤ τ*η*m:=by nlinarith only [(div_le_iff₀ (mul_pos hτ hη)).1 hM2]
  have hM3':2 ≤ τ*ε^2*m:=by nlinarith only [(div_le_iff₀ (by positivity : 0 < τ*ε^2)).1 hM3]
  obtain ⟨G,hG,hD,hCov⟩:=hU m hM0 f hf h0 hlo hhi
  have hG':∀p∈G,p.1∈Icc 0 (m:ℝ)∧p.2∈Icc 0 (m:ℝ)∧τ*m ≤ p.2-p.1:=
    fun p hp=>⟨(hG p hp).1.2.1,(hG p hp).1.2.2.1,(hG p hp).2⟩
  have hLen:∀p∈G,τ/2*m ≤ ((rwBranchRound p).2:ℝ)-((rwBranchRound p).1:ℝ):=by
    intro p hp
    obtain ⟨hA,hC,hB,hD⟩:=rwBranchRound_bounds (hG' p hp).1 (hG' p hp).2.1
    linarith [(hG' p hp).2.2]
  have hPos:∀p∈G,0 < ((rwBranchRound p).2:ℝ)-((rwBranchRound p).1:ℝ):=
    fun p hp=>(show 0 < τ/2*m by positivity).trans_le (hLen p hp)
  let F:=G.image rwBranchRound
  refine ⟨F,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    let c:ℝ:=(rwBranchRound q).1
    let d:ℝ:=(rwBranchRound q).2
    obtain ⟨hA,hC,hB,hD⟩:=rwBranchRound_bounds (hG' q hq).1 (hG' q hq).2.1
    have hcd:c < d:=sub_pos.mp (hPos q hq)
    have hOld:q.2-q.1 ≤ 2*(d-c):=by
      have H:=hLen q hq
      change τ/2*m ≤ d-c at H
      change c-q.1 ≤ 1 at hC
      change q.2-d ≤ 1 at hD
      linarith
    have hS:8 ≤ η*(d-c):=by
      have H:=mul_le_mul_of_nonneg_left (hLen q hq) hη.le
      change η*(τ/2*m) ≤ η*(d-c) at H
      nlinarith only [H,hM2']
    have hE:=mul_le_mul_of_nonneg_right hηε (sub_nonneg.mpr hcd.le)
    have hE':=mul_le_mul_of_nonneg_left hOld hη.le
    have hLin:2*η*(q.2-q.1)+8 ≤ ε*(d-c):=by nlinarith only [hE,hE',hS]
    have hTent:η*(q.2-q.1)+4+η*(d-c) ≤ ε*(d-c):=by nlinarith only [hE,hE',hS]
    exact ⟨by change ((rwBranchRound q).1:ℝ) < ((rwBranchRound q).2:ℝ) at hcd; exact_mod_cast hcd,by exact_mod_cast (hB.trans (hG' q hq).2.1.2),
      rwBranch_interval_inward hf (hG q hq).1 hs.le hu hη.le hη.le hA hB hcd hC hD hS hLin hTent,hLen q hq⟩
  · intro p hp q hq hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨hAa,_,hBa,_⟩:=rwBranchRound_bounds (hG' a ha).1 (hG' a ha).2.1
    obtain ⟨hAb,_,hBb,_⟩:=rwBranchRound_bounds (hG' b hb).1 (hG' b hb).2.1
    apply Set.disjoint_left.mpr
    intro x hx hy
    have H:=hD ha hb (fun h=>hn (congrArg rwBranchRound h))
    exact Set.disjoint_left.mp H ⟨hAa.trans_lt hx.1,hx.2.trans_le hBa⟩ ⟨hAb.trans_lt hy.1,hy.2.trans_le hBb⟩
  have hCard:=rwBranch_family_card hM0 hτ G hG' hD
  have hTail:2*(G.card:ℝ) ≤ ε^2*m:=by
    have H:=mul_le_mul_of_nonneg_left hCard (by norm_num : (0:ℝ) ≤ 2)
    have H' :2/τ ≤ ε^2*m:=(div_le_iff₀ hτ).2 (by nlinarith only [hM3'])
    exact H.trans (by simpa only [mul_one_div] using H')
  have hC1:2/(t-(s+η)) ≤ 4/(t-s):=by
    calc
      _ ≤ 2/((t-s)/2):=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = _:=by field_simp [sub_ne_zero.mpr hst.ne'] <;> ring
  have hC2:4/(u-η-t) ≤ 8/(u-t):=by
    calc
      _ ≤ 4/((u-t)/2):=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = _:=by field_simp [sub_ne_zero.mpr htu.ne'] <;> ring
  have hC3:0 ≤ 2/(t-(s+η))+4/(u-η-t)+2:=by
    have h1:0 < t-(s+η):=by linarith
    have h2:0 < u-η-t:=by linarith
    positivity
  have hE2:η^2 ≤ ε^2:=by nlinarith only [mul_le_mul (show η ≤ ε by linarith) (show η ≤ ε by linarith) hη.le hε.le]
  have hCap:(2/(t-(s+η))+4/(u-η-t)+2)*η^2*m ≤ (4/(t-s)+8/(u-t)+2)*ε^2*m:=by
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hE2 (sq_nonneg _) (by positivity)) hM0.le
  refine (rwBranchRound_cover_loss G (fun p hp=>⟨(hG' p hp).1,(hG' p hp).2.1⟩) hPos).trans ?_
  refine (add_le_add (hCov.trans (ENNReal.ofReal_le_ofReal hCap)) (ENNReal.ofReal_le_ofReal hTail)).trans ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end
end R532
