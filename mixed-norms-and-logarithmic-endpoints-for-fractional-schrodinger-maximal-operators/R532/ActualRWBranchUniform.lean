module
public import R532.ActualRWBranchCompact
public import R532.ActualRWBranchStability

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory BoundedContinuousFunction
open scoped Classical Topology ENNReal NNReal BigOperators BoundedContinuousFunction
noncomputable section

/-- Original Proposition 6.4 on the normalized scale interval, for actual
branching profiles f(0)=0. Proved via a two-slope envelope, Rademacher, finite
Vitali refinement and compactness, without any assumed scale partition. -/
theorem rwBranch_partition_uniform {s t u ε:ℝ}
    (hs:0 < s) (hst:s < t) (htu:t < u) (hu:u ≤ 2) (hε:0 < ε):
    ∃τ:ℝ,0 < τ ∧ ∀ f : ℝ→ℝ, LipschitzWith 2 f → f 0=0 → 
      (∀x∈Icc (0:ℝ) 1,t*x-ε^2 ≤ f x)→f 1 ≤ t+ε^2→
      ∃F:Finset (ℝ×ℝ),
        (∀p∈F,rwBranchGood f s u ε p∧τ ≤ p.2-p.1)∧
        (↑F:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
        volume (Icc (0:ℝ) 1\⋃p∈F,Icc p.1 p.2) ≤
          ENNReal.ofReal ((2/(t-s)+4/(u-t)+2)*ε^2):=by
  let η:=min (ε/8) (min ((t-s)/4) ((u-t)/4))
  have hη:0 < η:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηε:η ≤ ε/8:=min_le_left _ _
  have hηs:η ≤ (t-s)/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hηu:η ≤ (u-t)/4:=(min_le_right _ _).trans (min_le_right _ _)
  let A:=rwBranchClass t (ε^2)
  have hCompact:IsCompact A:=rwBranchClass_compact _ _
  have hOne:∀ g:A,∃ F:Finset (ℝ×ℝ),
      (∀p∈F,rwBranchGood (rwBranchClamped g.val) (s+η) (u-η) η p)∧
      (↑F:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
      volume (Icc (0:ℝ) 1\⋃p∈F,Icc p.1 p.2) ≤
        ENNReal.ofReal ((2/(t-s)+4/(u-t)+2)*ε^2):=by
    intro g
    have hg:g.val∈rwBranchClass t (ε^2):=g.property
    have hLip:LipschitzWith 2 (rwBranchClamped g.val):=rwBranchClamped_lip _ hg.1
    obtain ⟨F,hG,hD,hC⟩:=rwBranch_partition_one (s:=s+2*η) (t:=t) (u:=u-2*η)
      (e:=η) (η:=η) (E:=ε^2) (by linarith) (by linarith) (by linarith)
      (by linarith) hη le_rfl (by positivity) hLip hg.2.1 hg.2.2.1 hg.2.2.2
      (ρ:=ENNReal.ofReal (ε^2)) (by positivity)
    refine ⟨F,?_,hD,hC.trans ?_⟩
    · intro p hp
      convert hG p hp using 1 <;> ring
    have hA:(t-s)/2 ≤ t-(s+2*η):=by linarith
    have hB:(u-t)/2 ≤ u-2*η-t:=by linarith
    have hA':ε^2/(t-(s+2*η)) ≤ ε^2/((t-s)/2):=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hA
    have hB':2*ε^2/(u-2*η-t) ≤ 2*ε^2/((u-t)/2):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB
    rw [show (2:ℝ≥0∞)*ENNReal.ofReal (ε^2)=ENNReal.ofReal (2*ε^2) by
      rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]]
    have hDa:0 < t-(s+2*η):=(show 0 < (t-s)/2 by positivity).trans_le hA
    have hDb:0 < u-2*η-t:=(show 0 < (u-t)/2 by positivity).trans_le hB
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ε^2/((t-s)/2)+2*ε^2/((u-t)/2)+2*ε^2:=by linarith
      _ = _:=by field_simp [sub_ne_zero.mpr hst.ne',sub_ne_zero.mpr htu.ne'];ring
  choose F hGood hDisj hCov using hOne
  have hLen:∀ g:A,∃ q:ℝ,0 < q ∧ ∀p∈F g,q ≤ p.2-p.1:=by
    intro g
    exact rwBranch_finite_positive_lower (F g) (fun p=>p.2-p.1)
      (fun p hp=>sub_pos.mpr (hGood g p hp).1)
  choose q hq hqLen using hLen
  let R:A→ℝ:=fun g=>η*q g/4
  have hR:∀ g,0 < R g:=fun g=>div_pos (mul_pos hη (hq g)) (by norm_num)
  obtain ⟨J,hJ⟩:=hCompact.elim_finite_subcover (fun g:A=>ball g.val (R g))
    (fun _=>isOpen_ball) (by
      intro g hg
      exact Set.mem_iUnion.mpr ⟨⟨g,hg⟩,mem_ball_self (hR ⟨g,hg⟩)⟩)
  obtain ⟨τ,hτ,hτJ⟩:=rwBranch_finite_positive_lower J q (fun g _=>hq g)
  refine ⟨τ,hτ,?_⟩
  intro f hf h0 hlo hhi
  let v:=rwBranchMapOf f hf.continuous
  have hv:v∈A:=rwBranchClass_mem_of f hf h0 hlo hhi
  obtain ⟨g,hg,hvg⟩:=Set.mem_iUnion₂.mp (hJ hv)
  refine ⟨F g,?_,hDisj g,hCov g⟩
  intro p hp
  have hLen':q g ≤ p.2-p.1:=hqLen g p hp
  have hLen0:0 < p.2-p.1:=sub_pos.mpr (hGood g p hp).1
  have hError:∀x∈Icc (0:ℝ) 1,|f x-rwBranchClamped g.val x| ≤ R g:=by
    intro x hx
    have H:=rwBranchClamped_dist v g.val x
    have hCl:rwBranchClamped v x=f x:=rwBranchMapOf_clamped _ _ hx
    rw [hCl] at H
    exact H.trans (mem_ball.mp hvg).le
  refine ⟨rwBranchGood_stable (hGood g p hp) (hR g).le hη.le hError ?_ ?_,
    (hτJ g hg).trans hLen'⟩
  · dsimp[R]
    have H:=mul_le_mul_of_nonneg_left hLen' hη.le
    have H':=mul_nonneg hη.le (hq g).le
    linarith
  · dsimp[R]
    have H:=mul_le_mul_of_nonneg_left hLen' hη.le
    have H':=mul_le_mul_of_nonneg_right hηε hLen0.le
    have H'':=mul_nonneg hη.le hLen0.le
    nlinarith only [H,H',H'']

end
end R532
