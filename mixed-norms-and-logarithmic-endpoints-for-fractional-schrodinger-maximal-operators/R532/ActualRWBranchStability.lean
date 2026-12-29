module
public import R532.ActualRWBranchPartition

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwBranchGood_stable {f g:ℝ→ℝ}{s u e ε η r:ℝ}{p:ℝ×ℝ}
    (hp:rwBranchGood f (s+η) (u-η) e p)
    (hr:0 ≤ r) (hη:0 ≤ η)
    (hErr:∀x∈Icc (0:ℝ) 1,|g x-f x| ≤ r)
    (hR:2*r ≤ η*(p.2-p.1))
    (hE:4*r+(e+η)*(p.2-p.1) ≤ ε*(p.2-p.1)):
    rwBranchGood g s u ε p:=by
  have hab:0 < p.2-p.1:=sub_pos.mpr hp.1
  have hA:=abs_le.mp (hErr p.1 hp.2.1)
  have hB:=abs_le.mp (hErr p.2 hp.2.2.1)
  let Sf:=rwBranchSlope f p.1 p.2
  let Sg:=rwBranchSlope g p.1 p.2
  have hSf:Sf*(p.2-p.1)=f p.2-f p.1:=div_mul_cancel₀ _ hab.ne'
  have hSg:Sg*(p.2-p.1)=g p.2-g p.1:=div_mul_cancel₀ _ hab.ne'
  have hSL:(Sf-Sg)*(p.2-p.1) ≤ 2*r:=by nlinarith only [hSf,hSg,hA.2,hB.1]
  have hSU:(Sg-Sf)*(p.2-p.1) ≤ 2*r:=by nlinarith only [hSf,hSg,hA.1,hB.2]
  have hD1:Sf-Sg ≤ η:=(mul_le_mul_iff_of_pos_right hab).mp (hSL.trans hR)
  have hD2:Sg-Sf ≤ η:=(mul_le_mul_iff_of_pos_right hab).mp (hSU.trans hR)
  have hlo:s+η ≤ Sf:=hp.2.2.2.1
  have hhi:Sf ≤ u-η:=hp.2.2.2.2.1
  refine ⟨hp.1,hp.2.1,hp.2.2.1,by change s ≤ Sg;linarith,by change Sg ≤ u; linarith,?_⟩
  have hSub:Icc p.1 p.2⊆Icc 0 1:=fun z hz=>⟨hp.2.1.1.trans hz.1,hz.2.trans hp.2.2.1.2⟩
  have hScale:∀z∈Icc p.1 p.2, |(Sg-Sf)*(z-p.1)| ≤ 2*r:=by
    intro z hz
    have hz0:0 ≤ z-p.1:=sub_nonneg.mpr hz.1
    have hz1:z-p.1 ≤ p.2-p.1:=by linarith [hz.2]
    rw [abs_mul,abs_of_nonneg hz0]
    refine (mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)).trans ?_
    rw [←abs_of_nonneg hab.le,←abs_mul]
    exact abs_le.mpr ⟨by nlinarith only [hSL],hSU⟩
  rcases hp.2.2.2.2.2 with hlin|htent
  · left
    intro z hz
    have hF:=abs_le.mp (hlin z hz)
    have hZ:=abs_le.mp (hErr z (hSub hz))
    have hT:=abs_le.mp (hScale z hz)
    change |g z-g p.1-Sg*(z-p.1)| ≤ ε*(p.2-p.1)
    have hN:0 ≤ η*(p.2-p.1):=mul_nonneg hη hab.le
    apply abs_le.mpr
    constructor <;> nlinarith only [hF.1,hF.2,hZ.1,hZ.2,hA.1,hA.2,hT.1,hT.2,hE,hN]
  · right
    constructor
    · intro z hz
      have hF:=htent.1 z hz
      have hZ:=abs_le.mp (hErr z (hSub hz))
      have hT:=abs_le.mp (hScale z hz)
      have hN:0 ≤ η*(p.2-p.1):=mul_nonneg hη hab.le
      change g p.1+Sg*(z-p.1)-ε*(p.2-p.1) ≤ g z
      nlinarith only [hF,hZ.1,hA.2,hT.2,hE,hN]
    · intro z hz
      have hF:=htent.2 z hz
      have hZ:=abs_le.mp (hErr z (hSub hz))
      have hN1:=mul_le_mul_of_nonneg_left (show z-p.1 ≤ p.2-p.1 by linarith [hz.2]) hη
      have hN2:=mul_le_mul_of_nonneg_left (show p.2-z ≤ p.2-p.1 by linarith [hz.1]) hη
      rcases min_cases (f p.1+(u-η)*(z-p.1)) (f p.2-(s+η)*(p.2-z)) with H|H
      · rw [H.1] at hF
        exact (sub_le_sub_right (min_le_left _ _) _).trans (by nlinarith only [hF,hZ.1,hA.2,hN1,hE,hr])
      · rw [H.1] at hF
        exact (sub_le_sub_right (min_le_right _ _) _).trans (by nlinarith only [hF,hZ.1,hB.2,hN2,hE,hr])

theorem rwBranch_finite_positive_lower {ι:Type*}(F:Finset ι) (a:ι→ℝ)
    (h:∀i∈F,0 < a i):∃q:ℝ,0 < q ∧ ∀i∈F,q ≤ a i:=by
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by positivity,by simp⟩
  | @insert x F hx IH =>
    obtain ⟨q,hq,hQ⟩:=IH (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    have hX:=h x (Finset.mem_insert_self x F)
    refine ⟨min (a x) q,lt_min hX hq,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hQ i hi)

end
end R532
