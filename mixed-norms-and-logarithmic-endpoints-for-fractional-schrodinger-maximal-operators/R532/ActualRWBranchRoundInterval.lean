module
public import R532.ActualRWBranchScale

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

/-- Exact inward rounding stability. Both endpoints may move by at most one
level. The error budget records the literal length loss; slopes are not
assumed to survive rounding. -/
theorem rwBranch_interval_inward {f:ℝ→ℝ}{m s u η e ε a b c d:ℝ}
    (hf:LipschitzOnWith 2 f (Icc 0 m))
    (hG:rwBranchGoodOn f (s+η) (u-η) e m (a,b))
    (hs:0 ≤ s) (hu:u ≤ 2) (hη:0 ≤ η) (he:0 ≤ e)
    (hac:a ≤ c) (hdb:d ≤ b) (hcd:c < d)
    (hc1:c-a ≤ 1) (hd1:b-d ≤ 1)
    (hSlope:8 ≤ η*(d-c))
    (hLin:2*e*(b-a)+8 ≤ ε*(d-c))
    (hTent:e*(b-a)+4+η*(d-c) ≤ ε*(d-c)):
    rwBranchGoodOn f s u ε m (c,d):=by
  have hab:a < b:=hac.trans_lt (hcd.trans_le hdb)
  have ha:a∈Icc 0 m:=hG.2.1
  have hb:b∈Icc 0 m:=hG.2.2.1
  have hc:c∈Icc 0 m:=⟨ha.1.trans hac,(hcd.le.trans hdb).trans hb.2⟩
  have hd:d∈Icc 0 m:=⟨(ha.1.trans hac).trans hcd.le,hdb.trans hb.2⟩
  have hC:=hf.dist_le_mul c hc a ha
  have hD:=hf.dist_le_mul d hd b hb
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hac)] at hC
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hdb)] at hD
  have hC':|f c-f a| ≤ 2:=hC.trans (by change 2*(c-a) ≤ 2;linarith)
  have hD':|f d-f b| ≤ 2:=hD.trans (by change 2* -(d-b) ≤ 2;linarith)
  have hC0:=abs_le.mp hC'
  have hD0:=abs_le.mp hD'
  let S:=rwBranchSlope f a b
  let T:=rwBranchSlope f c d
  have hS0:s+η ≤ S:=hG.2.2.2.1
  have hS1:S ≤ u-η:=hG.2.2.2.2.1
  have hS2:0 ≤ S:=by linarith
  have hS3:S ≤ 2:=by linarith
  have hS:S*(b-a)=f b-f a:=div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have hT:T*(d-c)=f d-f c:=div_mul_cancel₀ _ (sub_pos.mpr hcd).ne'
  have hL0:0 ≤ (b-a)-(d-c):=by linarith
  have hL1:(b-a)-(d-c) ≤ 2:=by linarith
  have hSlen0:0 ≤ S*((b-a)-(d-c)):=mul_nonneg hS2 hL0
  have hSlen:S*((b-a)-(d-c)) ≤ 4:=
    (mul_le_mul hS3 hL1 hL0 (by norm_num)).trans_eq (by norm_num)
  have hST:|(T-S)*(d-c)| ≤ 8:=by
    apply abs_le.mpr
    constructor <;> nlinarith only [hS,hT,hC0.1,hC0.2,hD0.1,hD0.2,hSlen0,hSlen]
  have hSTη:|T-S| ≤ η:=by
    rw [abs_mul,abs_of_pos (sub_pos.mpr hcd)] at hST
    exact (mul_le_mul_iff_of_pos_right (sub_pos.mpr hcd)).mp (hST.trans hSlope)
  have htlo:s ≤ T:=by have H:=abs_le.mp hSTη;linarith
  have hthi:T ≤ u:=by have H:=abs_le.mp hSTη;linarith
  refine ⟨hcd,hc,hd,htlo,hthi,?_⟩
  have hX:∀x∈Icc c d,|(T-S)*(x-c)| ≤ 8:=by
    intro x hx
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have H:=mul_le_mul_of_nonneg_left (show x-c ≤ d-c by linarith [hx.2]) (abs_nonneg (T-S))
    refine H.trans ?_
    rw [←abs_of_pos (sub_pos.mpr hcd),←abs_mul]
    exact hST
  rcases hG.2.2.2.2.2 with H|H
  · left
    intro x hx
    have hOld:=abs_le.mp (H x ⟨hac.trans hx.1,hx.2.trans hdb⟩)
    have hOldC:=abs_le.mp (H c ⟨hac,hcd.le.trans hdb⟩)
    have hDiff:=abs_le.mp (hX x hx)
    change |f x-f c-T*(x-c)| ≤ ε*(d-c)
    apply abs_le.mpr
    constructor <;> nlinarith only [hOld.1,hOld.2,hOldC.1,hOldC.2,hDiff.1,hDiff.2,hLin]
  · right
    have hBound:∀x∈Icc c d,min (f c+u*(x-c)) (f d-s*(d-x))-ε*(d-c) ≤ f x:=by
      intro x hx
      have hOld:=H.2 x ⟨hac.trans hx.1,hx.2.trans hdb⟩
      have hU0:0 ≤ u-η:=hS2.trans hS1
      have hS0':0 ≤ s+η:=by positivity
      have h1:=mul_nonneg hU0 (sub_nonneg.mpr hac)
      have h2:=mul_nonneg hS0' (sub_nonneg.mpr hdb)
      have h3:=mul_le_mul_of_nonneg_left (show x-c ≤ d-c by linarith [hx.2]) hη
      have h4:=mul_le_mul_of_nonneg_left (show d-x ≤ d-c by linarith [hx.1]) hη
      rcases min_cases (f a+(u-η)*(x-a)) (f b-(s+η)*(b-x)) with hh|hh
      · rw [hh.1] at hOld
        exact (sub_le_sub_right (min_le_left _ _) _).trans (by nlinarith only [hOld,hC0.2,h1,h3,hTent])
      · rw [hh.1] at hOld
        -- The lower-slope endpoint correction costs at most 2 more.
        have hSupper:s+η ≤ 2:=hS0.trans hS3
        have h5:=mul_le_mul hSupper hd1 (sub_nonneg.mpr hdb) (by norm_num : (0:ℝ) ≤ 2)
        exact (sub_le_sub_right (min_le_right _ _) _).trans (by nlinarith only [hOld,hD0.2,h5,h4,hTent])
    refine ⟨?_,hBound⟩
    intro x hx
    refine le_trans (sub_le_sub_right ?_ _) (hBound x hx)
    apply le_min
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hthi (sub_nonneg.mpr hx.1))
    · have hT':T*(d-c)=f d-f c:=hT
      have hSub:=mul_le_mul_of_nonneg_right htlo (sub_nonneg.mpr hx.2)
      nlinarith only [hT',hSub]

end
end R532
