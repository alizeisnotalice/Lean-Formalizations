module
public import R532.ActualSPDifferenceScale
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spPosPairs (C:Finset ℝ)(v:ℝ):Finset (ℝ × ℝ):=
  (C ×ˢ C).filter (fun z=>0≤z.1-z.2∧z.1-z.2≤v)

def spNormSlope (v:ℝ)(p:ℝ × ℝ):ℝ:=(p.1-p.2)/v

def spSlopeFrac (C:Finset ℝ)(v a r:ℝ):ℝ:=
  ((spPosPairs C v).filter (fun p=>|spNormSlope v p-a|≤ r)).card/((spPosPairs C v).card:ℝ)

theorem spPosPairs_cover {C:Finset ℝ}{v:ℝ}:
    (spDiffPairs C 0 v).card≤ 2*(spPosPairs C v).card:=by
  let P:=spPosPairs C v
  have hSub:spDiffPairs C 0 v⊆P∪P.image Prod.swap:=by
    intro z hz
    obtain ⟨hzC,hzD⟩:=Finset.mem_filter.mp hz
    simp only [sub_zero] at hzD
    have hA:=abs_le.mp hzD
    by_cases h:0≤z.1-z.2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzC,h,hA.2⟩))
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z.swap,?_,by simp⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hzC).2,(Finset.mem_product.mp hzC).1⟩,by dsimp;constructor <;> linarith only [hA.1,hA.2,le_of_not_ge h]⟩
  change (spDiffPairs C 0 v).card≤2*P.card
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le P _).trans (by have H:=Finset.card_image_le (s:=P) (f:=Prod.swap);omega))

theorem spPosPairs_nonempty {C:Finset ℝ}(hC:C.Nonempty){v:ℝ}(hv:0≤v):
    (spPosPairs C v).Nonempty:=by
  obtain ⟨c,hc⟩:=hC
  exact ⟨(c,c),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hc⟩,by simp [hv]⟩⟩

theorem spNormSlope_range {C:Finset ℝ}{v:ℝ}(hv:0<v){p:ℝ × ℝ}(hp:p∈spPosPairs C v):
    spNormSlope v p∈Icc (0:ℝ) 1:=by
  obtain ⟨_,h1,h2⟩:=Finset.mem_filter.mp hp
  exact ⟨div_nonneg h1 hv.le,(div_le_one hv).2 h2⟩

theorem spDiffSize_signed {C:Finset ℝ}{v:ℝ}(hv:v∈spDiffSizes C):
    ∃a∈C,∃b∈C,v=a-b:=by
  obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hv
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hz
  by_cases h:0≤z.1-z.2
  · exact ⟨z.1,h1,z.2,h2,by rw [abs_of_nonneg h] at he; exact he.symm⟩
  · refine ⟨z.2,h2,z.1,h1,?_⟩
    rw [abs_of_neg (lt_of_not_ge h),neg_sub] at he
    exact he.symm

/-- Actual correlated, positively normalized slope law.  This is the
finite-distribution form of the Bourgain recentering step; no assumption
on an abstract uniformly Frostman normalized slope measure is needed. -/
theorem spSlopeFrac_bound {C:Finset ℝ}(hC:C.Nonempty)
    {δ τ v:ℝ}(hδ:0<δ)(hτ:0<τ)(hv:0<v)
    (hMass:v^τ≤ spDiffMass C 0 v)
    (hFirst:∀r∈Ico δ v,spDiffMass C 0 r<r^τ)
    (a r:ℝ)(hr:δ≤ r*v)(hr1:r<1):
    spSlopeFrac C v a r≤ 14*r^τ:=by
  let P:=spPosPairs C v
  let U:=P.filter (fun p=>|spNormSlope v p-a|≤ r)
  have hP:(0:ℝ)<P.card:=by exact_mod_cast (spPosPairs_nonempty hC hv.le).card_pos
  have hCv:(0:ℝ)<C.card:=by exact_mod_cast hC.card_pos
  have hrPos:0<r:=(pos_of_mul_pos_left (hδ.trans_le hr) hv.le)
  have hrV:r*v<v:=by nlinarith only [mul_lt_mul_of_pos_right hr1 hv]
  have hSub:U⊆spDiffPairs C (a*v) (r*v):=by
    intro p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpC,hD⟩:=Finset.mem_filter.mp hp1
    have he:v*(spNormSlope v p-a)=(p.1-p.2)-a*v:=by unfold spNormSlope;field_simp <;> ring
    exact Finset.mem_filter.mpr ⟨hpC,by rw [←he,abs_mul,abs_of_pos hv];nlinarith only [mul_le_mul_of_nonneg_left hp2 hv.le]⟩
  have hU: (U.card:ℝ)≤ 7*(r*v)^τ*(C.card:ℝ)^2:=by
    have H:=((show (U.card:ℝ)≤(spDiffPairs C (a*v) (r*v)).card by exact_mod_cast Finset.card_le_card hSub).trans
      (show ((spDiffPairs C (a*v) (r*v)).card:ℝ)≤ 7*((spDiffPairs C 0 (r*v)).card:ℝ) by exact_mod_cast spDiffPairs_center (hδ.trans_le hr) C (a*v)))
    have HH:=hFirst (r*v) ⟨hr,hrV⟩
    unfold spDiffMass at HH
    have hD:((spDiffPairs C 0 (r*v)).card:ℝ) < (r*v)^τ*(C.card:ℝ)^2:=(div_lt_iff₀ (by positivity)).1 HH
    nlinarith only [H,hD]
  have hLower:v^τ*(C.card:ℝ)^2≤ 2*(P.card:ℝ):=by
    unfold spDiffMass at hMass
    apply ((le_div_iff₀ (show 0<(C.card:ℝ)^2 by positivity)).1 hMass).trans
    exact_mod_cast (spPosPairs_cover (C:=C) (v:=v))
  unfold spSlopeFrac
  change (U.card:ℝ)/(P.card:ℝ)≤ 14*r^τ
  apply (div_le_iff₀ hP).2
  rw [Real.mul_rpow hrPos.le hv.le] at hU
  calc
    _≤ 7*r^τ*v^τ*(C.card:ℝ)^2:=by convert hU using 1 <;> ring
    _≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left hLower (show 0≤ 7*r^τ by positivity)]

end
end R532
