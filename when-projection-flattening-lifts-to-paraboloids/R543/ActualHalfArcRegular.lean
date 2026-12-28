module

public import R543.ActualHalfArcLaw

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

variable {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}

/-- Literal positive Ahlfors one-regularity on the whole fixed arc. -/
def actualAhlforsOne {d:ℕ}(σ:Measure (EVec d)):Prop:=
  ∃c>0,∃C>0,∀x∈σ.support,∀r>0,r≤ Metric.diam σ.support→
    c*r≤σ.real (ball x r) ∧ σ.real (ball x r)≤ C*r

theorem halfArcLaw_diam_bound (P:HalfMotionData d γ a b t₀ m):
    Metric.diam (halfArcLaw P).support≤ 2*halfArcLength P :=by
  rw [halfArcLaw_support_eq P,←halfGraph_image P]
  apply Metric.diam_le_of_forall_dist_le (by have:=halfArcLength_pos P;positivity)
  rintro x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩
  have hst:|s-t|≤ halfArcLength P:=abs_le.mpr ⟨by unfold halfArcLength;linarith [hs.1,ht.2],by unfold halfArcLength;linarith [hs.2,ht.1]⟩
  exact (halfGraph_lipschitz P s t).trans (mul_le_mul_of_nonneg_left hst (by norm_num))

theorem halfArcLaw_diam_pos (P:HalfMotionData d γ a b t₀ m):
    0< Metric.diam (halfArcLaw P).support :=by
  let A:=γ '' Icc a b
  have hB:Bornology.IsBounded A:=(isCompact_Icc.image_of_continuousOn P.γcont).isBounded
  have ha:γ a∈A:=⟨a,left_mem_Icc.mpr P.hab.le,rfl⟩
  have hb:γ b∈A:=⟨b,right_mem_Icc.mpr P.hab.le,rfl⟩
  rw [halfArcLaw_support_eq P]
  have hh:=scalarProjection_lipschitz P.θ P.θunit (γ b) (γ a)
  change |halfRight P-halfLeft P|≤ dist (γ b) (γ a) at hh
  rw [abs_of_pos (sub_pos.mpr (halfInterval_nontrivial P))] at hh
  exact (halfArcLength_pos P).trans_le (hh.trans (Metric.dist_le_diam_of_mem hB hb ha))

theorem halfArcLaw_ahlfors (P:HalfMotionData d γ a b t₀ m):actualAhlforsOne (halfArcLaw P) :=by
  have hL:=halfArcLength_pos P
  refine ⟨(2*halfArcLength P)⁻¹,by positivity,2/halfArcLength P,by positivity,?_⟩
  intro x hx r hr hR
  have hx':x∈halfGraph P '' Icc (halfLeft P) (halfRight P):=by
    rwa [halfGraph_image P,←halfArcLaw_support_eq P]
  obtain ⟨s,hs,rfl⟩:=hx'
  have hR':r/2≤ halfArcLength P:=by linarith [hR.trans (halfArcLaw_diam_bound P)]
  have hLo:=halfArcLaw_ball_lower P hs hr
  rw [min_eq_left hR'] at hLo
  have hLoR:=ENNReal.toReal_mono (measure_ne_top _ _) hLo
  rw [ENNReal.toReal_ofReal (by positivity)] at hLoR
  have hHiR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (halfArcLaw_ball_upper P (halfGraph P s) hr)
  rw [ENNReal.toReal_ofReal (by positivity)] at hHiR
  change (2*halfArcLength P)⁻¹*r≤_ ∧ _≤ 2/halfArcLength P*r
  constructor
  · exact le_trans (by field_simp [hL.ne'] <;> norm_num) hLoR
  · exact hHiR.trans_eq (by ring)

/-- Exact reverse doubling holds even for balls with centers off the
curve: the larger ball has an actual in-arc interval of length ≥4r. -/
theorem halfArcLaw_UP (P:HalfMotionData d γ a b t₀ m):uniformlyPerfect (halfArcLaw P) 16 (1/2) :=by
  intro x r hr hNot
  by_cases h0:halfArcLaw P (ball x r)=0
  · rw [h0];exact bot_le
  have hEx:(halfGraph P '' Icc (halfLeft P) (halfRight P)∩ball x r).Nonempty:=by
    by_contra! hEmpty
    have hAE:∀ᵐy∂halfArcLaw P,y∈halfGraph P '' Icc (halfLeft P) (halfRight P):=by
      rw [halfGraph_image P,←halfArcLaw_support_eq P]
      exact Measure.support_mem_ae
    apply h0
    apply measure_mono_null (t:=(halfGraph P '' Icc (halfLeft P) (halfRight P))ᶜ) ?_ hAE
    intro y hy hy'
    have hh:y∈halfGraph P '' Icc (halfLeft P) (halfRight P)∩ball x r:=⟨hy',hy⟩
    rw [hEmpty] at hh
    exact hh
  obtain ⟨_,⟨s,hs,rfl⟩,hsB⟩:=hEx
  obtain ⟨z,hz,hzB⟩:=not_subset.mp hNot
  have hz':z∈halfGraph P '' Icc (halfLeft P) (halfRight P):=by rwa [halfGraph_image P,←halfArcLaw_support_eq P]
  obtain ⟨t,ht,rfl⟩:=hz'
  have hFar:16*r≤ dist (halfGraph P t) x:=le_of_not_gt hzB
  have hNear:dist (halfGraph P s) x< r:=hsB
  have hTri:=dist_triangle (halfGraph P t) (halfGraph P s) x
  have hL:((15:ℝ)*r/2)≤ halfArcLength P:=by
    have hst:|t-s|≤ halfArcLength P:=abs_le.mpr ⟨by unfold halfArcLength;linarith [ht.1,hs.2],by unfold halfArcLength;linarith [ht.2,hs.1]⟩
    have hLip:dist (halfGraph P t) (halfGraph P s)≤ 2*halfArcLength P:=
      (halfGraph_lipschitz P t s).trans (mul_le_mul_of_nonneg_left hst (by norm_num))
    linarith
  have hSub:ball (halfGraph P s) (8*r)⊆ball x (16*r):=by
    intro y hy
    exact (dist_triangle y (halfGraph P s) x).trans_lt (by linarith [show dist y (halfGraph P s)< 8*r from hy])
  have hLow:=halfArcLaw_ball_lower P hs (show 0< 8*r by positivity)
  have he:(8*r)/2=4*r:=by ring
  rw [he,min_eq_left (by linarith)] at hLow
  have hHigh:=halfArcLaw_ball_upper P x hr
  refine hHigh.trans ?_
  have hLen:=halfArcLength_pos P
  calc
    ENNReal.ofReal (2*r/halfArcLength P)=ENNReal.ofReal (1/2)*ENNReal.ofReal (4*r/halfArcLength P):=by
      rw [←ENNReal.ofReal_mul (by norm_num :0≤(1/2:ℝ))]
      congr 1
      ring
    _≤_:=mul_le_mul_right (hLow.trans (measure_mono hSub)) _

end
end R543.Actual
