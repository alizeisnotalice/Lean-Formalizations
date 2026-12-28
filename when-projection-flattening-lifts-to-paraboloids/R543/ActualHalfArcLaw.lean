module

public import R543.ActualSmoothHalfMotion
public import R543.ActualUniformSegment

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 9000000

variable {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}

def halfArcLength (P:HalfMotionData d γ a b t₀ m):ℝ:=halfRight P-halfLeft P

theorem halfArcLength_pos (P:HalfMotionData d γ a b t₀ m):0< halfArcLength P:=
  sub_pos.mpr (halfInterval_nontrivial P)

def halfArcInput (P:HalfMotionData d γ a b t₀ m):Measure ℝ:=
  conditionalUniform ((halfRight P+halfLeft P)/2) (halfArcLength P/2)

instance halfArcInput_prob (P:HalfMotionData d γ a b t₀ m):IsProbabilityMeasure (halfArcInput P):=by unfold halfArcInput;infer_instance

def halfArcLaw (P:HalfMotionData d γ a b t₀ m):Measure (EVec d):=
  (halfArcInput P).map (halfGraph P)

instance halfArcLaw_prob (P:HalfMotionData d γ a b t₀ m):IsProbabilityMeasure (halfArcLaw P):=by
  unfold halfArcLaw
  refine ⟨?_⟩
  rw [Measure.map_apply (halfGraph_continuous P).measurable MeasurableSet.univ,preimage_univ,measure_univ]

theorem halfArcInput_apply (P:HalfMotionData d γ a b t₀ m)(S:Set ℝ)(hS:MeasurableSet S):
    halfArcInput P S=ENNReal.ofReal (halfArcLength P)⁻¹*volume (S∩Icc (halfLeft P) (halfRight P)) :=by
  unfold halfArcInput
  rw [conditionalUniform_apply _ _ (by have:=halfArcLength_pos P;positivity :0< halfArcLength P/2) S hS]
  unfold halfArcLength
  rw [show (halfRight P+halfLeft P)/2-(halfRight P-halfLeft P)/2=halfLeft P by ring,
    show (halfRight P+halfLeft P)/2+(halfRight P-halfLeft P)/2=halfRight P by ring,
    show 1/(2*((halfRight P-halfLeft P)/2))=(halfRight P-halfLeft P)⁻¹ by ring]

theorem halfArcInput_ae (P:HalfMotionData d γ a b t₀ m):
    ∀ᵐs∂halfArcInput P,s∈Icc (halfLeft P) (halfRight P) :=by
  change halfArcInput P (Icc (halfLeft P) (halfRight P))ᶜ=0
  rw [halfArcInput_apply P _ measurableSet_Icc.compl,compl_inter_self,measure_empty,mul_zero]

theorem halfArcLaw_support_subset (P:HalfMotionData d γ a b t₀ m):
    (halfArcLaw P).support⊆γ '' Icc a b :=by
  apply Measure.support_subset_of_isClosed (isCompact_Icc.image_of_continuousOn P.γcont).isClosed
  unfold halfArcLaw
  refine (ae_map_iff (halfGraph_continuous P).measurable.aemeasurable
    (isCompact_Icc.image_of_continuousOn P.γcont).measurableSet).mpr ?_
  exact Filter.Eventually.of_forall (fun s=>⟨halfInverse P s,halfInverse_mem P s,rfl⟩)

theorem halfArcLaw_ball_upper (P:HalfMotionData d γ a b t₀ m)(x:EVec d){r:ℝ}(hr:0< r):
    halfArcLaw P (ball x r)≤ ENNReal.ofReal (2*r/halfArcLength P) :=by
  unfold halfArcLaw
  rw [Measure.map_apply (halfGraph_continuous P).measurable measurableSet_ball,
    halfArcInput_apply P _ ((halfGraph_continuous P).measurable measurableSet_ball)]
  have hSub:(halfGraph P ⁻¹' ball x r)∩Icc (halfLeft P) (halfRight P)⊆ball (scalarProjection P.θ x) r:=by
    intro s hs
    have hh:=scalarProjection_lipschitz P.θ P.θunit (halfGraph P s) x
    rw [halfGraph_proj P hs.2] at hh
    rw [mem_ball,Real.dist_eq]
    exact hh.trans_lt hs.1
  refine (mul_le_mul_right (measure_mono hSub) _).trans_eq ?_
  rw [Real.volume_ball,←ENNReal.ofReal_mul (inv_nonneg.mpr (halfArcLength_pos P).le)]
  congr 1
  ring

theorem halfArcLaw_ball_lower (P:HalfMotionData d γ a b t₀ m){s:ℝ}
    (hs:s∈Icc (halfLeft P) (halfRight P)){r:ℝ}(hr:0< r):
    ENNReal.ofReal (min (r/2) (halfArcLength P)/halfArcLength P)≤ halfArcLaw P (ball (halfGraph P s) r) :=by
  unfold halfArcLaw
  rw [Measure.map_apply (halfGraph_continuous P).measurable measurableSet_ball,
    halfArcInput_apply P _ ((halfGraph_continuous P).measurable measurableSet_ball)]
  have hSub:ball s (r/2)∩Icc (halfLeft P) (halfRight P)⊆
      halfGraph P ⁻¹' ball (halfGraph P s) r∩Icc (halfLeft P) (halfRight P):=by
    intro y hy
    refine ⟨?_,hy.2⟩
    have hh:=halfGraph_lipschitz P y s
    have hyy:|y-s|< r/2:=by simpa [mem_ball,Real.dist_eq] using hy.1
    exact hh.trans_lt (by linarith)
  have hLen:ENNReal.ofReal (min (r/2) (halfArcLength P))≤
      volume (ball s (r/2)∩Icc (halfLeft P) (halfRight P)) :=by
    have he:ball s (r/2)∩Icc (halfLeft P) (halfRight P)=Ioo (s-r/2) (s+r/2)∩Icc (halfLeft P) (halfRight P):=by
      rw [Real.ball_eq_Ioo]
    rw [he]
    have hs' : Ioo (max (s-r/2) (halfLeft P)) (min (s+r/2) (halfRight P))⊆
        Ioo (s-r/2) (s+r/2)∩Icc (halfLeft P) (halfRight P):=by
      intro t ht
      exact ⟨⟨(le_max_left _ _).trans_lt ht.1,ht.2.trans_le (min_le_left _ _)⟩,
        ⟨(le_max_right _ _).trans ht.1.le,ht.2.le.trans (min_le_right _ _)⟩⟩
    refine (show ENNReal.ofReal (min (r/2) (halfArcLength P))≤ volume (Ioo (max (s-r/2) (halfLeft P)) (min (s+r/2) (halfRight P))) from ?_).trans (measure_mono hs')
    rw [Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    unfold halfArcLength
    rcases le_total (s-r/2) (halfLeft P) with hl|hl
    · rcases le_total (s+r/2) (halfRight P) with hh|hh
      · rw [max_eq_right hl,min_eq_left hh]
        linarith [min_le_left (r/2) (halfRight P-halfLeft P),hs.1]
      · rw [max_eq_right hl,min_eq_right hh];exact min_le_right _ _
    · rcases le_total (s+r/2) (halfRight P) with hh|hh
      · rw [max_eq_left hl,min_eq_left hh]
        linarith [min_le_left (r/2) (halfRight P-halfLeft P)]
      · rw [max_eq_left hl,min_eq_right hh]
        linarith [min_le_left (r/2) (halfRight P-halfLeft P),hs.2]

  calc
    _=ENNReal.ofReal (halfArcLength P)⁻¹*ENNReal.ofReal (min (r/2) (halfArcLength P)):=by
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (halfArcLength_pos P).le)]
      congr 1
      ring
    _≤_:=mul_le_mul_right (hLen.trans (measure_mono hSub)) _

theorem halfArcLaw_support_eq (P:HalfMotionData d γ a b t₀ m):
    (halfArcLaw P).support=γ '' Icc a b :=by
  apply subset_antisymm (halfArcLaw_support_subset P)
  rintro x ⟨t,ht,rfl⟩
  -- first obtain the particular inverse representation
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r,hr,hSubset⟩:=Metric.mem_nhds_iff.mp hU
  have he:halfGraph P (halfProjection P t)=γ t:=by unfold halfGraph;rw [halfInverse_left P t ht]
  have hLo:=halfArcLaw_ball_lower P (halfProjection_mem P t ht) hr
  rw [he] at hLo
  exact (ENNReal.ofReal_pos.mpr (div_pos (lt_min (by positivity) (halfArcLength_pos P)) (halfArcLength_pos P))).trans_le (hLo.trans (measure_mono hSubset))

end
end R543.Actual
