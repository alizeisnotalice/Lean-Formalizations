module
public import R532.ActualOSWConcentratedMass

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswAnnulus (y:ℂ)(r:ℝ):Set ℂ:={z|r ≤ dist z y∧dist z y<2*r}

theorem oswAnnulus_measurable (y:ℂ)(r:ℝ):MeasurableSet (oswAnnulus y r):=
  (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

theorem oswAnnular_cover (y:ℂ){r:ℝ}(hr:0<r)(M:ℕ):
    ball y ((2:ℝ)^M*r) \ ball y r ⊆ ⋃j∈Finset.range M,oswAnnulus y ((2:ℝ)^j*r):=by
  induction M with
  | zero => simp
  | succ M IH =>
    intro z hz
    by_cases h:dist z y<(2:ℝ)^M*r
    · have hEx:=IH (show z∈ball y ((2:ℝ)^M*r) \ ball y r from ⟨h,hz.2⟩)
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hEx
      obtain ⟨hjM,hzJ⟩:=Set.mem_iUnion.mp hj
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hjM).trans (Nat.lt_succ_self _)),hzJ⟩⟩
    · refine Set.mem_iUnion.mpr ⟨M,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),le_of_not_gt h,?_⟩⟩
      have hh:dist z y<(2:ℝ)^(M+1)*r:=hz.1
      rw [pow_succ] at hh
      linarith only [hh]

/-- Actual annular mass pigeonhole in a genuine measured tube.
All integer dyadic scales are explicit. Subtract the innermost
ball via real union bound, then a finite weighted pigeonhole. -/
theorem oswAnnular_pigeonhole (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (T:Set ℂ)(y:ℂ){r R m e:ℝ}(hr:0<r)(M:ℕ)(hM:0<M)
    (hR:R ≤ (2:ℝ)^M*r)
    (hMass:m ≤ ν.real (T∩ball y R))(hSmall:ν.real (ball y r) ≤ e):
    ∃j∈Finset.range M,(m-e)/(M:ℝ) ≤ ν.real (T∩oswAnnulus y ((2:ℝ)^j*r)):=by
  let S:ℕ → Set ℂ:=fun j=>T∩oswAnnulus y ((2:ℝ)^j*r)
  have hCov:T∩ball y R ⊆ ball y r∪⋃j∈Finset.range M,S j:=by
    intro z hz
    by_cases hIn:z∈ball y r
    · exact Or.inl hIn
    · have hB:z∈ball y ((2:ℝ)^M*r) \ ball y r:=⟨Metric.ball_subset_ball hR hz.2,hIn⟩
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp (oswAnnular_cover y hr M hB)
      obtain ⟨hjM,hjz⟩:=Set.mem_iUnion.mp hj
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hjM,hz.1,hjz⟩⟩)
  have hTotal:m ≤ e+∑j∈Finset.range M,ν.real (S j):=
    hMass.trans ((measureReal_mono hCov).trans ((measureReal_union_le _ _).trans
      (add_le_add hSmall (measureReal_biUnion_finset_le _ _))))
  let b:ℝ:=(m-e)/(M:ℝ)
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  by_contra hn
  push_neg at hn
  have hAll:∀j∈Finset.range M,ν.real (S j)<b:=by exact hn
  have hNE:(Finset.range M).Nonempty:=⟨0,Finset.mem_range.mpr hM⟩
  have hSum:(∑j∈Finset.range M,ν.real (S j))<∑_j∈Finset.range M,b:=
    Finset.sum_lt_sum_of_nonempty hNE hAll
  have hEq:(∑_j∈Finset.range M,b)=m-e:=by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,b]
    field_simp
  rw [hEq] at hSum
  linarith

/-- From each actual concentrated pair obtain a truly thick
annular strip of a member of the common finite grid at a
controlled scale. This is the (2.17) witness pre-pigeonhole. -/
theorem oswConcentratedAt_annulus (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ){x y:ℂ}
    (h:(x,y)∈oswConcentratedAt ν G K s n a R)
    {r e:ℝ}(hr:0<r)(M:ℕ)(hM:0<M)(hrR:6*R ≤ (2:ℝ)^M*r)
    (hSmall:ν.real (ball y r) ≤ e):
    ∃v:Bool,∃q∈oswStripLabels n,∃j∈Finset.range M,
      x∈oswGridStrip n v q∧y∈oswGridStrip n v q∧
      (a/3-e)/(M:ℝ) ≤ ν.real (oswGridStrip n v q∩oswAnnulus y ((2:ℝ)^j*r)):=by
  obtain ⟨v,q,hq,hx,hy,hMass⟩:=oswConcentratedAt_localMass ν G K s n a R h
  obtain ⟨j,hj,hAnn⟩:=oswAnnular_pigeonhole ν (oswGridStrip n v q) y hr M hM hrR hMass hSmall
  exact ⟨v,q,hq,j,hj,hx,hy,hAnn⟩

end
end R532
