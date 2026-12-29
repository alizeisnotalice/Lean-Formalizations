module
public import R532.ActualCFJLZProjectionContradiction

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def projectionTests (R:ℝ)(N:ℕ):Finset (Option ℝ):=
  insert none ((projectionRadiusList R N).image some)

def projectionTestRadius (R:ℝ)(q:Option ℝ):ℝ:=q.getD R

def projectionTestBound (B₁ B₂:ℝ)(q:Option ℝ):ℝ:=q.elim B₂ (fun r=>B₁*r)

theorem projectionTests_card (R:ℝ)(N:ℕ):(projectionTests R N).card ≤ N+2:=by
  unfold projectionTests
  exact (Finset.card_insert_le _ _).trans (by
    have h:= (Finset.card_image_le : ((projectionRadiusList R N).image some).card ≤ (projectionRadiusList R N).card)
    have hh:=projectionRadiusList_card R N
    omega)

theorem projectionTests_properties {R:ℝ}(hR:1 ≤ R)(N:ℕ)(q:Option ℝ)
    (hq:q ∈ projectionTests R N):
    1 ≤ projectionTestRadius R q ∧ projectionTestRadius R q ≤ R ∧
      (q=none∨∃r ∈ projectionRadiusList R N,q=some r):=by
  rcases Finset.mem_insert.mp hq with he|he
  · subst q
    exact ⟨hR,le_rfl,Or.inl rfl⟩
  · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp he
    have H:=projectionRadiusList_bounds hR N hr
    exact ⟨H.1,H.2,Or.inr ⟨r,hr,rfl⟩⟩

/-- Genuine finite pigeonhole over all continuous-radius rejections,
after the exact dyadic rounding and separate terminal bound. -/
theorem projection_choose_large_violation {α:Type*}(Pairs:Finset α)
    (μ:Measure Plane)[IsFiniteMeasure μ](E:α → Set Plane)
    (hE:∀i ∈ Pairs,MeasurableSet (E i))(v:α → ℝ)(S R B₁ B₂:ℝ)(N:ℕ)
    {L:ℝ}(hL:0<L)
    (hMass:L ≤ ∑i ∈ Pairs,μ.real (E i))
    (hFail:∑i ∈ Pairs,μ.real (projectionRetained (μ.restrict (E i)) (v i) S R B₁ B₂ N (E i))<
      (∑i ∈ Pairs,μ.real (E i))/2):
    ∃q ∈ projectionTests R N,L/(2*(N+2:ℝ))  ≤ 
      ∫z,((projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).card:ℝ)∂μ :=by
  let Test:=projectionTests R N
  let A:=fun i q=>projectionBadPoint (μ.restrict (E i)) (v i) S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) (E i)
  let Ret:=fun i=>projectionRetained (μ.restrict (E i)) (v i) S R B₁ B₂ N (E i)
  have hsub:∀i,E i\Ret i⊆⋃q ∈ Test,A i q:=by
    intro i z hz
    have H:=projectionRetained_complement (μ.restrict (E i)) (v i) S R B₁ B₂ N (E i) hz
    rcases H with H|H
    · obtain ⟨s,hs,h⟩:=Set.mem_iUnion₂.mp H
      exact Set.mem_iUnion₂.mpr ⟨some s,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s,hs,rfl⟩),h⟩
    · exact Set.mem_iUnion₂.mpr ⟨none,Finset.mem_insert_self _ _,H⟩
  have hEach:∀i ∈ Pairs,μ.real (E i) ≤ μ.real (Ret i)+∑q ∈ Test,μ.real (A i q):=by
    intro i hi
    have he:E i=Ret i∪(E i\Ret i):=by
      ext z
      constructor
      · intro hz
        by_cases h:z ∈ Ret i
        · exact Or.inl h
        · exact Or.inr ⟨hz,h⟩
      · rintro (hz|hz)
        · exact hz.1
        · exact hz.1
    calc
      _ ≤ μ.real (Ret i)+μ.real (E i\Ret i):=by
        conv_lhs=>rw [he]
        exact measureReal_union_le _ _
      _ ≤ _:=add_le_add le_rfl ((measureReal_mono (hsub i) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _))
  have hSum:=Finset.sum_le_sum hEach
  rw [Finset.sum_add_distrib,Finset.sum_comm] at hSum
  have hBig:L/2<∑q ∈ Test,∑i ∈ Pairs,μ.real (A i q):=by
    change ∑i ∈ Pairs,μ.real (Ret i)<_ at hFail
    linarith only [hSum,hFail,hMass]
  have ht:Test.Nonempty:=⟨none,Finset.mem_insert_self _ _⟩
  obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image Test (fun q=>∑i ∈ Pairs,μ.real (A i q)) ht
  have hQ:0 ≤ ∑i ∈ Pairs,μ.real (A i q):=Finset.sum_nonneg (fun _ _=>measureReal_nonneg)
  have HS:∑j ∈ Test,∑i ∈ Pairs,μ.real (A i j) ≤ (N+2:ℝ)*(∑i ∈ Pairs,μ.real (A i q)):=by
    calc
      _ ≤ ∑_ ∈ Test,∑i ∈ Pairs,μ.real (A i q):=Finset.sum_le_sum hmax
      _=(Test.card:ℝ)*(∑i ∈ Pairs,μ.real (A i q)):=by simp
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast projectionTests_card R N) hQ
  refine ⟨q,hq,?_⟩
  rw [projectionBadPairs_mass_identity Pairs μ E hE]
  change L/(2*(N+2:ℝ)) ≤ ∑i ∈ Pairs,μ.real (A i q)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hBig,HS,show (∑i ∈ Pairs,μ.real (A i q))*(2*(N+2:ℝ))=2*((N+2:ℝ)*(∑i ∈ Pairs,μ.real (A i q))) by ring]

/-- The true common mass and pointwise multiplicity bounds on the actual
Borel high-count set following such a selection. -/
theorem projection_large_bad_set {α:Type*}(Pairs:Finset α)
    (μ:Measure Plane)[IsFiniteMeasure μ](E:α → Set Plane)(hE:∀i ∈ Pairs,MeasurableSet (E i))
    (v:α → ℝ)(S r B:ℝ)(P:Set Plane)(hP:MeasurableSet P)
    (hSub:∀i ∈ Pairs,E i⊆P){U L:ℝ}(hU:0<U)(hL:0<L)(hM:0<μ.real P)
    (hUp:∀z ∈ P,((Pairs.filter (fun i=>z ∈ E i)).card:ℝ) ≤ U)
    (hMass:L ≤ ∫z,((projectionBadPairs Pairs μ E v S r B z).card:ℝ)∂μ):
    ∃P₂: Set Plane,MeasurableSet P₂∧P₂⊆P∧L/(2*U) ≤ μ.real P₂∧
      ∀z ∈ P₂,L/(2*μ.real P) ≤ ((projectionBadPairs Pairs μ E v S r B z).card:ℝ) :=by
  let u:=fun z=>((projectionBadPairs Pairs μ E v S r B z).card:ℝ)
  have hu:=projectionBadPairs_count_measurable Pairs μ E hE v S r B
  have hPos:∀z,0 ≤ u z:=fun z=>Nat.cast_nonneg _
  have hUpper:∀z ∈ P,u z ≤ U:=by
    intro z hz
    have hh:projectionBadPairs Pairs μ E v S r B z⊆Pairs.filter (fun i=>z ∈ E i):=by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩
    exact (by unfold u; exact_mod_cast Finset.card_le_card hh : u z ≤ ((Pairs.filter (fun i=>z ∈ E i)).card:ℝ)).trans (hUp z hz)
  have hZero:∀z∉P,u z=0:=by
    intro z hz
    have hz':projectionBadPairs Pairs μ E v S r B z=∅:=by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      exact hz (hSub i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2.1)
    simp [u,hz']
  have H:=projection_high_count_set μ P hP hM u hu U hU hPos hUpper hZero (hL.trans_le hMass)
  dsimp at H
  refine ⟨_,H.1,H.2.1,?_,?_⟩
  · exact (div_le_div_of_nonneg_right hMass (by positivity)).trans H.2.2.1
  · intro z hz
    exact (div_le_div_of_nonneg_right hMass (by positivity)).trans (H.2.2.2.1 z hz)

end R532.CFJLZSelection
