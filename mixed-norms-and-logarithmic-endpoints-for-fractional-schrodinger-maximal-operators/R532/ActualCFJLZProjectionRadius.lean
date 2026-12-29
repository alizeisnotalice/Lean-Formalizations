module
public import R532.ActualCFJLZProjectionPigeonhole

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def projectionRadiusList (R:ℝ)(N:ℕ):Finset ℝ :=
  (Finset.range (N+1)).image (fun j=>min R ((2:ℝ)^j))

theorem projectionRadiusList_card (R:ℝ)(N:ℕ):(projectionRadiusList R N).card ≤ N+1:=by
  exact (Finset.card_image_le).trans_eq (Finset.card_range _)

theorem projectionRadiusList_bounds {R:ℝ}(hR:1 ≤ R)(N:ℕ){r:ℝ}(hr:r∈projectionRadiusList R N):
    1 ≤ r ∧ r ≤ R :=by
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hr
  exact ⟨le_min hR (one_le_pow₀ (by norm_num)),min_le_left _ _⟩

/-- Exact dyadic rounding of every real radius in the whole interval,
including the final truncated radius R. -/
theorem projectionRadiusList_round {R:ℝ}(hR:1 ≤ R)(N:ℕ)(hTop:R ≤ (2:ℝ)^N){r:ℝ}(hr:1 ≤ r)(hrR:r ≤ R):
    ∃s∈projectionRadiusList R N,r ≤ s ∧ s ≤ 2*r :=by
  have hP:∃j:ℕ,r ≤ (2:ℝ)^j:=⟨N,hrR.trans hTop⟩
  let j:=Nat.find hP
  have hj:r ≤ (2:ℝ)^j:=Nat.find_spec hP
  have hjN:j ≤ N:=Nat.find_min' hP (hrR.trans hTop)
  refine ⟨min R ((2:ℝ)^j),Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,
    le_min hrR hj,?_⟩
  by_cases he:j=0
  · rw [he,pow_zero]
    exact (min_le_right _ _).trans (by linarith)
  · have H: (2:ℝ)^(j-1)<r:=lt_of_not_ge (Nat.find_min hP (by omega : j-1<j))
    exact (min_le_right _ _).trans (by
      rw [show j=j-1+1 by omega,pow_succ]
      linarith)

def projectionRetained (ν:Measure Plane)(v S R B₁ B₂:ℝ)(N:ℕ)(E:Set Plane):Set Plane :=
  E∩{z|(∀s∈projectionRadiusList R N,ν.real (projectionBox v S s z) ≤ B₁*s) ∧
    ν.real (projectionBox v S R z) ≤ B₂}

theorem projectionRetained_measurable (ν:Measure Plane)[IsFiniteMeasure ν]
    (v S R B₁ B₂:ℝ)(N:ℕ)(E:Set Plane)(hE:MeasurableSet E):
    MeasurableSet (projectionRetained ν v S R B₁ B₂ N E) :=by
  have hEq:projectionRetained ν v S R B₁ B₂ N E=
    E∩((⋂s∈projectionRadiusList R N,{z|ν.real (projectionBox v S s z) ≤ B₁*s})∩
      {z|ν.real (projectionBox v S R z) ≤ B₂}):=by ext z;simp [projectionRetained]
  rw [hEq]
  exact hE.inter (((projectionRadiusList R N).finite_toSet.measurableSet_biInter
    (fun s hs=>measurableSet_le (projectionBox_mass_measurable ν v S s) measurable_const)).inter
      (measurableSet_le (projectionBox_mass_measurable ν v S R) measurable_const))

theorem projectionRetained_all_radii (ν:Measure Plane)[IsFiniteMeasure ν]
    (v:ℝ){S R B₁ B₂:ℝ}(hS:0 ≤ S)(hR:1 ≤ R)(hB₁:0 ≤ B₁)
    (N:ℕ)(hTop:R ≤ (2:ℝ)^N)(E:Set Plane){z:Plane}
    (hz:z∈projectionRetained ν v S R B₁ B₂ N E):
    (∀r,1 ≤ r → r ≤ R → ν.real (projectionBox v S r z) ≤ 2*B₁*r) ∧
      ν.real (projectionBox v S R z) ≤ B₂ :=by
  refine ⟨?_,hz.2.2⟩
  intro r hr hrR
  obtain ⟨s,hs,hrs,hsr⟩:=projectionRadiusList_round hR N hTop hr hrR
  calc
    _ ≤ ν.real (projectionBox v S s z):=measureReal_mono (projectionBox_monotone v hS hrs z) (measure_ne_top _ _)
    _ ≤ B₁*s:=hz.2.1 s hs
    _ ≤ B₁*(2*r):=mul_le_mul_of_nonneg_left hsr hB₁
    _=_:=by ring

/-- All rejected points have a witness among the actual finite dyadic
radius roster, or the distinct terminal mass test. -/
theorem projectionRetained_complement (ν:Measure Plane)(v S R B₁ B₂:ℝ)(N:ℕ)(E:Set Plane):
    E\projectionRetained ν v S R B₁ B₂ N E ⊆
      (⋃s∈projectionRadiusList R N,projectionBadPoint ν v S s (B₁*s) E)∪projectionBadPoint ν v S R B₂ E :=by
  intro z hz
  have H:¬((∀s∈projectionRadiusList R N,ν.real (projectionBox v S s z) ≤ B₁*s) ∧
    ν.real (projectionBox v S R z) ≤ B₂):=fun h=>hz.2 ⟨hz.1,h⟩
  by_cases hTop:ν.real (projectionBox v S R z) ≤ B₂
  · have hFail:∃s∈projectionRadiusList R N,B₁*s<ν.real (projectionBox v S s z):=by
      by_contra! h
      exact H ⟨h,hTop⟩
    obtain ⟨s,hs,hviol⟩:=hFail
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨s,hs,hz.1,hviol⟩)
  · exact Or.inr ⟨hz.1,lt_of_not_ge hTop⟩

end R532.CFJLZSelection
