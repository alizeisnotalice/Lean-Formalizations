module
public import R532.ActualOSWPrunedEvents

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswGridCenter (R:ℝ)(h:ℤ × ℤ):ℂ:=⟨R*h.1,R*h.2⟩

theorem oswGridCenter_cover {R:ℝ}(hR:0<R)(z:ℂ):
    ∃h:ℤ × ℤ,ball z R ⊆ ball (oswGridCenter R h) (3*R):=by
  let h:ℤ × ℤ:=(⌊z.re/R⌋,⌊z.im/R⌋)
  have hb(a:ℝ): 0 ≤ a-R*(⌊a/R⌋:ℤ)∧a-R*(⌊a/R⌋:ℤ)<R:=by
    have H:= (le_div_iff₀ hR).mp (Int.floor_le (a/R))
    have H':=(div_lt_iff₀ hR).mp (Int.lt_floor_add_one (a/R))
    exact ⟨by linarith,by nlinarith⟩
  have hZ:dist z (oswGridCenter R h)<2*R:=by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    change |z.re-R*(⌊z.re/R⌋:ℤ)|+|z.im-R*(⌊z.im/R⌋:ℤ)|<2*R
    rw [abs_of_nonneg (hb z.re).1,abs_of_nonneg (hb z.im).1]
    linarith only [(hb z.re).2,(hb z.im).2]
  refine ⟨h,?_⟩
  intro y hy
  exact (dist_triangle y z (oswGridCenter R h)).trans_lt (by
    have hh:dist y z<R:=hy;linarith)

def oswConcentrationMass (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ)
    (q:Bool × (ℤ × ℤ))(h:ℤ × ℤ)(x:ℂ):ℝ:=
  ν.real (oswSection (oswPrunedAt ν G K s n a)
    (oswGridStrip n q.1 q.2∩ball (oswGridCenter R h) (3*R)) x)

def oswPrunedMass (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ)
    (q:Bool × (ℤ × ℤ))(x:ℂ):ℝ:=
  ν.real (oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n q.1 q.2) x)

def oswConcentrated (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ)
    (q:Bool × (ℤ × ℤ))(x:ℂ):Prop:=
  ∃h:ℤ × ℤ,oswPrunedMass ν G K s n a q x/3 ≤ oswConcentrationMass ν G K s n a R q h x

theorem oswConcentrated_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a R:ℝ)(q:Bool × (ℤ × ℤ)):
    MeasurableSet {x|oswConcentrated ν G K s n a R q x}:=by
  rw [show {x|oswConcentrated ν G K s n a R q x} = ⋃h:ℤ × ℤ,{x|oswPrunedMass ν G K s n a q x/3 ≤ oswConcentrationMass ν G K s n a R q h x} by ext x;simp [oswConcentrated]]
  apply MeasurableSet.iUnion
  intro h
  unfold oswPrunedMass oswConcentrationMass
  have hY:=oswPrunedAt_measurable ν hG K s n a
  have hT:=oswGridStrip_measurable n q.1 q.2
  exact measurableSet_le
    ((oswSection_mass_measurable ν hY hT).ennreal_toReal.div_const _)
    ((oswSection_mass_measurable ν hY (hT.inter measurableSet_ball)).ennreal_toReal)

theorem oswNonconcentrated_all_balls (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ){R:ℝ}(hR:0<R)
    (q:Bool × (ℤ × ℤ))(x:ℂ)
    (hNC:¬oswConcentrated ν G K s n a R q x):
    ∀z:ℂ,ν.real (oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n q.1 q.2) x∩ball z R)
       ≤ oswPrunedMass ν G K s n a q x/3:=by
  intro z
  obtain ⟨h,hCov⟩:=oswGridCenter_cover hR z
  have hSub:oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n q.1 q.2) x∩ball z R
       ⊆ oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n q.1 q.2∩ball (oswGridCenter R h) (3*R)) x:=
    fun y hy=>⟨hy.1.1,hy.1.2,hCov hy.2⟩
  exact (measureReal_mono hSub).trans (lt_of_not_ge (fun hV=>hNC ⟨h,hV⟩)).le

def oswConcentratedAt (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ):Set (ℂ × ℂ):=
  ⋃v:Bool,⋃q∈oswStripLabels n,
    ⋃h:ℤ × ℤ,oswPrunedAt ν G K s n a ∩ oswHeavyStrip ν G K s n v q∩
      {p| a ≤ oswPrunedMass ν G K s n a (v,q) p.1 ∧
        oswPrunedMass ν G K s n a (v,q) p.1/3 ≤ oswConcentrationMass ν G K s n a R (v,q) h p.1 ∧
        p.2∈ball (oswGridCenter R h) (3*R)}

theorem oswConcentratedAt_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a R:ℝ):
    MeasurableSet (oswConcentratedAt ν G K s n a R):=by
  unfold oswConcentratedAt
  apply MeasurableSet.iUnion;intro v
  apply MeasurableSet.iUnion;intro q
  apply MeasurableSet.iUnion;intro hq
  apply MeasurableSet.iUnion;intro h
  have hY:=oswPrunedAt_measurable ν hG K s n a
  have hT:=oswGridStrip_measurable n v q
  have hMass:Measurable (oswPrunedMass ν G K s n a (v,q)):= (oswSection_mass_measurable ν hY hT).ennreal_toReal
  have hCM:Measurable (oswConcentrationMass ν G K s n a R (v,q) h):=
    (oswSection_mass_measurable ν hY (hT.inter measurableSet_ball)).ennreal_toReal
  refine ((hY.inter (oswHeavyStrip_measurable ν hG K s n v q)).inter ?_)
  exact (measurableSet_le measurable_const (hMass.comp measurable_fst)).inter
    ((measurableSet_le ((hMass.comp measurable_fst).div_const _) (hCM.comp measurable_fst)).inter
      (measurableSet_ball.preimage measurable_snd))

theorem oswConcentratedAt_subset (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ):
    oswConcentratedAt ν G K s n a R ⊆ oswPrunedAt ν G K s n a:=by
  intro p hp
  obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hp
  obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
  obtain ⟨hqL,hh⟩:=Set.mem_iUnion.mp hq
  obtain ⟨h,hh⟩:=Set.mem_iUnion.mp hh
  exact hh.1.1

/-- Every point in the actual Borel concentrated event has an
actual witnessing common grid strip and a large mass in the
ball of radius 6R centered at the second point. No measurable
choice of ball centers is used. -/
theorem oswConcentratedAt_localMass (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ){x y:ℂ}
    (h:(x,y)∈oswConcentratedAt ν G K s n a R):
    ∃v:Bool,∃q∈oswStripLabels n,x∈oswGridStrip n v q∧y∈oswGridStrip n v q∧
      a/3 ≤ ν.real (oswGridStrip n v q∩ball y (6*R)):=by
  obtain ⟨v,hv⟩:=Set.mem_iUnion.mp h
  obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
  obtain ⟨hqL,hh⟩:=Set.mem_iUnion.mp hq
  obtain ⟨h,hh⟩:=Set.mem_iUnion.mp hh
  refine ⟨v,q,hqL,hh.1.2.1,hh.1.2.2.1,?_⟩
  have H:a/3 ≤ oswConcentrationMass ν G K s n a R (v,q) h x:=by linarith only [hh.2.1,hh.2.2.1]
  have hSub:oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n v q∩ball (oswGridCenter R h) (3*R)) x
       ⊆ oswGridStrip n v q∩ball y (6*R):=by
    intro z hz
    refine ⟨hz.2.1,?_⟩
    have h1:dist z (oswGridCenter R h)<3*R:=hz.2.2
    have h2:dist y (oswGridCenter R h)<3*R:=hh.2.2.2
    have he:=dist_triangle z (oswGridCenter R h) y
    rw [dist_comm (oswGridCenter R h) y] at he
    exact he.trans_lt (by linarith)
  exact H.trans (measureReal_mono hSub)

end
end R532
