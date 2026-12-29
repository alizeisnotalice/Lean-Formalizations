module
public import R532.ActualOSWStripPairs

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswMeasured_overlap {X ι:Type*}[MeasurableSpace X]
    (μ:Measure X)[IsProbabilityMeasure μ](I:Finset ι)(S:ι→Set X)
    (hS:∀i∈I,MeasurableSet (S i))(K:ℝ)
    (hBound:∀ᵐ x ∂μ, ((I.filter fun i=> x∈S i).card:ℝ)≤ K):
    ∑ i ∈ I, μ.real (S i)≤ K:= by
  classical
  let f:ι→X→ℝ:= fun i => (S i).indicator (fun _=>1)
  have hInt:∀i∈I,Integrable (f i) μ:=fun i hi=>(integrable_const (1:ℝ)).indicator (hS i hi)
  have hEq(i:ι)(hi:i∈I):(∫x,f i x∂μ)= μ.real (S i):=integral_indicator_one (hS i hi)
  have hSum:∀x:X,(∑ i ∈ I,f i x)=((I.filter fun i=> x∈S i).card:ℝ):=by
    intro x
    simp only [f,Set.indicator_apply,Finset.sum_filter,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all
  calc
    _ = ∑ i ∈ I, ∫x,f i x∂μ := Finset.sum_congr rfl (fun i hi=>(hEq i hi).symm)
    _ = ∫x,∑ i ∈ I,f i x∂μ := (integral_finsetSum I hInt).symm
    _ ≤ ∫_x:X,K∂μ := by
      apply integral_mono_ae (integrable_finsetSum I hInt) (integrable_const K)
      filter_upwards [hBound] with x hx
      rwa [hSum]
    _ = K:= by simp [integral_const,Measure.real,measure_univ]

def oswHeavyLabels (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(v:Bool)(x:ℂ):Finset (ℤ×ℤ):=
  (oswStripLabels n).filter (fun q=> x∈oswGridStrip n v q ∧
    ENNReal.ofReal (K*(rwScale 2 n)^s) ≤ ν (oswSection G (oswGridStrip n v q) x))

/-- The true heavy finite strip bound measured in the original second
probability. Bounded overlap uses separation of points in the
actual section only, and does not assume a discrete Frostman conclusion. -/
theorem oswHeavyLabels_card (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(x:ℂ)
    {κ:ℝ}(hκ:0<κ)(hSep:∀y,(x,y)∈G→κ≤ max |y.re-x.re| |y.im-x.im|)
    (K s:ℝ)(hK:0<K)(n:ℕ)(v:Bool):
    ((oswHeavyLabels ν G K s n v x).card:ℝ)*(K*(rwScale 2 n)^s)≤7*(24/κ+1):= by
  let I:=oswHeavyLabels ν G K s n v x
  let S:ℤ×ℤ→Set ℂ:=fun q => oswSection G (oswGridStrip n v q) x
  let τ:=K*(rwScale 2 n)^s
  have hτ:0≤τ:=mul_nonneg hK.le (Real.rpow_nonneg (rwScale_pos (by norm_num) n).le _)
  have hWeighted(q:ℤ×ℤ)(hq:q∈I): τ≤ν.real (S q):= by
    have H:ENNReal.ofReal τ≤ν (S q):=(Finset.mem_filter.mp hq).2.2
    simpa only [Measure.real,ENNReal.toReal_ofReal hτ] using
      ENNReal.toReal_mono (measure_lt_top _ _).ne H
  have hBound:∀ y:ℂ,((I.filter (fun q=>y∈S q)).card:ℝ)≤7*(24/κ+1):=by
    intro y
    by_cases hxy:(x,y)∈G
    · have hs:κ≤ max |(oswCoord v y).1-(oswCoord v x).1| |(oswCoord v y).2-(oswCoord v x).2|:=by
        cases v
        · exact hSep y hxy
        · simpa only [oswCoord,if_true,max_comm] using hSep y hxy
      have hSub:I.filter (fun q=>y∈S q)⊆oswCommonStripLabels n v x y:=by
        intro q hq
        have hp:= Finset.mem_filter.mp hq
        have ho:= Finset.mem_filter.mp hp.1
        exact Finset.mem_filter.mpr ⟨ho.1,ho.2.1,hp.2.2⟩
      exact (by exact_mod_cast Finset.card_le_card hSub :
        ((I.filter (fun q=>y∈S q)).card:ℝ)≤((oswCommonStripLabels n v x y).card:ℝ)).trans
          (oswCommonStripLabels_card n v x y hκ hs)
    · have he:I.filter (fun q=>y∈S q)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact hxy (Finset.mem_filter.mp hq).2.1
      rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
  calc
    _ = ∑ _q ∈ I, τ:=by simp [I,τ,nsmul_eq_mul]
    _ ≤ ∑ q ∈ I,ν.real (S q):=Finset.sum_le_sum hWeighted
    _ ≤ _ := oswMeasured_overlap ν I S (fun q _=>oswSection_measurable hG (oswGridStrip_measurable n v q) x) _ (ae_of_all _ hBound)

end
end R532
