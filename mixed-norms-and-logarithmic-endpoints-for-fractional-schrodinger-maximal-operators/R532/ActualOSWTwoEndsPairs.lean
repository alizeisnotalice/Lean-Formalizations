module
public import R532.ActualOSWMeasuredLocalOverlap

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswSeparatedPairs (S:Set ℂ)(r:ℝ):Set (ℂ × ℂ):=
  (S ×ˢ S) ∩ {p| r  ≤  dist p.1 p.2}

theorem oswSeparatedPairs_measurable {S:Set ℂ}(hS:MeasurableSet S)(r:ℝ):
    MeasurableSet (oswSeparatedPairs S r):=
  (hS.prod hS).inter (measurableSet_le measurable_const (measurable_fst.dist measurable_snd))

/-- Two ends via the actual product law directly. Nonconcentration
in every radius-r ball gives  ≥ 2/3 of the pair mass at separation r,
without measurable selections of two large subpieces. -/
theorem oswTwoEnds_pairMass (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {S:Set ℂ}(hS:MeasurableSet S){r:ℝ}
    (hNC:∀z:ℂ,ν.real (S∩ball z r) ≤ ν.real S/3):
    (2/3:ℝ)*(ν.real S)^2 ≤ (ν.prod ν).real (oswSeparatedPairs S r):=by
  let E:=oswSeparatedPairs S r
  have hE:MeasurableSet E:=oswSeparatedPairs_measurable hS r
  have hBase:0 ≤ ν.real S:=ENNReal.toReal_nonneg
  have hF:∀x∈S,Prod.mk x ⁻¹' E=S \ ball x r:=by
    intro x hx
    ext y
    change ((x∈S∧y∈S)∧ r ≤ dist x y)↔y∈S∧¬y∈ball x r
    simp only [hx,true_and,Metric.mem_ball,not_lt,dist_comm]
  have hLower:∀x∈S,(2/3:ℝ)*ν.real S ≤ ν.real (Prod.mk x ⁻¹' E):=by
    intro x hx
    rw [hF x hx]
    have H:ν.real (S \ ball x r)+ν.real (S∩ball x r)=ν.real S:=
      measureReal_sdiff_add_inter measurableSet_ball
    linarith only [H,hNC x]
  let a:= (2/3:ℝ)*ν.real S
  have ha:0 ≤ a:=by dsimp[a];positivity
  have hBound(x:ℂ):S.indicator (fun _=>ENNReal.ofReal a) x ≤ ν (Prod.mk x ⁻¹' E):=by
    by_cases hx:x∈S
    · rw [Set.indicator_of_mem hx]
      have H:=ENNReal.ofReal_le_ofReal (hLower x hx)
      simpa only [a,Measure.real,ENNReal.ofReal_toReal (measure_lt_top _ _).ne] using H
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hInt:ENNReal.ofReal a*ν S ≤ (ν.prod ν) E:=by
    rw [Measure.prod_apply hE,←lintegral_indicator_const hS]
    exact lintegral_mono hBound
  have H:=ENNReal.toReal_mono (measure_lt_top _ _).ne hInt
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at H
  change a*ν.real S ≤ (ν.prod ν).real E at H
  convert H using 1
  dsimp[a];ring

theorem oswCoordinate_separation (v:Bool)(x y:ℂ){r:ℝ}(h:r ≤ dist x y):
    r/2 ≤ max |(oswCoord v y).1-(oswCoord v x).1| |(oswCoord v y).2-(oswCoord v x).2|:=by
  let dx:ℝ:=(oswCoord v y).1-(oswCoord v x).1
  let dy:ℝ:=(oswCoord v y).2-(oswCoord v x).2
  have H:r ≤ |dx|+|dy|:=by
    rw [dist_comm,dist_eq_norm] at h
    have H:=h.trans (Complex.norm_le_abs_re_add_abs_im (y-x))
    cases v
    · simpa only [dx,dy,oswCoord,Bool.false_eq_true,if_false,Complex.sub_re,Complex.sub_im] using H
    · simpa only [dx,dy,oswCoord,if_true,Complex.sub_re,Complex.sub_im,add_comm] using H
  have h1:|dx| ≤ max |dx| |dy|:=le_max_left _ _
  have h2:|dy| ≤ max |dx| |dy|:=le_max_right _ _
  change r/2 ≤ max |dx| |dy|
  linarith

/-- The exact measured (2.12) two-end upper bound for a finite
physical chart strip family. Each retained label carries an
actual nonconcentrated Borel mass  ≥ m. This is the complete upper
count side of the nonconcentrated branch of OSW Lemma 2.8.
The external supercritical incidence lower bound is not assumed. -/
theorem oswTwoEnds_count (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (n:ℕ)(v:Bool)(I:Finset (ℤ × ℤ))(hI:I ⊆ oswStripLabels n)(S:ℤ × ℤ → Set ℂ)
    (hS:∀q∈I,MeasurableSet (S q))(hSub:∀q∈I,S q ⊆ oswGridStrip n v q)
    {r m:ℝ}(hr:0<r)(hm:0 ≤ m)(hM:∀q∈I,m ≤ ν.real (S q))
    (hNC:∀q∈I,∀z,ν.real (S q∩ball z r) ≤ ν.real (S q)/3):
    (I.card:ℝ)*((2/3:ℝ)*m^2) ≤ 7*(48/r+1):=by
  let T:ℤ × ℤ → Set (ℂ × ℂ):=fun q=>oswSeparatedPairs (S q) r
  have hC:∀q∈I,(2/3:ℝ)*m^2 ≤ (ν.prod ν).real (T q):=by
    intro q hq
    have hP:=oswTwoEnds_pairMass ν (hS q hq) (hNC q hq)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (hM q hq) 2) (by norm_num)).trans hP
  have hO:∀p:ℂ × ℂ,((I.filter (fun q=> p∈T q)).card:ℝ) ≤ 7*(48/r+1):=by
    intro p
    by_cases hp:r ≤ dist p.1 p.2
    · have hF:I.filter (fun q=>p∈T q) ⊆ oswCommonStripLabels n v p.1 p.2:=by
        intro q hq
        obtain ⟨hqi,hqt⟩:=Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hI hqi,hSub q hqi hqt.1.1,hSub q hqi hqt.1.2⟩
      have hB:=oswCommonStripLabels_card n v p.1 p.2 (show 0<r/2 by positivity) (oswCoordinate_separation v p.1 p.2 hp)
      have hb:((I.filter (fun q=> p∈T q)).card:ℝ) ≤ ((oswCommonStripLabels n v p.1 p.2).card:ℝ):=by exact_mod_cast Finset.card_le_card hF
      exact (hb.trans hB).trans_eq (by congr 1;field_simp <;> ring)
    · have he:I.filter (fun q=>p∈T q)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact hp (Finset.mem_filter.mp hq).2.2
      rw [he,Finset.card_empty,Nat.cast_zero];positivity
  calc
    _ = ∑ _q ∈ I,((2/3:ℝ)*m^2):=by simp [nsmul_eq_mul]
    _  ≤  ∑ q ∈ I,(ν.prod ν).real (T q):=Finset.sum_le_sum hC
    _  ≤  _:=oswMeasured_overlap (ν.prod ν) I T (fun q hq=>oswSeparatedPairs_measurable (hS q hq) r) _
      (by filter_upwards [] with p;convert hO p using 1 <;> congr 1 <;> congr 1 <;> (ext q;simp only [Finset.mem_filter]))

end
end R532
