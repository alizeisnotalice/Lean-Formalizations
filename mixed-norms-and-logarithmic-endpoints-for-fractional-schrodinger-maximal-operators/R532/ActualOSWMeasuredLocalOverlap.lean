module
public import R532.ActualOSWThinCrosswalk

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual finite-measure overlap localized to a Borel carrier.
In particular the integral bound scales with its true mass, not
with the total probability mass or the number of tube labels. -/
theorem oswMeasured_overlap_within {X ι:Type*}[MeasurableSpace X](μ:Measure X)
    [IsFiniteMeasure μ](I:Finset ι)(S:ι → Set X)(U:Set X)(hU:MeasurableSet U)
    (hS:∀i∈I,MeasurableSet (S i))(hSub:∀i∈I,S i ⊆ U)
    (K:ℝ)(hBound:∀ᵐ x ∂μ,((I.filter fun i=>x∈S i).card:ℝ) ≤ K):
    ∑ i ∈ I,μ.real (S i) ≤ K*μ.real U:=by
  classical
  let f:ι → X → ℝ:=fun i=>(S i).indicator (fun _=>1)
  let g:X → ℝ:=U.indicator (fun _=>K)
  have hInt:∀i∈I,Integrable (f i) μ:=fun i hi=>(integrable_const (1:ℝ)).indicator (hS i hi)
  have hg:Integrable g μ:=(integrable_const K).indicator hU
  have hEq(i:ι)(hi:i∈I):(∫x,f i x∂μ)=μ.real (S i):=integral_indicator_one (hS i hi)
  have hSum:∀x:X,(∑ i ∈ I,f i x)=((I.filter fun i=> x∈S i).card:ℝ):=by
    intro x
    simp only [f,Set.indicator_apply,Finset.sum_filter,Finset.card_eq_sum_ones,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all
  have hAe:∀ᵐ x ∂μ,(∑ i ∈ I,f i x) ≤ g x:=by
    filter_upwards [hBound] with x hx
    rw [hSum]
    by_cases hxU:x∈U
    · simpa [g,hxU] using hx
    · have he:I.filter (fun i=>x∈S i)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h:=Finset.mem_filter.mp hi
        exact hxU (hSub i h.1 h.2)
      simp [he,g,hxU]
  calc
    _ = ∑ i ∈ I,∫x,f i x∂μ:=Finset.sum_congr rfl (fun i hi=>(hEq i hi).symm)
    _ = ∫x,∑ i ∈ I,f i x∂μ:=(integral_finsetSum I hInt).symm
    _  ≤  ∫x,g x∂μ:=integral_mono_ae (integrable_finsetSum I hInt) hg hAe
    _ = _:=by simp [g,integral_indicator_const,hU,smul_eq_mul,mul_comm]

theorem oswStripSlope_cluster {n:ℕ}{v:Bool}{x y:ℂ}{q:ℤ × ℤ}
    (hxB:x∈oswBox)(hyB:y∈oswBox)
    (hx:x∈oswGridStrip n v q)(hy:y∈oswGridStrip n v q)
    {a w:ℝ}(hw:rwScale 2 n ≤ w)(ha:|(rwScale 2 n*q.1)-a| ≤ w):
    y∈oswStrip v a ((oswCoord v x).2-a*(oswCoord v x).1) (8*w):=by
  have hRes:=oswGridStrip_pair_residual hx hy
  let dx:ℝ:=(oswCoord v y).1-(oswCoord v x).1
  let dy:ℝ:=(oswCoord v y).2-(oswCoord v x).2
  have hxC:=oswCoord_box hxB (v:=v)
  have hyC:=oswCoord_box hyB (v:=v)
  have hdx:|dx| ≤ 2:=(oswAbsSub _ _).trans (by linarith only [hxC.1,hyC.1])
  have hw0:0 ≤ w:=(rwScale_pos (by norm_num) n).le.trans hw
  have hP:|((rwScale 2 n*q.1)-a)*dx| ≤ 2*w:=by
    rw [abs_mul]
    exact (mul_le_mul ha hdx (abs_nonneg _) hw0).trans_eq (by ring)
  change |(oswCoord v y).2-a*(oswCoord v y).1-((oswCoord v x).2-a*(oswCoord v x).1)| ≤ 8*w
  rw [show (oswCoord v y).2-a*(oswCoord v y).1-((oswCoord v x).2-a*(oswCoord v x).1)=
    (dy-(rwScale 2 n*q.1)*dx)+((rwScale 2 n*q.1)-a)*dx by dsimp[dy,dx];ring]
  exact (abs_add_le _ _).trans (by linarith only [hRes,hP,hw])

theorem oswPhysicalThin_section_cluster (ν:Measure ℂ)
    {G:Set (ℂ × ℂ)}(K s:ℝ)(hThin:oswPhysicalThin ν G K s)
    (v:Bool)(x:ℂ)(hx:x∈oswBox)(a:ℝ){r:ℝ}(hr:0<r):
    ν (oswSection G (oswStrip v a ((oswCoord v x).2-a*(oswCoord v x).1) r) x) ≤ 
      ENNReal.ofReal (K*r^s):=by
  let b:ℝ:=(oswCoord v x).2-a*(oswCoord v x).1
  obtain ⟨p,u,hu,hCov⟩:=oswStrip_physicalTube_cover v a b r
  have hX:x∈oswStrip v a b r:=by change |(oswCoord v x).2-a*(oswCoord v x).1-b| ≤ r;dsimp[b];rw [sub_self,abs_zero];exact hr.le
  exact (measure_mono (oswSection_mono (Set.Subset.rfl) hCov x)).trans (hThin x hx p u hu r hr (hCov hX))

/-- Actual slope clustering of a pruned heavy family in a fixed
chart. The upper bound is genuine thinness and true pair
intersection multiplicity, not a hypothesized finite incidence. -/
theorem oswSlopeCluster_card (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    (x:ℂ)(hxB:x∈oswBox){κ:ℝ}(hκ:0<κ)
    (hSep:∀y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    {K s:ℝ}(hK:0 ≤ K)(hThin:oswPhysicalThin ν G K s)
    (n:ℕ)(v:Bool)(I:Finset (ℤ × ℤ))
    (hI:I ⊆ oswStripLabels n)(hX:∀q∈I,x∈oswGridStrip n v q)
    (Y:Set ℂ)(hY:MeasurableSet Y)(hYG:∀y∈Y,(x,y)∈G)
    {τ:ℝ}(hτ:0 ≤ τ)(hMass:∀q∈I,τ ≤ ν.real (oswGridStrip n v q∩Y))
    (a:ℝ){w:ℝ}(hw:rwScale 2 n ≤ w):
    (((I.filter (fun q=> |(rwScale 2 n*q.1)-a| ≤ w)).card:ℝ)*τ) ≤ 
      7*(24/κ+1)*K*(8*w)^s:=by
  let F:=I.filter (fun q=> |(rwScale 2 n*q.1)-a| ≤ w)
  let S:ℤ × ℤ → Set ℂ:=fun q=>oswGridStrip n v q∩Y
  let U:=oswSection G (oswStrip v a ((oswCoord v x).2-a*(oswCoord v x).1) (8*w)) x
  have hU:MeasurableSet U:=oswSection_measurable hG (oswStrip_measurable _ _ _ _) x
  have hSub(q:ℤ × ℤ)(hq:q∈F):S q ⊆ U:=by
    intro y hy
    have hg:=hYG y hy.2
    have hCl:=Finset.mem_filter.mp hq
    exact ⟨hg,oswStripSlope_cluster hxB (hBox hg).2 (hX q hCl.1) hy.1 hw hCl.2⟩
  have hO:∀y:ℂ,((F.filter (fun q=>y∈S q)).card:ℝ) ≤ 7*(24/κ+1):=by
    intro y
    by_cases hy:y∈Y
    · have hs:κ ≤ max |(oswCoord v y).1-(oswCoord v x).1| |(oswCoord v y).2-(oswCoord v x).2|:=by
        cases v
        · exact hSep y (hYG y hy)
        · simpa only [oswCoord,if_true,max_comm] using hSep y (hYG y hy)
      have hsub:F.filter (fun q=>y∈S q) ⊆ oswCommonStripLabels n v x y:=by
        intro q hq
        have hh:=Finset.mem_filter.mp hq
        have hqI: q∈I:=(Finset.mem_filter.mp hh.1).1
        exact Finset.mem_filter.mpr ⟨hI hqI,hX q hqI,hh.2.1⟩
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((F.filter (fun q=>y∈S q)).card:ℝ) ≤ ((oswCommonStripLabels n v x y).card:ℝ)).trans
          (oswCommonStripLabels_card n v x y hκ hs)
    · have he:F.filter (fun q=>y∈S q)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact hy (Finset.mem_filter.mp hq).2.2
      rw [he,Finset.card_empty,Nat.cast_zero];positivity
  have hW:0<w:=(rwScale_pos (by norm_num) n).trans_le hw
  have hThinU:ν U ≤ ENNReal.ofReal (K*(8*w)^s):=
    oswPhysicalThin_section_cluster ν K s hThin v x hxB a (by positivity)
  have hPos:0≤K*(8*w)^s:=mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have hThinReal:ν.real U ≤ K*(8*w)^s:=by
    simpa only [Measure.real,ENNReal.toReal_ofReal hPos] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hThinU
  calc
    _ = ∑ _q ∈ F,τ:=by simp [F,nsmul_eq_mul]
    _  ≤  ∑ q ∈ F,ν.real (S q):=Finset.sum_le_sum (fun q hq=>hMass q (Finset.mem_filter.mp hq).1)
    _  ≤  7*(24/κ+1)*ν.real U:=oswMeasured_overlap_within ν F S U hU
      (fun q _=>(oswGridStrip_measurable _ _ _).inter hY) hSub (7*(24/κ+1)) (by
        filter_upwards [] with y
        convert hO y using 1 <;> congr 1
        congr 1
        ext q
        simp only [Finset.mem_filter])
    _ ≤ _:=by
      calc
        _ ≤ (7*(24/κ+1))*(K*(8*w)^s):=mul_le_mul_of_nonneg_left hThinReal (by positivity)
        _ = _:=by ring

end
end R532
