module
public import R532.ActualOSWAnnularDirection

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswAnnularLabels (ν:Measure ℂ)(n:ℕ)(v:Bool)(y:ℂ)(ξ m:ℝ):Finset (ℤ × ℤ):=
  (oswStripLabels n).filter (fun q=>y∈oswGridStrip n v q ∧
    m ≤ ν.real (oswGridStrip n v q∩oswAnnulus y ξ))

def oswAnnularBins (ν:Measure ℂ)(n:ℕ)(v:Bool)(y:ℂ)(ξ m:ℝ):Finset ℤ:=
  (oswAnnularLabels ν n v y ξ m).image (oswSlopeBin n (rwScale 2 n/ξ))

/-- Genuine actual annular occupancy for one standard orientation
chart. One representative fine tube per coarse slope bin suffices;
the 51 bound is an actual pair-geometric statement. The measure
of the annular sections is bounded by the physical outer ball. -/
theorem oswAnnularBins_packing (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (n:ℕ)(v:Bool)(y:ℂ){ξ m:ℝ}(hξ:0<ξ):
    ((oswAnnularBins ν n v y ξ m).card:ℝ)*m ≤ 51*ν.real (ball y (2*ξ)):=by
  let A:=oswAnnularBins ν n v y ξ m
  let I:=oswAnnularLabels ν n v y ξ m
  let w:=rwScale 2 n/ξ
  have H:∀b:ℤ,b∈A → ∃q∈I,oswSlopeBin n w q=b:=fun b hb=>Finset.mem_image.mp hb
  choose Q hQ using H
  let S:ℤ → Set ℂ:=fun b=>if hb:b∈A then oswGridStrip n v (Q b hb)∩oswAnnulus y ξ else ∅
  have hS:∀b∈A,MeasurableSet (S b):=by
    intro b hb
    simpa [S,hb] using (oswGridStrip_measurable n v (Q b hb)).inter (oswAnnulus_measurable y ξ)
  have hSub:∀b∈A,S b ⊆ ball y (2*ξ):=by
    intro b hb z hz
    have hz':z∈oswGridStrip n v (Q b hb)∩oswAnnulus y ξ:=by simpa [S,hb] using hz
    exact hz'.2.2
  have hM:∀b∈A,m ≤ ν.real (S b):=by
    intro b hb
    have hh:=Finset.mem_filter.mp (hQ b hb).1
    simpa [S,hb] using hh.2.2
  have hO(z:ℂ):((A.filter (fun b=>z∈S b)).card:ℝ) ≤ 51:=by
    by_cases hz:ξ ≤ dist z y
    · have hsub:A.filter (fun b=>z∈S b) ⊆ 
          (oswCommonStripLabels n v y z).image (oswSlopeBin n w):=by
        intro b hb
        have hh:=Finset.mem_filter.mp hb
        have hq:=Finset.mem_filter.mp (hQ b hh.1).1
        have hz':z∈oswGridStrip n v (Q b hh.1)∩oswAnnulus y ξ:=by simpa [S,hh.1] using hh.2
        exact Finset.mem_image.mpr ⟨Q b hh.1,Finset.mem_filter.mpr ⟨hq.1,hq.2.1,hz'.1⟩,(hQ b hh.1).2⟩
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((A.filter (fun b=>z∈S b)).card:ℝ) ≤ (((oswCommonStripLabels n v y z).image (oswSlopeBin n w)).card:ℝ)).trans
          (oswAnnular_bins_card n v y z hξ (by rwa [dist_comm]))
    · have he:A.filter (fun b=>z∈S b)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        have hh:=Finset.mem_filter.mp hb
        have hz':z∈oswGridStrip n v (Q b hh.1)∩oswAnnulus y ξ:=by simpa [S,hh.1] using hh.2
        exact hz hz'.2.1
      rw [he,Finset.card_empty,Nat.cast_zero];norm_num
  calc
    _ = ∑_b∈A,m:=by simp [A,nsmul_eq_mul]
    _  ≤  ∑b∈A,ν.real (S b):=Finset.sum_le_sum hM
    _  ≤  _:=oswMeasured_overlap_within ν A S (ball y (2*ξ)) measurableSet_ball hS hSub 51 (by
      filter_upwards [] with z
      convert hO z using 1 <;> congr 1 <;> congr 1 <;> (ext b;simp only [Finset.mem_filter]))

/-- The genuine concentrated-side bound: for any chosen second
point, reverse thinness controls the entire actual annular-event
row. Coarsen directions at δ/ξ, use the actual two-chart 51
overlap on annular sections, and sum both charts. No angular
separation, covering or incidence growth premise is assumed. -/
theorem oswAnnularRow_bound (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G H:Set (ℂ × ℂ)}(hG:G ⊆ oswBox ×ˢ oswBox)(hH:H ⊆ G)
    {K s:ℝ}(hK:0 ≤ K)
    (hThin:oswPhysicalThin μ (Prod.swap ⁻¹' G) K s)
    (n:ℕ)(y:ℂ)(hy:y∈oswBox){ξ m:ℝ}(hξ:0<ξ)(hξ1:ξ ≤ 1)(hm:0 ≤ m):
    m*μ.real {x|(x,y)∈oswAnnularAt ν H n ξ m} ≤ 
      102*K*(8*(rwScale 2 n/ξ))^s*ν.real (ball y (2*ξ)):=by
  let w:=rwScale 2 n/ξ
  let Y:Set ℂ:={x|(x,y)∈oswAnnularAt ν H n ξ m}
  let A:Bool → Finset ℤ:=fun v=>oswAnnularBins ν n v y ξ m
  let S:Bool → ℤ → Set ℂ:=fun v b=>oswSection (Prod.swap ⁻¹' G)
    (oswStrip v (w*b) ((oswCoord v y).2-(w*b)*(oswCoord v y).1) (8*w)) y
  have hw:0<w:=div_pos (rwScale_pos (by norm_num) n) hξ
  have hwδ:rwScale 2 n≤w:=by
    change rwScale 2 n≤rwScale 2 n/ξ
    apply (le_div_iff₀ hξ).2
    exact (mul_le_mul_of_nonneg_left hξ1 (rwScale_pos (show 0<(2:ℕ) by norm_num) n).le).trans_eq (mul_one _)
  have hCov:Y ⊆ ⋃v:Bool,⋃b∈A v,S v b:=by
    intro x hx
    obtain ⟨v,q,hq,hxQ,hyQ,hqM⟩:=oswAnnularAt_row_cover ν H n ξ m y x hx
    let b:=oswSlopeBin n w q
    have hb:b∈A v:=Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hyQ,hqM⟩,rfl⟩
    have hxG:(x,y)∈G:=hH (oswAnnularAt_subset ν H n ξ m hx)
    have hxB:x∈oswBox:=(hG hxG).1
    have hS:x∈oswStrip v (w*b) ((oswCoord v y).2-(w*b)*(oswCoord v y).1) (8*w):=
      oswStripSlope_cluster hy hxB hyQ hxQ hwδ (oswSlopeBin_error n hw q)
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨hb,hxG,hS⟩⟩⟩
  let B:ℝ:=K*(8*w)^s
  have hB:0 ≤ B:=mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have hMass:∀v:Bool,∀b:ℤ,μ.real (S v b) ≤ B:=by
    intro v b
    have HH:=oswPhysicalThin_section_cluster μ K s hThin v y hy (w*b) (show 0<8*w by positivity)
    simpa only [S,B,Measure.real,ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top HH
  have hEach(v:Bool):μ.real (⋃b∈A v,S v b) ≤ ((A v).card:ℝ)*B:=by
    calc
      _  ≤  ∑ b ∈ A v,μ.real (S v b):=measureReal_biUnion_finset_le _ _
      _  ≤  ∑_b∈A v,B:=Finset.sum_le_sum (fun b _=>hMass v b)
      _ = _:=by simp [nsmul_eq_mul]
  have hSum:μ.real Y ≤ ∑v:Bool,((A v).card:ℝ)*B:=by
    have hCov':Y ⊆ ⋃v∈(Finset.univ:Finset Bool),⋃b∈A v,S v b:=by
      simpa only [Finset.mem_univ,Set.iUnion_true] using hCov
    exact (measureReal_mono hCov' (measure_lt_top _ _).ne).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun v _=>hEach v)))
  have hPack(v:Bool):((A v).card:ℝ)*m ≤ 51*ν.real (ball y (2*ξ)):=
    oswAnnularBins_packing ν n v y hξ
  calc
    _  ≤  m*(∑v:Bool,((A v).card:ℝ)*B):=mul_le_mul_of_nonneg_left hSum hm
    _ = ∑v:Bool,(m*((A v).card:ℝ))*B:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro v hv;ring
    _  ≤  ∑_v:Bool,(51*ν.real (ball y (2*ξ)))*B:=Finset.sum_le_sum (fun v _=>
      mul_le_mul_of_nonneg_right (by simpa only [mul_comm m] using hPack v) hB)
    _ = _:=by simp [nsmul_eq_mul,B,w];ring

end
end R532
