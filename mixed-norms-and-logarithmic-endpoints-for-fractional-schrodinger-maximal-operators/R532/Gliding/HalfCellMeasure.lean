module
public import R532.Gliding.HalfCellGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem glideGoodHalfCells_measurable (B h:ℝ)(E:ℤ→Set ℝ)(hE:∀n,MeasurableSet (E n)):
    MeasurableSet (glideGoodHalfCells B h E):=by
  unfold glideGoodHalfCells
  exact MeasurableSet.biUnion (glideRealCenters B h).countable_toSet
    (fun n _=>glideCellTransport_measurable h n (measurableSet_Icc.diff (hE n)))

theorem glideGoodHalfCells_volume {B h l r ε:ℝ}(hB:1≤B)(hh:0<h)(hh₁:h≤1)(hl:-B≤l)(hr:r≤B)
    (hε:0≤ε)(E:ℤ→Set ℝ)
    (hBad:(∑n∈glideRealCenters B h,volume (E n))≤ENNReal.ofReal ε*((glideRealCenters B h).card:ℝ≥0∞)):
    ENNReal.ofReal (1/2)*volume (Set.Icc l r)≤
      volume (glideGoodHalfCells B h E∩Set.Icc l r)+ENNReal.ofReal (h+4*(B+1)*ε):=by
  let C:=glideRealCenters B h
  let J:=glideInsideCenters B h l r
  let H:=⋃n∈J,glideHalfCell h n
  let G:=glideGoodHalfCells B h E∩Set.Icc l r
  let D:=⋃n∈C,glideCellTransport h n (E n)
  have hJC:J⊆C:=Finset.filter_subset _ _
  have hSub:H⊆G∪D:=by
    intro x hx
    obtain ⟨n,hn,hx⟩:=Set.mem_iUnion₂.mp hx
    have hxI:=glideInside_half_subset hh hn hx
    have hC:=hJC hn
    change x/h-(n:ℝ)∈Set.Icc (1/4:ℝ) (3/4) at hx
    by_cases he:x/h-(n:ℝ)∈E n
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n,hC,he⟩)
    · exact Or.inl ⟨Set.mem_iUnion₂.mpr ⟨n,hC,⟨hx,he⟩⟩,hxI⟩
  have hMeasure:volume H≤volume G+volume D:=(measure_mono hSub).trans (measure_union_le _ _)
  have hV:volume H=ENNReal.ofReal ((h/2)*(J.card:ℝ)):=by
    unfold H
    rw [measure_biUnion_finset (fun i hi j hj hij=>glideHalfCell_disjoint hh hij)
      (fun n _=>glideCellTransport_measurable _ _ measurableSet_Icc)]
    simp only [glideHalfCell_volume hh,Finset.sum_const,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1;ring
  have hD:volume D≤ENNReal.ofReal (4*(B+1)*ε):=by
    calc
      _≤∑n∈C,volume (glideCellTransport h n (E n)):=measure_biUnion_finset_le _ _
      _=ENNReal.ofReal h*(∑n∈C,volume (E n)):=by simp only [glideCellTransport_volume hh,Finset.mul_sum]
      _≤ENNReal.ofReal h*(ENNReal.ofReal ε*(C.card:ℝ≥0∞)):=by gcongr
      _=ENNReal.ofReal (h*(C.card:ℝ)*ε):=by
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hε,← ENNReal.ofReal_mul hh.le]
        congr 1;ring
      _≤_:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (glideRealCenters_card hB hh hh₁) hε)
  have hCount:=glideInside_count hB hh hl hr
  have hFull:ENNReal.ofReal (1/2)*volume (Set.Icc l r)≤volume H+ENNReal.ofReal h:=by
    rw [Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num),hV,← ENNReal.ofReal_add (by positivity) hh.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  change _≤volume G+_
  calc
    _≤volume H+ENNReal.ofReal h:=hFull
    _≤(volume G+volume D)+ENNReal.ofReal h:=add_le_add hMeasure le_rfl
    _≤(volume G+ENNReal.ofReal (4*(B+1)*ε))+ENNReal.ofReal h:=add_le_add (add_le_add le_rfl hD) le_rfl
    _=_:=by rw [add_assoc,add_comm (ENNReal.ofReal (4*(B+1)*ε)),← ENNReal.ofReal_add hh.le (by positivity)]

end
end R532
