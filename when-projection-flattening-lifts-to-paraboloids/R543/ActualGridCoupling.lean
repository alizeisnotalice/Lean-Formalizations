module

public import R543.ActualAtomicConv

@[expose] public section

namespace R543.Actual

open R339.Actual R339.CSWZ MeasureTheory Set Metric Finset
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem snap_measurable {d:ℕ}(δ:ℝ) : Measurable (snap (d:=d) δ) := by
  unfold snap
  apply Measurable.comp (measurable_of_countable (gridCenter δ))
  rw [measurable_pi_iff]
  intro i
  have hm : Measurable (fun x : Param d => x i / δ) := by fun_prop
  exact Int.measurable_floor.comp hm

theorem snap_fiber_gridCell {d:ℕ}{δ:ℝ}(hδ:0 < δ){p:Param d}
    (hp:∃u:Lattice d,p=gridCenter δ u) :
    (snap δ) ⁻¹' {p} = gridCell δ (gridIndex δ p) := by
  obtain ⟨u,rfl⟩:=hp
  rw [R339.Frostman.gridIndex_center hδ]
  ext x
  rw [gridCell_iff hδ]
  change gridCenter δ (gridIndex δ x)=gridCenter δ u ↔ _
  exact (gridCenter_injective hδ).eq_iff

theorem gridCarrier_eq_preimage_snap {d:ℕ}(j:ℕ)(B:Finset (Param d))
    (hB:GridPoints (dyScale j) B) :
    gridCarrier j B=(snap (dyScale j))⁻¹' (B:Set (Param d)) := by
  ext x
  unfold gridCarrier gridUnion
  constructor
  · intro hx
    obtain ⟨u,hu,hxu⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    have h := (gridCell_iff (dyScale_pos j) x _).mp hxu
    change snap (dyScale j) x∈B
    unfold snap
    rw [h,←show snap (dyScale j) p=gridCenter (dyScale j) (gridIndex (dyScale j) p) from rfl,
      snap_id_grid (dyScale_pos j) p (hB p hp)]
    exact hp
  · intro hx
    change snap (dyScale j) x∈B at hx
    refine Set.mem_iUnion₂.mpr ⟨gridIndex (dyScale j) (snap (dyScale j) x),
      Finset.mem_image_of_mem _ hx,?_⟩
    rw [gridCell_iff (dyScale_pos j)]
    exact (R339.Frostman.gridIndex_center (dyScale_pos j) (gridIndex (dyScale j) x)).symm

/-- The specified bounded physical probability has an exact finite grid
carrier at every dyadic scale, with uniform enlarged box size. -/
theorem exists_full_grid_carrier {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ]
    (R j:ℕ)(hR:∀ᵐx∂μ,∀i,|x i| ≤ (R:ℝ)) :
    ∃B:Finset (Param d),B.Nonempty∧GridPoints (dyScale j) B∧
      (∀x∈B,∀i,|x i| ≤ ((R+1:ℕ):ℝ))∧μ (gridCarrier j B)=1 := by
  let δ:=dyScale j
  let k:ℤ:=⌈(R:ℝ)/δ⌉
  let B:= (latticeBox d k).image (gridCenter δ)
  have hδ:0 < δ:=dyScale_pos _
  have hδ1:δ ≤ 1:=dyScale_le_one _
  have hk0:0  ≤  k:=Int.ceil_nonneg (by positivity)
  have hkR: (R:ℝ)/δ  ≤  (k:ℝ):=Int.le_ceil _
  have hkR':(k:ℝ) < (R:ℝ)/δ+1:=Int.ceil_lt_add_one _
  have hBn:B.Nonempty := ⟨gridCenter δ 0,Finset.mem_image.mpr ⟨0,latticeBox_mem.mpr
    (fun i=>by simp [hk0]),rfl⟩⟩
  have hBg:GridPoints δ B := fun x hx=>Finset.mem_image.mp hx |>.imp (fun _ h=>h.2.symm)
  refine ⟨B,hBn,hBg,?_,?_⟩
  · intro x hx i
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    have h := latticeBox_mem.mp hu i
    have ha : |(u i:ℝ)| ≤ (k:ℝ) := abs_le.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
    change |(u i:ℝ)*δ| ≤ _
    rw [abs_mul,abs_of_pos hδ]
    have hh := mul_le_mul_of_nonneg_right ha hδ.le
    have hh' := mul_lt_mul_of_pos_right hkR' hδ
    rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul] at hh'
    push_cast
    linarith
  rw [←mem_ae_iff_prob_eq_one (gridCarrier_measurable j B), gridCarrier_eq_preimage_snap j B hBg]
  filter_upwards [hR] with x hx
  change snap δ x∈B
  refine Finset.mem_image.mpr ⟨gridIndex δ x,?_,rfl⟩
  apply gridIndex_mem_box hδ hk0
  intro i
  exact (hx i).trans ((div_le_iff₀ hδ).mp hkR)

/-- The rounded probability is the exact physical cell atomic law. -/
theorem map_snap_atomLaw {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ]
    (j:ℕ)(B:Finset (Param d))(hB:GridPoints (dyScale j) B)(hm:μ (gridCarrier j B)=1) :
    μ.map (snap (dyScale j)) = atomLaw B (gridWeight μ j) := by
  let s : Param d → Param d := snap (dyScale j)
  have hs : Measurable s := snap_measurable _
  have hfull : ∀ᵐx∂μ,s x∈B := by
    change (s ⁻¹' (B:Set (Param d))) ∈ ae μ
    rw [←show gridCarrier j B = s ⁻¹' (B:Set (Param d)) from gridCarrier_eq_preimage_snap j B hB]
    exact (mem_ae_iff_prob_eq_one (gridCarrier_measurable j B)).mpr hm
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hs,atomLaw_lintegral _ _ _ hf]
  let W (p:Param d) := (s ⁻¹' {p}).indicator (fun _=>f p)
  have he : (fun x=>f (s x))=ᵐ[μ] fun x=>∑p∈B,W p x := by
    filter_upwards [hfull] with x hx
    symm
    rw [Finset.sum_eq_single (s x)]
    · simp [W]
    · intro p hp hne
      simp [W,show s x≠p by exact Ne.symm hne]
    · exact fun hn=>(hn hx).elim
  rw [lintegral_congr_ae he,lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    unfold W
    rw [lintegral_indicator (hs (measurableSet_singleton _)),lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,snap_fiber_gridCell (dyScale_pos j) (hB p hp),
      gridWeight,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  · intro p hp
    exact measurable_const.indicator (hs (measurableSet_singleton _))

/-- The actual joint rounding law keeps the original physical point. -/
def gridCoupling {d:ℕ}(μ:Measure (Param d))(j:ℕ) : Measure (Param d×Param d) :=
  μ.map (fun x=>(x,snap (dyScale j) x))

theorem gridCoupling_map_measurable (d j:ℕ) : Measurable (fun x : Param d => (x,snap (dyScale j) x)) :=
  measurable_id.prodMk (snap_measurable _)

instance gridCoupling_probability {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ](j:ℕ):
    IsProbabilityMeasure (gridCoupling μ j) :=
  inferInstanceAs (IsProbabilityMeasure (μ.map (fun x : Param d => (x,snap (dyScale j) x))))

theorem gridCoupling_fst {d:ℕ}(μ:Measure (Param d))(j:ℕ):
    (gridCoupling μ j).map Prod.fst=μ := by
  unfold gridCoupling
  rw [Measure.map_map measurable_fst (gridCoupling_map_measurable d j)]
  exact Measure.map_id

theorem gridCoupling_snd {d:ℕ}(μ:Measure (Param d))(j:ℕ):
    (gridCoupling μ j).map Prod.snd=μ.map (snap (dyScale j)) := by
  unfold gridCoupling
  rw [Measure.map_map measurable_snd (gridCoupling_map_measurable d j)]
  rfl

theorem gridCoupling_power_err {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ](j m:ℕ) :
    ∀ᵐp∂measurePower (gridCoupling μ j) m,dist p.1 p.2 ≤ (m:ℝ)*dyScale j := by
  induction m with
  | zero => simp [measurePower]
  | succ m ih =>
    have hbase : ∀ᵐp∂gridCoupling μ j,dist p.1 p.2 ≤ dyScale j := by
      unfold gridCoupling
      rw [ae_map_iff (gridCoupling_map_measurable d j).aemeasurable
        (show MeasurableSet {p : Param d×Param d | dist p.1 p.2 ≤ dyScale j} from measurableSet_le (by fun_prop) measurable_const)]
      exact Filter.Eventually.of_forall (snap_dist (dyScale_pos j))
    change ∀ᵐp∂(measurePower (gridCoupling μ j) m ∗ gridCoupling μ j),_ 
    unfold Measure.conv
    rw [ae_map_iff (measurable_add.aemeasurable) (measurableSet_le (by fun_prop) measurable_const)]
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [ih] with p hp
    filter_upwards [hbase] with q hq
    change dist (p.1+q.1) (p.2+q.2) ≤ _
    calc
      _  ≤  dist p.1 p.2+dist q.1 q.2 := dist_add_add_le _ _ _ _
      _  ≤  (m:ℝ)*dyScale j+dyScale j := add_le_add hp hq
      _ = _ := by push_cast;ring

end
end R543.Actual
