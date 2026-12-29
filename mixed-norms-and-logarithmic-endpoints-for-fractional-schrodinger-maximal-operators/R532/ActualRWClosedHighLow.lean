module
public import R532.ActualRWHighLow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

/-- Closed six-width neighborhood as in Ren–Wang Definition 2.1.
The half-open tube need not itself be closed; cthickening uses actual
distance to its closure, as required by the closed-neighborhood convention. -/
def rwClosedSixIncidence (δ ρ:ℝ)(p t:ℤ×ℤ):Prop:=
  rwComplexPoint '' (rwCell δ p) ⊆ Metric.cthickening (6*ρ) (rwPhysicalTube ρ t)

theorem rwSixIncidence_closed {δ ρ:ℝ}{p t:ℤ×ℤ}(h:rwSixIncidence δ ρ p t):
    rwClosedSixIncidence δ ρ p t:=
  h.trans (Metric.thickening_subset_cthickening _ _)

theorem rwTube_closed_fine_plateau {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hI:rwClosedSixIncidence δ δ p t){q:ℝ×ℝ}(hq:q∈rwCell δ p):
    rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ)=1:=by
  obtain ⟨z,hz,hDist⟩:=Metric.mem_thickening_iff.mp
    ((Metric.cthickening_subset_thickening' (show 0<7*δ by positivity)
      (show 6*δ<7*δ by linarith) (rwPhysicalTube δ t))
      (hI (Set.mem_image_of_mem rwComplexPoint hq)))
  obtain ⟨a,ha,hLine⟩:=hz
  have habs:|a.1| ≤1:=abs_le.mpr ⟨ht.1.trans ha.1.1,ha.1.2.le.trans ht.2⟩
  have hX:|q.1-z.re| <7*δ:=by
    rw [dist_eq_norm] at hDist
    exact (Complex.abs_re_le_norm (rwComplexPoint q-z)).trans_lt hDist
  have hY:|q.2-z.im| <7*δ:=by
    rw [dist_eq_norm] at hDist
    exact (Complex.abs_im_le_norm (rwComplexPoint q-z)).trans_lt hDist
  have hq1:|q.1| ≤1:=abs_le.mpr ⟨by linarith [(hP hq).1.1],(hP hq).1.2.le⟩
  obtain ⟨ha₁,ha₂⟩:=rwCell_coordinate_close ha (rwCell_lower_mem hδ t)
  have hA:|a.1*(z.re-q.1)| ≤7*δ:=by
    rw [abs_mul,abs_sub_comm z.re q.1]
    nlinarith only [mul_le_mul_of_nonneg_right habs (abs_nonneg (q.1-z.re)),hX.le]
  have hB:|(a.1-δ*t.1)*q.1| ≤δ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)).trans (by simpa using ha₁.le)
  have he:q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ))=
      (q.2-z.im)+a.1*(z.re-q.1)+(a.1-δ*t.1)*q.1+(a.2-δ*t.2):=by
    rw [hLine]
    ring
  apply rwFineProfile_plateau
  rw [abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).2
  rw [he]
  have H₁:=abs_add_le (q.2-z.im) (a.1*(z.re-q.1))
  have H₂:=abs_add_le ((q.2-z.im)+a.1*(z.re-q.1)) ((a.1-δ*t.1)*q.1)
  have H₃:=abs_add_le ((q.2-z.im)+a.1*(z.re-q.1)+(a.1-δ*t.1)*q.1) (a.2-δ*t.2)
  linarith only [H₁,H₂,H₃,hY,hA,hB,ha₂,hδ]

def rwClosedFineCount (T:Finset (ℤ×ℤ))(δ:ℝ)(p:ℤ×ℤ):ℕ:=
  (T.filter (rwClosedSixIncidence δ δ p)).card

def rwClosedCoarseCount (T:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ)(p:ℤ×ℤ):ℕ:=
  (T.filter (fun t=>rwClosedSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t))).card

def rwClosedFineIncidences (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ):ℝ:=
  ∑p∈P,w p*rwClosedFineCount T δ p

def rwClosedCoarseIncidences (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ):ℝ:=
  ∑p∈P,w p*rwClosedCoarseCount T δ S p

theorem rwClosedFine_row {δ:ℝ}(hδ:0<δ)(T:Finset (ℤ×ℤ)){p:ℤ×ℤ}
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    (rwClosedFineCount T δ p:ℝ)≤rwFineTubeSum T δ q.1 q.2:=by
  unfold rwClosedFineCount rwFineTubeSum
  let U:=T.filter (rwClosedSixIncidence δ δ p)
  have H(t:ℤ×ℤ)(ht:t∈U):
      rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ)=1:=
    rwTube_closed_fine_plateau hδ (hT t (Finset.mem_filter.mp ht).1) hP (Finset.mem_filter.mp ht).2 hq
  calc
    _=∑t∈U,(1:ℝ):=by simp [U]
    _=∑t∈U,rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ):=Finset.sum_congr rfl (fun t ht=>(H t ht).symm)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>rwFineBump.nonneg)

theorem rwClosedCoarse_row {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(T:Finset (ℤ×ℤ)){p:ℤ×ℤ}
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    rwLowTubeSum T δ (S:ℝ) q.1 q.2≤rwBumpMassRatio/(S:ℝ)*rwClosedCoarseCount T δ S p:=by
  unfold rwLowTubeSum rwClosedCoarseCount
  let I:ℤ×ℤ→Prop:=fun t=>rwClosedSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t)
  have hSr:0<(S:ℝ):=by exact_mod_cast hS
  let W:=rwBumpMassRatio/(S:ℝ)
  have hW:0≤W:=div_nonneg rwBumpMassRatio_pos.le hSr.le
  calc
    _≤∑t∈T,if I t then W else 0:=by
      apply Finset.sum_le_sum
      intro t ht
      by_cases hi:I t
      · rw [if_pos hi]
        exact (mul_le_mul_of_nonneg_left rwLowBump.le_one hW).trans_eq (mul_one W)
      · rw [if_neg hi]
        have H:rwLowBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/((S:ℝ)*δ))=0:=by
          by_contra h
          exact hi (rwSixIncidence_closed (rwTube_low_incidence hδ hS (hT t ht) hq h))
        rw [H,mul_zero]
    _=W*(T.filter I).card:=by
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]

theorem rwClosedFine_weighted_pointwise {δ:ℝ}(hδ:0<δ)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hW:∀p∈P,0≤w p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(z:ℝ×ℝ):
    rwPointField P (fun p=>w p*rwClosedFineCount T δ p) δ z≤
      rwFineTubeSum T δ z.1 z.2*rwPointField P w δ z:=by
  by_cases hz:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=hz
    rw [rwPointField_at_cell hδ _ hp hz,rwPointField_at_cell hδ _ hp hz,mul_comm (w p)]
    exact mul_le_mul_of_nonneg_right (rwClosedFine_row hδ T hT (hP p hp) (rwCellInterior_subset δ p hz)) (hW p hp)
  · rw [rwPointField_zero_of_outside hz,rwPointField_zero_of_outside hz,mul_zero]

theorem rwClosedCoarse_weighted_pointwise {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(P T:Finset (ℤ×ℤ))
    (w:ℤ×ℤ→ℝ)(hW:∀p∈P,0≤w p)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(z:ℝ×ℝ):
    rwLowTubeSum T δ (S:ℝ) z.1 z.2*rwPointField P w δ z≤
      (rwBumpMassRatio/(S:ℝ))*rwPointField P (fun p=>w p*rwClosedCoarseCount T δ S p) δ z:=by
  by_cases hz:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=hz
    rw [rwPointField_at_cell hδ _ hp hz,rwPointField_at_cell hδ _ hp hz]
    exact (mul_le_mul_of_nonneg_right (rwClosedCoarse_row hδ hS T hT (rwCellInterior_subset δ p hz)) (hW p hp)).trans_eq (by ring)
  · rw [rwPointField_zero_of_outside hz,rwPointField_zero_of_outside hz,mul_zero,mul_zero]

theorem rwClosedIncidence_integral_comparison {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)
    (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(hW:∀p∈P,0≤w p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1):
    δ^2*rwClosedFineIncidences P T w δ≤
      (∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)+
      (rwBumpMassRatio/(S:ℝ))*(δ^2*rwClosedCoarseIncidences P T w δ S):=by
  have hS':0<(S:ℝ):=by exact_mod_cast hS
  have hF:=rwWeightedFine_integrable hδ P T w hP
  have hL:=rwWeightedLow_integrable hδ hS' P T w hP
  have hH:=rwWeightedHigh_integrable hδ hS' P T w hP
  have hFine:δ^2*rwClosedFineIncidences P T w δ≤
      ∫q,rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q ∂rwGridMeasure:=by
    unfold rwClosedFineIncidences
    rw [←rwPointField_integral hδ P (fun p=>w p*rwClosedFineCount T δ p) hP]
    exact integral_mono (rwPointField_integrable hδ P _ hP) hF
      (rwClosedFine_weighted_pointwise hδ P T w hW hP hT)
  have hLow:(∫q,rwLowTubeSum T δ (S:ℝ) q.1 q.2*rwPointField P w δ q ∂rwGridMeasure)≤
      (rwBumpMassRatio/(S:ℝ))*(δ^2*rwClosedCoarseIncidences P T w δ S):=by
    unfold rwClosedCoarseIncidences
    rw [←rwPointField_integral hδ P (fun p=>w p*rwClosedCoarseCount T δ S p) hP,←integral_const_mul]
    exact integral_mono hL ((rwPointField_integrable hδ P _ hP).const_mul _)
      (rwClosedCoarse_weighted_pointwise hδ hS P T w hW hT)
  have hEq:(∫q,rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q ∂rwGridMeasure)=
      (∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)+
      (∫q,rwLowTubeSum T δ (S:ℝ) q.1 q.2*rwPointField P w δ q ∂rwGridMeasure):=by
    rw [←integral_add hH hL]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    unfold rwHighTubeSum
    ring
  rw [hEq] at hFine
  linarith only [hFine,hLow]

/-- Exact closed-neighborhood weighted high-low inequality, with the
original same fine/coarse multiplicities and no epsilon loss. -/
theorem rw_actual_closed_high_low :
    ∃A B:ℝ,0<A∧0<B∧∀δ>0,∀S:ℕ,0<S→∀P T:Finset (ℤ×ℤ),∀w:ℤ×ℤ→ℝ,
      (∀p∈P,0≤w p)→
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      rwClosedFineIncidences P T w δ≤
        A*Real.sqrt (((S:ℝ)/δ)*T.card*(∑p∈P,w p^2))+
        B/(S:ℝ)*rwClosedCoarseIncidences P T w δ S:=by
  obtain ⟨K,hK,H⟩:=rwHighTubeSum_L2
  refine ⟨Real.sqrt K,rwBumpMassRatio,Real.sqrt_pos.2 hK,rwBumpMassRatio_pos,?_⟩
  intro δ hδ S hS P T w hw hP hT
  have hS1:1≤(S:ℝ):=by exact_mod_cast (show 1≤S from hS)
  have hS0:0<(S:ℝ):=by exact_mod_cast hS
  obtain ⟨hHigh,hHighE⟩:=H T δ hδ (S:ℝ) hS1
  obtain ⟨hPoint,hPointE⟩:=rwPointField_L2 hδ P w hP
  have hInt:=rwWeightedHigh_integrable hδ hS0 P T w hP
  have hC:=rwCauchy_product hHigh hPoint hInt
  rw [hPointE] at hC
  have h1:0≤∑p∈P,w p^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hBound:(∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)≤
      δ^2*(Real.sqrt K*Real.sqrt (((S:ℝ)/δ)*T.card*(∑p∈P,w p^2))):=
    hC.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hHighE) (Real.sqrt_nonneg _)).trans_eq
      (rwHighLow_sqrt_scale hδ hS0.le hK.le (Nat.cast_nonneg _) h1))
  have hInc:=rwClosedIncidence_integral_comparison hδ hS P T w hw hP hT
  have hFinal := hInc.trans (add_le_add hBound le_rfl)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  convert hFinal using 1
  ring

end
end R532
