module
public import R532.ActualRWStripProduct

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

def rwCornerResidual (δ:ℝ)(p t:ℤ×ℤ):ℝ:=
  δ*p.2-δ*t.1*(δ*p.1)-δ*t.2

def rwFourIncidence (δ:ℝ)(p t:ℤ×ℤ):Prop:=
  rwComplexPoint '' (rwCell δ p) ⊆ Metric.cthickening (4*δ) (rwPhysicalTube δ t)

theorem rwFour_corner_residual {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hI:rwFourIncidence δ p t): |rwCornerResidual δ p t| ≤12*δ:=by
  let q:ℝ×ℝ:=rwCellCorner δ p
  have hq:q∈rwCell δ p:=rwCell_lower_mem hδ p
  obtain ⟨z,hz,hDist⟩:=Metric.mem_thickening_iff.mp
    ((Metric.cthickening_subset_thickening' (show 0<5*δ by positivity)
      (show 4*δ<5*δ by linarith) (rwPhysicalTube δ t))
      (hI (Set.mem_image_of_mem rwComplexPoint hq)))
  obtain ⟨a,ha,hLine⟩:=hz
  have habs:|a.1| ≤1:=abs_le.mpr ⟨ht.1.trans ha.1.1,ha.1.2.le.trans ht.2⟩
  have hX:|q.1-z.re| <5*δ:=by
    rw [dist_eq_norm] at hDist
    exact (Complex.abs_re_le_norm (rwComplexPoint q-z)).trans_lt hDist
  have hY:|q.2-z.im| <5*δ:=by
    rw [dist_eq_norm] at hDist
    exact (Complex.abs_im_le_norm (rwComplexPoint q-z)).trans_lt hDist
  have hq1:|q.1| ≤1:=abs_le.mpr ⟨by linarith [(hP hq).1.1],(hP hq).1.2.le⟩
  obtain ⟨ha₁,ha₂⟩:=rwCell_coordinate_close ha (rwCell_lower_mem hδ t)
  have hA:|a.1*(z.re-q.1)| ≤5*δ:=by
    rw [abs_mul,abs_sub_comm z.re q.1]
    nlinarith only [mul_le_mul_of_nonneg_right habs (abs_nonneg (q.1-z.re)),hX.le]
  have hB:|(a.1-δ*t.1)*q.1| ≤δ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)).trans (by simpa using ha₁.le)
  have he:rwCornerResidual δ p t=
      (q.2-z.im)+a.1*(z.re-q.1)+(a.1-δ*t.1)*q.1+(a.2-δ*t.2):=by
    rw [hLine]
    dsimp[q,rwCornerResidual,rwCellCorner]
    ring
  rw [he]
  have H₁:=abs_add_le (q.2-z.im) (a.1*(z.re-q.1))
  have H₂:=abs_add_le ((q.2-z.im)+a.1*(z.re-q.1)) ((a.1-δ*t.1)*q.1)
  have H₃:=abs_add_le ((q.2-z.im)+a.1*(z.re-q.1)+(a.1-δ*t.1)*q.1) (a.2-δ*t.2)
  linarith only [H₁,H₂,H₃,hY,hA,hB,ha₂,hδ]

theorem rwCornerResidual_close {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (ht:|δ*t.1| ≤1){q:ℝ×ℝ}(hq:q∈rwCell δ p):
    |(q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))-rwCornerResidual δ p t| ≤2*δ:=by
  obtain ⟨hx,hy⟩:=rwCell_coordinate_close hq (rwCell_lower_mem hδ p)
  have H:|δ*t.1*(q.1-δ*p.1)| ≤δ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right ht hδ.le])
  rw [show (q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))-rwCornerResidual δ p t =
    (q.2-δ*p.2)-(δ*t.1*(q.1-δ*p.1)) by unfold rwCornerResidual;ring]
  have Ht := abs_add_le (q.2-δ*p.2) (-(δ*t.1*(q.1-δ*p.1)))
  rw [←sub_eq_add_neg,abs_neg] at Ht
  exact Ht.trans (by linarith only [hy,H])

theorem rwResidual_fine_plateau {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (ht:|δ*t.1| ≤1)(hI:|rwCornerResidual δ p t| ≤15*δ)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ)=1:=by
  apply rwFineProfile_plateau
  rw [abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).2
  have H:=rwCornerResidual_close hδ ht hq
  have hs:=abs_sub_abs_le_abs_sub (q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ))) (rwCornerResidual δ p t)
  linarith only [hs,H,hI]

theorem rwResidual_low_bound {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S){p t:ℤ×ℤ}
    (ht:|δ*t.1| ≤1){q:ℝ×ℝ}(hq:q∈rwCell δ p)
    (hI:rwLowBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/((S:ℝ)*δ))≠0):
    |rwCornerResidual δ p t| ≤((S:ℝ)+2)*δ:=by
  have hs:0<((S:ℝ)*δ):=mul_pos (by exact_mod_cast hS) hδ
  have H:|((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/((S:ℝ)*δ))| <1:=
    lt_of_not_ge (fun h=>hI (rwLowBump_support h))
  rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul] at H
  have hE:=rwCornerResidual_close hδ ht hq
  have ht':=abs_sub_abs_le_abs_sub (rwCornerResidual δ p t) (q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))
  rw [abs_sub_comm (rwCornerResidual δ p t)] at ht'
  linarith only [H,hE,ht']

def rwResidualFineCount (T:Finset (ℤ×ℤ))(δ:ℝ)(p:ℤ×ℤ):ℕ:=
  (T.filter ((fun t=>|rwCornerResidual δ p t| ≤15*δ))).card

def rwResidualCoarseCount (T:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ)(p:ℤ×ℤ):ℕ:=
  (T.filter (fun t=>|rwCornerResidual δ p t| ≤((S:ℝ)+2)*δ)).card

def rwResidualFineIncidences (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ):ℝ:=
  ∑p∈P,w p*rwResidualFineCount T δ p

def rwResidualCoarseIncidences (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ):ℝ:=
  ∑p∈P,w p*rwResidualCoarseCount T δ S p

theorem rwResidualFine_row {δ:ℝ}(hδ:0<δ)(T:Finset (ℤ×ℤ)){p:ℤ×ℤ}
    (hT:∀t∈T,|δ*t.1| ≤1)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ))
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    (rwResidualFineCount T δ p:ℝ)≤rwFineTubeSum T δ q.1 q.2:=by
  unfold rwResidualFineCount rwFineTubeSum
  let U:=T.filter ((fun t=>|rwCornerResidual δ p t| ≤15*δ))
  have H(t:ℤ×ℤ)(ht:t∈U):
      rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ)=1:=
    rwResidual_fine_plateau hδ (hT t (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2 hq
  calc
    _=∑t∈U,(1:ℝ):=by simp [U]
    _=∑t∈U,rwFineBump ((q.2-δ*((t.1:ℝ)*q.1+(t.2:ℝ)))/δ):=Finset.sum_congr rfl (fun t ht=>(H t ht).symm)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>rwFineBump.nonneg)

theorem rwResidualCoarse_row {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(T:Finset (ℤ×ℤ)){p:ℤ×ℤ}
    (hT:∀t∈T,|δ*t.1| ≤1)
    {q:ℝ×ℝ}(hq:q∈rwCell δ p):
    rwLowTubeSum T δ (S:ℝ) q.1 q.2≤rwBumpMassRatio/(S:ℝ)*rwResidualCoarseCount T δ S p:=by
  unfold rwLowTubeSum rwResidualCoarseCount
  let I:ℤ×ℤ→Prop:=fun t=>|rwCornerResidual δ p t| ≤((S:ℝ)+2)*δ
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
          exact hi (rwResidual_low_bound hδ hS (hT t ht) hq h)
        rw [H,mul_zero]
    _=W*(T.filter I).card:=by
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]

theorem rwResidualFine_weighted_pointwise {δ:ℝ}(hδ:0<δ)(P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hW:∀p∈P,0≤w p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ))
    (hT:∀t∈T,|δ*t.1| ≤1)(z:ℝ×ℝ):
    rwPointField P (fun p=>w p*rwResidualFineCount T δ p) δ z≤
      rwFineTubeSum T δ z.1 z.2*rwPointField P w δ z:=by
  by_cases hz:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=hz
    rw [rwPointField_at_cell hδ _ hp hz,rwPointField_at_cell hδ _ hp hz,mul_comm (w p)]
    exact mul_le_mul_of_nonneg_right (rwResidualFine_row hδ T hT (hP p hp) (rwCellInterior_subset δ p hz)) (hW p hp)
  · rw [rwPointField_zero_of_outside hz,rwPointField_zero_of_outside hz,mul_zero]

theorem rwResidualCoarse_weighted_pointwise {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)(P T:Finset (ℤ×ℤ))
    (w:ℤ×ℤ→ℝ)(hW:∀p∈P,0≤w p)
    (hT:∀t∈T,|δ*t.1| ≤1)(z:ℝ×ℝ):
    rwLowTubeSum T δ (S:ℝ) z.1 z.2*rwPointField P w δ z≤
      (rwBumpMassRatio/(S:ℝ))*rwPointField P (fun p=>w p*rwResidualCoarseCount T δ S p) δ z:=by
  by_cases hz:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=hz
    rw [rwPointField_at_cell hδ _ hp hz,rwPointField_at_cell hδ _ hp hz]
    exact (mul_le_mul_of_nonneg_right (rwResidualCoarse_row hδ hS T hT (rwCellInterior_subset δ p hz)) (hW p hp)).trans_eq (by ring)
  · rw [rwPointField_zero_of_outside hz,rwPointField_zero_of_outside hz,mul_zero,mul_zero]

theorem rwResidualIncidence_integral_comparison {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)
    (P T:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(hW:∀p∈P,0≤w p)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ))
    (hT:∀t∈T,|δ*t.1| ≤1):
    δ^2*rwResidualFineIncidences P T w δ≤
      (∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)+
      (rwBumpMassRatio/(S:ℝ))*(δ^2*rwResidualCoarseIncidences P T w δ S):=by
  have hS':0<(S:ℝ):=by exact_mod_cast hS
  have hF:=rwWeightedFine_integrable_strip hδ P T w hP
  have hL:=rwWeightedLow_integrable_strip hδ hS' P T w hP
  have hH:=rwWeightedHigh_integrable_strip hδ hS' P T w hP
  have hFine:δ^2*rwResidualFineIncidences P T w δ≤
      ∫q,rwFineTubeSum T δ q.1 q.2*rwPointField P w δ q ∂rwGridMeasure:=by
    unfold rwResidualFineIncidences
    rw [←rwPointField_integral_strip hδ P (fun p=>w p*rwResidualFineCount T δ p) hP]
    exact integral_mono (rwPointField_integrable_strip hδ P _ hP) hF
      (rwResidualFine_weighted_pointwise hδ P T w hW hP hT)
  have hLow:(∫q,rwLowTubeSum T δ (S:ℝ) q.1 q.2*rwPointField P w δ q ∂rwGridMeasure)≤
      (rwBumpMassRatio/(S:ℝ))*(δ^2*rwResidualCoarseIncidences P T w δ S):=by
    unfold rwResidualCoarseIncidences
    rw [←rwPointField_integral_strip hδ P (fun p=>w p*rwResidualCoarseCount T δ S p) hP,←integral_const_mul]
    exact integral_mono hL ((rwPointField_integrable_strip hδ P _ hP).const_mul _)
      (rwResidualCoarse_weighted_pointwise hδ hS P T w hW hT)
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
theorem rw_actual_residual_high_low :
    ∃A B:ℝ,0<A∧0<B∧∀δ>0,∀S:ℕ,0<S→∀P T:Finset (ℤ×ℤ),∀w:ℤ×ℤ→ℝ,
      (∀p∈P,0≤w p)→
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ))→
      (∀t∈T,|δ*t.1| ≤1)→
      rwResidualFineIncidences P T w δ≤
        A*Real.sqrt (((S:ℝ)/δ)*T.card*(∑p∈P,w p^2))+
        B/(S:ℝ)*rwResidualCoarseIncidences P T w δ S:=by
  obtain ⟨K,hK,H⟩:=rwHighTubeSum_L2
  refine ⟨Real.sqrt K,rwBumpMassRatio,Real.sqrt_pos.2 hK,rwBumpMassRatio_pos,?_⟩
  intro δ hδ S hS P T w hw hP hT
  have hS1:1≤(S:ℝ):=by exact_mod_cast (show 1≤S from hS)
  have hS0:0<(S:ℝ):=by exact_mod_cast hS
  obtain ⟨hHigh,hHighE⟩:=H T δ hδ (S:ℝ) hS1
  obtain ⟨hPoint,hPointE⟩:=rwPointField_L2_strip hδ P w hP
  have hInt:=rwWeightedHigh_integrable_strip hδ hS0 P T w hP
  have hC:=rwCauchy_product hHigh hPoint hInt
  rw [hPointE] at hC
  have h1:0≤∑p∈P,w p^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hBound:(∫q,rwHighTubeSum T δ (S:ℝ) q*rwPointField P w δ q ∂rwGridMeasure)≤
      δ^2*(Real.sqrt K*Real.sqrt (((S:ℝ)/δ)*T.card*(∑p∈P,w p^2))):=
    hC.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hHighE) (Real.sqrt_nonneg _)).trans_eq
      (rwHighLow_sqrt_scale hδ hS0.le hK.le (Nat.cast_nonneg _) h1))
  have hInc:=rwResidualIncidence_integral_comparison hδ hS P T w hw hP hT
  have hFinal := hInc.trans (add_le_add hBound le_rfl)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  convert hFinal using 1
  ring

end
end R532
