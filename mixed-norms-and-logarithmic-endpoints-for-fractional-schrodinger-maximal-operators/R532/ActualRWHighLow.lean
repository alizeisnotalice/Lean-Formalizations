module
public import R532.ActualRWHighLowProduct

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

theorem rwCauchy_product {f g:ℝ×ℝ→ℝ}(hf:MemLp f 2 rwGridMeasure)(hg:MemLp g 2 rwGridMeasure)
    (hI:Integrable (fun z=>f z*g z) rwGridMeasure):
    (∫z,f z*g z ∂rwGridMeasure)≤
      Real.sqrt (∫z,f z^2 ∂rwGridMeasure)*Real.sqrt (∫z,g z^2 ∂rwGridMeasure):=by
  have hC:(2:ℝ).HolderConjugate 2:=by rw [Real.holderConjugate_iff];norm_num
  have h₂:ENNReal.ofReal (2:ℝ)=2:=by norm_num
  have H:=integral_mul_norm_le_Lp_mul_Lq (μ:=rwGridMeasure) hC
    (show MemLp f (ENNReal.ofReal (2:ℝ)) rwGridMeasure by rw [h₂];exact hf)
    (show MemLp g (ENNReal.ofReal (2:ℝ)) rwGridMeasure by rw [h₂];exact hg)
  have hN:Integrable (fun z=>‖f z‖*‖g z‖) rwGridMeasure:=by
    apply hI.norm.congr
    exact ae_of_all _ (fun z=>norm_mul (f z) (g z))
  have hB:(∫z,f z*g z ∂rwGridMeasure)≤∫z,‖f z‖*‖g z‖ ∂rwGridMeasure:=
    integral_mono hI hN (fun z=>by rw [←norm_mul,Real.norm_eq_abs];exact le_abs_self _)
  apply hB.trans
  simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,←Real.sqrt_eq_rpow] using H

theorem rwHighLow_sqrt_scale {δ S K N W:ℝ}
    (hδ:0<δ)(hS:0≤S)(hK:0≤K)(hN:0≤N)(hW:0≤W):
    Real.sqrt (K*S*δ*N)*Real.sqrt (δ^2*W)=
      δ^2*(Real.sqrt K*Real.sqrt (S/δ*N*W)):=by
  rw [←Real.sqrt_mul (show 0≤K*S*δ*N by positivity)]
  have he:K*S*δ*N*(δ^2*W)=δ^4*(K*(S/δ*N*W)):=by field_simp [hδ.ne'] <;> ring
  rw [he,Real.sqrt_mul (show 0≤δ^4 by positivity),
    show δ^4=(δ^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_mul hK]

/-- Actual weighted high-low estimate for every finite set of distinct
integer-grid dyadic tubes and distinct half-open point cubes, retaining
the original multiplicities after coarsening. The physical tube on each
cell is the union of ALL corresponding lines. Sixfold enlargement is the
actual Euclidean six-width neighborhood, not a model incidence relation.
There is no epsilon loss in the lower-frequency term. -/
theorem rw_actual_high_low :
    ∃A B:ℝ,0<A∧0<B∧∀δ>0,∀S:ℕ,0<S→∀P T:Finset (ℤ×ℤ),∀w:ℤ×ℤ→ℝ,
      (∀p∈P,0≤w p)→
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      rwFineIncidences P T w δ≤
        A*Real.sqrt (((S:ℝ)/δ)*T.card*(∑p∈P,w p^2))+
        B/(S:ℝ)*rwCoarseIncidences P T w δ S:=by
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
  have hInc:=rwIncidence_integral_comparison hδ hS P T w hw hP hT
  have hFinal := hInc.trans (add_le_add hBound le_rfl)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  convert hFinal using 1
  ring

end
end R532
