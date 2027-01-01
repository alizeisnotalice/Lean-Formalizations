module
public import R604.ActualSamplingChoice
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem comparisonGroup_card_sum {α β:Type*}[DecidableEq β](g:α→β)(E:Finset α):
    ∑a∈E.image g,(comparisonGroup g E a).card=E.card:=by
  unfold comparisonGroup
  exact (Finset.card_eq_sum_card_fiberwise (fun z hz=>Finset.mem_image_of_mem g hz)).symm

theorem sampling_card_concavity {α β:Type*}[DecidableEq β] (g:α→β)(E:Finset α)
    {u:ℝ}(hu:0<u)(hu1:u≤1):
    ∑a∈E.image g,((comparisonGroup g E a).card:ℝ≥0∞)^u
      ≤((E.image g).card:ℝ≥0∞)^(1-u)*(E.card:ℝ≥0∞)^u:=by
  have hp:1≤u⁻¹:=(le_inv_comm₀ (by positivity:0<(1:ℝ)) hu).mpr (by simpa using hu1)
  have H:=ENNReal.inner_le_weight_mul_Lp_of_nonneg (E.image g) hp (fun _=>(1:ℝ≥0∞))
    (fun a=>((comparisonGroup g E a).card:ℝ≥0∞)^u)
  have hr:u*u⁻¹=1:=mul_inv_cancel₀ hu.ne'
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,inv_inv,←ENNReal.rpow_mul,hr,ENNReal.rpow_one] at H
  have hSum:∑a∈E.image g,((comparisonGroup g E a).card:ℝ≥0∞)=(E.card:ℝ≥0∞):=by
    exact_mod_cast comparisonGroup_card_sum g E
  rw [hSum] at H
  exact H

/-- Genuine scalar descent recurrence with the original sample loss;
the earlier geometry must construct the comparison partition and
its lower-dimensional actual group estimates. -/
theorem actualSampling_power_descent (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d K α v) (E:Finset α) (g:α→β) (f:AmbientL2 (n+1))
      {u:ℝ}(hu:0<u)(hu1:u≤1) (A L:ℝ≥0∞) (r:ℕ),
      ((E.image g).card:ℝ≥0∞)≤A*((r+1:ℕ):ℝ≥0∞)→
      (∀a∈E.image g,(∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume)≤
        L*((comparisonGroup g E a).card:ℝ≥0∞)^u*ENNReal.ofReal ‖f‖^2)→
      (∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2)≤2*(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹*ENNReal.ofReal ‖f‖^2→
      (∫⁻x,(smoothGroupMaxRat E v f x)^2∂volume)≤
        C*(ENNReal.ofReal F.B)^N*
        (L*A^(1-u)*((r+1:ℕ):ℝ≥0∞)^(1-u)*(E.card:ℝ≥0∞)^u+
          2*(E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹)*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,C,hC,H⟩:=actualComparisonFamily_descent n s d K
  refine ⟨N,C,hC,?_⟩
  intro α β _ v F E g f u hu hu1 A L r hCard hLoc hErr
  apply (H F E g f).trans
  have Hsum:∑a∈E.image g,(∫⁻x,(groupMaximal (comparisonGroup g E a) F.w f x)^2∂volume)≤
        L*A^(1-u)*((r+1:ℕ):ℝ≥0∞)^(1-u)*(E.card:ℝ≥0∞)^u*ENNReal.ofReal ‖f‖^2:=by
    apply (Finset.sum_le_sum hLoc).trans
    rw [←Finset.sum_mul,←Finset.mul_sum]
    apply mul_le_mul' ?_ le_rfl
    apply (mul_le_mul' le_rfl (sampling_card_concavity g E hu hu1)).trans
    have hP:=ENNReal.rpow_le_rpow hCard (by linarith:0≤1-u)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤1-u)] at hP
    exact (mul_le_mul' le_rfl (mul_le_mul' hP le_rfl)).trans_eq (by ac_rfl)
  exact (mul_le_mul' le_rfl (add_le_add Hsum hErr)).trans_eq (by rw [←add_mul,←mul_assoc])

end
end R604
