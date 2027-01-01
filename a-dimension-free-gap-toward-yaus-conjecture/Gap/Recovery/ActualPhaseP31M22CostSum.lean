module
public import Gap.Recovery.ActualPhaseP31M22Family
public import Gap.Recovery.ActualPhaseP31RealCostReadout
public import Gap.Recovery.ActualPhaseP31FisherFamily

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  (I:Finset ℕ)(m:ℕ→ℝ≥0∞)
  (X:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
  (B:∀i∈I,Transport.Range (X i) c C T)
  {f:ℝ→ℝ}(J:∀i(hi:i∈I),ActualP31CommonJet (B i hi) f)

theorem recoveryBracket_attach_eq (F:∀i∈I,ℝ→ℝ≥0∞):
    recoveryBracket I m T (fun i t=>if hi:i∈I then F i hi t else 0)=
      ∑i∈I.attach,m i.val*(∫⁻t,F i.val i.property t∂logTime T):=by
  classical
  unfold recoveryBracket
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [dif_pos i.property]

set_option maxHeartbeats 2300000 in
theorem actual_P31_M22_cost_sum_bounds
    (hc:0<c)(hcc:c≤C)(hs:0<s)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0)
    {h:ℝ}(hh:h∈Ioc 0 1)
    (Z:∀i(hi:i∈I),CommonOrderSquareTensorData (T:=T) (h:=h) (X i) f)
    (W₀:ℕ→Amb n→ℝ)(hW₀:∀i∈I,Charge (W₀ i))(hW:∀i∈I,W₀ i=ᵐ[weighted ρ](X i).weight)
    (dG:ℕ→ℝ→Amb n→Amb n)
    (hUpper:∀i∈I,∀ᵐx∂round n,(X i).weight x≤2)
    {K₀ K₁ K₂ K₃ K₄ K₅ K₆:ℝ}
    (hTensor:(∑i∈I.attach,m i.val*ENNReal.ofReal (Z i.val i.property).cost)≤ENNReal.ofReal K₀)
    (hDef:(∑i∈I.attach,m i.val*ENNReal.ofReal
      (∑z∈(X i.val).indices,(X i.val).c z*((X i.val).component z).M^2*
      ∫x,chargeDefectDensity ρ (weightedH2Value p ((X i.val).component z).q) A x∂round n))≤ENNReal.ofReal K₁)
    (hBase:(∑i∈I.attach,m i.val*ENNReal.ofReal
      (∑z∈(X i.val).indices,(X i.val).c z*∫x,componentFisherBase ((X i.val).component z) x∂weighted ρ))≤ENNReal.ofReal K₂)
    (hEnergy:recoveryBracket I m T (fun i t=>ENNReal.ofReal
       ((∫x,s*‖dG i t x‖^2∂round n)+(∫x,weakStressEnergyDensity A (dG i t) x∂weighted ρ)))≤ENNReal.ofReal K₃)
    (hFisher:(∑i∈I.attach,m i.val*actualP31CommonFisher X (J i.val i.property))≤ENNReal.ofReal K₄)
    (hAngle:(∑i∈I,m i*mixedTime T h (RoundNormal.angularI n hn ρ A) (W₀ i) (W₀ i) (commonScaleFactor (X i) (f^2)))≤ENNReal.ofReal K₅)
    (hTrace:recoveryBracket I m T (fun i t=>if hi:i∈I then ∫⁻x,ENNReal.ofReal (W₀ i x*⟪A x
        (roundH2Gradient (actualP31CommonGraph (J i hi) h t) x),
        roundH2Gradient (actualP31CommonGraph (J i hi) h t) x⟫_ℝ)∂weighted ρ else 0)≤ENNReal.ofReal K₆):
    ∀k:Fin 7,recoveryBracket I m T (fun i t=>ENNReal.ofReal
        (actualP31M22RowCosts I X B J hh.1 Z W₀ dG k i t))≤
      (![ENNReal.ofReal K₀,2*ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal K₁,
        ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal K₂,ENNReal.ofReal K₃,
        ENNReal.ofReal K₄,ENNReal.ofReal K₅,ENNReal.ofReal K₆]:Fin 7→ℝ≥0∞) k :=by
  intro k
  let Q:=actualP31M22RowCosts I X B J hh.1 Z W₀ dG
  have hEq (k:Fin 7)(F:∀i(hi:i∈I),ℝ→ℝ≥0∞)
      (hF:∀i (hi:i∈I),∀ᵐt∂logTime T,ENNReal.ofReal (Q k i t)=F i hi t):
      recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q k i t))=
      ∑i∈I.attach,m i.val*(∫⁻t,F i.val i.property t∂logTime T):=by
    rw [←recoveryBracket_attach_eq I m F]
    unfold recoveryBracket
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hF i hi] with t ht
    rwa [dif_pos hi]
  fin_cases k
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 0 i t))≤ENNReal.ofReal K₀
    rw [hEq 0 (fun i hi t=>ENNReal.ofReal (‖(Z i hi).tensor t‖^2))
      (fun i hi=>ae_of_all _ fun t=>by simp [Q,actualP31M22RowCosts,hi])]
    refine (Finset.sum_le_sum (fun i _=>mul_le_mul' le_rfl ?_)).trans hTensor
    rw [←ofReal_integral_eq_lintegral_ofReal (Z i.val i.property).integrable (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 1 i t))≤2*ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal K₁
    rw [hEq 1 (fun i hi t=>∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ ((J i hi).val t) A x)∂round n)
      (fun i hi=>by filter_upwards [ae_time T] with t ht
                    simp only [Q,actualP31M22RowCosts,dif_pos hi]
                    exact actual_P31_defect_ofReal (J i hi) ht)]
    let a:ℝ≥0∞:=2*ENNReal.ofReal (commonBandLength c C)
    let D (i:{i//i∈I}):=ENNReal.ofReal (∑z∈(X i.val).indices,(X i.val).c z*((X i.val).component z).M^2*
      ∫x,chargeDefectDensity ρ (weightedH2Value p ((X i.val).component z).q) A x∂round n)
    refine (Finset.sum_le_sum (g:=fun i:{i//i∈I}=>a*(m i.val*D i)) (fun i _=>?_)).trans ?_
    · have hD:=actual_P31_common_jet_defect_time (B i.val i.property) hF (hUpper i.val i.property) (J i.val i.property)
      have hL:=commonBandLength_nonneg hc hcc
      rw [ENNReal.ofReal_mul (by positivity :0≤commonBandLength c C*2), ENNReal.ofReal_mul hL] at hD
      rw [ENNReal.ofReal_ofNat] at hD
      rw [←mul_left_comm]
      exact mul_le_mul' le_rfl (hD.trans_eq (by unfold a;rw [mul_comm 2]))
    · rw [←Finset.mul_sum]
      exact mul_le_mul' le_rfl hDef
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 2 i t))≤ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal K₂
    rw [hEq 2 (fun i hi t=>∫⁻x,ENNReal.ofReal ((J i hi).val t x)∂weighted ρ)
      (fun i hi=>by filter_upwards [ae_time T] with t ht
                    simp only [Q,actualP31M22RowCosts,dif_pos hi]
                    exact actual_P31_mass_ofReal (J i hi) t ht)]
    let a:=ENNReal.ofReal (commonBandLength c C)
    let D(i:{i//i∈I}):=ENNReal.ofReal (∑z∈(X i.val).indices,(X i.val).c z*∫x,componentFisherBase ((X i.val).component z) x∂weighted ρ)
    refine (Finset.sum_le_sum (g:=fun i:{i//i∈I}=>a*(m i.val*D i)) (fun i _=>?_)).trans ?_
    · rw [←mul_left_comm]
      exact mul_le_mul' le_rfl (actual_P31_common_mass_budget (B i.val i.property) hF (J i.val i.property))
    · rw [←Finset.mul_sum];exact mul_le_mul' le_rfl hBase
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 3 i t))≤ENNReal.ofReal K₃
    refine le_trans ?_ hEnergy
    apply recoveryBracket_mono_ae I m T
    intro i hi
    exact ae_of_all _ fun t=>by simp [Q,actualP31M22RowCosts,hi]
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 4 i t))≤ENNReal.ofReal K₄
    rw [hEq 4 (fun i hi t=>∫⁻x,ENNReal.ofReal (⟪A x ((J i hi).grad t x),(J i hi).grad t x⟫_ℝ/(J i hi).val t x)∂weighted ρ)
      (fun i hi=>by filter_upwards [ae_time T] with t ht
                    simp only [Q,actualP31M22RowCosts,dif_pos hi]
                    exact actual_P31_fisher_ofReal (J i hi) hf hfC hF hSupp ht)]
    exact hFisher
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 5 i t))≤ENNReal.ofReal K₅
    refine le_trans ?_ hAngle
    unfold recoveryBracket
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul' le_rfl (le_of_eq (lintegral_congr_ae (ae_of_all _ fun t=>by simp [Q,actualP31M22RowCosts,hi,mixedTime])))
  · change recoveryBracket I m T (fun i t=>ENNReal.ofReal (Q 6 i t))≤ENNReal.ofReal K₆
    refine le_trans ?_ hTrace
    apply recoveryBracket_mono_ae I m T
    intro i hi
    filter_upwards [ae_time T] with t ht
    rw [dif_pos hi]
    simp only [Q,actualP31M22RowCosts,dif_pos hi,dif_pos ht]
    rw [actualP31CommonGraph_at (J i hi) hh.1 ht]
    exact le_of_eq (actual_P31_weighted_trace_ofReal (W₀ i) (hW₀ i hi) (hW i hi)
      (Lp.memLp (roundH2Gradient (actualP31CommonPrimitive (J i hi) h t hh.1 ht))))
end YauGap.Recovery
