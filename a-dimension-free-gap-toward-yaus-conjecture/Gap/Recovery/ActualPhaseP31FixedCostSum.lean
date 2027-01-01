module
public import Gap.Recovery.ActualPhaseP31FixedProjectionRow
public import Gap.Recovery.ActualPhaseP31SelectedTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(X:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
  (B:∀i∈I,Transport.Range (X i) c C T)
  {f:ℝ→ℝ}(J:∀i(hi:i∈I),ActualP31CommonJet (B i hi) f)

theorem P31_mass_le_fisher (Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s):
    (Q.law univ).toReal≤∑z∈Q.indices,Q.c z*∫x,componentFisherBase (Q.component z) x∂weighted ρ:=by
  rw [common_law_univ_eq_mass Q hs,ENNReal.toReal_ofReal (integral_nonneg (Q.weight_bounded hs.le).1)]
  have hR:=common_relative_strain Q hs
  refine le_trans ?_ (common_fisher_base_budget Q hs).2
  rw [show (∫x,commonFisherBase Q x∂weighted ρ)=(∫x,Q.weight x∂weighted ρ)+(∫x,commonRelativeStrain Q x∂weighted ρ) from
    integral_add (commonWeight_integrable Q hs.le) hR.1]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae hR.2.1)

def P31FixedCoeff (M δ s c C:ℝ):Fin 7→ℝ:=
  ![4*M*s⁻¹,4*M*s⁻¹*commonBandLength c C,4*M*massConstant C*residence c C*commonBandLength c C,
    2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2,8*M*commonBandLength c C+M^2,
    M*δ⁻¹*s⁻¹,4*δ⁻¹*M^2]

theorem P31FixedCoeff_nonneg {M δ s c C:ℝ}(hM:0≤M)(hδ:0<δ)(hs:0<s)(hc:0<c)(hcc:c≤C)(k:Fin 7):
    0≤P31FixedCoeff M δ s c C k:=by
  have hH:=commonBandLength_nonneg hc hcc
  have hR:=residence_nonneg hc hcc
  have hC:0≤massConstant C:=by unfold massConstant;have hC:=hc.trans_le hcc;positivity
  fin_cases k
  · change 0≤4*M*s⁻¹; positivity
  · change 0≤4*M*s⁻¹*commonBandLength c C; positivity
  · change 0≤4*M*massConstant C*residence c C*commonBandLength c C; positivity
  · change 0≤2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2; positivity
  · change 0≤8*M*commonBandLength c C+M^2; positivity
  · change 0≤M*δ⁻¹*s⁻¹; positivity
  · change 0≤4*δ⁻¹*M^2; positivity

def P31FixedRowCost {h:ℝ}
    (Z:∀i(hi:i∈I),CommonOrderSquareTensorData (T:=T) (h:=h) (X i) f)
    (W₀:ℕ→Amb n→ℝ)(dG:ℕ→Amb n→Amb n)(i:{i//i∈I}):Fin 7→ℝ≥0∞:=
  let W:=J i.val i.property
  let U:=∫t,actualP31CommonGraph W h t∂logTime T
  ![ENNReal.ofReal (‖(Z i.val i.property).total‖^2),
    ∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n∂logTime T,
    ENNReal.ofReal ((X i.val).law univ).toReal,
    ENNReal.ofReal (s*(∫x,‖dG i.val x‖^2∂round n)+(∫x,weakStressEnergyDensity A (dG i.val) x∂weighted ρ)),
    actualP31CommonFisher X W,
    mixedTime T h (RoundNormal.angularI n hn ρ A) (W₀ i.val) (W₀ i.val) (commonScaleFactor (X i.val) (f^2)),
    ∫⁻x,ENNReal.ofReal (W₀ i.val x*⟪A x (roundH2Gradient U x),roundH2Gradient U x⟫_ℝ)∂weighted ρ]

set_option maxHeartbeats 2600000 in
theorem actual_P31_fixed_cost_sum
    (hc:0<c)(hcc:c≤C)(hs:0<s)(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){h:ℝ}(hh:h∈Ioc 0 1)
    (Z:∀i(hi:i∈I),CommonOrderSquareTensorData (T:=T) (h:=h) (X i) f)
    (W₀:ℕ→Amb n→ℝ)(dG:ℕ→Amb n→Amb n)
    (hUpper:∀i∈I,∀ᵐx∂round n,(X i).weight x≤2)
    {K₀ K₁ K₂ K₃ K₄ K₅ K₆:ℝ}
    (hTensor:(∑i∈I.attach,m i.val*ENNReal.ofReal (Z i.val i.property).cost)≤ENNReal.ofReal K₀)
    (hDef:(∑i∈I.attach,m i.val*ENNReal.ofReal
      (∑z∈(X i.val).indices,(X i.val).c z*((X i.val).component z).M^2*
      ∫x,chargeDefectDensity ρ (weightedH2Value p ((X i.val).component z).q) A x∂round n))≤ENNReal.ofReal K₁)
    (hBase:(∑i∈I.attach,m i.val*ENNReal.ofReal
      (∑z∈(X i.val).indices,(X i.val).c z*∫x,componentFisherBase ((X i.val).component z) x∂weighted ρ))≤ENNReal.ofReal K₂)
    (hEnergy:(∑i∈I.attach,m i.val*ENNReal.ofReal
       (s*(∫x,‖dG i.val x‖^2∂round n)+(∫x,weakStressEnergyDensity A (dG i.val) x∂weighted ρ)))≤ENNReal.ofReal K₃)
    (hFisher:(∑i∈I.attach,m i.val*actualP31CommonFisher X (J i.val i.property))≤ENNReal.ofReal K₄)
    (hAngle:(∑i∈I,m i*mixedTime T h (RoundNormal.angularI n hn ρ A) (W₀ i) (W₀ i)
       (commonScaleFactor (X i) (f^2)))≤ENNReal.ofReal K₅)
    (hTrace:(∑i∈I.attach,m i.val*(∫⁻x,ENNReal.ofReal (W₀ i.val x*⟪A x
        (roundH2Gradient (∫t,actualP31CommonGraph (J i.val i.property) h t∂logTime T) x),
        roundH2Gradient (∫t,actualP31CommonGraph (J i.val i.property) h t∂logTime T) x⟫_ℝ)∂weighted ρ))≤ENNReal.ofReal K₆):
    ∀k:Fin 7,(∑i∈I.attach,m i.val*P31FixedRowCost I X B J Z W₀ dG i k)≤
       (![ENNReal.ofReal K₀,2*ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal K₁,
        ENNReal.ofReal K₂,ENNReal.ofReal K₃,ENNReal.ofReal K₄,ENNReal.ofReal K₅,ENNReal.ofReal K₆]:Fin 7→ℝ≥0∞) k:=by
  intro k
  have hH:=commonBandLength_nonneg hc hcc
  fin_cases k <;> simp only [P31FixedRowCost,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · refine le_trans (Finset.sum_le_sum fun i _=>mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) hTensor
    exact le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)
  · let a:ℝ≥0∞:=2*ENNReal.ofReal (commonBandLength c C)
    let D(i:{i//i∈I}):=ENNReal.ofReal (∑z∈(X i.val).indices,(X i.val).c z*((X i.val).component z).M^2*
       ∫x,chargeDefectDensity ρ (weightedH2Value p ((X i.val).component z).q) A x∂round n)
    refine (Finset.sum_le_sum (g:=fun i:{i//i∈I}=>a*(m i.val*D i)) (fun i _=>?_)).trans ?_
    · have hD:=actual_P31_common_jet_defect_time (B i.val i.property) hF (hUpper i.val i.property) (J i.val i.property)
      rw [ENNReal.ofReal_mul (by positivity :0≤commonBandLength c C*2),ENNReal.ofReal_mul hH,ENNReal.ofReal_ofNat] at hD
      rw [←mul_left_comm]
      exact mul_le_mul' le_rfl (hD.trans_eq (by unfold a;rw [mul_comm 2]))
    · rw [←Finset.mul_sum]
      exact mul_le_mul' le_rfl hDef
  · exact (Finset.sum_le_sum fun i _=>mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (P31_mass_le_fisher (X i.val) hs))).trans hBase
  · exact hEnergy
  · exact hFisher
  · change (∑i∈I.attach,m i.val*mixedTime T h (RoundNormal.angularI n hn ρ A) (W₀ i.val) (W₀ i.val) (commonScaleFactor (X i.val) (f^2)))≤ENNReal.ofReal K₅
    rw [Finset.sum_attach I (fun i=>m i*mixedTime T h (RoundNormal.angularI n hn ρ A) (W₀ i) (W₀ i) (commonScaleFactor (X i) (f^2)))]
    exact hAngle
  · exact hTrace

theorem P31_fixed_coeff_normalize {M δ s c C K₀ K₁ K₂ K₃ K₄ K₅ K₆:ℝ}
    (hs:0<s)(hδ:0<δ)(hM:0≤M)(hc:0<c)(hcc:c≤C)
    (h₀:0≤K₀)(h₁:0≤K₁)(h₂:0≤K₂)(h₃:0≤K₃)(h₄:0≤K₄)(h₅:0≤K₅)(h₆:0≤K₆):
    let H:=commonBandLength c C
    (∑k:Fin 7,ENNReal.ofReal (P31FixedCoeff M δ s c C k)*
      (![ENNReal.ofReal (s*K₀),2*ENNReal.ofReal H*ENNReal.ofReal (s*K₁),ENNReal.ofReal K₂,ENNReal.ofReal K₃,
        ENNReal.ofReal K₄,ENNReal.ofReal (s*K₅),ENNReal.ofReal K₆]:Fin 7→ℝ≥0∞) k)=
      ENNReal.ofReal (4*M*K₀+8*M*H^2*K₁+4*M*massConstant C*residence c C*H*K₂+
        (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*K₃+
        (8*M*H+M^2)*K₄+M*δ⁻¹*K₅+4*δ⁻¹*M^2*K₆):=by
  intro H
  have hH:=commonBandLength_nonneg hc hcc
  have hR:=residence_nonneg hc hcc
  have hC:0≤massConstant C:=by unfold massConstant;have hC:=hc.trans_le hcc;positivity
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one,P31FixedCoeff,Matrix.cons_val_zero,Matrix.cons_val_succ]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
  repeat' rw [←ENNReal.ofReal_mul (by positivity)]
  repeat' rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hs.ne',hδ.ne']
  <;> ring
end YauGap.Recovery
