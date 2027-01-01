module
public import Gap.Recovery.ActualPhaseP31CostFields
public import Gap.Recovery.ActualPhaseP31ProjectionReadout
public import Gap.Recovery.ActualPhaseP31LinearBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  (I:Finset ℕ)(m:ℕ→ℝ≥0∞)
  (X:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
  (B:∀i∈I,Transport.Range (X i) c C T)
  {f:ℝ→ℝ}(J:∀i(hi:i∈I),ActualP31CommonJet (B i hi) f)

def actualP31M22CostCoeff (M δ s C:ℝ) : Fin 7→ℝ :=
  ![4*M*s⁻¹,4*M*s⁻¹,4*M*massConstant C,
    2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2,8*M+M^2,M*δ⁻¹*s⁻¹,4*δ⁻¹*M^2]

def actualP31M22RowCosts {h:ℝ}(hh:0<h)
    (Z:∀i(hi:i∈I),CommonOrderSquareTensorData (T:=T) (h:=h) (X i) f)
    (W₀:ℕ→Amb n→ℝ)(dG:ℕ→ℝ→Amb n→Amb n)
    (k:Fin 7)(i:ℕ)(t:ℝ):ℝ:=
  if hi:i∈I then
    (![‖(Z i hi).tensor t‖^2,
      ∫x,chargeDefectDensity ρ ((J i hi).val t) A x∂round n,
      ∫x,(J i hi).val t x∂weighted ρ,
      (∫x,s*‖dG i t x‖^2∂round n)+(∫x,weakStressEnergyDensity A (dG i t) x∂weighted ρ),
      ∫x,⟪A x ((J i hi).grad t x),(J i hi).grad t x⟫_ℝ/(J i hi).val t x∂weighted ρ,
      RoundNormal.angularI n hn ρ A (h*t) (W₀ i∘radial n) ((W₀ i*commonScaleFactor (X i) (f^2) t)∘radial n),
      if ht:t∈Ioc 0 T then
        ∫x,(X i).weight x*⟪A x (roundH2Gradient (actualP31CommonPrimitive (J i hi) h t hh ht) x),
          roundH2Gradient (actualP31CommonPrimitive (J i hi) h t hh ht) x⟫_ℝ∂weighted ρ else 0] : Fin 7→ℝ) k
  else 0

set_option maxHeartbeats 2500000 in
theorem actual_P31_M22_family_bound
    (hc:0<c)(hcc:c≤C)(hs:0<s)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:∀i(hi:i∈I),CommonOrderSquareTensorData (T:=T) (h:=h) (X i) f)
    (W₀:ℕ→Amb n→ℝ)(hW₀:∀i∈I,Charge (W₀ i))(hW:∀i∈I,W₀ i=ᵐ[weighted ρ](X i).weight)
    {δ M B₀:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)(hC:M≥massConstant C)
    (hUpper:∀i∈I,∀ᵐx∂round n,(X i).weight x≤2)
    (G₀:ℕ→ℝ→Lp ℝ 2 (weighted ρ))(G:ℕ→ℝ→Amb n→ℝ)(dG:ℕ→ℝ→Amb n→Amb n)
    (hdG:∀i∈I,Measurable (Function.uncurry (dG i)))
    (hG₀:∀i∈I,∀t∈Ioc 0 T,G₀ i t=ᵐ[weighted ρ]G i t)
    (hG:∀i∈I,∀t∈Ioc 0 T,VolumeHOne (G i t) (dG i t))
    (hGB:∀i∈I,∀t∈Ioc 0 T,∀ᵐx∂round n,|G i t x|≤B₀)
    (hGS:∀i∈I,∀t∈Ioc 0 T,∀ᵐx∂round n,(G i t x=0∧dG i t x=0)∨1≤M*(X i).weight x)
    (hGW:∀i∈I,∀t∈Ioc 0 T,∀ᵐx∂round n,(G i t x)^2≤M*(X i).weight x):
    let F i t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (G₀ i t)
    recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal
      (directionCost hn (h*t) ρ A (W₀ i*commonScaleFactor (X i) (f^2) t) x (roundH2Gradient (F i t) x))∂round n)≤
      ∑k:Fin 7,ENNReal.ofReal (actualP31M22CostCoeff M δ s C k)*
        recoveryBracket I m T (fun i t=>ENNReal.ofReal (actualP31M22RowCosts I X B J hh.1 Z W₀ dG k i t)) :=by
  intro F
  let Q:=actualP31M22RowCosts I X B J hh.1 Z W₀ dG
  let a:=actualP31M22CostCoeff M δ s C
  apply recoveryBracket_linear_real_bound I m T Finset.univ Q a
  · intro k hk
    have hM₀:0≤M:=by linarith
    have hC₀:0≤massConstant C:=by unfold massConstant;have hcp:=hc.trans_le hcc;positivity
    fin_cases k
    · change 0≤4*M*s⁻¹;positivity
    · change 0≤4*M*s⁻¹;positivity
    · change 0≤4*M*massConstant C;positivity
    · change 0≤2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2;positivity
    · change 0≤8*M+M^2;positivity
    · change 0≤M*δ⁻¹*s⁻¹;positivity
    · change 0≤4*δ⁻¹*M^2;positivity
  · intro k hk i hi
    have H:=actual_P31_common_cost_measurable (J i hi)
    fin_cases k
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero]
      exact (Z i hi).integrable.aemeasurable.ennreal_ofReal
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero,Matrix.cons_val_succ]
      exact H.1.ennreal_ofReal.aemeasurable
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero,Matrix.cons_val_succ]
      exact H.2.1.ennreal_ofReal.aemeasurable
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero,Matrix.cons_val_succ]
      exact (actual_P31_input_cost_measurable (s:=s) (pair:=pair) (hdG i hi)).ennreal_ofReal.aemeasurable
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero,Matrix.cons_val_succ]
      exact H.2.2.ennreal_ofReal.aemeasurable
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero,Matrix.cons_val_succ]
      exact (actual_P31_common_angle_measurable (J i hi) (W₀ i) (hW₀ i hi) (hW i hi) hf hF hh.1).ennreal_ofReal
    · unfold Q actualP31M22RowCosts
      simp only [dif_pos hi,Matrix.cons_val_zero,Matrix.cons_val_succ]
      exact (actual_P31_common_trace_measurable (J i hi) (W₀ i) (hW₀ i hi) (hW i hi) hh.1).ennreal_ofReal
  · intro i hi
    filter_upwards [ae_time T] with t ht
    let w:=(J i hi).val t
    let g:=W₀ i*commonScaleFactor (X i) (f^2) t
    let u:=F i t
    have he:w=ᵐ[round n]g:=by
      apply Measure.absolutelyContinuous_of_le_smul p.le_weighted
      filter_upwards [(J i hi).val_eq t ht,hW i hi] with x hx hy
      change (J i hi).val t x=g x
      rw [hx]
      change (X i).weight x*(f ((X i).scale t x/s))^2=W₀ i x*(f ((X i).scale t x/s))^2
      rw [hy]
    have hProj:=actual_P31_projected_lintegral hn (mul_pos hh.1 ht.1) pair
      (Measurable.of_uncurry_left (J i hi).measurable_val) ((J i hi).weak t ht).1
      (ae_of_all _ fun x=>((J i hi).bounded t x).1) he (Lp.memLp (roundH2Gradient u))
    have hRow:=actual_P31_M22_budget_row (B i hi) hf hfC hF hSupp (J i hi) ht hh hT (Z i hi) (W₀ i)
      (hW₀ i hi) (hW i hi) hδ hB₀ hM hB₁ hB₂ hC (hUpper i hi) (G₀ i t) (hG₀ i hi t ht)
      (hG i hi t ht) (hGB i hi t ht) (hGS i hi t ht) (hGW i hi t ht)
    let U:=tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A w)
    let q:=scalarRotationHeat hn (h*t).toNNReal (ρ*w)
    have hPos:0≤δ⁻¹*s⁻¹*(∫x,(roundH2Value u x)^2*ρ x*angle A U q x∂round n):=by
      apply mul_nonneg (by positivity)
      apply integral_nonneg_of_ae
      filter_upwards [round_support n,actual_heat_angle_nonneg hn (mul_pos hh.1 ht.1) pair
        (Measurable.of_uncurry_left (J i hi).measurable_val) ((J i hi).weak t ht).1
          (ae_of_all _ fun x=>((J i hi).bounded t x).1)] with x hx hr
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair.2.2.2 x hx).1.le) hr
    rw [hProj]
    apply ENNReal.ofReal_le_ofReal
    refine (le_add_of_nonneg_right hPos).trans (hRow.trans_eq ?_)
    simp only [a,Q,actualP31M22CostCoeff,actualP31M22RowCosts,dif_pos hi,dif_pos ht,
      Fin.sum_univ_succ,Fin.sum_univ_one,Matrix.cons_val_succ,Matrix.cons_val_zero]
    ring
end YauGap.Recovery
