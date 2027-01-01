module
public import Gap.Recovery.ActualPhaseP31FixedCostSum
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(X:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
  (B:∀i∈I,Transport.Range (X i) c C T)
  {f:ℝ→ℝ}(J:∀i(hi:i∈I),ActualP31CommonJet (B i hi) f)

set_option maxHeartbeats 3500000 in
theorem actual_P31_fixed_family
    (hc:0<c)(hcc:c≤C)(hs:0<s)(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:∀i(hi:i∈I),CommonOrderSquareTensorData (T:=T) (h:=h) (X i) f)
    (W₀:ℕ→Amb n→ℝ)(hW₀:∀i∈I,Charge (W₀ i))(hW:∀i∈I,W₀ i=ᵐ[weighted ρ](X i).weight)
    (hLaw:∀i∈I,raw (ρ*W₀ i)=(X i).law)
    {δ M B₀:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMW:2*commonBandLength c C≤M)(hMC:massConstant C*residence c C≤M)
    (hUpper:∀i∈I,∀ᵐx∂round n,(X i).weight x≤2)
    (G₀:ℕ→Lp ℝ 2 (weighted ρ))(G:ℕ→Amb n→ℝ)(dG:ℕ→Amb n→Amb n)
    (hG₀:∀i∈I,G₀ i=ᵐ[weighted ρ]G i)
    (hG:∀i∈I,VolumeHOne (G i) (dG i))
    (hGB:∀i∈I,∀ᵐx∂round n,|G i x|≤B₀)
    (hGS:∀i∈I,∀ᵐx∂round n,(G i x=0∧dG i x=0)∨1≤M*(X i).weight x)
    (hGW:∀i∈I,∀ᵐx∂round n,(G i x)^2≤M*(X i).weight x):
    let F i:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (G₀ i)
    recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal
      (directionCost hn (h*t) ρ A (W₀ i*commonScaleFactor (X i) (f^2) t) x (roundH2Gradient (F i) x))∂round n)≤
    ∑k:Fin 7,ENNReal.ofReal (P31FixedCoeff M δ s c C k)*(∑i∈I.attach,m i.val*P31FixedRowCost I X B J Z W₀ dG i k):=by
  intro F
  let H:=commonBandLength c C
  let a:=P31FixedCoeff M δ s c C
  let Q:=P31FixedRowCost I X B J Z W₀ dG
  have hM₀:0≤M:=by linarith
  have hPos k:0≤a k:=P31FixedCoeff_nonneg hM₀ hδ hs hc hcc k
  unfold recoveryBracket
  rw [←Finset.sum_attach]
  calc
    _≤∑i∈I.attach,m i.val*(∑k:Fin 7,ENNReal.ofReal (a k)*Q i k):=by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul' le_rfl
      let W:=J i.val i.property
      let U:=∫t,actualP31CommonGraph W h t∂logTime T
      let E:=s*(∫x,‖dG i.val x‖^2∂round n)+(∫x,weakStressEnergyDensity A (dG i.val) x∂weighted ρ)
      let Tb:=∫x,(X i.val).weight x*⟪A x (roundH2Gradient U x),roundH2Gradient U x⟫_ℝ∂weighted ρ
      have hE:0≤E:=add_nonneg (mul_nonneg hs.le (integral_nonneg fun _=>sq_nonneg _))
        (integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _))
      have hTb:0≤Tb:=integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun x hx=>
        mul_nonneg (((X i.val).weight_bounded hs.le).1 x) (hx.2.2.1 _))
      have hRead:=actual_P31_weighted_trace_ofReal (W₀ i.val) (hW₀ i.val i.property) (hW i.val i.property)
        (Lp.memLp (roundH2Gradient U))
      have hR:=actual_P31_fixed_projection_row W (W₀ i.val) (hW₀ i.val i.property) (hW i.val i.property) (hLaw i.val i.property)
        hf hfC hF hSupp hD hDeriv (hUpper i.val i.property) hh hT (Z i.val i.property)
        hδ hB₀ hM hB₁ hB₂ hMW hMC (G₀ i.val) (hG₀ i.val i.property) (hG i.val i.property) (hGB i.val i.property)
        (hGS i.val i.property) (hGW i.val i.property)
      refine hR.trans ?_
      have hEq:(∑k:Fin 7,a k*(Q i k).toReal)=
        4*M*s⁻¹*‖(Z i.val i.property).total‖^2+
        4*M*s⁻¹*H*(∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n∂logTime T).toReal+
        4*M*massConstant C*residence c C*H*((X i.val).law univ).toReal+
        (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*E+
        (8*M*H+M^2)*(actualP31CommonFisher X W).toReal+
        M*δ⁻¹*s⁻¹*(mixedTime T h (RoundNormal.angularI n hn ρ A) (W₀ i.val) (W₀ i.val) (commonScaleFactor (X i.val) (f^2))).toReal+
        4*δ⁻¹*M^2*Tb:=by
        simp only [a,Q,P31FixedCoeff,P31FixedRowCost,Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero,
          Finset.univ_eq_empty,Finset.sum_empty,add_zero]
        change _=_
        rw [←hRead,ENNReal.toReal_ofReal hTb,ENNReal.toReal_ofReal hE,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg,ENNReal.toReal_ofReal (sq_nonneg _)]
        dsimp only [H,W]
        ring
      refine (le_of_eq (congrArg ENNReal.ofReal hEq.symm)).trans ((ofReal_finsetSum_le Finset.univ _).trans ?_)
      apply Finset.sum_le_sum
      intro k hk
      rw [ENNReal.ofReal_mul (hPos k)]
      exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
    _=∑k:Fin 7,ENNReal.ofReal (a k)*(∑i∈I.attach,m i.val*Q i k):=by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      ac_rfl
end YauGap.Recovery
