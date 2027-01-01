module
public import R604.ActualGeneralCurveGroupBound
public import R604.ActualConflictGroupDifferenceBound

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

/-- The original shared-conflict projection controls the genuine
difference between two comparison operators for every selected
label in one pair of prepared one-dimensional groups. -/
theorem actual_conflict_general_curve_difference_bound (n s d₁ d₂ K₁ K₂:ℕ):
    ∃N:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d₁ K₁ α v)(G:ActualComparisonFamily (n+1) s d₂ K₂ α v)
      (E:Finset α){D₀ D₁:ℕ}(y:α→Ambient 1)
      {U₀ U₁:Set (Ambient 1)}{V₀:Ambient 1→Fin d₁→Ambient (n+1)}{V₁:Ambient 1→Fin d₂→Ambient (n+1)}
      (hCarrier0:GroupCarrier D₀ 1 U₀ V₀)(hCarrier1:GroupCarrier D₁ 1 U₁ V₁)
      (hy:∀z∈E,y z∈U₀∧y z∈U₁∧V₀ (y z)=F.w z∧V₁ (y z)=G.w z)
      (f:AmbientL2 (n+1))(S:Set (Ambient (n+1)))(hS:MeasurableSet S)
      (hF:∀z∈E,F.bad z⊆S)(hG:∀z∈E,G.bad z⊆S),
      (∫⁻x,(comparisonDifferenceMax F G E f x)^2∂volume)≤
        C*(ENNReal.ofReal (max F.B G.B))^N*
          ((((curveGroupCoverBudgetPoly (n+1) d₁).eval D₀:ℕ):ℝ≥0∞)+(((curveGroupCoverBudgetPoly (n+1) d₂).eval D₁:ℕ):ℝ≥0∞))*(ENNReal.ofReal (Real.log (2+E.card)))^2*
          ENNReal.ofReal ‖actualFrequencyProjection (n+1) S hS f‖^2:=by
  obtain ⟨N₁,A₁,hA₁,H₁⟩:=actualComparisonFamily_pointwise n s d₁ K₁
  obtain ⟨N₂,A₂,hA₂,H₂⟩:=actualComparisonFamily_pointwise n s d₂ K₂
  obtain ⟨C₁,hC₁,HC₁⟩:=actual_one_parameter_group_log_bound n d₁
  obtain ⟨C₂,hC₂,HC₂⟩:=actual_one_parameter_group_log_bound n d₂
  let C:ℝ≥0∞:=2*((ENNReal.ofReal A₁)^2*C₁+(ENNReal.ofReal A₂)^2*C₂)
  let N:=2*N₁+2*N₂
  refine ⟨N,C,by dsimp [C];finiteness,?_⟩
  intro α v F G E D₀ D₁ y U₀ U₁ V₀ V₁ hCarrier0 hCarrier1 hy f S hS hF hG
  let u:=actualFrequencyProjection (n+1) S hS f
  let B:=ENNReal.ofReal (max F.B G.B)
  have hB:1≤B:=by simpa [B] using ENNReal.ofReal_le_ofReal (F.hB.trans (le_max_left _ _))
  have hPow1:ENNReal.ofReal (A₁*F.B^N₁)^2≤(ENNReal.ofReal A₁)^2*B^N:=by
    have he:ENNReal.ofReal (A₁*F.B^N₁)=ENNReal.ofReal A₁*(ENNReal.ofReal F.B)^N₁:=by
      rw [ENNReal.ofReal_mul hA₁.le,ENNReal.ofReal_pow (by linarith [F.hB])]
    rw [he,mul_pow,←pow_mul,Nat.mul_comm N₁ 2]
    apply mul_le_mul' le_rfl
    exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_left F.B G.B)) _).trans
      (pow_le_pow_right' hB (by dsimp [N];omega))
  have hPow2:ENNReal.ofReal (A₂*G.B^N₂)^2≤(ENNReal.ofReal A₂)^2*B^N:=by
    have he:ENNReal.ofReal (A₂*G.B^N₂)=ENNReal.ofReal A₂*(ENNReal.ofReal G.B)^N₂:=by
      rw [ENNReal.ofReal_mul hA₂.le,ENNReal.ofReal_pow (by linarith [G.hB])]
    rw [he,mul_pow,←pow_mul,Nat.mul_comm N₂ 2]
    apply mul_le_mul' le_rfl
    exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right F.B G.B)) _).trans
      (pow_le_pow_right' hB (by dsimp [N];omega))
  have hSqr:∀ᵐx:Ambient (n+1)∂volume,(comparisonDifferenceMax F G E f x)^2≤
    2*(((ENNReal.ofReal A₁)^2*B^N)*(groupMaximal E F.w u x)^2+
       ((ENNReal.ofReal A₂)^2*B^N)*(groupMaximal E G.w u x)^2):=by
    filter_upwards [comparisonDifferenceMax_le F G E u,H₁ F E u,H₂ G E u] with x h h1 h2
    rw [comparisonDifferenceMax_shared F G E f S hS hF hG x]
    apply ((pow_le_pow_left' h 2).trans (ennreal_add_sq_le _ _)).trans
    exact mul_le_mul' le_rfl (add_le_add ((pow_le_pow_left' h1 2).trans
      (by rw [mul_pow];exact mul_le_mul' hPow1 le_rfl))
      ((pow_le_pow_left' h2 2).trans (by rw [mul_pow];exact mul_le_mul' hPow2 le_rfl)))
  apply (lintegral_mono_ae hSqr).trans
  let L:ℝ≥0∞:=(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖u‖^2
  have hX:AEMeasurable (fun x:Ambient (n+1)=>((ENNReal.ofReal A₁)^2*B^N)*(groupMaximal E F.w u x)^2) volume:=
    aemeasurable_const.mul ((groupMaximalL2_aemeasurable E F.w u).pow_const 2)
  have hY:AEMeasurable (fun x:Ambient (n+1)=>((ENNReal.ofReal A₂)^2*B^N)*(groupMaximal E G.w u x)^2) volume:=
    aemeasurable_const.mul ((groupMaximalL2_aemeasurable E G.w u).pow_const 2)
  have hSum:AEMeasurable (fun x:Ambient (n+1)=>((ENNReal.ofReal A₁)^2*B^N)*(groupMaximal E F.w u x)^2+
       ((ENNReal.ofReal A₂)^2*B^N)*(groupMaximal E G.w u x)^2) volume:=hX.add hY
  rw [lintegral_const_mul'' _ hSum,lintegral_add_left' hX,
    lintegral_const_mul'' _ ((groupMaximalL2_aemeasurable E F.w u).pow_const 2),
    lintegral_const_mul'' _ ((groupMaximalL2_aemeasurable E G.w u).pow_const 2)]
  let Q₀:ℝ≥0∞:=(((curveGroupCoverBudgetPoly (n+1) d₁).eval D₀:ℕ):ℝ≥0∞)
  let Q₁:ℝ≥0∞:=(((curveGroupCoverBudgetPoly (n+1) d₂).eval D₁:ℕ):ℝ≥0∞)
  have hF0:∀x,groupMaximal E F.w u x=groupMaximal E (fun z=>V₀ (y z)) u x:=by
    intro x
    unfold groupMaximal
    apply iSup_congr;intro z
    apply iSup_congr;intro hz
    rw [←(hy z hz).2.2.1]
  have hF1:∀x,groupMaximal E G.w u x=groupMaximal E (fun z=>V₁ (y z)) u x:=by
    intro x
    unfold groupMaximal
    apply iSup_congr;intro z
    apply iSup_congr;intro hz
    rw [←(hy z hz).2.2.2]
  have h₁:(∫⁻x,(groupMaximal E F.w u x)^2∂volume)≤C₁*(Q₀+Q₁)*L:=by
    simp_rw [hF0]
    exact (HC₁ hCarrier0 E y (fun z hz=>(hy z hz).1) u).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (le_add_right (le_refl Q₀) : Q₀≤Q₀+Q₁)) le_rfl) le_rfl |>.trans_eq (by simp [L];ac_rfl))
  have h₂:(∫⁻x,(groupMaximal E G.w u x)^2∂volume)≤C₂*(Q₀+Q₁)*L:=by
    simp_rw [hF1]
    exact (HC₂ hCarrier1 E y (fun z hz=>(hy z hz).2.1) u).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (le_add_left (le_refl Q₁) : Q₁≤Q₀+Q₁)) le_rfl) le_rfl |>.trans_eq (by simp [L];ac_rfl))
  apply (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h₁) (mul_le_mul' le_rfl h₂))).trans_eq
  unfold C B L u Q₀ Q₁
  simp only [mul_add,add_mul];ac_rfl

theorem actual_conflict_general_curve_difference_probability (n s d₁ d₂ K₁ K₂:ℕ):
    ∃N:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d₁ K₁ α v)(G:ActualComparisonFamily (n+1) s d₂ K₂ α v)
      (E:Finset α){D₀ D₁:ℕ}(y:α→Ambient 1)
      {U₀ U₁:Set (Ambient 1)}{V₀:Ambient 1→Fin d₁→Ambient (n+1)}{V₁:Ambient 1→Fin d₂→Ambient (n+1)}
      (hCarrier0:GroupCarrier D₀ 1 U₀ V₀)(hCarrier1:GroupCarrier D₁ 1 U₁ V₁)
      (hy:∀z∈E,y z∈U₀∧y z∈U₁∧V₀ (y z)=F.w z∧V₁ (y z)=G.w z)
      (f:AmbientL2 (n+1))(hf:f≠0)(S:Set (Ambient (n+1)))(hS:MeasurableSet S)
      (hF:∀z∈E,F.bad z⊆S)(hG:∀z∈E,G.bad z⊆S),
      (∫⁻x,(comparisonDifferenceMax F G E f x)^2∂volume)≤
        C*(ENNReal.ofReal (max F.B G.B))^N*
          ((((curveGroupCoverBudgetPoly (n+1) d₁).eval D₀:ℕ):ℝ≥0∞)+(((curveGroupCoverBudgetPoly (n+1) d₂).eval D₁:ℕ):ℝ≥0∞))*(ENNReal.ofReal (Real.log (2+E.card)))^2*
          actualSpectralProbability f S*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,C,hC,H⟩:=actual_conflict_general_curve_difference_bound n s d₁ d₂ K₁ K₂
  refine ⟨N,C,hC,?_⟩
  intro α v F G E D₀ D₁ y U₀ U₁ V₀ V₁ hCarrier0 hCarrier1 hy f hf S hS hF hG
  apply (H F G E y hCarrier0 hCarrier1 hy f S hS hF hG).trans_eq
  rw [actualSpectralProbability_projection_energy f hf S hS]
  ac_rfl

end
end R604
