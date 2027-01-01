module

public import Gap.Geometry.CommonFirstMixedBorel
public import Gap.Geometry.CommonTimeComponentBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonFirstMixed (X : CommonPhysicalSources hn p pair s ι) (h : ℝ → ℝ) (t : ℝ) :=
  ∫ x,⟪commonProfileJet X h t x,A x (commonRetainedPrimitiveGradient X t x)⟫_ℝ ∂weighted ρ

set_option maxHeartbeats 1050000 in
theorem common_first_mixed_split (X : CommonPhysicalSources hn p pair s ι)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    (h : ℝ → ℝ) (t : ℝ)
    (hZ : Integrable (commonProfileWeightError X h t) (weighted ρ))
    (hE : Integrable (movingProfilePrimitiveError A X.scale h s (commonRetainedPrimitiveGradient X) t) X.law)
    (hD : Integrable (commonProfileTimeDerivative X h t) X.law) :
    commonFirstMixed X h t =
      (∫ x,commonProfileTimeDerivative X h t x ∂X.law)+
      (∫ x,commonProfileWeightError X h t x ∂weighted ρ)+
      (∫ x,movingProfilePrimitiveError A X.scale h s (commonRetainedPrimitiveGradient X) t x ∂X.law) := by
  let τ := weighted ρ
  let Z := commonProfileWeightError X h t
  let D := commonProfileTimeDerivative X h t
  let J := commonRetainedPrimitiveGradient X
  let E := movingProfilePrimitiveError A X.scale h s J t
  have hLaw : X.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) :=
    (withDensity_congr_ae (hWL.mono fun x hx => congrArg ENNReal.ofReal hx)).symm
  have hA : ∀ᵐ x ∂τ, (ENNReal.ofReal (W x)).toReal = W x :=
    pair.2.2.1.2.1.mono fun x hx => ENNReal.toReal_ofReal (hW.pos _ hx)
  have hi (G : Amb n → ℝ) (hGi : Integrable G X.law) :
      Integrable (fun x => W x*G x) τ := by
    rw [hLaw,integrable_withDensity_iff_integrable_smul' hW.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hGi
    exact hGi.congr (hA.mono fun x hx => by change (ENNReal.ofReal (W x)).toReal*G x = _; rw [hx])
  have hI (G : Amb n → ℝ) :
      (∫ x,G x ∂X.law) = ∫ x,W x*G x ∂τ := by
    rw [hLaw,integral_withDensity_eq_integral_toReal_smul hW.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hA.mono fun x hx => by change (ENNReal.ofReal (W x)).toReal*G x = _; rw [hx])
  have hSplit : commonFirstMixed X h t = ∫ x,Z x+W x*D x+W x*E x ∂τ := by
    unfold commonFirstMixed
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.1,hWL] with x hx hw
    have hS (a : Amb n) : ⟪a,A x (J t x)⟫_ℝ = ⟪A x a,J t x⟫_ℝ :=
      ((pair.2.2.2 x hx).2.1.2.1 a (J t x)).symm
    change ⟪commonProfileMask X h t x • Transport.commonGradient X x+X.weight x • commonProfileDerivative X h t x,
      A x (J t x)⟫_ℝ = _
    rw [← hw,inner_add_left,real_inner_smul_left,real_inner_smul_left,hS]
    unfold commonProfileDerivative
    rw [real_inner_smul_left,hS]
    unfold Z D E commonProfileTimeDerivative movingProfilePrimitiveError commonProfileWeightError
    change _ = _ + _ * (_ * ⟪A x (scalePrimitiveGradient X.scale t x),scalePrimitiveGradient X.scale t x⟫_ℝ) + _
    ring
  have hZI : Integrable (fun x => Z x+W x*D x) τ := hZ.add (hi D hD)
  rw [hSplit,integral_add hZI (hi E hE),integral_add hZ (hi D hD),← hI D,← hI E]
  ring

set_option maxHeartbeats 1800000 in
theorem common_first_mixed_log (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ X.U)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    let τ := weighted ρ
    let μ := volume.restrict (Iic (Real.log T))
    let σ := X.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let Z w := commonProfileWeightError X h (Real.exp w)
    let E w := movingProfilePrimitiveError A X.scale h s (commonRetainedPrimitiveGradient X) (Real.exp w)
    let D w := commonProfileTimeDerivative X h (Real.exp w)
    let P w := commonFirstMixed X h (Real.exp w)
    Integrable (fun q : ℝ × PhysicalSphere n => D q.1 q.2.val) (μ.prod σ) →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal |Z w x| ∂τ ∂μ) ≤ ENNReal.ofReal C₁ →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal |E w x| ∂X.law ∂μ) ≤ ENNReal.ofReal C₂ →
      Integrable P μ ∧
      (∫ w,∫ x,D w x ∂X.law ∂μ) ≤ (∫ w,P w ∂μ)+C₁+C₂ := by
  intro τ μ σ Z E D P hDi hZ hE
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hS := physicalSphere_measurable n
  have hMap : σ.map (Subtype.val : PhysicalSphere n → Amb n) = X.law :=
    (map_comap_subtypeVal hS X.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : PhysicalSphere n → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hT).mp hw⟩
  obtain ⟨f,g,hf,hg,hfE,hgE⟩ := common_first_mixed_borel X hs T hTU hh
  let q := fun y : ℝ × Amb n => (Real.exp y.1,y.2)
  have hq : Measurable q := (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
  have hf₀ : ∀ᵐ w ∂μ, ∀ᵐ x ∂τ, (f ∘ q) (w,x) = Z w x :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw => hfE _ (ht w hw)
  have hg₀ : ∀ᵐ w ∂μ, ∀ᵐ x ∂X.law, (g ∘ q) (w,x) = E w x :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw => ae_of_all _ (hgE _ (ht w hw))
  obtain ⟨hZi,hZs,hZb⟩ := logDouble_absolute (hf.comp hq) hf₀ hC₁ hZ
  obtain ⟨hEi,hEs,hEb⟩ := logDouble_absolute (hg.comp hq) hg₀ hC₂ hE
  have hDa : ∀ᵐ w ∂μ, Integrable (D w) X.law := hDi.prod_right_ae.mono fun w hw => by
    rw [← hMap]
    exact ((MeasurableEmbedding.subtypeVal hS).integrable_map_iff).mpr hw
  have hDs : Integrable (fun w => ∫ x,D w x ∂X.law) μ :=
    hDi.integral_prod_left.congr (ae_of_all _ fun w => by
      change (∫ x : PhysicalSphere n,D w x.val ∂σ) = ∫ x,D w x ∂X.law
      rw [← hMap,(MeasurableEmbedding.subtypeVal hS).integral_map])
  have hSplit : P =ᵐ[μ] (fun w => (∫ x,D w x ∂X.law)+(∫ x,Z w x ∂τ)+(∫ x,E w x ∂X.law)) := by
    filter_upwards [hDa,hZi,hEi] with w hd hz he
    exact common_first_mixed_split X hW hWL h (Real.exp w) hz he hd
  have hSum : Integrable (fun w => (∫ x,D w x ∂X.law)+(∫ x,Z w x ∂τ)) μ := hDs.add hZs
  have hPi : Integrable P μ := (hSum.add hEs).congr hSplit.symm
  refine ⟨hPi,?_⟩
  have hInt : (∫ w,P w ∂μ) = (∫ w,∫ x,D w x ∂X.law ∂μ)+(∫ w,∫ x,Z w x ∂τ ∂μ)+
      (∫ w,∫ x,E w x ∂X.law ∂μ) := by
    rw [integral_congr_ae hSplit,integral_add hSum hEs,integral_add hDs hZs]
  have hLowerZ : -C₁ ≤ ∫ w,∫ x,Z w x ∂τ ∂μ := by
    have hz := norm_integral_le_integral_norm (fun w => ∫ x,Z w x ∂τ) (μ := μ)
    rw [Real.norm_eq_abs] at hz
    exact neg_le_of_abs_le (hz.trans hZb)
  have hLowerE : -C₂ ≤ ∫ w,∫ x,E w x ∂X.law ∂μ := by
    have he := norm_integral_le_integral_norm (fun w => ∫ x,E w x ∂X.law) (μ := μ)
    rw [Real.norm_eq_abs] at he
    exact neg_le_of_abs_le (he.trans hEb)
  linarith only [hInt,hLowerZ,hLowerE]

end YauGap.Geometry
