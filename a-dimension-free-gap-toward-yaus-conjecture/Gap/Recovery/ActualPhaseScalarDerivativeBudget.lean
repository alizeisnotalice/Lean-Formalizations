module
public import Gap.Recovery.ActualDyadicScalarCosts
public import Gap.Endpoint.DyadicProductPairing
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Product L² and true stress cost of the two terms in the physical
scalar derivative. The stationary response contribution pays only
its original stress energy times the time-support overlap. -/
theorem phase_scalar_derivative_split_cost {n : ℕ} {ρ a : Amb n→ℝ} {A : Amb n→End n}
    (pair : SmoothPair ρ A) (p : RoundDensityBounds ρ) (ha : ContDiff ℝ ∞ a)
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [SFinite ν]
    (S : Set (Amb n×T)) (hS : MeasurableSet S) {L : ℝ} (hL : 0≤L)
    (hO : ∀ᵐ x ∂round n,ν {t|(x,t)∈S}≤ENNReal.ofReal L)
    (Y : Amb n×T→Amb n) (hY : MemLp Y 2 ((round n).prod ν)) (hYm : Measurable Y)
    (U V : Amb n×T→ℝ) (hUm : Measurable U) (hVm : Measurable V)
    {K : ℝ} (hK : 0≤K) (hU : ∀ᵐ z ∂(round n).prod ν,|U z|≤K)
    (hV : ∀ᵐ z ∂(round n).prod ν,|V z|≤K)
    (hVS : ∀ᵐ z ∂(round n).prod ν,z∉S→V z=0) :
    let D (z : Amb n×T) := U z • Y z+V z • gradS a z.1
    MemLp D 2 ((round n).prod ν) ∧
    (∫ z,⟪A z.1 (D z),D z⟫_ℝ ∂(weighted ρ).prod ν)≤
      2*K^2*((∫ z,⟪A z.1 (Y z),Y z⟫_ℝ ∂(weighted ρ).prod ν)+L*energy (weighted ρ) A a) := by
  intro D
  let μ := round n
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := pair.2.2.1.1
  let G x := gradS a x
  let Z₁ (z : Amb n×T) := U z • Y z
  let Z₂ (z : Amb n×T) := V z • G z.1
  have hGm : Continuous G := (contDiff_gradS ha).continuous
  have hZ₁m : Measurable Z₁ := hUm.smul hYm
  have hZ₂m : Measurable Z₂ := hVm.smul (hGm.measurable.comp measurable_fst)
  have hZ₁ : MemLp Z₁ 2 (μ.prod ν) :=
    (hY.const_smul K).norm.mono' hZ₁m.aestronglyMeasurable (hU.mono fun z hz=>by
      change ‖U z • Y z‖≤‖K • Y z‖
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg hK]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hV₂ : ∀ᵐ z ∂μ.prod ν,0≤(V z)^2 ∧ (V z)^2≤K^2 := hV.mono fun z hz=>
    ⟨sq_nonneg _,by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2⟩
  have hV₂S : ∀ᵐ z ∂μ.prod ν,z∉S→(V z)^2=0 := hVS.mono fun z hz hzs=>by rw [hz hzs,zero_pow (by norm_num : 2≠0)]
  obtain ⟨hI₂,_⟩ := overlap_stationary_density_cost μ ν S hS hL hO
    (fun x=>‖G x‖^2) (hGm.measurable.norm.pow_const 2)
    ((memLp_roundSupport (round_support n) hGm).integrable_norm_pow (p:=2) (by norm_num))
    (ae_of_all _ fun _=>sq_nonneg _) (fun z=>(V z)^2) (hVm.pow_const 2) (sq_nonneg K) hV₂ hV₂S
  have hZ₂ : MemLp Z₂ 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hZ₂m.aestronglyMeasurable).mpr
      (hI₂.congr (ae_of_all _ fun z=>by
        change ‖G z.1‖^2*(V z)^2=‖V z • G z.1‖^2
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs];ring))
  have hD : MemLp D 2 (μ.prod ν) := hZ₁.add hZ₂
  refine ⟨hD,?_⟩
  have hAC : τ≪μ := withDensity_absolutelyContinuous _ _
  have hAC' : τ.prod ν≪μ.prod ν := hAC.prod Measure.AbsolutelyContinuous.rfl
  have hS₀ : ∀ᵐ x ∂τ,∀ y : Amb n,0≤⟪A x y,y⟫_ℝ ∧ ⟪A x y,y⟫_ℝ≤‖y‖^2 :=
    pair.2.2.1.2.2.2.1.mono fun x hx y=>⟨hx.2.2.1 y,hx.2.2.2.1 y⟩
  have hS₁ : ∀ᵐ z ∂τ.prod ν,∀ y : Amb n,0≤⟪A z.1 y,y⟫_ℝ ∧ ⟪A z.1 y,y⟫_ℝ≤‖y‖^2 :=
    Measure.quasiMeasurePreserving_fst.ae hS₀
  have hInt (W : Amb n×T→Amb n) (hW : MemLp W 2 (μ.prod ν)) :
      Integrable (fun z=>⟪A z.1 (W z),W z⟫_ℝ) (τ.prod ν) := by
    have hWτ : MemLp W 2 (τ.prod ν) := by
      apply (hW.smul_measure ENNReal.ofReal_ne_top).mono_measure
      rw [← Measure.prod_smul_left]
      exact Measure.prod_mono p.weighted_le le_rfl
    have hAm : AEStronglyMeasurable (fun z : Amb n×T=>A z.1) (τ.prod ν) :=
      (pair.2.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    have hAop : Continuous (fun v : End n×Amb n=>v.1 v.2) := continuous_fst.clm_apply continuous_snd
    refine (hWτ.integrable_norm_pow (p:=2) (by norm_num)).mono'
      ((hAop.comp_aestronglyMeasurable (hAm.prodMk hWτ.aestronglyMeasurable)).inner hWτ.aestronglyMeasurable) ?_
    filter_upwards [hS₁] with z hz
    rw [Real.norm_of_nonneg (hz _).1]
    exact (hz _).2
  let g x := ⟪A x (G x),G x⟫_ℝ
  have hgc : Continuous g := (pair.2.1.continuous.clm_apply hGm).inner hGm
  obtain ⟨hIg,hEg⟩ := overlap_stationary_density_cost τ ν S hS hL (hAC.ae_le hO)
    g hgc.measurable (pair.2.2.1.integrable hgc)
    (pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _) (fun z=>(V z)^2) (hVm.pow_const 2) (sq_nonneg K)
    (hAC'.ae_le hV₂) (hAC'.ae_le hV₂S)
  have hPt : ∀ᵐ z ∂τ.prod ν,⟪A z.1 (D z),D z⟫_ℝ≤
      2*K^2*⟪A z.1 (Y z),Y z⟫_ℝ+2*(g z.1*(V z)^2) := by
    filter_upwards [hS₁,hAC'.ae_le hU] with z hz hu
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hSq
    change ⟪A z.1 (Z₁ z+Z₂ z),Z₁ z+Z₂ z⟫_ℝ≤_
    have hNeg := (hz (Z₁ z-Z₂ z)).1
    simp only [map_sub,inner_sub_left,inner_sub_right] at hNeg
    have hAdd : ⟪A z.1 (Z₁ z+Z₂ z),Z₁ z+Z₂ z⟫_ℝ≤
        2*(⟪A z.1 (Z₁ z),Z₁ z⟫_ℝ+⟪A z.1 (Z₂ z),Z₂ z⟫_ℝ) := by
      simp only [map_add,inner_add_left,inner_add_right]
      linarith only [hNeg]
    refine hAdd.trans ?_
    unfold Z₁ Z₂ g
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    have he := mul_le_mul_of_nonneg_right hSq (hz (Y z)).1
    nlinarith only [he]
  have hBound := integral_mono_ae (hInt D hD) (((hInt Y hY).const_mul (2*K^2)).add (hIg.const_mul 2)) hPt
  change (∫ z,⟪A z.1 (D z),D z⟫_ℝ ∂τ.prod ν)≤
    ∫ z,2*K^2*⟪A z.1 (Y z),Y z⟫_ℝ+2*(g z.1*(V z)^2) ∂τ.prod ν at hBound
  rw [integral_add ((hInt Y hY).const_mul (2*K^2)) (hIg.const_mul 2),integral_const_mul,integral_const_mul] at hBound
  have hE : (∫ x,g x ∂τ)=energy τ A a := intrinsic_grad pair a a
  rw [hE] at hEg
  calc
    _ ≤ 2*K^2*(∫ z,⟪A z.1 (Y z),Y z⟫_ℝ ∂τ.prod ν)+2*(∫ z,g z.1*(V z)^2 ∂τ.prod ν) := hBound
    _ ≤ 2*K^2*(∫ z,⟪A z.1 (Y z),Y z⟫_ℝ ∂τ.prod ν)+2*(K^2*L*energy τ A a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hEg (by norm_num))
    _ = _ := by ring

end YauGap.Recovery
