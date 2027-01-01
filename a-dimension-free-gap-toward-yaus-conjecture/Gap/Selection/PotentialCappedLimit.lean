module

public import Gap.Selection.PotentialDyadicCap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Moving YauGap.Endpoint

theorem volumeHOne_of_smooth {n : ℕ} {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) :
    VolumeHOne v (gradS v) := by
  refine ⟨memLp_roundSupport (round_support n) hv.continuous,
    memLp_roundSupport (round_support n) (contDiff_gradS hv).continuous,
    fun _ => v,fun _ => hv,?_,?_⟩ <;> simp

theorem tail_compare_of_lp_difference {n : ℕ} {μ : Measure (Amb n)}
    {z : Lp ℝ 2 μ} {a : Amb n → ℝ} (ha : MemLp a 2 μ) (S : Set (Amb n)) :
    (∫ x in S,a x^2 ∂μ) ≤ 2*(∫ x in S,(z x)^2 ∂μ)+2*(∫ x,(a x-z x)^2 ∂μ) := by
  have hI := ha.integrable_sq
  have hJ := (Lp.memLp z).integrable_sq
  have hK : Integrable (fun x => (a x-z x)^2) μ := (ha.sub (Lp.memLp z)).integrable_sq
  calc
    _ ≤ ∫ x in S,2*(z x)^2+2*(a x-z x)^2 ∂μ := by
      apply integral_mono hI.integrableOn ((hJ.const_mul _).add (hK.const_mul _)).integrableOn
      intro x
      change a x^2 ≤ 2*(z x)^2+2*(a x-z x)^2
      nlinarith only [sq_nonneg (a x-2*z x)]
    _ = 2*(∫ x in S,(z x)^2 ∂μ)+2*(∫ x in S,(a x-z x)^2 ∂μ) := by
      rw [integral_add (hJ.const_mul _).integrableOn (hK.const_mul _).integrableOn,
        integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hK (ae_of_all _ fun _ => sq_nonneg _)) (by norm_num)) _

theorem commonPotential_capped_integral_tendsto (I : ℕ → Input) {C : ℝ} (hC : 0 ≤ C)
    (r : CommonTestResponses I C) :
    let v i := Real.sqrt (r.s i) • r.a i
    Tendsto (fun i => ∫ x, squareCap 1 (v i x)*(r.a i x)^2 ∂weighted (I i).ρ) atTop (𝓝 0) := by
  classical
  let τ i := weighted (I i).ρ
  let vol i := round (I i).dim
  let a := r.a
  let v i := Real.sqrt (r.s i) • a i
  letI (i : ℕ) : IsProbabilityMeasure (τ i) := (I i).pair.2.2.1.1
  let n₀ (i : ℕ) : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
  let p (i : ℕ) : RoundDensityBounds (I i).ρ := Classical.choice
    (exists_roundDensityBounds (I i).pair.1.continuous
      (fun x hx => ((I i).pair.2.2.2 x hx).1))
  let u i := smoothRoundH2 (vol i) (round_support (I i).dim) (a i) (r.smooth i).2.1
  let x i := weightedH2Value (p i) (u i)
  let z i := lowIntrinsicProjection (intrinsicCompact (n₀ i) (p i) (I i).pair) (x i)
  let ε i := ∫ y, (a i y-z i y)^2 ∂τ i
  let M i := ∫ y, squareCap 1 (v i y)*(a i y)^2 ∂τ i
  have ha (i : ℕ) := (r.smooth i).2.1
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) := (ha i).const_smul (Real.sqrt (r.s i))
  have hAa (i : ℕ) : x i =ᵐ[τ i] a i := weightedH2Value_smooth_ae (p i) (ha i)
  have hNm (i : ℕ) : ‖x i‖^2 = 1 := by
    rw [real_Lp_normSq, integral_congr_ae ((hAa i).mono fun y hy => congrArg (fun s : ℝ => s^2) hy)]
    exact r.unit_mass i
  have hUnit (i : ℕ) : ‖x i‖ ≤ 1 := by nlinarith only [hNm i,norm_nonneg (x i),sq_nonneg (‖x i‖-1)]
  have hMean (i : ℕ) : lpMean (τ i) (x i) = 0 :=
    (lpMean_ae_eq _ _ (hAa i)).trans (r.centered i).2.1
  have hDef := (selected_response_defects_tendsto I r).2.1
  have hDel (i : ℕ) : ε i ≤ 10*defectFormValue (τ i) (I i).A (a i) := by
    have hRep : x i-z i =ᵐ[τ i] a i-z i := by
      filter_upwards [Lp.coeFn_sub (x i) (z i),hAa i] with y hy hx
      change (x i-z i) y = a i y-z i y
      rw [hy,Pi.sub_apply,hx]
    have hE : ε i = ‖x i-z i‖^2 := by
      rw [real_Lp_normSq]
      exact integral_congr_ae (hRep.mono fun y hy => (congrArg (fun s : ℝ => s^2) hy).symm)
    have hQ := intrinsic_projection_defect_le (n₀ i) (p i) (I i).pair (u i) (hMean i)
    change ‖x i-z i‖^2 ≤ 10*(⟪weightedH2L (p i) (I i).A (I i).pair.2.1.continuous
      (u i),x i⟫_ℝ-‖x i‖^2/2) at hQ
    have hEq := (weighted_graph_pairs_smooth (n₀ i) (p i) (I i).pair (ha i) (ha i)).1
    change ⟪weightedH2L (p i) (I i).A (I i).pair.2.1.continuous (u i),x i⟫_ℝ =
      energy (τ i) (I i).A (a i) at hEq
    rw [hEq,hNm] at hQ
    rw [hE]
    convert hQ using 1
    unfold defectFormValue variance
    rw [(r.centered i).2.1]
    simp only [sub_zero]
    rw [show (∫ x,(a i x)^2 ∂τ i) = 1 from r.unit_mass i]
    ring
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun i => defectFormValue (τ i) (I i).A (a i)) atTop (𝓝 0) := hDef
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hDel
    simpa only [mul_zero] using h.const_mul (10:ℝ)
  obtain ⟨K,hK,hK'⟩ := commonPotential_uniform_bounds C hC
  obtain ⟨D,hD,h⟩ := lemma33_intrinsic_projection (Real.sqrt K) (Real.sqrt_nonneg _)
  have hK₁ (i : ℕ) : (∫ y,v i y^2 ∂vol i)+(∫ y,‖gradS (v i) y‖^2 ∂vol i) ≤ (Real.sqrt K)^2 := by
    rw [Real.sq_sqrt hK]
    exact (hK' I r i).2
  have hL (j : ℕ) : 1 ≤ amplitude j := one_le_pow₀ (by norm_num)
  have hChoose : ∀ j : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i,
      M i ≤ 25*(amplitude j)^2*
        (∫ y in {y | amplitude j < |v i y|}, (a i y)^2 ∂τ i)+e i :=
    fun j => commonPotential_cap_le_tail I hC r (hL j)
  choose e he using hChoose
  let err j i := e j i + 50*(amplitude j)^2* ε i
  let upper (J : ℕ) := 50*D*(J:ℝ)^(-1/8:ℝ)
  have hErr (j : ℕ) : Tendsto (err j) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (he j).1.add (hε.const_mul (50*(amplitude j)^2))
  have hUpper : Tendsto upper atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/8 by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa only [upper,Function.comp_def,neg_div,mul_zero] using h.const_mul (50*D)
  apply tendsto_zero_from_finite_dyadic_tails M upper err
    (fun i => integral_nonneg fun y => mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    hUpper hErr
  intro J hJ
  apply Eventually.of_forall
  intro i
  obtain ⟨j,hj,hTail⟩ := h (I i).dim (I i).dim_ge (I i).ρ (I i).A (I i).pair
    (n₀ i) (p i) (x i) (hUnit i) (v i) (gradS (v i)) (volumeHOne_of_smooth (hv i)) (hK₁ i) J hJ
  let S := {y | amplitude j < |v i y|}
  have hCt : (∫ y in S,a i y^2 ∂τ i) ≤ 2*(∫ y in S,(z i y)^2 ∂τ i)+2*ε i :=
    tail_compare_of_lp_difference (memLp_roundSupport (I i).pair.2.2.1.2.1 (ha i).continuous) S
  refine ⟨j,hj,(he j).2 i |>.trans ?_⟩
  have hR := mul_le_mul_of_nonneg_left hCt
    (show (0:ℝ) ≤ 25*(amplitude j)^2 by positivity)
  have hT : (amplitude j)^2*(∫ y in S,(z i y)^2 ∂τ i) ≤ D*(J:ℝ)^(-1/8:ℝ) := hTail
  unfold upper err
  nlinarith only [hR,hT]

end YauGap.Selection
