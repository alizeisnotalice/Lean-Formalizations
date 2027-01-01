module

public import Gap.Recovery.CommonFixedScoreMajorant
public import Gap.Core.Transport.ZeroSet
public import Gap.Geometry.CommonCutoffEnergyIdentity

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Endpoint Heat Transport
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

private theorem stress_negative_pair_young {T : End n}
    (hSym : ∀ u v, ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ)
    (hPos : ∀ u, 0 ≤ ⟪T u,u⟫_ℝ) (u v : Amb n) {a : ℝ} (ha : 0 < a) :
    -2*⟪u,T v⟫_ℝ ≤ a*⟪T u,u⟫_ℝ+⟪T v,v⟫_ℝ/a := by
  have h := hPos (a • u+v)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at h
  have h₁ : ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ := hSym u v
  have h₂ : ⟪T v,u⟫_ℝ = ⟪u,T v⟫_ℝ := real_inner_comm _ _
  rw [h₁,h₂] at h
  have he := mul_nonneg h (inv_nonneg.mpr ha.le)
  have hExpand : (a*(a*⟪T u,u⟫_ℝ)+a*⟪u,T v⟫_ℝ+(a*⟪u,T v⟫_ℝ+⟪T v,v⟫_ℝ))*a⁻¹ =
      a*⟪T u,u⟫_ℝ+2*⟪u,T v⟫_ℝ+⟪T v,v⟫_ℝ/a := by field_simp; ring
  rw [hExpand] at he
  linarith only [he]

private theorem cutoff_stress_young {T : End n}
    (hSym : ∀ u v, ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ)
    (hPos : ∀ u, 0 ≤ ⟪T u,u⟫_ℝ) (hUpper : ∀ u, ⟪T u,u⟫_ℝ ≤ ‖u‖^2)
    {χ W E : ℝ} (hχ : 0 ≤ χ) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (u v : Amb n) (hWZero : W = 0 → u = 0) (hF : ‖v‖^2 ≤ E*χ) :
    -2*⟪u,T v⟫_ℝ ≤ (3/4)*(χ*(⟪T u,u⟫_ℝ/W))+(4/3)*W*E := by
  rcases hχ.eq_or_lt with hχ₀|hχ₀
  · have hV : v = 0 := by
      rw [← hχ₀,mul_zero] at hF
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hF (sq_nonneg _)))
    rw [hV,map_zero,inner_zero_right,mul_zero,← hχ₀,zero_mul,mul_zero,zero_add]
    positivity
  rcases hW.eq_or_lt with hW₀|hW₀
  · rw [hWZero hW₀.symm,inner_zero_left,mul_zero,map_zero,inner_zero_left,zero_div,mul_zero,mul_zero,
      ← hW₀,mul_zero,zero_mul,zero_add]
  let a := (3/4)*χ/W
  have ha : 0 < a := by unfold a; positivity
  have hYoung := stress_negative_pair_young hSym hPos u v ha
  have hQ := div_le_div_of_nonneg_right ((hUpper v).trans hF) ha.le
  have haEq : E*χ/a = (4/3)*W*E := by
    unfold a
    field_simp
  rw [haEq] at hQ
  exact hYoung.trans (by
    have he : a*⟪T u,u⟫_ℝ = (3/4)*(χ*(⟪T u,u⟫_ℝ/W)) := by unfold a; ring
    rw [he]
    exact add_le_add_right hQ _)

variable {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

def commonRestrictedScoreSource (Q : CommonPhysicalSources hn p h s ι) (χ : Amb n → ℝ) (x : Amb n) : ℝ :=
  χ x*commonStressSource Q x+Q.weight x*Lop A χ x-
    2*⟪commonGradient Q x,A x (gradS χ x)⟫_ℝ

theorem common_restricted_score_source_integrable (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Integrable (commonRestrictedScoreSource Q χ) (weighted ρ) := by
  let τ := weighted ρ
  let F x := A x (gradS χ x)
  let D := commonGradient Q
  have hS : ∀ᵐ x ∂τ, x ∈ Metric.sphere (0:Amb n) (Real.sqrt n) :=
    h.2.2.1.2.1.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hL := integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hS hχ.continuous.continuousOn
    (commonStressSource_integrable Q hs)
  have hW := integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hS
    (continuous_Lop h.2.1.continuous hχ).continuousOn (commonWeight_integrable Q hs)
  have hF : Continuous F := h.2.1.continuous.clm_apply (contDiff_gradS hχ).continuous
  have hD := commonGradient_integrable Q hs
  obtain ⟨M,hM⟩ := norm_ae_bounded_round h.2.2.1.2.1 hF.continuousOn
  have hP : Integrable (fun x => ⟪D x,F x⟫_ℝ) τ := by
    refine (hD.norm.mul_const (max 0 M)).mono' (hD.aestronglyMeasurable.inner hF.aestronglyMeasurable) ?_
    exact hM.mono fun x hx => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hx.trans (le_max_right _ _)) (norm_nonneg _))
  refine ((hL.add hW).sub (hP.const_mul 2)).congr (ae_of_all _ fun x => ?_)
  change commonStressSource Q x*χ x+Q.weight x*Lop A χ x-2*⟪D x,F x⟫_ℝ =
    χ x*commonStressSource Q x+Q.weight x*Lop A χ x-2*⟪D x,F x⟫_ℝ
  ring
/-- Componentwise quartic Fisher absorption for the spatial cutoff of the
stationary density. The derivative bounds use the same physical band. -/
theorem common_restricted_score_source_upper (Q : CommonPhysicalSources hn p h s ι)
    {χ : Amb n → ℝ} {E l : ℝ} (hE : 0 ≤ E) (hl : 0 < l) {B : Set (Amb n)}
    (hχ : ∀ x,‖x‖ = Real.sqrt n → 0 ≤ χ x ∧ χ x ≤ 1 ∧
      ‖gradS χ x‖^2 ≤ E*χ x ∧ |Lop A χ x| ≤ E)
    (hSupport : ∀ x,‖x‖ = Real.sqrt n → x ∉ B → χ x = 0 ∧ gradS χ x = 0 ∧ Lop A χ x = 0) :
    ∀ᵐ x ∂weighted ρ, commonRestrictedScoreSource Q χ x ≤
      B.indicator (fun y => (1/(400*l)+(7/3)*E)*Q.weight y+l^3*commonFixedScoreMajorant Q y) x := by
  filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1,
    (Filter.eventually_all_finset Q.indices).2 (fun i _ => commonObstacle_fixed_score_upper (Q.component i) hl)] with x hx hAx hUpper
  rcases hχ x hx with ⟨hχ₀,hχ₁,hχG,hχL⟩
  by_cases hB : x ∈ B
  · rw [indicator_of_mem hB]
    let O := Q.component
    let Y i := obstacleWeightedGrad (O i).b p (O i).u x
    let F i := obstacleStressExpression (O i).b p h (O i).u x
    let H i := commonObstacleFixedMajorant (O i) x
    have hW i : 0 ≤ (O i).weight x := obstacleWeight_nonneg _ _ _
    have hH i : 0 ≤ H i := by unfold H commonObstacleFixedMajorant; positivity
    have hZero (i : ι) (hi : (O i).weight x = 0) : Y i = 0 := by
      change (max (weightedH2Value p (O i).u x-(O i).b) 0)^4 = 0 at hi
      have hz := eq_zero_of_pow_eq_zero hi
      simp [Y,obstacleWeightedGrad,hz]
    have hPoint (i : ι) (hi : i ∈ Q.indices) :
        χ x*F i+(O i).weight x*Lop A χ x-2*⟪Y i,A x (gradS χ x)⟫_ℝ ≤
          (1/(400*l)+(7/3)*E)*(O i).weight x+l^3*H i := by
      have hF := mul_le_mul_of_nonneg_left (hUpper i hi) hχ₀
      have hL := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hχL) (hW i)
      have hPair := cutoff_stress_young hAx.2.1 hAx.2.2.1 hAx.2.2.2.1 hχ₀ (hW i) hE (Y i)
        (gradS χ x) (hZero i) hχG
      have hV : χ x*((O i).weight x/(400*l)+l^3*H i) ≤
          (O i).weight x/(400*l)+l^3*H i :=
        mul_le_of_le_one_left (add_nonneg (div_nonneg (hW i) (by positivity))
          (mul_nonneg (pow_nonneg hl.le _) (hH i))) hχ₁
      change χ x*F i ≤ χ x*((O i).weight x/(400*l)+l^3*H i-
        (3/4)*(⟪A x (Y i),Y i⟫_ℝ/(O i).weight x)) at hF
      rw [show (1/(400*l)+(7/3)*E)*(O i).weight x =
        (O i).weight x/(400*l)+(7/3)*E*(O i).weight x by ring]
      linarith only [hF,hL,hPair,hV]
    have hL : commonRestrictedScoreSource Q χ x =
        ∑ i ∈ Q.indices, Q.c i*(χ x*F i+(O i).weight x*Lop A χ x-2*⟪Y i,A x (gradS χ x)⟫_ℝ) := by
      unfold commonRestrictedScoreSource commonStressSource CommonPhysicalSources.weight commonWeight commonGradient
      change χ x*(∑ i ∈ Q.indices,Q.c i*F i)+(∑ i ∈ Q.indices,Q.c i*(O i).weight x)*Lop A χ x-
        2*⟪∑ i ∈ Q.indices,Q.c i • Y i,A x (gradS χ x)⟫_ℝ = _
      rw [sum_inner,Finset.mul_sum,Finset.sum_mul]
      simp only [real_inner_smul_left,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hL]
    refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hPoint i hi) (Q.positive i hi).le).trans_eq ?_
    unfold CommonPhysicalSources.weight commonWeight commonFixedScoreMajorant
    change (∑ i ∈ Q.indices,Q.c i*((1/(400*l)+(7/3)*E)*(O i).weight x+l^3*H i)) =
      (1/(400*l)+(7/3)*E)*(∑ i ∈ Q.indices,Q.c i*(O i).weight x)+l^3*(∑ i ∈ Q.indices,Q.c i*H i)
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by ring
  · obtain ⟨h₁,h₂,h₃⟩ := hSupport x hx hB
    simp [indicator_of_notMem hB,commonRestrictedScoreSource,h₁,h₂,h₃]

end YauGap.Recovery
