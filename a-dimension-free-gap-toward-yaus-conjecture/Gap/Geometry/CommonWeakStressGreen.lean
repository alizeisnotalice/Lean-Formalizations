module

public import Gap.Angular.ActualCommonWeightHOne
public import Gap.Moving.WeakObstacleTestLimit
public import Gap.Moving.UniformJetMeasurable
public import Gap.Moving.ObstacleMassBudget

/-! # Weak Green formula and total variation for the actual common source -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonStressSource (S : CommonPhysicalSources hn p pair s ι) (x : Amb n) : ℝ :=
  ∑ i ∈ S.indices,S.c i*obstacleStressExpression (S.component i).b p pair (S.component i).u x

theorem commonComponent_value_bound (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s) (i : ι) :
    ∀ᵐ x ∂weighted ρ, weightedH2Value p (S.component i).u x ≤ (S.component i).M := by
  let O := S.component i
  filter_upwards [obstacle_solution_below hn p pair hs O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hM
  exact hx.trans ((le_abs_self _).trans hM)

theorem commonStressSource_integrable (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s) :
    Integrable (commonStressSource S) (weighted ρ) := by
  let F i := obstacleStressExpression (S.component i).b p pair (S.component i).u
  have hF (i : ι) : Integrable (F i) (weighted ρ) :=
    obstacleStressExpression_integrable p pair (S.component i).u (S.component i).b
      (S.component i).M (commonComponent_value_bound S hs i)
  exact (integrable_finsetSum S.indices fun i _ => (hF i).const_mul (S.c i)).congr
    (ae_of_all _ fun x => by simp only [commonStressSource,F])

theorem commonStressSource_variation (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    (K : ι → ℝ) (hK : ∀ i ∈ S.indices, ‖weightedH2Value p (S.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ S.indices, (∫ x,⟪A x (roundH2Gradient (S.component i).u x),
      roundH2Gradient (S.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i) :
    (∫ x,|commonStressSource S x| ∂weighted ρ) ≤
      ∑ i ∈ S.indices,S.c i*((8*Real.exp 2/(S.component i).ε)*(S.component i).M^2*K i) := by
  let F i := obstacleStressExpression (S.component i).b p pair (S.component i).u
  have hF (i : ι) : Integrable (F i) (weighted ρ) :=
    obstacleStressExpression_integrable p pair (S.component i).u (S.component i).b
      (S.component i).M (commonComponent_value_bound S hs.le i)
  let G i x := S.c i*|F i x|
  have hG (i : ι) : Integrable (G i) (weighted ρ) := (hF i).abs.const_mul _
  calc
    _ ≤ ∫ x,∑ i ∈ S.indices,G i x ∂weighted ρ := by
      have hI : Integrable (fun x => ∑ i ∈ S.indices,G i x) (weighted ρ) :=
        integrable_finsetSum S.indices fun i _ => hG i
      apply integral_mono_ae (commonStressSource_integrable S hs.le).abs hI
      refine ae_of_all _ fun x => ?_
      unfold commonStressSource
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul,abs_of_nonneg (S.positive i hi).le]
    _ = ∑ i ∈ S.indices,S.c i*(∫ x,|F i x| ∂weighted ρ) := by
      rw [integral_finsetSum _ (fun i _ => hG i)]
      simp_rw [G,integral_const_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      let O := S.component i
      exact mul_le_mul_of_nonneg_left (actual_obstacle_mass_budget hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg
        O.u O.q O.source_bound (hK i hi) O.obstacle_eq (hE i hi)).2.2.2 (S.positive i hi).le

theorem commonStressSource_weakGreen (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s)
    {F : Amb n → ℝ} {G : Amb n → Amb n}
    (hApprox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |F x-f x| ≤ δ ∧ ‖G x-gradS f x‖ ≤ δ) :
    (∫ x,⟪commonGradient S x,A x (G x)⟫_ℝ ∂weighted ρ) =
      ∫ x,commonStressSource S x*F x ∂weighted ρ := by
  let τ := weighted ρ
  let U i := obstacleWeightedGrad (S.component i).b p (S.component i).u
  let L i := obstacleStressExpression (S.component i).b p pair (S.component i).u
  let V x := A x (G x)
  have hτ := pair.2.2.1.2.1
  have hG := (uniform_jet_aestronglyMeasurable hτ hApprox).2
  have hF := (uniform_jet_aestronglyMeasurable hτ hApprox).1
  obtain ⟨B,hB,hBd⟩ := uniform_jet_bounded hApprox
  have hF₀ : ∀ᵐ x ∂τ, ‖F x‖ ≤ B :=
    hτ.mono fun x hx => by simpa only [Real.norm_eq_abs] using (hBd x hx).1
  have hV : AEStronglyMeasurable V τ :=
    (show Continuous (fun q : End n × Amb n => q.1 q.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (pair.2.1.continuous.aestronglyMeasurable.prodMk hG)
  obtain ⟨C,hC⟩ := norm_ae_bounded_round hτ pair.2.1.continuous.continuousOn
  have hV₀ : ∀ᵐ x ∂τ, ‖V x‖ ≤ (max C 0)*B := by
    filter_upwards [hτ,hC] with x hx hCx
    exact ((A x).le_opNorm _).trans (mul_le_mul (hCx.trans (le_max_left _ _))
      (hBd x hx).2 (norm_nonneg _) (le_max_right _ _))
  have hIntU (i : ι) : Integrable (fun x => S.c i*⟪U i x,V x⟫_ℝ) τ := by
    have hU : Integrable (U i) τ := obstacleWeightedGrad_integrable p pair (S.component i).u
      (commonComponent_value_bound S hs i)
    have hI : Integrable (fun x => ⟪U i x,V x⟫_ℝ) τ := by
      refine (hU.norm.const_mul ((max C 0)*B)).mono'
        (hU.aestronglyMeasurable.inner hV) ?_
      filter_upwards [hV₀] with x hx
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hx
        (norm_nonneg _)).trans_eq (mul_comm _ _))
    exact hI.const_mul _
  have hIntL (i : ι) : Integrable (fun x => S.c i*(L i x*F x)) τ :=
    ((obstacleStressExpression_integrable p pair (S.component i).u (S.component i).b
      (S.component i).M (commonComponent_value_bound S hs i)).mul_bdd hF hF₀).const_mul _
  have hLeft (x : Amb n) : ⟪commonGradient S x,V x⟫_ℝ =
      ∑ i ∈ S.indices,S.c i*⟪U i x,V x⟫_ℝ := by
    unfold commonGradient
    rw [sum_inner]
    simp_rw [real_inner_smul_left,U]
  have hRight (x : Amb n) : commonStressSource S x*F x = ∑ i ∈ S.indices,S.c i*(L i x*F x) := by
    unfold commonStressSource
    rw [Finset.sum_mul]
    simp_rw [mul_assoc,L]
  change (∫ x,⟪commonGradient S x,V x⟫_ℝ ∂τ) = ∫ x,commonStressSource S x*F x ∂τ
  simp_rw [hLeft,hRight]
  rw [integral_finsetSum _ (fun i _ => hIntU i),integral_finsetSum _ (fun i _ => hIntL i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [integral_const_mul]
  exact congrArg (S.c i * ·) (weak_obstacle_first_green_approx hn p pair (S.component i).u
    (S.component i).b (S.component i).M (commonComponent_value_bound S hs i) hApprox)

end YauGap.Geometry
