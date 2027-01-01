module

public import Gap.Moving.ObstacleMassBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The graph energy in the Bellman estimate is the integral of the
same weak gradient in the actual quartic's derivative budget. -/
theorem graph_stress_energy_identity (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) :
    ⟪weightedH2L p A h.2.1.continuous u,weightedH2Value p u⟫_ℝ =
      ∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let D := weightedH2Gradient p
  obtain ⟨C,hC⟩ := norm_ae_bounded_round h.2.2.1.2.1 h.2.1.continuous.continuousOn
  let T := (lpFiber A h.2.1.continuous.aestronglyMeasurable C hC).comp D
  have hD (v : RoundDomain n) : ⟪T v,D v⟫_ℝ =
      ∫ x, ⟪A x (roundH2Gradient v x),roundH2Gradient v x⟫_ℝ ∂weighted ρ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [lpFiber_ae A h.2.1.continuous.aestronglyMeasurable C hC (D v),
      weightedH2Gradient_ae p v] with x hx hd
    change ⟪T v x,D v x⟫_ℝ = _
    rw [show T v x = A x (D v x) from hx,show D v x = roundH2Gradient v x from hd]
  rw [← hD]
  let K : Set (RoundDomain n) := {v | ⟪L v,V v⟫_ℝ = ⟪T v,D v⟫_ℝ}
  have hK : IsClosed K := isClosed_eq
    (L.continuous.inner V.continuous) (T.continuous.inner D.continuous)
  change u ∈ K
  apply closure_minimal _ hK (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f,rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  have h₁ : ⟪L z,V z⟫_ℝ = mixedEnergy (weighted ρ) A f.val f.val := by
    rw [mixedEnergy_eq_integral_Lop hn h hf hf, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,weightedH2Value_smooth_ae p hf] with x hx hy
    change ⟪L z x,V z x⟫_ℝ = _
    rw [hx,hy]
    rfl
  have h₂ : ⟪T z,D z⟫_ℝ = mixedEnergy (weighted ρ) A f.val f.val := by
    rw [L2.inner_def,mixedEnergy]
    apply integral_congr_ae
    filter_upwards [lpFiber_ae A h.2.1.continuous.aestronglyMeasurable C hC (D z),
      weightedH2Gradient_smooth_ae p hf,h.2.2.1.2.2.2.1] with x hTx hDx hAx
    change ⟪T z x,D z x⟫_ℝ = _
    rw [show T z x = A x (D z x) from hTx,show D z x = gradS f.val x from hDx]
    have hProj : A x (gradS f.val x) = A x (gradient f.val x) :=
      DFunLike.congr_fun (comp_proj_of_annihilates hAx.1) _
    rw [hProj,hAx.2.1,hProj,hAx.2.1]
  exact h₁.trans h₂.symm

/-- The single obstacle supplied by the actual Bellman equation satisfies
both the energy estimate and all mass, strain and weak-source budgets. -/
theorem heat_obstacle_linked_budget (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hK : 0 ≤ K) (q qX : RoundDomain n)
    (hqX : weightedH2Value p qX = weightedH2X p h.1.continuous s q)
    (hq : ⟪weightedH2L p A h.2.1.continuous q,weightedH2Value p q⟫_ℝ ≤ K)
    (hq' : ⟪weightedH2L p A h.2.1.continuous qX,weightedH2Value p qX⟫_ℝ ≤ K)
    (hX : ‖weightedH2X p h.1.continuous s q‖^2 ≤ K)
    (hq₀ : ‖weightedH2Value p q‖^2 ≤ K)
    (hq₁ : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M) :
    ∃ u : RoundDomain n,
      (∀ᵐ x ∂weighted ρ,
        max (obstacleY p h ε u x-weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
          (obstacleZ p h s ε u x-obstacleZ p h s ε q x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ weightedH2Value p q x) ∧
      (‖weightedH2Value p (q-u)‖^2+ε*s*‖(q-u).val.2.1‖^2+
        ε*⟪weightedH2L p A h.2.1.continuous u,weightedH2Value p u⟫_ℝ+
        ε^2*⟪weightedH2L p A h.2.1.continuous u,weightedH2X p h.1.continuous s u⟫_ℝ ≤ 9*ε*K) ∧
      let W := obstacleWeight b (weightedH2Value p u)
      let LW := obstacleStressExpression b p h u
      (∀ᵐ x ∂weighted ρ, W x ≤ M^4) ∧
      (∫ x, W x ∂weighted ρ) ≤ M^2*K ∧
      (∫ x, obstacleRelativeEnergy b p A u x ∂weighted ρ) ≤ 144*M^2*K ∧
      (∫ x, |LW x| ∂weighted ρ) ≤ (8*Real.exp 2/ε)*M^2*K := by
  obtain ⟨u,hu,hlu,hE⟩ := heat_obstacle_energy hn p h hs hε hε₁ hK q qX hqX hq hq' hX
  refine ⟨u,hu,hlu,hE,actual_obstacle_mass_budget hn p h hs hε hb hM u q hq₁ hq₀ hu ?_⟩
  rw [← graph_stress_energy_identity hn p h u]
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let V := weightedH2Value p
  have hpos := weighted_value_pair_nonneg hn p h hs.le u
  have hC := weighted_cross_ge_half hn p h hs u
  have hPe : 0 ≤ ⟪L u,X u⟫_ℝ := (div_nonneg hpos.2 (by norm_num)).trans hC
  have hP₁ := sq_nonneg ‖V (q-u)‖
  have hP₂ := mul_nonneg (mul_nonneg hε.le hs.le) (sq_nonneg ‖(q-u).val.2.1‖)
  have hP₃ := mul_nonneg (sq_nonneg ε) hPe
  apply le_of_mul_le_mul_left _ hε
  change ‖V (q-u)‖^2+ε*s*‖(q-u).val.2.1‖^2+ε*⟪L u,V u⟫_ℝ+ε^2*⟪L u,X u⟫_ℝ ≤ _ at hE
  nlinarith only [hE,hP₁,hP₂,hP₃]

end YauGap.Moving
