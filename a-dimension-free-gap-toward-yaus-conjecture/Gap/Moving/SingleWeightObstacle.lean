module

public import Gap.Moving.ObstacleLinkedBudget

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving
open YauGap.Selection YauGap.Geometry

/-- The precise input budget of Proposition 7.1 in the true weak
spherical graph. The graph representative of (Xq) is explicit. -/
def singleWeightEnergy {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) (s : ℝ) (q qX y : RoundDomain n) : ℝ :=
  ‖weightedH2Value p q‖^2+‖weightedH2Value p qX‖^2+
    ⟪weightedH2L p A pair.2.1.continuous q,weightedH2Value p q⟫_ℝ+
    ⟪weightedH2L p A pair.2.1.continuous qX,weightedH2Value p qX⟫_ℝ+
    ⟪weightedH2L p A pair.2.1.continuous y,weightedH2Value p y⟫_ℝ+s*‖roundH2Gradient y‖^2

set_option maxHeartbeats 1600000 in
/-- Construct the unique obstacle with the original forcing before the
quartic threshold is chosen. -/
theorem single_weight_obstacle {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (q qX y : RoundDomain n)
    (hX : weightedH2Value p qX = weightedH2X p pair.1.continuous s q)
    (hK : singleWeightEnergy p pair s q qX y ≤ K) :
    let V := weightedH2Value p
    let L := weightedH2L p A pair.2.1.continuous
    let X := weightedH2X p pair.1.continuous s
    0 ≤ K ∧ ‖V q‖^2 ≤ K ∧ s*‖roundH2Gradient y‖^2 ≤ K ∧
      ⟪V y,L y⟫_ℝ+⟪V q,L q⟫_ℝ ≤ K ∧
    ∃ u : RoundDomain n,
      (∀ᵐ x ∂weighted ρ,
        max (obstacleY p pair ε u x-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) x)
          (obstacleZ p pair s ε u x-obstacleZ p pair s ε q x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, V u x ≤ V q x) ∧
      (‖V (q-u)‖^2+ε*s*‖(q-u).val.2.1‖^2+ε*⟪L u,V u⟫_ℝ+ε^2*⟪L u,X u⟫_ℝ ≤ 9*ε*K) ∧
      (∫ x,⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K := by
  intro V L X
  have hPos (f : RoundDomain n) : 0 ≤ ⟪L f,V f⟫_ℝ :=
    (real_inner_comm (L f) (V f)) ▸ (weighted_value_pair_nonneg hn p pair hs.le f).1
  have hY : 0 ≤ s*‖roundH2Gradient y‖^2 := mul_nonneg hs.le (sq_nonneg _)
  change ‖V q‖^2+‖V qX‖^2+⟪L q,V q⟫_ℝ+⟪L qX,V qX⟫_ℝ+⟪L y,V y⟫_ℝ+
    s*‖roundH2Gradient y‖^2 ≤ K at hK
  have hp₁ := sq_nonneg ‖V q‖
  have hp₂ := sq_nonneg ‖V qX‖
  have hK₀ : 0 ≤ K := by linarith only [hK,hp₁,hp₂,hPos q,hPos qX,hPos y,hY]
  have hvq : ‖V q‖^2 ≤ K := by linarith only [hK,hp₂,hPos q,hPos qX,hPos y,hY]
  have hy : s*‖roundH2Gradient y‖^2 ≤ K := by linarith only [hK,hp₁,hp₂,hPos q,hPos qX,hPos y]
  have hq : ⟪L q,V q⟫_ℝ ≤ K := by linarith only [hK,hp₁,hp₂,hPos qX,hPos y,hY]
  have hqX : ⟪L qX,V qX⟫_ℝ ≤ K := by linarith only [hK,hp₁,hp₂,hPos q,hPos y,hY]
  have hXq : ‖X q‖^2 ≤ K := by rw [← hX]; linarith only [hK,hp₁,hPos q,hPos qX,hPos y,hY]
  have hE : ⟪V y,L y⟫_ℝ+⟪V q,L q⟫_ℝ ≤ K := by
    rw [real_inner_comm (L y),real_inner_comm (L q)]
    linarith only [hK,hp₁,hp₂,hPos qX,hY]
  obtain ⟨u,hu,huq,huE⟩ := heat_obstacle_energy hn p pair hs hε hε₁ hK₀ q qX hX hq hqX hXq
  refine ⟨hK₀,hvq,hy,hE,u,hu,huq,huE,?_⟩
  rw [← graph_stress_energy_identity hn p pair u]
  have hLX : 0 ≤ ⟪L u,X u⟫_ℝ :=
    (div_nonneg (weighted_value_pair_nonneg hn p pair hs.le u).2 (by norm_num)).trans
      (weighted_cross_ge_half hn p pair hs u)
  have hug := mul_nonneg (mul_nonneg hε.le hs.le) (sq_nonneg ‖(q-u).val.2.1‖)
  apply le_of_mul_le_mul_left _ hε
  change ‖V (q-u)‖^2+ε*s*‖(q-u).val.2.1‖^2+ε*⟪L u,V u⟫_ℝ+ε^2*⟪L u,X u⟫_ℝ ≤ _ at huE
  nlinarith only [huE,sq_nonneg ‖V (q-u)‖,hug,mul_nonneg (sq_nonneg ε) hLX]

end YauGap.Moving
