module

public import Gap.Geometry.CommonM6MassCosts

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

private theorem common_m6_component_coeff_bounds (a b M₀ : ℝ) (D : ℝ≥0) (D₃ D₀ ε bᵢ M : ℝ) :
    let C := commonM6ComponentCoeff a b M₀ D D₃ D₀ ε bᵢ M
    let L := commonBandLength 1 64
    let N := commonM6CurlCoeff bᵢ M
    commonM6TimeCoeff ε M ≤ C ∧ commonM6LinearCoeff a b M₀ D ε M ≤ C ∧
      145*M^2 ≤ C ∧ (L*145+1)*M^2 ≤ C ∧
      Real.sqrt D₃*Real.sqrt N ≤ C ∧
      D₀*Real.sqrt (L*N+M^2) ≤ C := by
  intro C L N
  have h₁ := abs_nonneg (commonM6TimeCoeff ε M)
  have h₂ := abs_nonneg (commonM6LinearCoeff a b M₀ D ε M)
  have h₃ : 0 ≤ (145:ℝ)*M^2 := by positivity
  have h₄ : 0 ≤ |L*145+1| * M^2 := by positivity
  have h₅ : 0 ≤ Real.sqrt D₃*Real.sqrt N := by positivity
  have h₆ : 0 ≤ |D₀| * Real.sqrt (L*N+M^2) := by positivity
  have h₇ := mul_le_mul_of_nonneg_right (le_abs_self (L*145+1)) (sq_nonneg M)
  have h₈ := mul_le_mul_of_nonneg_right (le_abs_self D₀) (Real.sqrt_nonneg (L*N+M^2))
  unfold C commonM6ComponentCoeff
  exact ⟨by linarith only [le_abs_self (commonM6TimeCoeff ε M),h₂,h₃,h₄,h₅,h₆],
    by linarith only [le_abs_self (commonM6LinearCoeff a b M₀ D ε M),h₁,h₃,h₄,h₅,h₆],
    by linarith only [h₁,h₂,h₄,h₅,h₆],
    by linarith only [h₇,h₁,h₂,h₃,h₅,h₆],
    by linarith only [h₁,h₂,h₃,h₄,h₆],
    by linarith only [h₈,h₁,h₂,h₃,h₄,h₅]⟩

set_option maxHeartbeats 3500000 in
/-- The two positive component sums of §8 imply all the physical
budget inequalities of the gradient estimate. No factor depends on the
number of summands. -/
theorem common_m6_budget_of_summability (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T a b M₀ : ℝ} (hT : T ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hM₀ : 0 ≤ M₀)
    (D : ℝ≥0) (D₃ D₀ : ι → ℝ) (hD₀ : ∀ i ∈ X.indices, 0 ≤ D₀ i)
    (y : ι → RoundDomain n) (K : ι → ℝ)
    (hε₁ : ∀ i ∈ X.indices, (X.component i).ε ≤ 1)
    (hY : ∀ i ∈ X.indices, weightedH2Value p (X.component i).q = weightedH2X p pair.1.continuous s (y i))
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    (hL : ∀ i ∈ X.indices, ⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
      ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ ≤ K i)
    (hY' : ∀ i ∈ X.indices, s*‖roundH2Gradient (y i)‖^2 ≤ K i)
    {K₀ : ℝ} :
    let C i := commonM6ComponentCoeff a b M₀ D (D₃ i) (D₀ i)
      (X.component i).ε (X.component i).b (X.component i).M
    (∑ i ∈ X.indices,X.c i*(C i*K i)) ≤ K₀ →
    (∑ i ∈ X.indices,Real.sqrt (X.c i)*C i*Real.sqrt (K i)) ≤ Real.sqrt K₀ →
    CommonM6Budget X a b T M₀ D D₃ D₀ y K K₀ := by
  intro C hSum hNorm
  let W := ∑ i ∈ X.indices,X.c i*((X.component i).M^2*K i)
  let L := commonBandLength 1 64
  let N i := commonM6CurlCoeff (X.component i).b (X.component i).M
  let G i := commonComponentGlobalCurlBudget X T y i
  let V i := L*G i+s*(∫ x,(X.component i).weight x ∂weighted ρ)
  let Z := ∑ i ∈ X.indices, Real.sqrt (X.c i)*Real.sqrt (D₃ i)*Real.sqrt (G i)
  have hKi i hi : 0 ≤ K i := (sq_nonneg _).trans (hK i hi)
  have hCi i : 0 ≤ C i := commonM6ComponentCoeff_nonneg _ _ _ _ _ _ _ _ _
  have hK₀ : 0 ≤ K₀ := (Finset.sum_nonneg fun i hi => mul_nonneg (X.positive i hi).le
    (mul_nonneg (hCi i) (hKi i hi))).trans hSum
  have hL₀ : 0 ≤ L := commonBandLength_nonneg (by norm_num) (by norm_num)
  have hC i := common_m6_component_coeff_bounds a b M₀ D (D₃ i) (D₀ i) (X.component i).ε
    (X.component i).b (X.component i).M
  have hComp i hi := common_m6_component_costs X hs hT y K i (hY i hi) (hK i hi) (hE i hi) (hL i hi) (hY' i hi)
  obtain ⟨hMass,hF,hF'⟩ := common_m6_fisher_mass_bounds X hs K hK (fun i hi => (hComp i hi).2.1)
  have hLin (K' : ι → ℝ) (hK' : ∀ i ∈ X.indices,K' i ≤ C i) :
      (∑ i ∈ X.indices,X.c i*(K' i*K i)) ≤ K₀ :=
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK' i hi) (hKi i hi))
      (X.positive i hi).le).trans hSum
  have hT' := common_m6_time_budget X hs K hε₁ hK (fun i hi => (hComp i hi).2.1)
  have hL' := common_m6_linear_budget X hs ha hab hM₀ D K hK (fun i hi => (hComp i hi).2.2.1)
  have hSq := Real.sqrt_nonneg s
  have hS (F : ι → ℝ) (hF : ∀ i ∈ X.indices,F i ≤ C i) :
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*F i*Real.sqrt (K i)) ≤ Real.sqrt K₀ :=
    (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF i hi) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)).trans hNorm
  have hGr (i : ι) (hi : i ∈ X.indices) : Real.sqrt (G i) ≤ Real.sqrt s*(Real.sqrt (N i)*Real.sqrt (K i)) := by
    have hB : 0 ≤ N i := by unfold N commonM6CurlCoeff; positivity
    have hh : G i ≤ s*(N i*K i) := ((hComp i hi).2.2.2).trans_eq (by unfold N; ring)
    simpa only [Real.sqrt_mul hs.le,Real.sqrt_mul hB] using Real.sqrt_le_sqrt hh
  have hVr (i : ι) (hi : i ∈ X.indices) : Real.sqrt (V i) ≤ Real.sqrt s*(Real.sqrt (L*N i+(X.component i).M^2)*Real.sqrt (K i)) := by
    have hB : 0 ≤ N i := by unfold N commonM6CurlCoeff; positivity
    have hB' := add_nonneg (mul_nonneg hL₀ hB) (sq_nonneg (X.component i).M)
    have hh : V i ≤ s*((L*N i+(X.component i).M^2)*K i) :=
      (add_le_add (mul_le_mul_of_nonneg_left (hComp i hi).2.2.2 hL₀)
        (mul_le_mul_of_nonneg_left (hComp i hi).1 hs.le)).trans_eq (by unfold N; ring)
    simpa only [Real.sqrt_mul hs.le,Real.sqrt_mul hB'] using Real.sqrt_le_sqrt hh
  have hZ : Z ≤ Real.sqrt (s*K₀) := by
    rw [Real.sqrt_mul hs.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hS (fun i => Real.sqrt (D₃ i)*Real.sqrt (N i))
      (fun i _ => (hC i).2.2.2.2.1)) hSq)
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (hGr i hi) (mul_nonneg (Real.sqrt_nonneg (X.c i)) (Real.sqrt_nonneg (D₃ i)))).trans_eq (by ring)
  have hZ₀ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => by positivity
  have hZ₂ := pow_le_pow_left₀ hZ₀ hZ 2
  rw [Real.sq_sqrt (mul_nonneg hs.le hK₀)] at hZ₂
  have hV : (∑ i ∈ X.indices,D₀ i*Real.sqrt (X.c i)*Real.sqrt (V i)) ≤ Real.sqrt (s*K₀) := by
    rw [Real.sqrt_mul hs.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hS (fun i => D₀ i*Real.sqrt (L*N i+(X.component i).M^2)) (fun i _ => (hC i).2.2.2.2.2)) hSq)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (hVr i hi) (mul_nonneg (hD₀ i hi) (Real.sqrt_nonneg (X.c i)))).trans_eq (by ring)
  have hF₀ : 145*W ≤ K₀ := by
    have he : 145*W = ∑ i ∈ X.indices,X.c i*(145*(X.component i).M^2*K i) := by
      unfold W
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact hLin _ (fun i _ => (hC i).2.2.1)
  have hF₁ : s*L*(∫ x,commonFisherBase X x ∂weighted ρ)+s*(∫ x,X.weight x ∂weighted ρ) ≤ s*K₀ := by
    have he : s*L*(145*W)+s*W = s*(∑ i ∈ X.indices,X.c i*((L*145+1)*(X.component i).M^2*K i)) := by
      unfold W
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (add_le_add (mul_le_mul_of_nonneg_left hF' (mul_nonneg hs.le hL₀))
      (mul_le_mul_of_nonneg_left hMass hs.le)).trans (he.le.trans
        (mul_le_mul_of_nonneg_left (hLin _ (fun i _ => (hC i).2.2.2.1)) hs.le))
  exact ⟨hT'.trans (hLin _ (fun i _ => (hC i).1)),
    hL'.trans (mul_le_mul_of_nonneg_left (hLin _ (fun i _ => (hC i).2.1)) hs.le),
    hZ₂,hV,mul_le_mul_of_nonneg_left (hF.trans hF₀) hs.le,hF₁⟩

end YauGap.Geometry
