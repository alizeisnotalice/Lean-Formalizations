module

public import Gap.Angular.MaskPairings

@[expose] public section

namespace YauGap

variable {ι : Type*} [Fintype ι]

/-- Bilinear averaging with the finite symmetric Markov edge weights. -/
def markovTablePair (K : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * a i * b j

theorem markovTablePair_comm (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i)
    (a b : ι → ℝ) : markovTablePair K a b = markovTablePair K b a := by
  unfold markovTablePair
  rw [Finset.sum_comm (f := fun i j ↦ K i j * a i * b j)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK j i]
  ring

theorem markovTable_gap_bound (K : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ K i j)
    (hK : ∀ i j, K i j = K j i) (a : ι → ℝ) :
    (∑ i, ∑ j, K i j * (a i - a j)^2) ≤ 4 * ∑ i, (∑ j, K i j) * (a i)^2 := by
  have hSwap :
      (∑ i, ∑ j, K i j * (a j)^2) = ∑ i, ∑ j, K i j * (a i)^2 := by
    rw [Finset.sum_comm (f := fun i j ↦ K i j * (a j)^2)]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
      congrArg (fun z : ℝ ↦ z*(a i)^2) (hK j i)))
  calc
    _ ≤ ∑ i, ∑ j, (2*(K i j*(a i)^2) + 2*(K i j*(a j)^2)) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have h := mul_le_mul_of_nonneg_left
        (show (a i-a j)^2 ≤ 2*(a i)^2+2*(a j)^2 by nlinarith only [sq_nonneg (a i+a j)])
        (hn i j)
      linarith only [h]
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,hSwap,← Finset.sum_mul]
      ring

theorem dyadicMarkovTable_pair_error (K : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ K i j)
    (hK : ∀ i j, K i j = K j i) (a : ι → ℝ)
    {χ : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L χ) (hsupport : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) :
    let aS i := a i * (∑ l ∈ S, (cutoffMultiplier χ j l (a i))^2)
    let f l i := amplitudeMask χ j l (a i)
    |(∑ l ∈ S, markovTablePair K (f l) (f l)) - markovTablePair K aS a| ≤
      (80 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ∑ i, (∑ k, K i k) * (a i)^2 := by
  dsimp only
  let D (i : ι) := ∑ l ∈ S, (cutoffMultiplier χ j l (a i))^2
  let aS (i : ι) := a i * D i
  let f (l : ℤ) (i : ι) := amplitudeMask χ j l (a i)
  let err (i k : ι) := (∑ l ∈ S, f l i * f l k) - (a i*a k/2) * (D i+D k)
  let C := (20 * (L : ℝ)^2 / (j * (Real.log 2)^2))
  have hC : 0 ≤ C := by unfold C; positivity
  have hE (i k : ι) : |err i k| ≤ C*(a i-a k)^2 :=
    amplitudeMask_pairing_error_le hL hsupport hj S (a i) (a k)
  have hAvg :
      (∑ i, ∑ k, K i k * ((a i*a k/2)*(D i+D k))) = markovTablePair K aS a := by
    have hI (i k : ι) : K i k * ((a i*a k/2)*(D i+D k)) =
        (1/2) * (K i k * aS i * a k) + (1/2) * (K i k * a i * aS k) := by
      unfold aS
      ring
    simp only [hI,Finset.sum_add_distrib,← Finset.mul_sum]
    change (1/2)*markovTablePair K aS a + (1/2)*markovTablePair K a aS = _
    rw [markovTablePair_comm K hK a aS]
    ring
  have hFull : (∑ l ∈ S, markovTablePair K (f l) (f l)) - markovTablePair K aS a =
      ∑ i, ∑ k, K i k * err i k := by
    rw [← hAvg]
    unfold markovTablePair err
    simp only [mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm (f := fun l i ↦ ∑ k, K i k*f l i*f l k)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm (f := fun l k ↦ K i k*f l i*f l k)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.mul_sum,mul_assoc]
  change |(∑ l ∈ S, markovTablePair K (f l) (f l)) - markovTablePair K aS a| ≤ _
  rw [hFull]
  calc
    _ ≤ ∑ i, ∑ k, K i k * |err i k| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp only [abs_mul,abs_of_nonneg (hn i _)]
    _ ≤ ∑ i, ∑ k, K i k * (C*(a i-a k)^2) :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hE i k) (hn i k))
    _ = C * ∑ i, ∑ k, K i k * (a i-a k)^2 := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun k _ ↦ by ring)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (markovTable_gap_bound K hn hK a) hC
      convert hh using 1
      unfold C
      ring

end YauGap
