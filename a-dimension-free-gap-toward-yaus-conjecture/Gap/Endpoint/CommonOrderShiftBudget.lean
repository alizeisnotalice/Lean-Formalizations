module

public import Gap.Endpoint.DyadicTailBudget
public import Gap.Endpoint.ObstacleApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Finset

private def amplitudeTailEmbedding (i : ℕ) : ℕ ↪ ℕ :=
  ⟨fun d => i+d,fun _ _ h => Nat.add_left_cancel h⟩

private theorem amplitude_tail_subset (i N : ℕ) :
    Ico i N ⊆ (range N).map (amplitudeTailEmbedding i) := by
  intro l hl
  obtain ⟨hl₀,hl₁⟩ := mem_Ico.mp hl
  exact mem_map.mpr ⟨l-i,mem_range.mpr (by omega),by change i+(l-i)=l; omega⟩

/-- Summing the actual linear cost over retained amplitude labels
pays a universal geometric factor for all higher labels. -/
theorem dyadic_common_linear_tail (I : Finset ℕ) (N : ℕ) (K : ℕ → ℝ) (hK : ∀ l, 0 ≤ K l)
    {B : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ L : Finset ℕ, (∑ l ∈ L,(amplitudeLevel l)^2*K l) ≤ B) :
    (∑ i ∈ I,(amplitudeLevel i)^2*(∑ l ∈ Ico i N,K l)) ≤ 2*B := by
  calc
    _ ≤ ∑ i ∈ I, ∑ d ∈ range N,((1/2:ℝ)^d)^2*((amplitudeLevel (i+d))^2*K (i+d)) := by
      apply sum_le_sum
      intro i hi
      have he : (∑ l ∈ Ico i N,K l) ≤ ∑ d ∈ range N,K (i+d) := by
        have h := sum_le_sum_of_subset_of_nonneg (amplitude_tail_subset i N) (fun l _ _ => hK l)
        rw [sum_map] at h
        exact h
      calc
        _ ≤ (amplitudeLevel i)^2*(∑ d ∈ range N,K (i+d)) :=
          mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro d hd
          nth_rw 1 [amplitudeLevel_add_shift i d]
          ring
    _ = ∑ d ∈ range N,((1/2:ℝ)^d)^2*
        (∑ i ∈ I,(amplitudeLevel (i+d))^2*K (i+d)) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ d ∈ range N,(1/2:ℝ)^d*B := by
      apply sum_le_sum
      intro d hd
      have hRow := hQ (I.map ⟨fun i => i+d,fun _ _ h => Nat.add_right_cancel h⟩)
      simp only [sum_map] at hRow
      have hp : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpN : 0 ≤ (1/2:ℝ)^d := by positivity
      have hSq : ((1/2:ℝ)^d)^2 ≤ (1/2:ℝ)^d := by nlinarith only [mul_nonneg hpN (sub_nonneg.mpr hp)]
      exact (mul_le_mul_of_nonneg_left hRow (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hSq hB)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa using finite_dyadic_shift_weight (range N) 0 (fun _ _ => Nat.zero_le _)) hB

/-- The corresponding square of the sum of square roots pays the same
dyadic shifts before the dimension-free square is taken. -/
theorem dyadic_common_root_tail (I : Finset ℕ) (N : ℕ) (K : ℕ → ℝ) (hK : ∀ l, 0 ≤ K l)
    {B : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ L : Finset ℕ, (∑ l ∈ L,(amplitudeLevel l)^2*K l) ≤ B) :
    (∑ i ∈ I,(amplitudeLevel i)^2*(∑ l ∈ Ico i N,Real.sqrt (K l))^2) ≤ 4*B := by
  let F l := amplitudeLevel l*Real.sqrt (K l)
  have hF (L : Finset ℕ) : (∑ l ∈ L,(F l)^2) ≤ B := by
    simpa only [F,mul_pow,Real.sq_sqrt (hK _)] using hQ L
  calc
    _ ≤ ∑ i ∈ I,(∑ d ∈ range N,(1/2:ℝ)^d*F (i+d))^2 := by
      apply sum_le_sum
      intro i hi
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (amplitudeLevel_pos i).le
        (sum_nonneg fun _ _ => Real.sqrt_nonneg _)) _ 2
      have he : (∑ l ∈ Ico i N,Real.sqrt (K l)) ≤ ∑ d ∈ range N,Real.sqrt (K (i+d)) := by
        have h := sum_le_sum_of_subset_of_nonneg (amplitude_tail_subset i N)
          (fun l _ _ => Real.sqrt_nonneg (K l))
        rw [sum_map] at h
        exact h
      calc
        _ ≤ amplitudeLevel i*(∑ d ∈ range N,Real.sqrt (K (i+d))) :=
          mul_le_mul_of_nonneg_left he (amplitudeLevel_pos i).le
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro d hd
          unfold F
          rw [← mul_assoc,← amplitudeLevel_add_shift]
    _ ≤ _ := by
      have h := finite_dyadic_tail_square_le I (range N) 0 (fun _ _ => Nat.zero_le _) F hB hF
      norm_num only [pow_zero,mul_one,show (2:ℝ)^2=4 by norm_num] at h
      exact h

/-- A single sequence of positive coefficients absorbs all fixed-order
norm and pointwise budgets before choosing any truncation. -/
theorem common_order_coefficients (B D U : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j) (hD : ∀ j, 0 ≤ D j) (hU : ∀ j, 0 ≤ U j) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧ ∀ J : Finset ℕ,
      (∑ j ∈ J,c j*U j) ≤ 2 ∧
      (∑ j ∈ J,c j*D j*B j) ≤ 2 ∧
      (∑ j ∈ J,Real.sqrt (c j)*D j*Real.sqrt (B j)) ≤ 2 := by
  let M j := U j+D j*B j+D j*Real.sqrt (B j)
  obtain ⟨c,hc⟩ := exists_summable_order_coefficients M (fun j => by
    unfold M
    exact add_nonneg (add_nonneg (hU j) (mul_nonneg (hD j) (hB j))) (mul_nonneg (hD j) (Real.sqrt_nonneg _)))
  refine ⟨c,fun j => ⟨(hc j).1,(hc j).2.1⟩,?_⟩
  intro J
  have hSum : (∑ j ∈ J,(1/2:ℝ)^j) ≤ 2 := by
    simpa using finite_dyadic_shift_weight J 0 (fun _ _ => Nat.zero_le _)
  have hProj (j : ℕ) : U j ≤ M j ∧ D j*B j ≤ M j ∧ D j*Real.sqrt (B j) ≤ M j := by
    unfold M
    constructor
    · linarith only [mul_nonneg (hD j) (hB j),mul_nonneg (hD j) (Real.sqrt_nonneg (B j))]
    · constructor
      · linarith only [hU j,mul_nonneg (hD j) (Real.sqrt_nonneg (B j))]
      · linarith only [hU j,mul_nonneg (hD j) (hB j)]
  refine ⟨(sum_le_sum fun j _ => ?_).trans hSum,(sum_le_sum fun j _ => ?_).trans hSum,
    (sum_le_sum fun j _ => ?_).trans hSum⟩
  · exact (mul_le_mul_of_nonneg_left (hProj j).1 (hc j).1.le).trans (hc j).2.2.1
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hProj j).2.1 (hc j).1.le).trans (hc j).2.2.1
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hProj j).2.2 (Real.sqrt_nonneg _)).trans (hc j).2.2.2

/-- The (P:9) weighted total of the actual upper tails of the two signs.
The coefficient sequence is chosen using the order budgets only. The
bound for the square roots is a squared bound after summing orders. -/
theorem common_order_summed_tails (B D U : ℕ → ℝ)
    (hB : ∀ j, 0 < B j) (hD : ∀ j, 0 ≤ D j) (hU : ∀ j, 0 ≤ U j) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧
      (∀ J : Finset ℕ, (∑ j ∈ J,c j*U j) ≤ 2) ∧
      ∀ (J I : Finset ℕ) (N : ℕ → ℕ) (K : ℕ → ℕ → ℝ)
        (_hK : ∀ j l, 0 ≤ K j l)
        (_hCost : ∀ j ∈ J, ∀ V : Finset ℕ, (∑ l ∈ V,(amplitudeLevel l)^2*K j l) ≤ B j),
        let L i := 2*(∑ j ∈ J,c j*D j*(∑ l ∈ Ico i (N j),K j l))
        let R i := 2*(∑ j ∈ J,Real.sqrt (c j)*D j*(∑ l ∈ Ico i (N j),Real.sqrt (K j l)))
        (∑ i ∈ I,(amplitudeLevel i)^2*(L i+(R i)^2)) ≤ 72 := by
  obtain ⟨c,hc,hcBud⟩ := common_order_coefficients B D U (fun j => (hB j).le) hD hU
  refine ⟨c,hc,fun J => (hcBud J).1,?_⟩
  intro J I N K hK hCost L R
  have hS₁ (j : ℕ) (hj : j ∈ J) :=
    dyadic_common_linear_tail I (N j) (K j) (hK j) (hB j).le (hCost j hj)
  have hS₂ (j : ℕ) (hj : j ∈ J) :=
    dyadic_common_root_tail I (N j) (K j) (hK j) (hB j).le (hCost j hj)
  have hL : (∑ i ∈ I,(amplitudeLevel i)^2*L i) ≤ 8 := by
    calc
      _ = 2*(∑ j ∈ J,c j*D j*(∑ i ∈ I,(amplitudeLevel i)^2*(∑ l ∈ Ico i (N j),K j l))) := by
        have h (i : ℕ) : (amplitudeLevel i)^2*L i =
            2*(∑ j ∈ J,c j*D j*((amplitudeLevel i)^2*(∑ l ∈ Ico i (N j),K j l))) := by
          unfold L
          rw [mul_left_comm, mul_sum]
          congr 1
          apply sum_congr rfl
          intro j _
          ring
        simp_rw [h]
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
      _ ≤ 2*(∑ j ∈ J,c j*D j*(2*B j)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hS₁ j hj)
          (mul_nonneg (hc j).1.le (hD j))) (by norm_num)
      _ = 4*(∑ j ∈ J,c j*D j*B j) := by
        rw [show (∑ j ∈ J,c j*D j*(2*B j))=2*(∑ j ∈ J,c j*D j*B j) from by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring]
        ring
      _ ≤ 8 := (mul_le_mul_of_nonneg_left (hcBud J).2.1 (by norm_num)).trans_eq (by norm_num)
  let G j i := amplitudeLevel i*(∑ l ∈ Ico i (N j),Real.sqrt (K j l))
  let d j := Real.sqrt (c j)*D j
  let P j := d j*Real.sqrt (B j)
  let Q j := d j/Real.sqrt (B j)
  have hd j : 0 ≤ d j := mul_nonneg (Real.sqrt_nonneg _) (hD j)
  have hp j : 0 ≤ P j := mul_nonneg (hd j) (Real.sqrt_nonneg _)
  have hq j : 0 ≤ Q j := div_nonneg (hd j) (Real.sqrt_nonneg _)
  have hG j (hj : j ∈ J) : (∑ i ∈ I,(G j i)^2) ≤ 4*B j := by
    simpa only [G,mul_pow] using hS₂ j hj
  have hRow (i : ℕ) :
      (∑ j ∈ J,d j*G j i)^2 ≤ (∑ j ∈ J,P j)*(∑ j ∈ J,Q j*(G j i)^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun j _ => hp j)
      (fun j _ => mul_nonneg (hq j) (sq_nonneg _))
    intro j hj
    dsimp only [P,Q]
    have hDen : Real.sqrt (B j) ≠ 0 := (Real.sqrt_pos.2 (hB j)).ne'
    apply le_of_eq
    field_simp [hDen]
  have hCol (j : ℕ) (hj : j ∈ J) :
      Q j*(∑ i ∈ I,(G j i)^2) ≤ 4*P j := by
    apply (mul_le_mul_of_nonneg_left (hG j hj) (hq j)).trans_eq
    calc
      Q j*(4*B j) = Q j*(4*(Real.sqrt (B j))^2) := by rw [Real.sq_sqrt (hB j).le]
      _ = 4*P j := by
        dsimp only [P,Q]
        field_simp [(Real.sqrt_pos.2 (hB j)).ne']
  have hPsum : (∑ j ∈ J,P j) ≤ 2 := (hcBud J).2.2
  have hPnonneg : 0 ≤ ∑ j ∈ J,P j := sum_nonneg fun j _ => hp j
  have hR : (∑ i ∈ I,(amplitudeLevel i)^2*(R i)^2) ≤ 64 := by
    calc
      _ = 4*(∑ i ∈ I,(∑ j ∈ J,d j*G j i)^2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have he : amplitudeLevel i*(R i)=2*(∑ j ∈ J,d j*G j i) := by
          unfold R
          rw [mul_left_comm, mul_sum]
          congr 1
          apply sum_congr rfl
          intro j hj
          unfold d G
          ring
        rw [← mul_pow,he]
        ring
      _ ≤ 4*(∑ j ∈ J,P j)*(∑ j ∈ J,Q j*(∑ i ∈ I,(G j i)^2)) := by
        have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := I) fun i _ => hRow i) (by norm_num : (0:ℝ) ≤ 4)
        have he : (∑ i ∈ I,(∑ j ∈ J,P j)*(∑ j ∈ J,Q j*G j i^2))=
            (∑ j ∈ J,P j)*(∑ j ∈ J,Q j*(∑ i ∈ I,G j i^2)) := by
          rw [← mul_sum]
          congr 1
          rw [sum_comm]
          apply sum_congr rfl
          intro j hj
          rw [mul_sum]
        rw [he] at h
        simpa only [mul_assoc] using h
      _ ≤ 4*(∑ j ∈ J,P j)*(4*∑ j ∈ J,P j) := by
        have he : 4*(∑ j ∈ J,P j) = ∑ j ∈ J,4*P j := mul_sum ..
        have hz := (sum_le_sum (s := J) hCol).trans_eq he.symm
        exact mul_le_mul_of_nonneg_left hz
          (mul_nonneg (by norm_num : (0:ℝ)≤4) hPnonneg)
      _ ≤ 64 := by nlinarith only [mul_nonneg hPnonneg (sub_nonneg.mpr hPsum),hPsum]
  rw [show (∑ i ∈ I,(amplitudeLevel i)^2*(L i+(R i)^2)) =
      (∑ i ∈ I,(amplitudeLevel i)^2*L i)+(∑ i ∈ I,(amplitudeLevel i)^2*(R i)^2) by
    simp_rw [mul_add,sum_add_distrib]]
  exact (add_le_add hL hR).trans_eq (by norm_num)

end YauGap.Endpoint
