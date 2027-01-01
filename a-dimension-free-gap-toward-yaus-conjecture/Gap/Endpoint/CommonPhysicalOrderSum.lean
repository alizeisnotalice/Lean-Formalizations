module

public import Gap.Endpoint.CommonPhysicalOrders
public import Gap.Endpoint.CommonOrderShiftBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry Finset
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal}

theorem sum_commonOrderIndices (J i : ℕ) (N : ℕ → ℕ)
    (F : ℕ × (ℕ × Bool) → ℝ) :
    (∑ z ∈ commonOrderIndices J i N,F z)=
      ∑ j ∈ Icc 2 J, ∑ l ∈ Ico i (N j), (F (j,l,true)+F (j,l,false)) := by
  rw [commonOrderIndices,sum_biUnion]
  · apply sum_congr rfl
    intro j hj
    rw [sum_map]
    change (∑ z ∈ Ico i (N j) ×ˢ (univ : Finset Bool),F (j,z))=_
    rw [sum_product]
    exact sum_congr rfl fun l _ => Fintype.sum_bool _
  · intro j hj k hk hne
    apply disjoint_left.mpr
    intro z hzj hzk
    rcases mem_map.mp hzj with ⟨q,hq,rfl⟩
    rcases mem_map.mp hzk with ⟨q',hq',hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

/-- Choose the common coefficients before dimensions or geometry for
any continuous-analysis shape constants. The choice simultaneously
accounts for the fourth-power bound and both original cost sums. -/
theorem common_physical_order_coefficients (L : NNReal) (D : ℝ → ℝ → ℝ → ℝ)
    (hD : ∀ ε θ M, 0 ≤ D ε θ M) :
    let d j := D (coefficientOrderParameters L j).ε (coefficientOrderParameters L j).θ
      (baseMaskPointwiseBound j)
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧
      (∀ J : Finset ℕ, (∑ j ∈ J,c j*(2*(baseMaskPointwiseBound j)^4)) ≤ 2) ∧
      ∀ (J I : Finset ℕ) (N : ℕ → ℕ) (K : ℕ → ℕ → ℝ)
        (_hK : ∀ j l, 0 ≤ K j l)
        (_hCost : ∀ j ∈ J, ∀ V : Finset ℕ, (∑ l ∈ V,(amplitudeLevel l)^2*K j l) ≤
          commonOrderCostBound L j),
        (∑ i ∈ I,(amplitudeLevel i)^2*
          (2*(∑ j ∈ J,c j*d j*(∑ l ∈ Ico i (N j),K j l))+
           (2*(∑ j ∈ J,Real.sqrt (c j)*d j*(∑ l ∈ Ico i (N j),Real.sqrt (K j l))))^2)) ≤ 72 := by
  intro d
  exact common_order_summed_tails (commonOrderCostBound L) d (fun j => 2*(baseMaskPointwiseBound j)^4)
    (commonOrderCostBound_pos L) (fun j => hD _ _ _) (fun _ => by positivity)

variable {hs : 0 < s} {ha : ContDiff ℝ ∞ a}
variable (O : CommonOrderObstacleFamily hn p pair hs ha L)

def CommonOrderObstacleFamily.physicalSources (J i : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0) :
    CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool)) :=
  commonOrderedSources J i O.N c (fun j => (coefficientOrderParameters L j).ε)
    hc (fun j => (coefficientOrderParameters L j).ε_pos) O.source (fun z _ => (O.source_shape z).1) hq

theorem CommonOrderObstacleFamily.physical_weight_bound (J i : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0)
    (hcW : (∑ j ∈ Icc 2 J,c j*(2*(baseMaskPointwiseBound j)^4)) ≤ 2) :
    ∀ᵐ x ∂round n, (O.physicalSources J i c hc hq).pruneZero.weight x ≤ 2 := by
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hW (j : ℕ) (hj : j ∈ Icc 2 J) : ∀ᵐ x ∂round n,
      (∑ l ∈ Ico i (O.N j), ((O.source (j,l,true)).weight x+(O.source (j,l,false)).weight x)) ≤
        2*(baseMaskPointwiseBound j)^4 := by
    have hj' : 0 < j := by have := (mem_Icc.mp hj).1; omega
    apply actual_ordered_obstacle_fourth_power hs hj' ha (Ico i (O.N j)) (fun l b => O.source (j,l,b))
    · exact fun l _ b => (O.source_shape (j,l,b)).2.2
    · intro l hl
      have he := O.source_signed hj' (mem_Ico.mp hl).2
      exact ⟨by simpa only [commonOrderResponse,dite_eq_left hj'] using he.1,
        by simpa only [commonOrderResponse,dite_eq_left hj'] using he.2.1⟩
  let X := O.physicalSources J i c hc hq
  filter_upwards [hAC (X.pruneZero_weight hs.le),(Icc 2 J).eventually_all.mpr hW] with x hx hWx
  change X.pruneZero.weight x ≤ 2
  rw [hx]
  change (commonOrderedSources J i O.N c (fun j => (coefficientOrderParameters L j).ε)
    hc (fun j => (coefficientOrderParameters L j).ε_pos) O.source (fun z _ => (O.source_shape z).1) hq).weight x≤2
  rw [commonOrderedSources_weight]
  exact (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hWx j hj) (hc j).le).trans hcW

/-- The original two sums over the literal physical upper tails, with
the actual cost of each signed source. Pruning changes no analytic data. -/
theorem CommonOrderObstacleFamily.physical_tail_budget (J i : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0)
    (D : ℝ → ℝ → ℝ → ℝ) (hD : ∀ ε θ M, 0 ≤ D ε θ M) :
    let K j l := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j l
    let d j := D (coefficientOrderParameters L j).ε (coefficientOrderParameters L j).θ
      (baseMaskPointwiseBound j)
    let L₁ := 2*(∑ j ∈ Icc 2 J,c j*d j*(∑ l ∈ Ico i (O.N j),K j l))
    let R₁ := 2*(∑ j ∈ Icc 2 J,Real.sqrt (c j)*d j*(∑ l ∈ Ico i (O.N j),Real.sqrt (K j l)))
    let X := (O.physicalSources J i c hc hq).pruneZero
    let K₀ := L₁+R₁^2
    (∑ z ∈ X.indices,X.c z*(D (X.component z).ε (X.component z).b (X.component z).M*K z.1 z.2.1)) ≤ K₀ ∧
    (∑ z ∈ X.indices,Real.sqrt (X.c z)*D (X.component z).ε (X.component z).b (X.component z).M*
      Real.sqrt (K z.1 z.2.1)) ≤ Real.sqrt K₀ := by
  intro K d L₁ R₁ X K₀
  have hK (j l : ℕ) : 0 ≤ K j l := common_order_physical_cost_nonneg hs ha j l
  have hd j : 0 ≤ d j := hD _ _ _
  have hL : 0 ≤ L₁ := mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hc j).le (hd j)) (sum_nonneg fun l _ => hK j l))
  have hR : 0 ≤ R₁ := mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (hd j)) (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  have hSub : X.indices ⊆ commonOrderIndices J i O.N := fun z hz =>
    ((O.physicalSources J i c hc hq).mem_pruneZero z).mp hz |>.1
  have hShape (z : ℕ × (ℕ × Bool)) :
      D (X.component z).ε (X.component z).b (X.component z).M=d z.1 := by
    change D (O.source z).ε (O.source z).b (O.source z).M=d z.1
    rw [(O.source_shape z).1,(O.source_shape z).2.1,(O.source_shape z).2.2]
  have hLsum : (∑ z ∈ commonOrderIndices J i O.N,c z.1*(d z.1*K z.1 z.2.1)) = L₁ := by
    rw [sum_commonOrderIndices]
    unfold L₁
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc 2 (c j*d j), mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  have hRsum : (∑ z ∈ commonOrderIndices J i O.N,Real.sqrt (c z.1)*d z.1*
      Real.sqrt (K z.1 z.2.1)) = R₁ := by
    rw [sum_commonOrderIndices]
    unfold R₁
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc 2 (Real.sqrt (c j)*d j),mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  constructor
  · change (∑ z ∈ X.indices,c z.1*(D (X.component z).ε (X.component z).b (X.component z).M*
      K z.1 z.2.1))≤_
    simp_rw [hShape]
    exact (sum_le_sum_of_subset_of_nonneg hSub fun z _ _ => mul_nonneg (hc z.1).le
      (mul_nonneg (hd z.1) (hK _ _))).trans (hLsum.le.trans (le_add_of_nonneg_right (sq_nonneg _)))
  · change (∑ z ∈ X.indices,Real.sqrt (c z.1)*D (X.component z).ε (X.component z).b (X.component z).M*
      Real.sqrt (K z.1 z.2.1))≤_
    simp_rw [hShape]
    have hRs : R₁ ≤ Real.sqrt K₀ := (Real.le_sqrt hR (add_nonneg hL (sq_nonneg _))).mpr
      (le_add_of_nonneg_left hL)
    exact (sum_le_sum_of_subset_of_nonneg hSub fun z _ _ => mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (hd z.1)) (Real.sqrt_nonneg _)).trans (hRsum.le.trans hRs)

end YauGap.Endpoint
