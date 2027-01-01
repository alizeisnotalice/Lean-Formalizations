module

public import Gap.Endpoint.ActualMaskTailBudget
public import Gap.Endpoint.ActualCoefficientLoss
public import Gap.Endpoint.SelectedMaskError

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Exact Bellman responses of the positive and negative graphs. -/
def PairedObstacleEquations (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s ε : ℝ) (q up un : RoundDomain n) : Prop :=
  let Z := obstacleZ p h s ε
  let V := weightedH2Value p
  (∀ᵐ x ∂weighted ρ, max
    (obstacleY p h ε up x-V (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
    (Z up x-Z q x) = 0) ∧
  (∀ᵐ x ∂weighted ρ, max
    (obstacleY p h ε un x-V (intrinsicHeatAverageGraph hn p h (ε^2) (-q)) x)
    (Z un x-Z (-q) x) = 0)

private theorem sum_amplitudeErrorGraphs (N₀ : RoundDomain n → ℝ) (V : ℕ → ℝ)
    (z q up un H : ℕ → RoundDomain n) (k : ℕ) :
    (∑ i : Fin k × Fin 4, (N₀ (amplitudeErrorGraphs (V i.1) (z i.1) (q i.1) (up i.1) (un i.1)
      (H i.1) i.2))^2) =
    ∑ i ∈ Finset.range k, ((N₀ (V i • q i-z i))^2+(N₀ (V i • (q i-up i)))^2+
      (N₀ (V i • (-q i-un i)))^2+(N₀ (V i • H i))^2) := by
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_four]
  rfl

/-- The physical coefficient graph family and its uniform quadratic error
budget. The large-amplitude tail and both weak obstacles are made from
the same finite mask family, including the masks above the retained list. -/
theorem actual_coefficient_graphs (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε θ η₀ U : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ)
    {j : ℕ} (hj : 0 < j) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    (hU : (1344 * (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))) *
        (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2 ≤ U)
    (hC8 :
      let z := baseMaskGraph ha hj
      let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
      ∀ R : Finset ℕ,
        (∑ i ∈ R, (graphClipNorm p h s (amplitudeLevel i • q i-z i))^2)+
        (∑ i ∈ R, (amplitudeLevel i)^2*graphDefectPair p h.2.1.continuous (q i) (q i)) ≤ η₀) :
    ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧
      (∀ᵐ x ∂weighted ρ, |a x| < amplitudeLevel k) ∧
      ∃ up un : ℕ → RoundDomain n,
        let r := mul_pos (half_pos hε) hs
        let z := baseMaskGraph ha hj
        let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
        let H i := physicalTailMarker hn p h r (2*θ) (Finset.Ico ((j+1)/2) k) up un i
        (∀ i < k, PairedObstacleEquations hn p h s ε (q i) (up i) (un i)) ∧
        (∀ i < k, (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (q i-up i) x) ∧
          (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (-q i-un i) x) ∧
          (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (q i) x| ≤ baseMaskPointwiseBound j)) ∧
        (∑ i : Fin k × Fin 4, (graphClipNorm p h s (amplitudeErrorGraphs (amplitudeLevel i.1)
          (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2) ≤
          2*η₀+34*Real.sqrt ε*U+(4*(1/2:ℝ)^j)*
            ((373760*(5+5*(L : ℝ)^2/(Real.log 2)^2))*(j : ℝ)*
              (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2) := by
  intro kmin
  obtain ⟨k₀,_,hTop₀⟩ := eventually_baseMaskGraph_eq_zero hn ha hj
  let k := max kmin k₀
  have hTop := hTop₀.mono fun _ hx => hx.trans_le (amplitudeLevel_strictMono.monotone (le_max_right kmin k₀))
  let R := Finset.range k
  let m := (j+1)/2
  let r := mul_pos (half_pos hε) hs
  let z := baseMaskGraph ha hj
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let qX i := actualAmplitudeSecondResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let y i := actualAmplitudePredecessor hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let K i := amplitudePredecessorBudget p h s (y i) (q i) (qX i)
  let V := weightedH2Value p
  let B i := (amplitudeLevel i)^2*graphDefectPair p h.2.1.continuous (q i) (q i)
  let N₀ := graphClipNorm p h s
  let Cj := (373760*(5+5*(L : ℝ)^2/(Real.log 2)^2))*(j : ℝ)*
    (N₀ (smoothGraphMap n ⟨a,ha⟩))^2
  obtain ⟨up,un,_,hPair,hTail⟩ := actual_mask_tail_budget hn p h hs hε hε₁ hθ hj ha hL R
  let H i := physicalTailMarker hn p h r (2*θ) (Finset.Ico m k) up un i
  have hX := baseMask_actual_pointwise hn p h hs hj ha R
  refine ⟨k,le_max_left _ _,(withDensity_absolutelyContinuous _ _) hTop,up,un,
    (fun i hi => ⟨(hPair i (Finset.mem_range.mpr hi)).1,(hPair i (Finset.mem_range.mpr hi)).2.1⟩),
    (fun i hi => ⟨(hPair i (Finset.mem_range.mpr hi)).2.2.1,
      (hPair i (Finset.mem_range.mpr hi)).2.2.2.1,hX i (Finset.mem_range.mpr hi)⟩),?_⟩
  have hD (d : ℕ) (hd : d ∈ Finset.Ico m k) : m ≤ d := (Finset.mem_Ico.mp hd).1
  have hCt : (∑ i ∈ R, (amplitudeLevel i)^2*(N₀ (H i))^2) ≤ (4*(1/2:ℝ)^j)*Cj :=
    (hTail R (Finset.Ico m k) m hD).trans (mul_le_mul_of_nonneg_right (dyadic_tail_order_decay j)
      (by positivity))
  have hB (i : ℕ) : 0 ≤ B i :=
    mul_nonneg (sq_nonneg _) (graphDefectPair_nonneg hn p h (q i))
  have hBudget : (∑ i ∈ R, (amplitudeLevel i)^2*K i) ≤ U :=
    (baseMask_actual_weighted_budget hn p h hs hj hL ha R).trans hU
  have hErrors : (∑ i ∈ R, (amplitudeLevel i)^2*((N₀ (q i-up i))^2+(N₀ (-q i-un i))^2)) ≤
      2*(∑ i ∈ R, B i)+34*Real.sqrt ε*U := by
    calc
      _ ≤ ∑ i ∈ R, (amplitudeLevel i)^2*(2*graphDefectPair p h.2.1.continuous (q i) (q i)+
          34*Real.sqrt ε*K i) := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (hPair i hi).2.2.2.2 (sq_nonneg _))
      _ = 2*(∑ i ∈ R, B i)+34*Real.sqrt ε*(∑ i ∈ R, (amplitudeLevel i)^2*K i) := by
        simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold B; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hBudget (by positivity))
  have hSmall := hC8 R
  change (∑ i ∈ R, (N₀ (amplitudeLevel i • q i-z i))^2)+(∑ i ∈ R, B i) ≤ η₀ at hSmall
  change (∑ i : Fin k × Fin 4, (N₀ (amplitudeErrorGraphs (amplitudeLevel i.1)
    (z i.1) (q i.1) (up i.1) (un i.1) (H i.1) i.2))^2) ≤ _
  rw [sum_amplitudeErrorGraphs]
  change (∑ i ∈ R, _) ≤ 2*η₀+34*Real.sqrt ε*U+4*(1/2:ℝ)^j*Cj
  have hEq (i : ℕ) (w : RoundDomain n) :
      (N₀ (amplitudeLevel i • w))^2 = (amplitudeLevel i)^2*(N₀ w)^2 := by
    unfold N₀
    rw [graphClipNorm_smul,abs_of_pos (amplitudeLevel_pos i),mul_pow]
  simp_rw [hEq,Finset.sum_add_distrib]
  simp_rw [mul_add,Finset.sum_add_distrib] at hErrors
  linarith only [hSmall,hErrors,hCt,Finset.sum_nonneg (fun i (_ : i ∈ R) => sq_nonneg (N₀ (amplitudeLevel i • q i-z i)))]

end YauGap.Endpoint
