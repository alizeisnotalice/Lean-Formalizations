module

public import Gap.Endpoint.BaseMaskFamily

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem graphClipNorm_square (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) (u : RoundDomain n) :
    (graphClipNorm p h s u)^2 =
      ‖weightedH2Value p u‖^2 + physicalGraphEnergy p h u + s*‖roundH2Gradient u‖^2 := by
  unfold graphClipNorm physicalGraphEnergy
  rw [Real.sq_sqrt (graphClipForm_nonneg hn p h hs u),graphClipForm_apply,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

/-- The two Bellman obstacles with the full contractive graph budget
needed for their common fourth-power weight and for all upper tails. -/
theorem exists_paired_round_obstacles_form (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (I : Finset ℕ) (q qX : ℕ → RoundDomain n) (K : ℕ → ℝ)
    (hK : ∀ i ∈ I, 0 ≤ K i)
    (hqX : ∀ i ∈ I, weightedH2Value p (qX i) = weightedH2X p h.1.continuous s (q i))
    (hq : ∀ i ∈ I, physicalGraphEnergy p h (q i) ≤ K i)
    (hq' : ∀ i ∈ I, physicalGraphEnergy p h (qX i) ≤ K i)
    (hX : ∀ i ∈ I, ‖weightedH2X p h.1.continuous s (q i)‖^2 ≤ K i) :
    let Z := obstacleZ p h s ε
    let V := weightedH2Value p
    let B := graphDefectPair p h.2.1.continuous
    let N := graphClipNorm p h s
    ∃ up un : ℕ → RoundDomain n,
      (∀ i ∉ I, up i = 0 ∧ un i = 0) ∧ ∀ i ∈ I,
      (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (up i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) x)
        (Z (up i) x-Z (q i) x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (un i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (-q i)) x)
        (Z (un i) x-Z (-q i) x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, 0 ≤ Z (q i-up i) x) ∧
      (∀ᵐ x ∂weighted ρ, 0 ≤ Z (-q i-un i) x) ∧
      (N (q i-up i))^2+(N (-q i-un i))^2 ≤ 2*B (q i) (q i)+34*Real.sqrt ε*K i := by
  classical
  let B := graphDefectPair p h.2.1.continuous
  let N := graphClipNorm p h s
  have hPos (i : ℕ) (hi : i ∈ I) := exists_round_obstacle_defect_budget hn p h hs hε hε₁
    (hK i hi) (q i) (qX i) (hqX i hi) (hq i hi) (hq' i hi) (hX i hi)
  have hNeg (i : ℕ) (hi : i ∈ I) := exists_round_obstacle_defect_budget hn p h hs hε hε₁
    (hK i hi) (-q i) (-qX i) (by simp only [map_neg,hqX i hi])
    (by simpa only [physicalGraphEnergy,map_neg,inner_neg_left,inner_neg_right,neg_neg] using hq i hi)
    (by simpa only [physicalGraphEnergy,map_neg,inner_neg_left,inner_neg_right,neg_neg] using hq' i hi)
    (by simpa only [map_neg,norm_neg] using hX i hi)
  choose up hup using hPos
  choose un hun using hNeg
  let uP i := if hi : i ∈ I then up i hi else 0
  let uN i := if hi : i ∈ I then un i hi else 0
  refine ⟨uP,uN,fun i hi => by simp only [uP,uN,dite_eq_right hi,and_self],?_⟩
  intro i hi
  simp only [uP,uN,dite_eq_left hi]
  obtain ⟨hP,_,hPz,hPe⟩ := hup i hi
  obtain ⟨hN,_,hNz,hNe⟩ := hun i hi
  refine ⟨hP,hN,hPz,hNz,?_⟩
  have hNsymm : B (-q i) (-q i) = B (q i) (q i) := by
    simp only [B,graphDefectPair,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  have hE (u : RoundDomain n) :
      (N u)^2 = ‖weightedH2Value p u‖^2 + s*‖u.val.2.1‖^2 + physicalGraphEnergy p h u :=
    (graphClipNorm_square hn p h hs.le u).trans (by
      change _ + physicalGraphEnergy p h u + s*‖u.val.2.1‖^2 = _
      ring)
  rw [hE,hE]
  unfold physicalGraphEnergy
  change _ ≤ 2*B (q i) (q i)+34*Real.sqrt ε*K i
  change _ ≤ B (q i) (q i) + _ at hPe
  change _ ≤ B (-q i) (-q i) + _ at hNe
  rw [hNsymm] at hNe
  linarith only [hPe,hNe]

end YauGap.Endpoint
