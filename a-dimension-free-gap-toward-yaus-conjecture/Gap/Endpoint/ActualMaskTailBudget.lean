module

public import Gap.Endpoint.PairedObstacleForm
public import Gap.Endpoint.PhysicalTailMarker

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 700000 in
theorem paired_obstacle_norm_square_bound (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε K : ℝ} (hs : 0 ≤ s) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (q up un : RoundDomain n)
    (hErr :
      (graphClipNorm p h s (q-up))^2+(graphClipNorm p h s (-q-un))^2 ≤
        2*graphDefectPair p h.2.1.continuous q q+34*Real.sqrt ε*K) :
    (graphClipNorm p h s up+graphClipNorm p h s un)^2 ≤
      16*(graphClipNorm p h s q)^2+136*K := by
  let N := graphClipSeminorm hn p h hs
  change (N up+N un)^2 ≤ 16*(N q)^2+136*K
  have hPlus : N up ≤ N q+N (q-up) := by
    simpa only [sub_sub_cancel] using map_sub_le_add N q (q-up)
  have hMinus : N un ≤ N q+N (-q-un) := by
    simpa only [sub_sub_cancel,map_neg_eq_map] using map_sub_le_add N (-q) (-q-un)
  have hBound := pow_le_pow_left₀ (add_nonneg (apply_nonneg N _) (apply_nonneg N _))
    (add_le_add hPlus hMinus) 2
  have hBQ : graphDefectPair p h.2.1.continuous q q ≤ (N q)^2 := by
    change _ ≤ (graphClipNorm p h s q)^2
    rw [graphClipNorm_square hn p h hs]
    unfold graphDefectPair physicalGraphEnergy
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖weightedH2Value p q‖,
      sq_nonneg ‖weightedCenteredValue p q‖,mul_nonneg hs (sq_nonneg ‖roundH2Gradient q‖)]
  have hE := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hε₁) hK
  change (N (q-up))^2+(N (-q-un))^2 ≤ _ at hErr
  nlinarith only [hBound,hBQ,hErr,hE,
    sq_nonneg (N (q-up)-N (-q-un)),sq_nonneg (2*N q-(N (q-up)+N (-q-un)))]

/-- At a fixed mask order, the actual obstacle tail has the weighted
quadratic form budget from (10.5). The coefficient preceding the dyadic
decay grows at most linearly in the mask order. -/
theorem actual_mask_tail_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)] {s ε θ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ)
    {j : ℕ} (hj : 0 < j) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff) (R : Finset ℕ) :
    let Z := obstacleZ p h s ε
    let V := weightedH2Value p
    let y l := actualAmplitudePredecessor hn p h.1.continuous hs (baseMaskGraph ha hj l)
      (retainedMaskLabel l)
    let qX l := actualAmplitudeSecondResponse hn p h.1.continuous hs (baseMaskGraph ha hj l)
      (retainedMaskLabel l)
    let q l := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj l)
      (retainedMaskLabel l)
    ∃ up un : ℕ → RoundDomain n,
      (∀ i ∉ R, up i = 0 ∧ un i = 0) ∧
      (∀ i ∈ R, (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (up i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) x)
        (Z (up i) x-Z (q i) x) = 0) ∧ (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (un i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (-q i)) x)
        (Z (un i) x-Z (-q i) x) = 0) ∧
        (∀ᵐ x ∂weighted ρ, 0 ≤ Z (q i-up i) x) ∧
        (∀ᵐ x ∂weighted ρ, 0 ≤ Z (-q i-un i) x) ∧
        (graphClipNorm p h s (q i-up i))^2+(graphClipNorm p h s (-q i-un i))^2 ≤
          2*graphDefectPair p h.2.1.continuous (q i) (q i)+34*Real.sqrt ε*
            amplitudePredecessorBudget p h s (y i) (q i) (qX i)) ∧
      ∀ I D : Finset ℕ, ∀ m : ℕ, (∀ d ∈ D, m ≤ d) →
        (∑ i ∈ I, (amplitudeLevel i)^2*(graphClipNorm p h s
          (physicalTailMarker hn p h (mul_pos (half_pos hε) hs) (2*θ) D up un i))^2) ≤
          (2*(1/2 : ℝ)^m)^2 *
            ((373760*(5+5*(L : ℝ)^2/(Real.log 2)^2))*(j : ℝ)*
              (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2) := by
  dsimp only
  let z := baseMaskGraph ha hj
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let qX i := actualAmplitudeSecondResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let y i := actualAmplitudePredecessor hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let N := graphClipNorm p h s
  let K i := amplitudePredecessorBudget p h s (y i) (q i) (qX i)
  have hK (i : ℕ) := baseMaskPredecessor_nonneg hn p h hs.le (y i) (q i) (qX i)
  have hX (i : ℕ) : weightedH2Value p (qX i) = weightedH2X p h.1.continuous s (q i) :=
    actualAmplitudeSecondResponse_value hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  obtain ⟨up,un,hOutside,hPair⟩ := exists_paired_round_obstacles_form hn p h hs hε hε₁ R q qX K
    (fun i _ => (hK i).1) (fun i _ => hX i) (fun i _ => (hK i).2.1)
    (fun i _ => (hK i).2.2.1) (fun i _ => by rw [← hX i]; exact (hK i).2.2.2)
  refine ⟨up,un,hOutside,hPair,?_⟩
  let C := 373760*(5+5*(L : ℝ)^2/(Real.log 2)^2)
  let B := C*(j:ℝ)*(N (smoothGraphMap n ⟨a,ha⟩))^2
  let F i := amplitudeLevel i*(N (up i)+N (un i))
  have hB : 0 ≤ B := by unfold B C; positivity
  have hAll : (∑ i ∈ R, (F i)^2) ≤ B := by
    have hEach (i : ℕ) (hi : i ∈ R) :
        (F i)^2 ≤ 186880*(N (z i))^2 := by
      have hA := paired_obstacle_norm_square_bound hn p h hs.le hε₁ (hK i).1
        (q i) (up i) (un i) (hPair i hi).2.2.2.2
      obtain ⟨h₁,h₂⟩ :=
        actual_amplitudePredecessor_scaled_budget hn p h hs (z i) (retainedMaskLabel i)
      have hlevel : amplitudeScale (retainedMaskLabel i) = amplitudeLevel i := amplitudeScale_sub_one_eq_level i
      rw [hlevel] at h₁ h₂
      have hp := mul_le_mul_of_nonneg_left hA (sq_nonneg (amplitudeLevel i))
      unfold F
      rw [mul_pow]
      change (amplitudeLevel i)^2*K i ≤ 1344*(N (z i))^2 at h₁
      change (amplitudeLevel i)^2*(N (q i))^2 ≤ 256*(N (z i))^2 at h₂
      nlinarith only [hp,h₁,h₂]
    have hSum := smooth_dyadic_mask_form_sum hn p h hs.le dyadicAmplitudeCutoff_smooth hL
      (fun _ => dyadicAmplitudeCutoff_zero)
      (fun x => abs_le.mpr ⟨by linarith only [(dyadicAmplitudeCutoff_mem_Icc x).1],
        (dyadicAmplitudeCutoff_mem_Icc x).2⟩) hj (R.map retainedMaskLabel) ha
    dsimp only at hSum
    rw [Finset.sum_map] at hSum
    have hh : (∑ i ∈ R, (N (z i))^2) ≤ _ := hSum
    have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    let Q := 5*(L : ℝ)^2/(Real.log 2)^2
    have hQ : 0 ≤ Q := by positivity
    have hh' : 4*(j:ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2) ≤ (5+Q)*(j:ℝ) := by
      have hrewrite : 5*(L : ℝ)^2/(j*(Real.log 2)^2) = Q/j := by unfold Q; rw [div_div,mul_comm ((Real.log 2)^2) (j:ℝ)]
      rw [hrewrite]
      have h₁ : Q/(j:ℝ) ≤ Q := (div_le_iff₀ (by positivity : (0:ℝ) < j)).mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hj₁ hQ)
      have h₂ : Q ≤ Q*(j:ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hj₁ hQ
      linarith only [h₁,h₂,hj₁]
    calc
      _ ≤ ∑ i ∈ R, 186880*(N (z i))^2 := Finset.sum_le_sum hEach
      _ = 186880*(∑ i ∈ R, (N (z i))^2) := (Finset.mul_sum _ _ _).symm
      _ ≤ B := by
        apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 186880)).trans
        have hSq : 0 ≤ (N (smoothGraphMap n ⟨a,ha⟩))^2 := sq_nonneg _
        have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 373760)) hSq
        calc
          _ = 373760*(4*(j:ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2))*
            (N (smoothGraphMap n ⟨a,ha⟩))^2 := by ring
          _ ≤ 373760*((5+Q)*(j:ℝ))*(N (smoothGraphMap n ⟨a,ha⟩))^2 := ht
          _ = B := by unfold B C Q; ring
  have hAll' (J : Finset ℕ) : (∑ i ∈ J, (F i)^2) ≤ B := by
    classical
    have he : (∑ i ∈ J ∩ R, (F i)^2) = ∑ i ∈ J, (F i)^2 := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro x hx hxr
      have hxc : x ∉ R := fun hh => hxr (Finset.mem_inter.mpr ⟨hx,hh⟩)
      simp only [F,N,(hOutside x hxc).1,(hOutside x hxc).2,
        ← graphClipSeminorm_apply hn p h hs.le,map_zero,add_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [← he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => sq_nonneg _)).trans hAll
  intro I D m hD
  exact actual_tail_marker_form_budget hn p h hs.le (mul_pos (half_pos hε) hs) (mul_nonneg (by norm_num) hθ)
    I D m hD up un hB hAll'

end YauGap.Endpoint
