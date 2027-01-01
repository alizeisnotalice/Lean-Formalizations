module

public import Gap.Moving.SpatialTimeTransport

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace YauGap.Moving

/-- A single finite time partition uniformly approximates a Bochner integral
for all spatial parameters in a compact set. -/
theorem compact_time_quadrature {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set X} (hS : IsCompact S) {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → X → E} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (r : ℕ → ℝ) (w : ℝ), 0 ≤ w ∧ (∀ k < N, r k ∈ Icc a b) ∧
      ∀ x ∈ S, ‖(∫ l in a..b, F l x) - ∑ k ∈ Finset.range N, w • F (r k) x‖ ≤ ε := by
  let η := ε/(1+(b-a))
  have hba := sub_nonneg.mpr hab
  have hη : 0 < η := div_pos hε (by positivity)
  have hu := (isCompact_Icc.prod hS).uniformContinuousOn_of_continuous hF
  obtain ⟨δ,hδ,hδU⟩ := Metric.uniformContinuousOn_iff_le.mp hu η hη
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/δ)
  have hNp : 0 < (N : ℝ) := (div_nonneg hba hδ.le).trans_lt hN
  let w := (b-a)/(N : ℝ)
  have hw : 0 ≤ w := div_nonneg hba hNp.le
  have hwδ : w < δ := by
    dsimp only [w]
    rw [div_lt_iff₀ hNp]
    exact mul_comm δ (N : ℝ) ▸ (div_lt_iff₀ hδ).mp hN
  let r := fun k : ℕ => a+(k:ℝ)*w
  have hr₀ : r 0 = a := by simp [r]
  have hNw : (N : ℝ)*w = b-a := by dsimp [w]; field_simp
  have hrN : r N = b := by dsimp [r]; linarith only [hNw]
  have hrstep (k : ℕ) : r (k+1)-r k = w := by
    dsimp [r]
    push_cast
    ring
  have hrasc : Monotone r := fun i j hij => add_le_add_right
    (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) hw) a
  have hrI (k : ℕ) (hk : k ≤ N) : r k ∈ Icc a b := by
    have hl := hrasc (Nat.zero_le k)
    have hb := hrasc hk
    rw [hr₀] at hl
    rw [hrN] at hb
    exact ⟨hl,hb⟩
  refine ⟨N,r,w,hw,fun k hk => hrI k hk.le,?_⟩
  intro x hx
  have hC : ContinuousOn (fun l => F l x) (Icc a b) := hF.uncurry_right x hx
  have hS₀ (k : ℕ) (hk : k < N) : r k ≤ r (k+1) := hrasc (Nat.le_succ _)
  have hI (k : ℕ) (hk : k < N) : IntervalIntegrable (fun l => F l x) volume (r k) (r (k+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hS₀ k hk)]
    exact hC.mono (Icc_subset_Icc (hrI k hk.le).1 (hrI (k+1) hk).2)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hI
  rw [hr₀,hrN] at hsum
  rw [← hsum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hloc (k : ℕ) (hk : k ∈ Finset.range N) :
      ‖(∫ l in r k..r (k+1), F l x) - w • F (r k) x‖ ≤ η*w := by
    have hk' := Finset.mem_range.mp hk
    have hc : (∫ _ in r k..r (k+1), F (r k) x) = w • F (r k) x := by
      rw [intervalIntegral.integral_const,hrstep]
    rw [← hc,← intervalIntegral.integral_sub (hI k hk') intervalIntegrable_const]
    apply (intervalIntegral.norm_integral_le_integral_norm (hS₀ k hk')).trans
    have hBd (l : ℝ) (hl : l ∈ Icc (r k) (r (k+1))) : ‖F l x-F (r k) x‖ ≤ η := by
      have hlb : l ∈ Icc a b := ⟨(hrI k hk'.le).1.trans hl.1,hl.2.trans (hrI (k+1) hk').2⟩
      have hd : dist (l,x) (r k,x) ≤ δ := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl.1),max_eq_left]
        · exact (sub_le_sub_right hl.2 _).trans (le_of_eq (hrstep k)) |>.trans hwδ.le
        · exact sub_nonneg.mpr hl.1
      have hdist : dist (F l x) (F (r k) x) ≤ η :=
        hδU (l,x) ⟨hlb,hx⟩ (r k,x) ⟨hrI k hk'.le,hx⟩ hd
      rwa [dist_eq_norm_sub] at hdist
    have hi := (hI k hk').sub (intervalIntegrable_const (c := F (r k) x))
    have hmap := intervalIntegral.integral_mono_on (hS₀ k hk') hi.norm intervalIntegrable_const hBd
    rwa [intervalIntegral.integral_const,hrstep,smul_eq_mul,mul_comm] at hmap
  apply (Finset.sum_le_sum hloc).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [show (N:ℝ)*(η*w) = η*((N:ℝ)*w) by ring,hNw]
  dsimp [η]
  have heq : ε / (1+(b-a)) * (b-a) = ε * ((b-a)/(1+(b-a))) := by ring
  rw [heq]
  exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))

end YauGap.Moving
