module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The discrete scale summation used downstream of the time-deletion step. -/

namespace R532

/-- A nonnegative sequence dominated by a geometric scale envelope is summable. -/
theorem summable_of_geometric_majorant
    {r C : ℝ} {z : ℕ → ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hz₀ : ∀ n, 0 ≤ z n)
    (hz : ∀ n, z n ≤ C * r ^ n) : Summable z := by
  have hgeom : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left C
  exact hgeom.of_nonneg_of_le hz₀ hz

/-- The exact geometric-envelope total. -/
theorem tsum_geometric_majorant
    {r C : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∑' n : ℕ, C * r ^ n = C * (1 - r)⁻¹ := by
  rw [tsum_mul_left]
  rw [tsum_geometric_of_lt_one hr₀ hr₁]

/-- A finite scale version of the geometric majorization. -/
theorem finite_sum_geometric_majorant
    {r C : ℝ} {z : ℕ → ℝ} (m : ℕ)
    (hz : ∀ n, z n ≤ C * r ^ n) :
    (∑ n ∈ Finset.range m, z n) ≤ ∑ n ∈ Finset.range m, C * r ^ n := by
  exact Finset.sum_le_sum fun n _ => hz n

/-- The dyadic tail has total mass at most two. -/
theorem dyadic_tail_bound (m : ℕ) :
    (∑ n ∈ Finset.range m, ((1 : ℝ) / 2) ^ n) ≤ 2 := by
  simpa using sum_geometric_two_le m

/-- Quantitative finite summation of a dyadic off-critical-scale envelope. -/
theorem dyadic_majorant_bound
    {C : ℝ} {z : ℕ → ℝ} (m : ℕ) (hC : 0 ≤ C)
    (hz : ∀ n, z n ≤ C * ((1 : ℝ) / 2) ^ n) :
    (∑ n ∈ Finset.range m, z n) ≤ 2 * C := by
  calc
    (∑ n ∈ Finset.range m, z n) ≤ ∑ n ∈ Finset.range m, C * ((1 : ℝ) / 2) ^ n :=
      finite_sum_geometric_majorant m hz
    _ = C * ∑ n ∈ Finset.range m, ((1 : ℝ) / 2) ^ n := by
      rw [Finset.mul_sum]
    _ ≤ C * 2 := by gcongr; exact dyadic_tail_bound m
    _ = 2 * C := by ring

/-- Finite Markov accounting for the exceptional sets in the deletion
argument.  The left side is the mass of `ε` assigned to every scale whose
deleted mass is larger than `ε`; it is bounded by the total deleted mass. -/
theorem threshold_mass_le_total
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) {ε : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ε * ((S.filter fun i => ε < w i).card : ℝ) ≤ ∑ i ∈ S, w i := by
  let A := S.filter fun i => ε < w i
  calc
    ε * (A.card : ℝ) = ∑ _ ∈ A, ε := by simp [A, mul_comm]
    _ ≤ ∑ i ∈ A, w i := by
      exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ S, w i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun i hiS _ => hw i hiS)

/-- A dyadic threshold can meet at most `k` scales before a geometric
envelope falls below it.  This is the formal finite-scale version of the
`O(1 + log (1 / λ))` count in the proof of Theorem 4.2. -/
theorem dyadic_critical_scale_card
    (N k : ℕ) :
    ((Finset.range N).filter fun n => ((1 : ℝ) / 2) ^ k < ((1 : ℝ) / 2) ^ n).card ≤ k := by
  calc
    ((Finset.range N).filter fun n => ((1 : ℝ) / 2) ^ k < ((1 : ℝ) / 2) ^ n).card
        ≤ (Finset.range k).card := by
      apply Finset.card_le_card
      intro n hn
      have hlt : ((1 : ℝ) / 2) ^ k < ((1 : ℝ) / 2) ^ n :=
        (Finset.mem_filter.mp hn).2
      have hnk : n < k := by
        by_contra h
        have hkn : k ≤ n := Nat.le_of_not_gt h
        have hpow : ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ k := by
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
        linarith
      exact Finset.mem_range.mpr hnk
    _ = k := Finset.card_range k

private theorem exists_geometric_band {r x : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hx : 0 < x) (hx₁ : x ≤ 1) :
    ∃ k : ℕ, r ^ (k + 1) < x ∧ x ≤ r ^ k := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁
  have hex : ∃ n : ℕ, r ^ n < x := (hlim.eventually (eventually_lt_nhds hx)).exists
  generalize hk : Nat.find hex = k
  cases k with
  | zero =>
    have h := Nat.find_spec hex
    rw [hk, pow_zero] at h
    exact (not_lt_of_ge hx₁ h).elim
  | succ k =>
    refine ⟨k, hk ▸ Nat.find_spec hex, ?_⟩
    apply le_of_not_gt
    exact Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k)

/-- Discrete layer integration of the critical distribution bound. The
quadratic loss in the threshold index is absorbed by the strict exponent
gap, exactly as in the layer-cake proof of Theorem 4.2. -/
theorem critical_summation_of_distribution
    {z : ℕ → ℝ} {r p q C : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hq : 0 < q) (hqp : q < p)
    (hC : 0 ≤ C) (hz₀ : ∀ j, 0 ≤ z j) (hz₁ : ∀ j, z j ≤ 1)
    (hdist : ∀ (s : Finset ℕ) (k : ℕ),
      ((s.filter fun j => r ^ (k + 1) < z j).card : ℝ)
        ≤ C * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k) :
    Summable (fun j => z j ^ p) := by
  classical
  have hp : 0 < p := hq.trans hqp
  have hb : ∀ j, ∃ k : ℕ, 0 < z j → r ^ (k + 1) < z j ∧ z j ≤ r ^ k := by
    intro j
    by_cases h : 0 < z j
    · obtain ⟨k, hk⟩ := exists_geometric_band hr hr₁ h (hz₁ j)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose b hb using hb
  let R : ℝ := r ^ (p - q)
  have hR₀ : 0 < R := Real.rpow_pos_of_pos hr _
  have hR₁ : R < 1 := Real.rpow_lt_one hr.le hr₁ (sub_pos.mpr hqp)
  let w : ℕ → ℝ := fun k => C * ((k : ℝ) + 1) ^ 2 * R ^ k
  have hw₀ (k) : 0 ≤ w k := by dsimp [w]; positivity
  have hw : Summable w := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 0
      (show ‖R‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hR₀] using hR₁)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖R‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hR₀] using hR₁)
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖R‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hR₀] using hR₁)
    convert (h2.add ((h1.mul_left 2).add h0)).mul_left C using 1
    funext k
    simp only [w, Pi.add_apply, pow_zero, one_mul, pow_one, Nat.cast_ofNat]
    ring
  apply summable_of_sum_le (fun j => Real.rpow_nonneg (hz₀ j) p) (c := ∑' k, w k)
  intro s
  let S := s.filter fun j => 0 < z j
  have hfilter : ∑ j ∈ s, z j ^ p = ∑ j ∈ S, z j ^ p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hjs hjS
    have hz : z j = 0 := le_antisymm (not_lt.mp fun h => hjS (Finset.mem_filter.mpr ⟨hjs, h⟩))
      (hz₀ j)
    simp [hz, Real.zero_rpow hp.ne']
  have hmap : Set.MapsTo b (S : Set ℕ) (S.image b : Set ℕ) := by
    intro j hj
    exact Finset.mem_image_of_mem b hj
  rw [hfilter, ← Finset.sum_fiberwise_of_maps_to hmap (fun j => z j ^ p)]
  apply le_trans _ (hw.sum_le_tsum (S.image b) fun k _ => hw₀ k)
  apply Finset.sum_le_sum
  intro k _
  let F := S.filter fun j => b j = k
  have hband (j) (hj : j ∈ F) : r ^ (k+1) < z j ∧ z j ≤ r ^ k := by
    obtain ⟨hj', hjk⟩ := Finset.mem_filter.mp hj
    simpa only [hjk] using hb j (Finset.mem_filter.mp hj').2
  have hcard : (F.card : ℝ) ≤ C * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k := by
    apply le_trans _ (hdist s k)
    exact_mod_cast Finset.card_le_card (show F ⊆ s.filter (fun j => r ^ (k+1) < z j) from
      fun j hj => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1, (hband j hj).1⟩)
  have hprod : (r ^ (-q)) ^ k * (r ^ p) ^ k = R ^ k := by
    rw [← mul_pow, ← Real.rpow_add hr, show -q + p = p - q by ring]
  change (∑ j ∈ F, z j ^ p) ≤ w k
  calc
    (∑ j ∈ F, z j ^ p) ≤ ∑ _j ∈ F, (r ^ p) ^ k := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Real.rpow_mul_natCast hr.le, mul_comm p (k : ℝ), Real.rpow_natCast_mul hr.le]
      exact Real.rpow_le_rpow (hz₀ j) (hband j hj).2 hp.le
    _ = (F.card : ℝ) * (r ^ p) ^ k := by simp
    _ ≤ C * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k * (r ^ p) ^ k :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = w k := by dsimp[w];rw [mul_assoc (C * _) _ _, hprod]

/-- Markov's inequality for the deleted mass gives the critical distribution
estimate. The scales in the exceptional finsets have the linear counting
loss. On other scales the small kernel terms total at most half the
threshold. -/
theorem critical_distribution_of_deletion
    {z : ℕ → ℝ} {r q D A : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hq : 0 < q)
    (hD : 0 ≤ D) (hA : 0 ≤ A)
    {bad : ℕ → Finset ℕ} (hbad : ∀ k, ((bad k).card : ℝ) ≤ A * ((k : ℝ) + 1))
    {w : ℕ → ℕ → ℝ} (hw : ∀ k j, 0 ≤ w k j)
    (hmass : ∀ (s : Finset ℕ) k, (∑ j ∈ s, w k j) ≤ D * ((k : ℝ) + 1) ^ 2)
    (hoff : ∀ k j, j ∉ bad k → z j ≤ r ^ (k+1) / 2 + w k j ^ q⁻¹) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Finset ℕ) (k : ℕ),
      ((s.filter fun j => r ^ (k+1) < z j).card : ℝ)
        ≤ C * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k := by
  classical
  let u := (r / 2) ^ q
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨A + D / u, by positivity, ?_⟩
  intro s k
  let threshold0 := r ^ (k+1) / 2
  let ε := threshold0 ^ q
  let K := s.filter fun j => ε < w k j
  have hThreshold : 0 < threshold0 := by dsimp [threshold0]; positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hThreshold _
  have hsub : s.filter (fun j => r ^ (k+1) < z j) ⊆ bad k ∪ K := by
    intro j hj
    obtain ⟨hjs, hjz⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_union.mpr
    by_cases hb : j ∈ bad k
    · exact Or.inl hb
    · refine Or.inr (Finset.mem_filter.mpr ⟨hjs, ?_⟩)
      have hlo : threshold0 < w k j ^ q⁻¹ := by
        dsimp [threshold0]
        linarith [hoff k j hb]
      have hrw := Real.rpow_lt_rpow hThreshold.le hlo hq
      rwa [Real.rpow_inv_rpow (hw k j) hq.ne'] at hrw
  have hεu : ε * (r ^ (-q)) ^ k = u := by
    dsimp [ε, threshold0, u]
    have hcomm : (r ^ k) ^ q = (r ^ q) ^ k := by
      rw [← Real.rpow_natCast_mul hr.le, mul_comm, Real.rpow_mul_natCast hr.le]
    rw [pow_succ, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity), hcomm,
      mul_right_comm, ← mul_pow, ← Real.rpow_add hr]
    simp
  have hK : (K.card : ℝ) ≤ (D / u) * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k := by
    have hM : ε * (K.card : ℝ) ≤ D * ((k : ℝ) + 1) ^ 2 :=
      (threshold_mass_le_total s (w k) (ε := ε) (fun j _ => hw k j)).trans (hmass s k)
    apply (mul_le_mul_iff_right₀ hε).mp
    calc
      ε * (K.card : ℝ) ≤ D * ((k : ℝ) + 1) ^ 2 := hM
      _ = ε * (D / u * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k) := by
        rw [show ε * (D / u * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k) =
          (D / u * ((k : ℝ) + 1) ^ 2) * (ε * (r ^ (-q)) ^ k) by ring, hεu]
        field_simp
  have h1k : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have h1pow : 1 ≤ (r ^ (-q)) ^ k :=
    one_le_pow₀ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁.le (by linarith))
  have hB : ((bad k).card : ℝ) ≤ A * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k := by
    calc
      ((bad k).card : ℝ) ≤ A * ((k : ℝ) + 1) := hbad k
      _ ≤ A * ((k : ℝ) + 1) ^ 2 := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr h1k) (show 0 ≤ (k : ℝ) + 1 by positivity)]
      _ ≤ A * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k := le_mul_of_one_le_right
        (by positivity) h1pow
  have hcard : ((s.filter fun j => r ^ (k+1) < z j).card : ℝ) ≤
      ((bad k).card : ℝ) + (K.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    _ ≤ ((bad k).card : ℝ) + (K.card : ℝ) := hcard
    _ ≤ _ := by
      convert add_le_add hB hK using 1
      ring

end R532
