module
public import R532.TimeDistribution

@[expose] public section
namespace R532
open Filter Set
open scoped Classical BigOperators
private theorem exists_geometric_band_uniform {r x : ℝ}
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
theorem critical_summation_uniform_bound
    {z : ℕ → ℝ} {r p q C : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hq : 0 < q) (hqp : q < p)
    (hC : 0 ≤ C) (hz₀ : ∀ j, 0 ≤ z j) (hz₁ : ∀ j, z j ≤ 1)
    (hdist : ∀ (s : Finset ℕ) (k : ℕ),
      ((s.filter fun j => r ^ (k + 1) < z j).card : ℝ)
        ≤ C * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k) :
    (∑' j,z j^p)≤∑' k:ℕ,C*((k:ℝ)+1)^2*(r^(p-q))^k := by
  classical
  have hp : 0 < p := hq.trans hqp
  have hb : ∀ j, ∃ k : ℕ, 0 < z j → r ^ (k + 1) < z j ∧ z j ≤ r ^ k := by
    intro j
    by_cases h : 0 < z j
    · obtain ⟨k, hk⟩ := exists_geometric_band_uniform hr hr₁ h (hz₁ j)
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
  have hS:∀ s:Finset ℕ,(∑ j∈s,z j^p)≤∑'k,w k:=by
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

  have hsum:Summable (fun j=>z j^p):=summable_of_sum_le (fun j=>Real.rpow_nonneg (hz₀ j) p) hS
  exact hsum.tsum_le_of_sum_le hS

theorem critical_distribution_exact
    {z : ℕ → ℝ} {r q D A : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hq : 0 < q)
    (hD : 0 ≤ D) (hA : 0 ≤ A)
    {bad : ℕ → Finset ℕ} (hbad : ∀ k, ((bad k).card : ℝ) ≤ A * ((k : ℝ) + 1))
    {w : ℕ → ℕ → ℝ} (hw : ∀ k j, 0 ≤ w k j)
    (hmass : ∀ (s : Finset ℕ) k, (∑ j ∈ s, w k j) ≤ D * ((k : ℝ) + 1) ^ 2)
    (hoff : ∀ k j, j ∉ bad k → z j ≤ r ^ (k+1) / 2 + w k j ^ q⁻¹) :
    ∀ (s : Finset ℕ) (k : ℕ),
      ((s.filter fun j => r ^ (k+1) < z j).card : ℝ)
        ≤ (A+D/(r/2)^q) * ((k : ℝ) + 1) ^ 2 * (r ^ (-q)) ^ k := by
  classical
  let u := (r / 2) ^ q
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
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
