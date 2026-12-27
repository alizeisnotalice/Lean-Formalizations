module

public import R551.MatchAffine
public import R551.MatchPhase
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! Nonlinear lattice sampling along growing logarithmic radii. -/

namespace R551

open Filter Topology

private theorem sample_near_ray {d n : ℕ}
    (A : (Fin n → ℝ) ≃L[ℝ] (Space d × Space d))
    (base : Space d × Space d) (v lam : Space d) (hv : ‖v‖ = 1)
    (C M ε R : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hR : 0 < R) (hscale : 1 + 2 * C ≤ Real.sqrt R)
    (hcover : ∀ η : Space d, ∃ w : Space d × Space d,
      FullRankAffinePoint A base w ∧ ‖w.2 - η‖ ≤ C)
    (hmatch : ∀ y ν : Space d, (∃ x : Space d, FullRankAffinePoint A base (x, ν)) →
      ∃ w : Space d × Space d, FullRankAffinePoint A base w ∧
        ‖w.1 - y‖ ≤ M ∧ ‖w.2 - ν‖ < ε) :
    ∃ w : Space d × Space d, FullRankAffinePoint A base w ∧
      ‖w.1 - R • v‖ ≤ M + (2 + C) * C * Real.sqrt R ∧
      ‖w.2 + phaseGradient w.1 - lam‖ ≤ ε + 6 * (1 + M) / Real.sqrt R := by
  let z := R • v
  let u₀ := homogeneousChirp z
  have hu₀ : ‖u₀‖ = Real.sqrt R := by
    rw [norm_homogeneousChirp, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hv, mul_one]
  obtain ⟨q, hq, hqf⟩ := hcover (lam - (3 / 2 : ℝ) • u₀)
  let u := (2 / 3 : ℝ) • (lam - q.2)
  have hu : ‖u - u₀‖ ≤ C := by
    have hid : u - u₀ = (-(2 / 3) : ℝ) • (q.2 - (lam - (3 / 2 : ℝ) • u₀)) := by
      dsimp [u]
      rw [neg_smul, smul_sub, smul_sub, smul_sub, smul_smul,
        show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
      abel
    rw [hid, norm_smul, Real.norm_eq_abs, show |(-(2 / 3) : ℝ)| = (2 / 3 : ℝ) by norm_num]
    linarith
  let y := homogeneousChirpInv u
  have hys : Real.sqrt ‖y‖ = ‖u‖ := sqrt_norm_homogeneousChirpInv _
  have hu_upper : ‖u‖ ≤ Real.sqrt R + C := by
    rw [← hu₀]
    linarith [(norm_sub_norm_le u u₀).trans hu]
  have hu_lower : Real.sqrt R / 2 ≤ ‖u‖ := by
    have hd := (norm_sub_norm_le u₀ u).trans (by simpa [norm_sub_rev] using hu)
    rw [hu₀] at hd
    linarith
  have hypos : 0 < ‖y‖ := by
    apply Real.sqrt_pos.1
    rw [hys]
    linarith [Real.sqrt_pos.2 hR]
  have hyz : ‖y - z‖ ≤ (2 + C) * C * Real.sqrt R := by
    rw [← homogeneousChirp_leftInverse z]
    calc
      ‖homogeneousChirpInv u - homogeneousChirpInv u₀‖ ≤ (‖u‖ + ‖u₀‖) * ‖u - u₀‖ :=
        homogeneousChirpInv_bound _ _
      _ ≤ (Real.sqrt R + C + Real.sqrt R) * C := by rw [hu₀]; gcongr
      _ ≤ _ := by
        have hcR : C ≤ C * Real.sqrt R := by
          have hs : 1 ≤ Real.sqrt R := by linarith
          simpa using mul_le_mul_of_nonneg_left hs hC
        nlinarith [mul_le_mul_of_nonneg_right hcR hC]
  obtain ⟨w, hw, hwt, hwf⟩ := hmatch y q.2 ⟨q.1, hq⟩
  have hgrad : ‖phaseGradient w.1 - (lam - q.2)‖ ≤ 6 * (1 + M) / Real.sqrt R := by
    have hrel : (3 / 2 : ℝ) • homogeneousChirp y = lam - q.2 := by
      rw [show homogeneousChirp y = u from homogeneousChirp_rightInverse u]
      dsimp [u]
      rw [smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul]
    rw [← hrel]
    apply (phaseGradient_comparison w.1 y hypos).trans
    calc
      (3 / 2 : ℝ) * ((2 * ‖w.1 - y‖ + 1) / Real.sqrt ‖y‖)
          ≤ (3 / 2 : ℝ) * ((2 * M + 1) / (Real.sqrt R / 2)) := by
        rw [hys]
        gcongr
      _ ≤ _ := by
        have hs := Real.sqrt_pos.2 hR
        field_simp
        linarith
  refine ⟨w, hw, ?_, ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add hwt hyz)
  · rw [show w.2 + phaseGradient w.1 - lam = (w.2 - q.2) + (phaseGradient w.1 - (lam - q.2)) by abel]
    exact (norm_add_le _ _).trans (add_le_add hwf.le hgrad)

/-- A time sequence at bounded square-root distance from a ray escapes every
finite time-frequency set as the radius goes to infinity. -/
theorem eventually_avoids_finite_of_ray {d : ℕ}
    (w : ℕ → Space d × Space d) (R : ℕ → ℝ) (v : Space d)
    (hv : ‖v‖ = 1) (hR : Tendsto R atTop atTop) (D : ℝ)
    (hbound : ∀ᶠ j in atTop, ‖(w j).1 - R j • v‖ ≤ D * Real.sqrt (R j)) :
    ∀ S : Set (Space d × Space d), S.Finite → ∀ᶠ j in atTop, w j ∉ S := by
  have ht : Tendsto (fun j => ‖(w j).1‖) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hR.atTop_div_const (by norm_num : (0:ℝ)<2))
    filter_upwards [hbound, (Real.tendsto_sqrt_atTop.comp hR).eventually_ge_atTop (2 * D),
      hR.eventually_ge_atTop 0] with j hj hd hn
    have hnorm : ‖R j • v‖ = R j := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, hv, mul_one]
    have htri := (norm_sub_norm_le (R j • v) (w j).1).trans (by rwa [norm_sub_rev])
    rw [hnorm] at htri
    have hs := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (R j))
    change 2 * D * Real.sqrt (R j) ≤ Real.sqrt (R j) * Real.sqrt (R j) at hs
    nlinarith [Real.sq_sqrt hn]
  have hc : Tendsto w atTop (Bornology.cobounded (Space d × Space d)) :=
    tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono (fun j => norm_fst_le (w j)) ht)
  intro S hS
  exact hc.eventually (Bornology.isBounded_def.mp hS.isBounded)

/-- Equation `seq` for the explicit phase on every full-rank affine lattice.
The natural indices may be viewed as nonnegative integers. -/
theorem fullRankAffine_frequency_sequence {d n : ℕ}
    (A : (Fin n → ℝ) ≃L[ℝ] (Space d × Space d)) (base : Space d × Space d)
    (v lam : Space d) (hv : ‖v‖ = 1) (θ : ℝ) :
    ∃ (k : ℕ → ℕ) (w : ℕ → Space d × Space d) (D : ℝ),
      StrictMono k ∧ 0 ≤ D ∧ (∀ j, FullRankAffinePoint A base (w j)) ∧
      (let R : ℕ → ℝ := fun j => Real.exp (2 * Real.pi * (k j : ℝ) + θ)
       Tendsto R atTop atTop ∧
       (∀ j, ‖(w j).1 - R j • v‖ ≤ D * Real.sqrt (R j)) ∧
       Tendsto (fun j => (w j).2 + phaseGradient (w j).1) atTop (𝓝 lam)) ∧
      (∀ S : Set (Space d × Space d), S.Finite → ∀ᶠ j in atTop, w j ∉ S) := by
  obtain ⟨C, hC, hc⟩ := fullRankAffine_cover A
  have hcover (η : Space d) : ∃ w : Space d × Space d,
      FullRankAffinePoint A base w ∧ ‖w.2 - η‖ ≤ C := by
    obtain ⟨w, hw, _, hη⟩ := hc base (0, η)
    exact ⟨w, hw, hη⟩
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose M hM hmatch using fun j => fullRankAffine_frequency_matching A (ε j) (hε j)
  let R₀ : ℕ → ℝ := fun k => Real.exp (2 * Real.pi * (k : ℝ) + θ)
  have hR₀ : Tendsto R₀ atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact (hcast.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add tendsto_const_nhds
  have hR₀s := Real.tendsto_sqrt_atTop.comp hR₀
  have hselect (j : ℕ) : ∀ᶠ k in atTop,
      1 + 2 * C ≤ Real.sqrt (R₀ k) ∧
        6 * ((j : ℝ) + 1) * (1 + M j) ≤ Real.sqrt (R₀ k) :=
    (hR₀s.eventually_ge_atTop _).and (hR₀s.eventually_ge_atTop _)
  obtain ⟨k, hk, hks⟩ := Filter.extraction_forall_of_eventually hselect
  let R : ℕ → ℝ := R₀ ∘ k
  have hR : Tendsto R atTop atTop := hR₀.comp hk.tendsto_atTop
  have hRp (j : ℕ) : 0 < R j := Real.exp_pos _
  choose w hw hwt hwf using fun j =>
    sample_near_ray A base v lam hv C (M j) (ε j) (R j) hC (hM j) (hRp j) (hks j).1
      hcover (hmatch j base)
  let D : ℝ := (2 + C) * C + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have htime (j : ℕ) : ‖(w j).1 - R j • v‖ ≤ D * Real.sqrt (R j) := by
    have hM' : M j ≤ Real.sqrt (R j) := by
      have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hg : 6 * (1 + M j) ≤ 6 * ((j : ℝ) + 1) * (1 + M j) := by
        nlinarith [mul_le_mul_of_nonneg_right hj (by linarith [hM j] : 0 ≤ 1 + M j)]
      have hs : 6 * ((j : ℝ) + 1) * (1 + M j) ≤ Real.sqrt (R j) := (hks j).2
      linarith [hs,hM j]
    exact (hwt j).trans (by dsimp [D]; nlinarith)
  have hfreq (j : ℕ) : ‖(w j).2 + phaseGradient (w j).1 - lam‖ ≤ 2 * ε j := by
    have he : 6 * (1 + M j) / Real.sqrt (R j) ≤ ε j := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 (hRp j))).2
      dsimp [ε]
      have hj : 0 < (j : ℝ) + 1 := by positivity
      field_simp
      have hs : 6 * ((j : ℝ) + 1) * (1 + M j) ≤ Real.sqrt (R j) := (hks j).2
      linarith [hs,hM j]
    linarith [hwf j]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ht.inv_tendsto_atTop.congr (fun j => by simp [ε, one_div])
  have hflim : Tendsto (fun j => (w j).2 + phaseGradient (w j).1) atTop (𝓝 lam) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hεlim.const_mul 2) (fun _ => norm_nonneg _) hfreq
  exact ⟨k, w, D, hk, hD, hw, ⟨hR, htime, hflim⟩,
    eventually_avoids_finite_of_ray w R v hv hR D (Eventually.of_forall htime)⟩

end R551
