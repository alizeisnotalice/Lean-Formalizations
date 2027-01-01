module

public import Gap.Angular.ZonalRotationPolynomial
public import Gap.Core.Heat

open MeasureTheory Set Filter NormedSpace
open scoped Topology ContDiff Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

theorem rotationHeatProbability_zero
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ H) {n : ℝ} (hn : 0 < n) :
    (rotationHeatProbability b n hn 0 : Measure (unitary (H →L[ℝ] H))) = Measure.dirac 1 := by
  apply rotation_probability_eq_of_moments b
  intro k
  rw [rotationHeatProbability_moment, integral_dirac, map_one, NNReal.coe_zero, zero_smul, exp_zero]

namespace Heat

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {x y : Amb n} {t : ℝ}

noncomputable def rotationPower (n : ℕ) (hn : 0 < n) (x y : Amb n) (j : ℕ) (t : ℝ) : ℝ :=
  rotationMoment (basis n) (show 0 < (n : ℝ) by exact_mod_cast hn)
    (fun g : RoundRotationGroup n ↦ power n j (coord x ((g : End n) y))) t

theorem rotationPower_zero (hn : 0 < n) (x y : Amb n) (j : ℕ) :
    rotationPower n hn x y j 0 = power n j (coord x y) := by
  rw [rotationPower,rotationMoment,Real.toNNReal_zero,rotationHeatProbability_zero,integral_dirac]
  rfl

theorem rotationPower_deriv (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (j : ℕ) (ht : 0 ≤ t) :
    HasDerivWithinAt (rotationPower n hn x y j)
      (jump n (fun j ↦ rotationPower n hn x y j t) j) (Ici 0) t := by
  let f (k : ℕ) : RoundRotationGroup n → ℝ := fun g ↦ power n k (coord x ((g : End n) y))
  let hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := rotationMoment_hasDerivWithinAt (basis n) hnr (zonePower_mem_polynomial n x y j) ht
  have he (g : RoundRotationGroup n) :
      rotationLaplacian (basis n) n (f j) g = jump n (fun k ↦ f k g) j := by
    have hgy : ‖(g : End n) y‖ = Real.sqrt n := by
      change ‖Unitary.linearIsometryEquiv g y‖ = _
      rwa [LinearIsometryEquiv.norm_map]
    rw [rotationLaplacian]
    change (1/(2*(n : ℝ))) * (∑ p : Fin (n+2) × Fin (n+2),
      deriv (deriv (fun (u : ℝ) ↦ power n j (coord x
        ((coordinateRotation (basis n p.1) (basis n p.2) u : End n) ((g : End n) y))))) 0) = _
    have hf : powerJet n 0 (coord x ((g : End n) y)) = fun k ↦ f k g :=
      funext (powerJet_zero n _)
    rw [← hf]
    exact zonePower_second hn hx hgy j
  have he' : rotationMoment (basis n) hnr (rotationLaplacian (basis n) n (f j)) t =
      jump n (fun j ↦ rotationPower n hn x y j t) j := by
    rw [show rotationLaplacian (basis n) n (f j) = fun g ↦ jump n (fun k ↦ f k g) j from funext he]
    let μ : Measure (RoundRotationGroup n) := rotationHeatProbability (basis n) n hnr (Real.toNNReal t)
    have hi (k : ℕ) : Integrable (f k) μ :=
      (rotationPolynomial_regular (basis n) (zonePower_mem_polynomial n x y k)).1.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ g, jump n (fun k ↦ f k g) j ∂μ) = jump n (fun k ↦ ∫ g, f k g ∂μ) j
    simp only [jump,integral_const_mul,integral_sub (hi _) (hi _)]
  rwa [← he'] 

noncomputable def heatPower (n : ℕ) (x y : Amb n) (j : ℕ) (t : ℝ) : ℝ :=
  heatApply (kernel n) t (power n j ∘ coord x) y

theorem heatPower_deriv (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (j : ℕ) (ht : 0 < t) :
    HasDerivAt (heatPower n x y j) (jump n (fun j ↦ heatPower n x y j t) j) t := by
  let f (k : ℕ) := power n k ∘ coord x
  let K := kernel n t y
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) := (power_smooth n k).comp (coord_smooth x)
  have hK : ContDiff ℝ ∞ K := kernel_slice hn ht y
  have h : HasDerivAt (heatPower n x y j) (flow 1 (round n) (f j) t y) t :=
    (flow_deriv hn (isotropic_round_stress hn) ht (hf j).continuous hy).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with r hr
      exact congrFun (heatApply_eq hr (f j)) y)
  have he : flow 1 (round n) (f j) t y = ∫ z, f j z * lapS K z ∂round n := by
    unfold flow
    apply integral_congr_ae
    filter_upwards [round_support n] with z hz
    change series n 1 0 t (coord y z) * f j z = f j z * lapS (profile n t ∘ coord y) z
    rw [profile_equation hn hy hz ht,mul_comm]
  have hIBP : (∫ z, f j z * lapS K z ∂round n) = ∫ z, K z * lapS (f j) z ∂round n := by
    apply neg_injective
    rw [← round_green hn hK (hf j), ← round_green hn (hf j) hK]
    exact integral_congr_ae (ae_of_all _ (fun _ ↦ real_inner_comm _ _))
  rw [he,hIBP] at h
  refine h.congr_deriv ?_
  simp only [heatPower, show t ≠ 0 from ht.ne', heatApply, ite_false]
  rw [integral_congr_ae (f := fun z ↦ K z * lapS (f j) z)
    (g := fun z ↦ K z * jump n (fun k ↦ f k z) j) (by
      filter_upwards [round_support n] with z hz
      have hf' : (f j) = power n j ∘ coord x := rfl
      rw [hf', lap_power hn hx hz]
      exact congrArg (fun q : ℕ → ℝ ↦ K z * jump n q j)
        (funext (powerJet_zero n (coord x z))) )]
  have hi (k : ℕ) : Integrable (fun z ↦ K z * f k z) (round n) :=
    (isotropic_round_stress hn).integrable (hK.continuous.mul (hf k).continuous)
  change (∫ z, K z * jump n (fun k ↦ f k z) j ∂round n) =
    jump n (fun k ↦ ∫ z, K z * f k z ∂round n) j
  rw [jump, ← integral_sub (hi _) (hi _), ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun _ ↦ by unfold jump; ring)

theorem heatPower_continuous (hn : 0 < n) (x : Amb n) (hy : ‖y‖ = Real.sqrt n) (j : ℕ) :
    ContinuousOn (heatPower n x y j) (Ici 0) := by
  refine (heat_continuous hn ((power_smooth n j).comp (coord_smooth x))).comp
    (continuous_id.prodMk continuous_const).continuousOn ?_
  intro s hs
  exact ⟨hs,hy⟩

/-- Uniqueness of the finite triangular Jacobi moment system on each compact
positive time interval, with continuity at the initial endpoint. -/
theorem triangular_moments_eq (n : ℕ) (A B : ℕ → ℝ → ℝ)
    (hA : ∀ j, ContinuousOn (A j) (Ici 0))
    (hB : ∀ j, ContinuousOn (B j) (Ici 0))
    (hdA : ∀ j s, 0 < s → HasDerivAt (A j) (jump n (fun k ↦ A k s) j) s)
    (hdB : ∀ j s, 0 < s → HasDerivAt (B j) (jump n (fun k ↦ B k s) j) s)
    (h0 : ∀ j, A j 0 = B j 0) :
    ∀ j s, 0 ≤ s → A j s = B j s := by
  intro j
  induction j with
  | zero =>
    intro s hs
    let F := fun t ↦ A 0 t - B 0 t
    have hh (a : ℝ) (ha : 0 < a) (has : a ≤ s) : F s = F a := by
      refine eq_of_has_deriv_right_eq (f' := fun _ ↦ 0) (g := fun _ ↦ F a) ?_
        (fun z _ ↦ (hasDerivAt_const z (F a)).hasDerivWithinAt)
        ((hA 0).sub (hB 0) |>.mono (fun z hz ↦ ha.le.trans hz.1))
        continuousOn_const rfl s ⟨has, le_rfl⟩
      intro z hz
      simpa only [F,jump_zero,sub_self] using
        ((hdA 0 z (ha.trans_le hz.1)).sub (hdB 0 z (ha.trans_le hz.1))).hasDerivWithinAt
    rcases hs.eq_or_lt with he|hp
    · simpa [← he] using h0 0
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), F a = F s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with a ha hlt
      exact (hh a ha hlt.le).symm
    have hf := ((hA 0).sub (hB 0) 0 le_rfl).mono (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
    have hz : F 0 = F s := tendsto_nhds_unique hf (tendsto_const_nhds.congr' (hev.mono (fun _ ha ↦ ha.symm)))
    exact sub_eq_zero.mp (hz.symm.trans (sub_eq_zero.mpr (h0 0)))
  | succ j IH =>
    intro s hs
    let F := fun t ↦ Real.exp (rate n (j+1) * t) * (A (j+1) t - B (j+1) t)
    have hderiv (z : ℝ) (hz : 0 < z) : HasDerivAt F 0 z := by
      have hE := ((hasDerivAt_id' z).const_mul (rate n (j+1))).exp
      have hd := hE.mul ((hdA (j+1) z hz).sub (hdB (j+1) z hz))
      change HasDerivAt F _ z at hd
      rw [jump_succ,jump_succ,IH z hz.le] at hd
      convert hd using 1
      simp only [Pi.sub_apply]
      ring
    have hc : ContinuousOn F (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hA _).sub (hB _))
    rcases hs.eq_or_lt with he|hp
    · simpa [← he] using h0 (j+1)
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), F a = F s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with a ha hlt
      refine (eq_of_has_deriv_right_eq (f' := fun _ ↦ 0) (g := fun _ ↦ F a)
        (fun z hz ↦ (hderiv z (ha.trans_le hz.1)).hasDerivWithinAt)
        (fun z _ ↦ (hasDerivAt_const z (F a)).hasDerivWithinAt)
        (hc.mono (fun z hz ↦ ha.le.trans hz.1)) continuousOn_const rfl s ⟨hlt.le,le_rfl⟩).symm
    have hf := (hc 0 le_rfl).mono (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
    have hz : F 0 = F s := tendsto_nhds_unique hf (tendsto_const_nhds.congr' (hev.mono (fun _ ha ↦ ha.symm)))
    have hz0 : F 0 = 0 := by simp [F,h0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hz.symm.trans hz0)).resolve_left (Real.exp_ne_zero _))

theorem rotationPower_eq_heatPower (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
    (j : ℕ) (ht : 0 ≤ t) : rotationPower n hn x y j t = heatPower n x y j t := by
  apply triangular_moments_eq n _ _ (fun k s hs ↦ (rotationPower_deriv hn hx hy k hs).continuousWithinAt)
    (heatPower_continuous hn x hy) ?_ (fun k s hs ↦ heatPower_deriv hn hx hy k hs) ?_ j t ht
  · exact fun k s hs ↦ (rotationPower_deriv hn hx hy k hs.le).hasDerivAt (Ici_mem_nhds hs)
  · intro k
    rw [rotationPower_zero, heatPower, heatApply, ite_eq_left rfl, Function.comp_apply]

end Heat
end YauGap
