module

public import Gap.Moving.ObstacleBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Equivalence of the actual scaled charge norm with the volume Laplacian
norm, for a fixed positive density. -/
theorem weightedX_norm_compare (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    {s : ℝ} (hs : 0 < s) : ∃ C₀ > 0, ∃ C₁ > 0, ∀ u : RoundDomain n,
      ‖roundH2D n u‖ ≤ C₀ * ‖weightedH2X p hρ s u‖ ∧
        ‖weightedH2X p hρ s u‖ ≤ C₁ * ‖roundH2D n u‖ := by
  let P := p.positiveExtension
  have hP : Continuous P := p.continuous_positiveExtension hρ
  let K := fun x => (P x)⁻¹
  have hK : Continuous K := hP.inv₀ (fun x => (p.positiveExtension_pos x).ne')
  let M := roundMul (round_support n) P hP
  let N := roundMul (round_support n) K hK
  let E := s • (p.volumeToWeighted.toContinuousLinearMap.comp N)
  let F := s⁻¹ • (M.comp p.volumeToWeighted.symm.toContinuousLinearMap)
  have hMX (v : Lp ℝ 2 (round n)) : M (N v) = v := by
    apply Lp.ext
    filter_upwards [roundMul_ae (round_support n) hP (N v), roundMul_ae (round_support n) hK v]
      with x hx hy
    rw [show M (N v) x = P x * N v x from hx, show N v x = K x * v x from hy, ← mul_assoc]
    have he : P x * K x = 1 := mul_inv_cancel₀ (p.positiveExtension_pos x).ne'
    rw [he, one_mul]
  have hX (u : RoundDomain n) : weightedH2X p hρ s u = E (roundH2D n u) := by
    change p.volumeToWeighted (N (s • roundH2D n u)) = s • p.volumeToWeighted (N (roundH2D n u))
    rw [map_smul, map_smul]
  have hF (u : RoundDomain n) : F (weightedH2X p hρ s u) = roundH2D n u := by
    rw [hX]
    change s⁻¹ • M (p.volumeToWeighted.symm (s • p.volumeToWeighted (N (roundH2D n u)))) = _
    rw [map_smul, p.volumeToWeighted.symm_apply_apply, map_smul, hMX, inv_smul_smul₀ hs.ne']
  refine ⟨1 + ‖F‖, by positivity, 1 + ‖E‖, by positivity, fun u => ⟨?_, ?_⟩⟩
  · conv_lhs => rw [← hF u]
    exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [hX]
    exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The positive shifted intrinsic stress operator is bijective on the actual
round graph. Corrected cross coercivity controls continuation from the
weighted volume shift. -/
theorem bijective_intrinsic_shift (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {a : ℝ} (ha : 0 < a) :
    Function.Bijective (a • weightedH2Value p + weightedH2L p A h.2.1.continuous) := by
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous 1
  let L := weightedH2L p A h.2.1.continuous
  let T := a • V + X
  let B := L - X
  obtain ⟨c, hc, hcross⟩ := weighted_cross_coercive hn p h zero_lt_one
  obtain ⟨C₀, hC₀, C₁, hC₁, hX⟩ := weightedX_norm_compare p h.1.continuous zero_lt_one
  let C := min ((C₀⁻¹)^2) c
  have hC : 0 < C := lt_min (by positivity) hc
  let M := ‖p.volumeToWeighted.symm.toContinuousLinearMap‖
  have hM (u : RoundDomain n) : ‖u.val.1‖ ≤ M * ‖V u‖ := by
    have he : p.volumeToWeighted.symm (V u) = u.val.1 := p.volumeToWeighted.symm_apply_apply _
    simpa only [ContinuousLinearEquiv.coe_coe, he] using
      p.volumeToWeighted.symm.toContinuousLinearMap.le_opNorm (V u)
  have hT : Function.Bijective T := bijective_weighted_shift hn p h.1.continuous ha zero_lt_one
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : RoundDomain n) :
      ‖u‖ ≤ max (M * a⁻¹) (C₁ / C) * ‖(T + t • B) u‖ := by
    let y := (T + t • B) u
    have hy : y = a • V u + (1 - t) • X u + t • L u := by
      change a • V u + X u + t • (L u - X u) = _
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hPos := weighted_value_pair_nonneg hn p h (zero_le_one (α := ℝ)) u
    have hposX : 0 ≤ ⟪V u, X u⟫_ℝ := hPos.2
    have hposL : 0 ≤ ⟪V u, L u⟫_ℝ := hPos.1
    have hVY : a * ‖V u‖^2 ≤ ‖V u‖ * ‖y‖ := by
      apply le_trans _ (real_inner_le_norm (V u) y)
      rw [hy, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith only [mul_nonneg (sub_nonneg.mpr ht.2) hposX, mul_nonneg ht.1 hposL]
    have hV : ‖V u‖ ≤ a⁻¹ * ‖y‖ := by
      by_cases hzero : ‖V u‖ = 0
      · rw [hzero]; positivity
      have hvpos : 0 < ‖V u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have he : ‖V u‖ * (‖V u‖ * a) ≤ ‖V u‖ * ‖y‖ := by convert hVY using 1 <;> ring
      rw [← div_eq_inv_mul, le_div_iff₀ ha]
      exact le_of_mul_le_mul_left he hvpos
    have hXbound : C * ‖roundH2D n u‖^2 ≤ ‖X u‖^2 := by
      have he : C₀⁻¹ * ‖roundH2D n u‖ ≤ ‖X u‖ := by
        rw [← div_eq_inv_mul, div_le_iff₀ hC₀, mul_comm]
        exact (hX u).1
      have hh : (C₀⁻¹)^2 * ‖roundH2D n u‖^2 ≤ ‖X u‖^2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) he 2
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hh
    have hLX : C * ‖roundH2D n u‖^2 ≤ ⟪X u, L u⟫_ℝ := by
      rw [show ⟪X u, L u⟫_ℝ = ⟪L u, X u⟫_ℝ from real_inner_comm _ _]
      exact (mul_le_mul_of_nonneg_right (min_le_right ((C₀⁻¹)^2) c) (sq_nonneg ‖roundH2D n u‖)).trans
        (hcross u)
    have hY : C * ‖roundH2D n u‖^2 ≤ ‖X u‖ * ‖y‖ := by
      apply le_trans _ (real_inner_le_norm (X u) y)
      rw [hy, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ⟪X u, V u⟫_ℝ = ⟪V u, X u⟫_ℝ from real_inner_comm _ _]
      nlinarith only [mul_nonneg ha.le hposX, mul_le_mul_of_nonneg_left hLX ht.1,
        mul_le_mul_of_nonneg_left hXbound (sub_nonneg.mpr ht.2)]
    have hD : ‖roundH2D n u‖ ≤ (C₁ / C) * ‖y‖ := by
      by_cases hzero : ‖roundH2D n u‖ = 0
      · rw [hzero]; positivity
      have hdpos : 0 < ‖roundH2D n u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hh := hY.trans (mul_le_mul_of_nonneg_right (hX u).2 (norm_nonneg y))
      have hh' : (C * ‖roundH2D n u‖) * ‖roundH2D n u‖ ≤
          (C₁ * ‖y‖) * ‖roundH2D n u‖ := by convert hh using 1 <;> ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hC, mul_comm ‖roundH2D n u‖ C]
      exact le_of_mul_le_mul_right hh' hdpos
    have hV' := (hM u).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
    rw [← mul_assoc] at hV'
    have hjet := physical_jet_components_le hn u
    change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) ≤ _
    have hd' := hD.trans (mul_le_mul_of_nonneg_right (le_max_right (M * a⁻¹) _) (norm_nonneg y))
    exact max_le (hV'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)))
      (max_le (hjet.1.trans hd') (hjet.2.trans hd'))
  have hbij := bijective_affine_of_uniform_lower_bound T B
    (show 0 ≤ max (M * a⁻¹) (C₁ / C) from (by positivity : 0 ≤ C₁ / C).trans (le_max_right _ _))
    hT hbound
  have he : T + B = a • weightedH2Value p + weightedH2L p A h.2.1.continuous := by
    change a • V + X + (L - X) = a • V + L
    abel
  rwa [he] at hbij

end YauGap.Moving
