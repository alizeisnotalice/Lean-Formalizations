module

public import Gap.Angular.ActualMovingDualBandApprox
public import Gap.Endpoint.CommonSmoothBandCutoff

@[expose] public noncomputable section

namespace YauGap.Geometry

open MeasureTheory Filter Set Moving Recovery Endpoint
open scoped ContDiff Topology

private theorem log_cutoff_profile {a₀ a₁ b₁ b₀ : ℝ}
    (ha : a₀ < a₁) (hb : b₁ < b₀) :
    ∃ e > 0, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, φ z ∈ Icc 0 1) ∧
      (∀ z ≤ a₀+e, φ z = 0) ∧ (∀ z ≥ b₀-e, φ z = 0) ∧
      (∀ z ∈ Icc (a₁-e) (b₁+e), φ z = 1) := by
  let e := min ((a₁-a₀)/4) ((b₀-b₁)/4)
  have he : 0 < e := lt_min (by linarith only [ha]) (by linarith only [hb])
  have hel : e ≤ (a₁-a₀)/4 := min_le_left _ _
  have her : e ≤ (b₀-b₁)/4 := min_le_right _ _
  have ha' : a₀+e < a₁-e := by linarith only [ha,hel]
  have hb' : -(b₀-e) < -(b₁+e) := by linarith only [hb,her]
  let φ z := risingCutoff (a₀+e) (a₁-e) z*risingCutoff (-(b₀-e)) (-(b₁+e)) (-z)
  have hφ : ContDiff ℝ ∞ φ := (risingCutoff_smooth _ _).mul
    ((risingCutoff_smooth _ _).comp contDiff_id.neg)
  have hl (z : ℝ) (hz : z ≤ a₀+e) : φ z = 0 := by
    unfold φ
    rw [risingCutoff_zero ha' hz,zero_mul]
  have hr (z : ℝ) (hz : b₀-e ≤ z) : φ z = 0 := by
    unfold φ
    rw [risingCutoff_zero hb' (neg_le_neg hz),mul_zero]
  refine ⟨e,he,φ,hφ,?_,?_,hl,hr,?_⟩
  · apply HasCompactSupport.intro (isCompact_Icc (a := a₀+e) (b := b₀-e))
    intro z hz
    by_cases hz' : z ≤ a₀+e
    · exact hl z hz'
    · exact hr z (le_of_not_ge fun h => hz ⟨le_of_not_ge hz',h⟩)
  · intro z
    exact ⟨mul_nonneg (risingCutoff_nonneg _ _ _) (risingCutoff_nonneg _ _ _),
      (mul_le_of_le_one_left (risingCutoff_nonneg _ _ _) (risingCutoff_le_one _ _ _)).trans (risingCutoff_le_one _ _ _)⟩
  · intro z hz
    unfold φ
    rw [risingCutoff_one ha' hz.1,risingCutoff_one hb' (neg_le_neg hz.2),one_mul]

/-- Two fixed nested bands of the actual single-obstacle moving scale
have a smooth cutoff whose derivative costs are independent of the
physical data and of dimension. -/
theorem exists_actual_single_smooth_band_cutoff {c ci Ci C : ℝ}
    (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hC : Ci < C) :
    ∃ G ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
      {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
      (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ y ∂weighted ρ, max
        (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
        (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
      {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32),
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
      ∃ ζ : Amb n → ℝ, ContDiff ℝ ∞ ζ ∧
        (∀ y, ζ y ∈ Icc 0 1) ∧
        ∀ y, ‖y‖ = Real.sqrt n →
          (y ∈ centralBand ci Ci s v t → ζ y = 1) ∧
          (ζ y ≠ 0 → y ∈ centralBand c C s v t) ∧
          2*|lapS ζ y|+14*‖gradS ζ y‖^2 ≤ G/t := by
  have hci₀ := hc.trans hci
  have hCi := hci₀.trans_le hii
  have hC₀ := hCi.trans hC
  obtain ⟨e,he,φ,hφ,hφC,hφB,hφL,hφR,hφI⟩ := log_cutoff_profile
    ((Real.log_lt_log_iff hc hci₀).mpr hci) ((Real.log_lt_log_iff hCi hC₀).mpr hC)
  have hφ' : ContDiff ℝ 1 (deriv φ) := (hφ.of_le (show 1+1 ≤ ∞ by simp)).deriv'
  obtain ⟨D,hD,hBD⟩ := exists_abs_bound_of_compact_support hφ'.continuous hφC.deriv
  obtain ⟨E,hE,hBE⟩ := exists_abs_bound_of_compact_support hφ'.continuous_deriv_one hφC.deriv.deriv
  let G := 30000*(2*(D+E)+14*D^2)
  refine ⟨G,by unfold G; positivity,?_⟩
  intro n ρ A hn p h s ε b M hs hε hb hM u q hq hq₀ hu t ht htU
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
  have htU₁ : t ≤ ε^2/32 := by linarith only [ht,htU]
  have hx₀ : ‖(Real.sqrt n) • (EuclideanSpace.single (0 : Fin (n+2)) (1:ℝ))‖ = Real.sqrt n := by
    simp [norm_smul,Real.sqrt_nonneg]
  have hS : S.Nonempty := ⟨_, by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx₀⟩
  have hspt (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :=
    actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU₁ hy
  have hv : Continuous v := (hspt _ hx₀).2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn hS hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (actual_moving_log_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU
    (show ‖y₀‖ = Real.sqrt n by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy₀)).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy)
  obtain ⟨g,hg,hgj⟩ := exists_smooth_log_approx hn ht hm hmp
    (fun y hy => (hspt y hy).1) (fun y hy => (hspt y hy).2.1)
    (fun _ hd => actual_scale_smooth_approx hn p h hs hε hM u q hq hu ht htU₁ hd) he
  let L := g + fun _ => -Real.log s
  have hL : ContDiff ℝ ∞ L := hg.add contDiff_const
  have hgrad : gradS L = gradS g := by
    unfold L
    rw [gradS_add hg contDiff_const]
    have heq : gradS (fun _ : Amb n => -Real.log s) = 0 := by
      funext x
      simp [gradS,gradient,fderiv_const_apply]
    rw [heq,add_zero]
  have hlap : lapS L = lapS g := by simp only [lapS,hgrad]
  let ζ := φ ∘ L
  refine ⟨ζ,hφ.comp hL,fun y => hφB (L y),?_⟩
  intro y hy
  obtain ⟨herr,hGg,hLg⟩ := hgj y hy
  have hvp := hm.trans_le (hmp y hy)
  have hErr : |Real.log (v y/s)-L y| ≤ e := by
    rw [Real.log_div hvp.ne' hs.ne']
    convert herr using 1
    simp only [L,Pi.add_apply]
    ring
  have hlo := (abs_le.mp hErr).1
  have hhi := (abs_le.mp hErr).2
  have hratio : 0 < v y/s := div_pos hvp hs
  refine ⟨?_,?_,?_⟩
  · intro hy'
    have h₁ : Real.log ci ≤ Real.log (v y/s) :=
      (Real.log_le_log_iff hci₀ hratio).mpr ((le_div_iff₀ hs).mpr hy'.1)
    have h₂ : Real.log (v y/s) ≤ Real.log Ci :=
      (Real.log_le_log_iff hratio hCi).mpr ((div_le_iff₀ hs).mpr hy'.2)
    exact hφI _ ⟨by linarith only [h₁,hhi],by linarith only [h₂,hlo]⟩
  · intro hy'
    have h₁ : Real.log c+e < L y := lt_of_not_ge fun h => hy' (hφL (L y) h)
    have h₂ : L y < Real.log C-e := lt_of_not_ge fun h => hy' (hφR (L y) h)
    exact ⟨(le_div_iff₀ hs).mp ((Real.log_le_log_iff hc hratio).mp (by linarith only [h₁,hlo])),
      (div_le_iff₀ hs).mp ((Real.log_le_log_iff hratio hC₀).mp (by linarith only [h₂,hhi]))⟩
  · have hJetG : ‖gradS ζ y‖^2 ≤ D^2*(30000/t) := by
      rw [show ζ = φ ∘ L from rfl,round_gradient_chain (hL.differentiable (by simp)) (hφ.differentiable (by simp)),
        norm_smul,Real.norm_eq_abs,mul_pow,hgrad]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hBD _) 2) hGg (sq_nonneg _) (sq_nonneg _)
    have hJetL : |lapS ζ y| ≤ (D+E)*(30000/t) := by
      rw [show ζ = φ ∘ L from rfl,round_lap_chain hn hL hφ hy,hlap,hgrad]
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_nonneg (sq_nonneg (‖gradS g y‖))]
      exact (add_le_add (mul_le_mul (hBD _) hLg (abs_nonneg _) hD)
        (mul_le_mul (hBE _) hGg (sq_nonneg _) hE)).trans_eq (by ring)
    calc
      _ ≤ 2*((D+E)*(30000/t))+14*(D^2*(30000/t)) := by gcongr
      _ = G/t := by unfold G; ring

end YauGap.Geometry
