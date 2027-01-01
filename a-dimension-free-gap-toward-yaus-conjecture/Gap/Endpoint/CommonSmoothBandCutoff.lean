module

public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Endpoint.ActualActivationSupport
public import Gap.Angular.WeakCaccioppoli
public import Gap.Core.Transport.Range

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Recovery Transport
open scoped ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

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

/-- A smooth spatial cutoff between two fixed nested bands of the true
common scale. Its derivative budget is independent of dimensions,
the list of weights, the scale s, and t. -/
theorem exists_common_smooth_band_cutoff {c ci Ci C : ℝ}
    (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hC : Ci < C) :
    ∃ G ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {T t : ℝ},
      Transport.Range Q c C T → t ∈ Ioc 0 T →
      ∃ ζ : Amb n → ℝ, ContDiff ℝ ∞ ζ ∧
        (∀ y, ζ y ∈ Icc 0 1) ∧
        ∀ y, ‖y‖ = Real.sqrt n →
          (y ∈ centralBand ci Ci s Q.scale t → ζ y = 1) ∧
          (ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t) ∧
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
  intro n ρ A hn p h s ι Q T t B ht
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  let v := Q.scale t
  have hU := (B.time ht).1
  have htU : t ≤ Q.U := by linarith only [ht.1,hU]
  have hx₀ : ‖(Real.sqrt n) • (EuclideanSpace.single (0 : Fin (n+2)) (1:ℝ))‖ = Real.sqrt n := by
    simp [norm_smul,Real.sqrt_nonneg]
  have hS : S.Nonempty := ⟨_, by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx₀⟩
  have hspt (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := Q.spatial B.hs ht.1 htU hy
  have hv : Continuous v := (hspt _ hx₀).2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn hS hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (Q.temporal B.hs
    (show ‖y₀‖ = Real.sqrt n by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy₀) ht.1 hU).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy)
  obtain ⟨g,hg,hgj⟩ := exists_smooth_log_approx hn ht.1 hm hmp
    (fun y hy => (hspt y hy).1) (fun y hy => (hspt y hy).2.1)
    (fun d hd => Q.smooth_approx B.hs ht.1 htU hd) he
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
    rw [Real.log_div hvp.ne' B.hs.ne']
    convert herr using 1
    simp only [L,Pi.add_apply]
    ring
  have hlo := (abs_le.mp hErr).1
  have hhi := (abs_le.mp hErr).2
  have hratio : 0 < v y/s := div_pos hvp B.hs
  refine ⟨?_,?_,?_⟩
  · intro hy'
    have h₁ : Real.log ci ≤ Real.log (v y/s) :=
      (Real.log_le_log_iff hci₀ hratio).mpr ((le_div_iff₀ B.hs).mpr hy'.1)
    have h₂ : Real.log (v y/s) ≤ Real.log Ci :=
      (Real.log_le_log_iff hratio hCi).mpr ((div_le_iff₀ B.hs).mpr hy'.2)
    exact hφI _ ⟨by linarith only [h₁,hhi],by linarith only [h₂,hlo]⟩
  · intro hy'
    have h₁ : Real.log c+e < L y := lt_of_not_ge fun h => hy' (hφL (L y) h)
    have h₂ : L y < Real.log C-e := lt_of_not_ge fun h => hy' (hφR (L y) h)
    exact ⟨(le_div_iff₀ B.hs).mp ((Real.log_le_log_iff hc hratio).mp (by linarith only [h₁,hlo])),
      (div_le_iff₀ B.hs).mp ((Real.log_le_log_iff hratio hC₀).mp (by linarith only [h₂,hhi]))⟩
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

end YauGap.Endpoint
