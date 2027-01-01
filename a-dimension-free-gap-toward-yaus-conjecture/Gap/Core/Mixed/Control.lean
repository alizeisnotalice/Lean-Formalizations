module
public import Gap.Core.Mixed.Energy

/-! # Quantitative polarization for the exact and co-closed parts -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

theorem Babs (hn : 2 ≤ n) (h : SmoothPair ρ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    |B ρ A f g| ≤ Real.sqrt (D ρ A f) * Real.sqrt (D ρ A g) := by
  rw [← Real.sqrt_mul (D_nonneg hn h hf),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (smooth_half_defect_sq_le (by omega) h hf hg)

theorem polar_control (hn : 2 ≤ n) (h : SmoothPair ρ A) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hz : ContDiff ℝ ∞ z) (hab : Charge ρ s a b) (hwz : Charge ρ s w z)
    (he : u = w + z) (hJ : Real.sqrt (energy (weighted ρ) A z) ≤ J ρ A s α ∧
      Real.sqrt (B ρ A w z) ≤ J ρ A s α) :
    |B ρ A b u| ≤ 4 * Real.sqrt (err ρ A a b) * J ρ A s α := by
  have hn' : 0 < n := by omega
  have hi := hab.nonneg hn' h hs ha hb
  have hj := hwz.nonneg hn' h hs hw hz
  obtain ⟨h1,h2,h3,h4⟩ := err_bounds hn h ha hb
  have hp := hi.trans h4
  have hζ := (Real.sqrt_le_sqrt (D_le ρ A z)).trans hJ.1
  have h5 := (Babs hn h ha hz).trans (mul_le_mul (Real.sqrt_le_sqrt h1) hζ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h6 := (Babs hn h hb hz).trans (mul_le_mul (Real.sqrt_le_sqrt h2) hζ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h7 : |B ρ A w b + B ρ A a z| ≤
      2 * Real.sqrt (err ρ A a b) * J ρ A s α := by
    have h8 := hab.discrim hn' h hs ha hb hw hz hwz
    apply le_trans (b := 2 * Real.sqrt (B ρ A a b) * Real.sqrt (B ρ A w z))
    · apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hi,Real.sq_sqrt hj]
      norm_num
      exact h8
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) zero_le_two)
        hJ.2 (Real.sqrt_nonneg _) (by positivity)
  rw [he,B_add hn' h hb hw hz,B_comm h b w]
  obtain ⟨hl1,hu1⟩ := abs_le.mp h5
  obtain ⟨hl2,hu2⟩ := abs_le.mp h6
  obtain ⟨hl3,hu3⟩ := abs_le.mp h7
  exact abs_le.mpr ⟨by linarith only [hu1,hl2,hl3],by linarith only [hl1,hu2,hu3]⟩

theorem exact_control (hn : 2 ≤ n) (h : SmoothPair ρ A) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hab : Charge ρ s a b)
    (hα : ContDiff ℝ ∞ α) (hu : ContDiff ℝ ∞ u) (hη : CoClosed η)
    (he : α = gradS u + η) (hc : covMass η + formMass η = curlSq α) :
    |B ρ A b u| ≤ 4 * Real.sqrt (err ρ A a b) * J ρ A s α := by
  have hn' : 0 < n := by omega
  obtain ⟨w,z,hw,hz,hu',hwz⟩ := split hn' h hs hu
  exact polar_control hn h hs ha hb hw hz hab hwz hu'
    (energy_of_split hn' h hs hα hu hη he hc hw hz hwz hu')

end YauGap.Mixed
