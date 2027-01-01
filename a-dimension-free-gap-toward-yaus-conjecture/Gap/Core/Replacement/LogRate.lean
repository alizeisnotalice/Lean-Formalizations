module
public import Gap.Core.Replacement.Time

/-! # Cancellation of the full Fisher term in the logarithmic estimate -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

theorem marker_grad {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) (ht : 0 < t) (hx : 0 < g x) :
    gradS (fun z => marker t (g z)) x =
      (fraction (scale (1/2) t (g x))/g x) • gradS g x := by
  apply grad_comp (φ := marker t) hg
  have hs := pos_scale (1/2) ht hx
  have hd := (((hasDerivAt_id' (g x)).const_mul (t ^ (1/2:ℝ))).const_add 1).log
      (by change 1 + scale (1/2) t (g x) ≠ 0; linarith)
  convert hd using 1
  · rfl
  · unfold fraction scale
    field_simp

theorem marker_smooth {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ z, 0 < g z) (ht : 0 < t) : ContDiff ℝ ∞ (fun z => marker t (g z)) :=
  (contDiff_const.add (contDiff_const.mul hg)).log
    (fun z => (add_pos zero_lt_one (pos_scale (1/2) ht (hp z))).ne')

theorem log_comparison {P V D G : ℝ} (ht : 0 < t) (hp : 0 < P) (hg : 0 ≤ G)
    (h : D/P - P/(2*t) - G ≤ V) :
    -G + (marker t P * V + fraction (scale (1/2) t P)/P*D) ≤ dLog t P V := by
  have hb := frac_mem (pos_scale (1/2) ht hp).le
  have ha := mul_le_mul_of_nonneg_left (by linarith : D/P - G ≤ V + P/(2*t)) hb.1
  rw [mul_sub] at ha
  have he : fraction (scale (1/2) t P)/P*D = fraction (scale (1/2) t P)*(D/P) := by ring
  rw [he,dLog]
  linarith only [ha,mul_le_of_le_one_left hg hb.2]

theorem Bounds.log_rate_lower (hn : 0 < n) (h : Bounds p K) (ht : 0 < t) (ht1 : t ≤ 1) :
    -(K/Real.sqrt t) ≤ ∫ z, Replacement.logRate p t z ∂round n := by
  obtain ⟨G,hG,hG0,hGi,hV⟩ := (h.budget t ht ht1).2
  obtain ⟨g,hg,hp,he⟩ := positive_extension (h.smooth t ht) (h.positive t ht)
  have hi : -(K/Real.sqrt t) ≤ ∫ z, -G z ∂round n := by rw [integral_neg]; exact neg_le_neg hGi
  apply hi.trans
  refine green_comparison hn (h.smooth t ht) (marker_smooth hg hp ht)
    hG.neg (h.logRate.integrable ht) ?_
  filter_upwards [round_support n,hG0,hV] with z hz h0 hv
  rw [marker_grad hg ht (hp z),(he z hz).eq_of_nhds,(grad_local (he z hz)).eq_of_nhds,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact log_comparison ht (h.positive t ht z hz) h0 hv

theorem sqrt_dt (ht : 0 < t) :
    HasDerivAt Real.sqrt (1/(2*Real.sqrt t)) t := by
  simpa only [one_div] using Real.hasDerivAt_sqrt ht.ne'

theorem Bounds.log_monotone (hn : 0 < n) (h : Bounds p K) :
    MonotoneOn (fun t => logMass p t + 2*K*Real.sqrt t) (Ioc 0 1) := by
  apply time_compare (D := fun t => (∫ z, Replacement.logRate p t z ∂round n) + K/Real.sqrt t)
  · intro r hr
    convert (h.log_mass_deriv hr).add ((sqrt_dt hr).const_mul (2*K)) using 1
    · ring
  · intro r hr hr1
    exact neg_le_iff_add_nonneg.mp (h.log_rate_lower hn hr hr1)

end YauGap.Replacement
