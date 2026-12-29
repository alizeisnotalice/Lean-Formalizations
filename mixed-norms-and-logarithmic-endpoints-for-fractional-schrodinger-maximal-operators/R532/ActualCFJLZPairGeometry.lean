module
public import R532.ActualCFJLZClosedSquare

@[expose] public section
namespace R532
open Set Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual common incidence of two separated-slope labels lies in a
single physical ball. No tube model replaces either residual. -/
theorem cfjlz_pair_common_ball {δ F V ρ:ℝ}(hδ:0 < δ)(hF:1 ≤ F)(hV:0 ≤ V)(hρ:0 < ρ)(hρ1:ρ ≤ 1)
    {v₁ v₂ b₁ b₂:ℝ}(hv:|v₁| ≤ V)(hsep:ρ < |v₁-v₂|)
    {z w:ℝ×ℝ}
    (hz₁:|z.1-z.2*v₁-b₁| ≤ F*δ)(hz₂:|z.1-z.2*v₂-b₂| ≤ F*δ)
    (hw₁:|w.1-w.2*v₁-b₁| ≤ F*δ)(hw₂:|w.1-w.2*v₂-b₂| ≤ F*δ):
    w∈cfjlzEuclideanBall z ((10+4*V)*F*δ/ρ):=by
  have hA:|(w.2-z.2)*(v₁-v₂)| ≤ 4*F*δ:=by
    have hEq:(w.2-z.2)*(v₁-v₂)=
        ((z.1-z.2*v₁-b₁)-(w.1-w.2*v₁-b₁))-((z.1-z.2*v₂-b₂)-(w.1-w.2*v₂-b₂)):=by ring
    rw [hEq]
    obtain ⟨hz₁l,hz₁u⟩:=abs_le.mp hz₁
    obtain ⟨hz₂l,hz₂u⟩:=abs_le.mp hz₂
    obtain ⟨hw₁l,hw₁u⟩:=abs_le.mp hw₁
    obtain ⟨hw₂l,hw₂u⟩:=abs_le.mp hw₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul] at hA
  have hY:|w.2-z.2| ≤ 4*F*δ/ρ:=(le_div_iff₀ hρ).2
    ((mul_le_mul_of_nonneg_left hsep.le (abs_nonneg _)).trans hA)
  have hX:|w.1-z.1| ≤ 2*F*δ+V*(4*F*δ/ρ):=by
    have hEq:w.1-z.1=((w.1-w.2*v₁-b₁)-(z.1-z.2*v₁-b₁))+(w.2-z.2)*v₁:=by ring
    rw [hEq]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h1:|(w.1-w.2*v₁-b₁)-(z.1-z.2*v₁-b₁)| ≤ 2*F*δ:=
      by
      obtain ⟨a,b⟩:=abs_le.mp hw₁
      obtain ⟨c,d⟩:=abs_le.mp hz₁
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have h2:=mul_le_mul hY hv (abs_nonneg _) (by positivity : 0 ≤ 4*F*δ/ρ)
    nlinarith only [h1,h2]
  let R:=((10+4*V)*F*δ/ρ)
  have hR:0 < R:=by dsimp[R];positivity
  have hFD:F*δ ≤ F*δ/ρ:=(le_div_iff₀ hρ).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hρ1) (show 0 ≤ F*δ by positivity)])
  have hSum:|w.1-z.1|+|w.2-z.2| < R:=by
    have H:0 < F*δ/ρ:=by positivity
    dsimp [R]
    have he:(10+4*V)*F*δ/ρ=10*(F*δ/ρ)+V*(4*F*δ/ρ):=by ring
    rw [he]
    rw [show 4*F*δ/ρ=4*(F*δ/ρ) by ring] at hY hX ⊢
    nlinarith only [hX,hY,hFD,H]
  change (w.1-z.1)^2+(w.2-z.2)^2 < R^2
  rw [←sq_abs (w.1-z.1),←sq_abs (w.2-z.2)]
  have H:=pow_lt_pow_left₀ hSum (by positivity : 0 ≤ |w.1-z.1|+|w.2-z.2|) (by decide : (2:ℕ)≠0)
  nlinarith [mul_nonneg (abs_nonneg (w.1-z.1)) (abs_nonneg (w.2-z.2))]

/-- Uniform ball count extends to all radii r > =delta for the genuine
unit-square-selected point set, including radii beyond the unit box. -/
theorem cfjlz_pair_count_large {δ d:ℝ}(hδ:0 < δ)(hδ1:δ ≤ 1)(hd:0 < d)
    (P:Finset (ℝ×ℝ))(hBox:(↑P:Set (ℝ×ℝ))⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)
    (hCount:∀q : ℝ × ℝ, ∀r : ℝ, δ ≤ r → r ≤ 1 → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ 35*(r/δ)^d):
    (P.card:ℝ) ≤ 35*(1/δ)^d∧
    ∀q : ℝ × ℝ, ∀r : ℝ, δ ≤ r → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ 35*(r/δ)^d:=by
  have hP:(P.card:ℝ) ≤ 35*(1/δ)^d:=by
    have H:=hCount (1/2,1/2) 1 hδ1 le_rfl
    have he:P.filter (fun z=> z∈cfjlzEuclideanBall (1/2,1/2) 1)=P:=Finset.filter_true_of_mem (fun z hz=> cfjlzClosedSquare_ball (hBox hz))
    rwa [he] at H
  refine ⟨hP,?_⟩
  intro q r hr
  by_cases h:r ≤ 1
  · exact hCount q r hr h
  · exact (by exact_mod_cast Finset.card_filter_le P _ : (_:ℝ) ≤ P.card).trans
      (hP.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (le_of_not_ge h) hδ.le) hd.le) (by norm_num)))

end
end R532
