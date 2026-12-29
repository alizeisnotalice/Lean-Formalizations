module
public import R532.ActualCFJLZDualShading

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def cfjlzDualPoint (s:ℝ)(z:ℝ×ℝ):ℂ:=⟨-z.2,s*z.1⟩

def cfjlzUndualPoint (s:ℝ)(w:ℂ):ℝ×ℝ:=(w.im/s,-w.re)

theorem cfjlzDualPoint_inverse {s:ℝ}(hs:0<s)(w:ℂ):
    cfjlzDualPoint s (cfjlzUndualPoint s w)=w:=by
  apply Complex.ext <;> simp [cfjlzDualPoint,cfjlzUndualPoint,hs.ne'] <;> field_simp

theorem cfjlzDualPoint_injective {s:ℝ}(hs:0<s):Function.Injective (cfjlzDualPoint s):=by
  intro z w he
  have hx:=congrArg Complex.im he
  have hy:=congrArg Complex.re he
  change s*z.1=s*w.1 at hx
  change -z.2= -w.2 at hy
  exact Prod.ext ((mul_right_inj' hs.ne').mp hx) (neg_inj.mp hy)

theorem cfjlzDualPoint_dist_lower {s:ℝ}(hs:0<s)(hs1:s≤1)(z w:ℝ×ℝ):
    s^2*((z.1-w.1)^2+(z.2-w.2)^2)≤dist (cfjlzDualPoint s z) (cfjlzDualPoint s w)^2:=by
  rw [dist_eq_norm,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change s^2*((z.1-w.1)^2+(z.2-w.2)^2)≤(-z.2-(-w.2))*(-z.2-(-w.2))+(s*z.1-s*w.1)*(s*z.1-s*w.1)
  have H:0≤1-s^2:=by nlinarith only [mul_le_mul hs1 hs1 hs.le (by norm_num : (0:ℝ)≤1)]
  nlinarith only [mul_nonneg H (sq_nonneg (z.2-w.2))]

theorem cfjlzDualPoint_ball_subset {s r:ℝ}(hs:0<s)(hs1:s≤1)(hr:0<r)(q:ℂ):
    (cfjlzDualPoint s) ⁻¹' Metric.ball q r⊆cfjlzEuclideanBall (cfjlzUndualPoint s q) (r/s):=by
  intro z hz
  have hL:=cfjlzDualPoint_dist_lower hs hs1 z (cfjlzUndualPoint s q)
  rw [cfjlzDualPoint_inverse hs] at hL
  have hb:dist (cfjlzDualPoint s z) q<r:=Metric.mem_ball.mp hz
  have hD:dist (cfjlzDualPoint s z) q^2<r^2:=by
    nlinarith only [mul_pos (sub_pos.mpr hb) (add_pos_of_pos_of_nonneg hr (show 0≤dist (cfjlzDualPoint s z) q from dist_nonneg))]
  change (z.1-(cfjlzUndualPoint s q).1)^2+(z.2-(cfjlzUndualPoint s q).2)^2<(r/s)^2
  rw [div_pow]
  apply (lt_div_iff₀ (show 0<s^2 by positivity)).2
  rw [mul_comm]
  exact hL.trans_lt hD

/-- The transformed dual line parameters really satisfy the separated
Katz–Tao hypotheses at Δ=sδ, not just a count of the original points. -/
theorem cfjlzDualPoint_KatzTao {δ d s:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hd:0<d)(hs:0<s)(hs1:s≤1)
    (T:Finset (ℝ×ℝ))(hBox:(↑T:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (hSep:∀z∈T,∀w∈T,z≠w→δ^2≤(z.1-w.1)^2+(z.2-w.2)^2)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 →
        ((T.filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤35*(r/δ)^d):
    let U:=T.image (cfjlzDualPoint s)
    U.card=T.card∧
      (∀z∈U,∀w∈U,z≠w→s*δ≤dist z w)∧
      ∀q:ℂ,∀r:ℝ,s*δ ≤ r → r ≤ 1 →
        ((U.filter (fun z=>z∈Metric.ball q r)).card:ℝ)≤35*(r/(s*δ))^d:=by
  let U:=T.image (cfjlzDualPoint s)
  change U.card=T.card∧_
  refine ⟨Finset.card_image_of_injective _ (cfjlzDualPoint_injective hs),?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hb
    have h:=hSep z hz w hw (fun h=>hab (congrArg _ h))
    have H: (s*δ)^2≤dist (cfjlzDualPoint s z) (cfjlzDualPoint s w)^2:=by
      calc
        _=s^2*δ^2:=by ring
        _≤_:=mul_le_mul_of_nonneg_left h (sq_nonneg s)
        _≤_:=cfjlzDualPoint_dist_lower hs hs1 z w
    by_contra! hlt
    have hPos:0<s*δ:=mul_pos hs hδ
    have hContr:=mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hPos (show 0≤dist (cfjlzDualPoint s z) (cfjlzDualPoint s w) from dist_nonneg))
    nlinarith only [H,hContr]
  · intro q r hr hr1
    have hr0:0<r:=(mul_pos hs hδ).trans_le hr
    have hR:δ≤r/s:=(le_div_iff₀ hs).2 (by simpa only [mul_comm] using hr)
    have he:r/s/δ=r/(s*δ):=by rw [div_div]
    have hSub:U.filter (fun a=>a∈Metric.ball q r)⊆
        (T.filter (fun z=>z∈cfjlzEuclideanBall (cfjlzUndualPoint s q) (r/s))).image (cfjlzDualPoint s):=by
      intro a ha
      obtain ⟨z,hz,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      have hb:cfjlzDualPoint s z∈Metric.ball q r:=he.symm ▸ (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,cfjlzDualPoint_ball_subset hs hs1 hr0 q hb⟩,he⟩
    by_cases hh:r/s≤1
    · have H:=hCount (cfjlzUndualPoint s q) (r/s) hR hh
      rw [he] at H
      exact (by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le :
        ((U.filter (fun a=>a∈Metric.ball q r)).card:ℝ)≤
         (T.filter (fun z=>z∈cfjlzEuclideanBall (cfjlzUndualPoint s q) (r/s))).card).trans H
    · have H:=hCount (1/2,1/2) 1 hδ1 le_rfl
      have hT:T.filter (fun z=>z∈cfjlzEuclideanBall (1/2,1/2) 1)=T:=
        Finset.filter_true_of_mem (fun z hz=>cfjlzClosedSquare_ball (hBox hz))
      rw [hT] at H
      have hPow:(1/δ)^d≤(r/(s*δ))^d:=Real.rpow_le_rpow (by positivity)
        (by rw [←he];exact div_le_div_of_nonneg_right (le_of_not_ge hh) hδ.le) hd.le
      have hC:((U.filter (fun a=>a∈Metric.ball q r)).card:ℝ)≤T.card:=by
        have h:=Finset.card_filter_le (s:=U) (p:=fun a=>a∈Metric.ball q r)
        exact_mod_cast h.trans Finset.card_image_le
      exact hC.trans (H.trans (mul_le_mul_of_nonneg_left hPow (by norm_num)))

theorem cfjlzShading_near_line {A:Type*}{s δ:ℝ}(z:ℝ×ℝ)(v:A→ℝ)(L:Finset A):
    cfjlzShading s δ z v L⊆{w|Metric.infDist w (cfjlzDualLine s z)<s*δ}:=by
  intro w hw
  obtain ⟨a,ha,hw⟩:=Set.mem_iUnion₂.mp hw
  exact (Metric.infDist_le_dist_of_mem (cfjlzShadingCenter_mem_line s z (v a))).trans_lt (Metric.mem_ball.mp hw)

theorem cfjlzShading_unit_ball {A:Type*}{s δ V:ℝ}(hs:0<s)(hδ:0<δ)(hδ1:δ≤1)(hV:0≤V)
    (hsV:s*(2+2*V)<1)(z:ℝ×ℝ)(hz:z∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (v:A→ℝ)(L:Finset A)(hv:∀a∈L,|v a| ≤ V):
    cfjlzShading s δ z v L⊆Metric.ball 0 1:=by
  intro w hw
  obtain ⟨a,ha,hw⟩:=Set.mem_iUnion₂.mp hw
  let c:=cfjlzShadingCenter s z (v a)
  have hNorm:‖c‖ ≤ s*(1+2*V):=by
    apply (Complex.norm_le_abs_re_add_abs_im c).trans
    change |s*v a|+|s*z.1-z.2*(s*v a)| ≤ s*(1+2*V)
    have h₁:|s*v a| ≤ s*V:=by rw [abs_mul,abs_of_pos hs];exact mul_le_mul_of_nonneg_left (hv a ha) hs.le
    have h₂:|s*z.1| ≤ s:=by
      rw [abs_mul,abs_of_pos hs,abs_of_nonneg hz.1.1]
      nlinarith only [mul_le_mul_of_nonneg_left hz.1.2 hs.le]
    have h₃:|z.2*(s*v a)| ≤ s*V:=by
      rw [abs_mul,abs_of_nonneg hz.2.1]
      exact (mul_le_mul hz.2.2 h₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₄:|s*z.1-z.2*(s*v a)| ≤ |s*z.1|+|z.2*(s*v a)|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (s*z.1) (-(z.2*(s*v a)))
    exact (add_le_add h₁ (h₄.trans (add_le_add h₂ h₃))).trans_eq (by ring)
  have hD:‖w-c‖ < s*δ:=by simpa only [Metric.mem_ball,dist_eq_norm] using hw
  have hW:=norm_add_le (w-c) c
  rw [sub_add_cancel] at hW
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith only [hNorm,hD,hW,hsV,mul_le_mul_of_nonneg_left hδ1 hs.le]

end
end R532
