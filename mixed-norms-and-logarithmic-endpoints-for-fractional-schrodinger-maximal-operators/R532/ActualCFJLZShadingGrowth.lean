module
public import R532.ActualCFJLZDualGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem cfjlzShading_projection_area {A:Type*}{s δ:ℝ}(hs:0<s)(hδ:0<δ)
    (z:ℝ×ℝ)(v:A→ℝ)(L:Finset A)(J:Set ℂ)(a b:ℝ)
    (hJ:∀w∈J,w.re∈Icc a b):
    (volume:Measure ℂ).real (cfjlzShading s δ z v L∩J)≤
      Real.pi*(s*δ)^2*((L.filter (fun l=>v l∈Icc ((a-s*δ)/s) ((b+s*δ)/s))).card:ℝ):=by
  let Q:=L.filter (fun l=>v l∈Icc ((a-s*δ)/s) ((b+s*δ)/s))
  let E:=⋃ l∈Q,Metric.ball (cfjlzShadingCenter s z (v l)) (s*δ)
  have hFin:(volume:Measure ℂ) E≠⊤:=by
    apply measure_biUnion_ne_top Q.finite_toSet
    intro l hl
    rw [Complex.volume_ball]
    finiteness
  have hSub:cfjlzShading s δ z v L∩J⊆E:=by
    rintro w ⟨hw,hJw⟩
    obtain ⟨l,hl,hw⟩:=Set.mem_iUnion₂.mp hw
    have hg:=Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hg
    have hx:|w.re-s*v l|<s*δ:=(Complex.abs_re_le_norm _).trans_lt hg
    have hw':w.re∈Icc a b:=hJ w hJw
    have hL:v l∈Icc ((a-s*δ)/s) ((b+s*δ)/s):=by
      have H:=abs_lt.mp hx
      exact ⟨(div_le_iff₀ hs).2 (by linarith [H.2,hw'.1]),(le_div_iff₀ hs).2 (by linarith [H.1,hw'.2])⟩
    exact Set.mem_iUnion₂.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hL⟩,hw⟩
  apply (measureReal_mono hSub hFin).trans
  calc
    _≤∑ l∈Q,(volume:Measure ℂ).real (Metric.ball (cfjlzShadingCenter s z (v l)) (s*δ)):=measureReal_biUnion_finset_le Q _
    _=Real.pi*(s*δ)^2*(Q.card:ℝ):=by
      simp_rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg hs.le hδ.le)]
      simp [mul_comm]

/-- All labels with bounded slopes can be covered by a genuine finite
family of unit intervals, giving the large-interval extension of the
original direction counting hypothesis. -/
theorem cfjlzSlope_interval_all {A:Type*}{δ d B V:ℝ}(hδ:0<δ)(hδ1:δ≤1)
    (hd:0≤d)(hB:0≤B)(hV:0≤V)(v:A→ℝ)(L:Finset A)
    (hVb:∀a∈L,|v a|≤V)
    (hCount:∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 →
      ((L.filter (fun l=>v l∈Icc a b)).card:ℝ)≤B*((b-a)/δ)^d):
    ∀a b:ℝ,δ ≤ b-a →
      ((L.filter (fun l=>v l∈Icc a b)).card:ℝ)≤
        (⌈2*V⌉₊+1:ℝ)*B*((b-a)/δ)^d:=by
  let N:=⌈2*V⌉₊+1
  let j(l:A):ℕ:=⌊v l+V⌋₊
  have hJ:∀l∈L,j l∈Finset.range N:=by
    intro l hl
    have H:=abs_le.mp (hVb l hl)
    have h₀:0≤v l+V:=by linarith
    have hL:v l+V≤2*V:=by linarith
    apply Finset.mem_range.mpr
    unfold N j
    have H':(⌊v l+V⌋₊:ℝ)≤(⌈2*V⌉₊:ℝ):=(Nat.floor_le h₀).trans (hL.trans (Nat.le_ceil _))
    exact Nat.lt_succ_of_le (by exact_mod_cast H')
  have hSum:L.card=∑ i∈Finset.range N,(L.filter (fun l=>j l=i)).card:=Finset.card_eq_sum_card_fiberwise hJ
  have hFib(i:ℕ):((L.filter (fun l=>j l=i)).card:ℝ)≤B*(1/δ)^d:=by
    have hSub:L.filter (fun l=>j l=i)⊆ L.filter (fun l=>v l∈Icc ((i:ℝ)-V) ((i:ℝ)-V+1)):=by
      intro l hl
      obtain ⟨hlL,hlj⟩:=Finset.mem_filter.mp hl
      have H:=abs_le.mp (hVb l hlL)
      have h₀:0≤v l+V:=by linarith
      have h₁:=Nat.floor_le h₀
      have h₂:=Nat.lt_floor_add_one (v l+V)
      change (⌊v l+V⌋₊:ℕ)=i at hlj
      rw [hlj] at h₁ h₂
      exact Finset.mem_filter.mpr ⟨hlL,⟨by linarith,by linarith⟩⟩
    have H:=hCount ((i:ℝ)-V) ((i:ℝ)-V+1) (by linarith) (by linarith)
    rw [show (i:ℝ)-V+1-((i:ℝ)-V)=1 by ring] at H
    exact (by exact_mod_cast Finset.card_le_card hSub :
      ((L.filter (fun l=>j l=i)).card:ℝ)≤(L.filter (fun l=>v l∈Icc ((i:ℝ)-V) ((i:ℝ)-V+1))).card).trans H
  have hTotal:(L.card:ℝ)≤(N:ℝ)*B*(1/δ)^d:=by
    rw [hSum,Nat.cast_sum]
    calc
      _≤∑ i∈Finset.range N,B*(1/δ)^d:=Finset.sum_le_sum (fun i _=>hFib i)
      _=_:=by simp [mul_assoc]
  intro a b hab
  have hN:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by unfold N;omega)
  have hn:N=(⌈2*V⌉₊+1):=rfl
  have hCast:(N:ℝ)=(⌈2*V⌉₊:ℝ)+1:=by simp [N]
  rw [←hCast]
  by_cases h:b-a≤1
  · have H:=mul_le_mul_of_nonneg_right hN (mul_nonneg hB (Real.rpow_nonneg (div_nonneg (hδ.le.trans hab) hδ.le) d))
    exact (hCount a b hab h).trans (by nlinarith only [H])
  · have hPow:(1/δ)^d≤((b-a)/δ)^d:=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (le_of_not_ge h) hδ.le) hd
    exact (by exact_mod_cast (Finset.card_filter_le L (fun l=>v l∈Icc a b)) : ((L.filter (fun l=>v l∈Icc a b)).card:ℝ)≤L.card).trans
      (hTotal.trans (mul_le_mul_of_nonneg_left hPow (mul_nonneg (by positivity) hB)))

theorem cfjlzShading_ball_growth {A:Type*}{s δ d B V:ℝ}(hs:0<s)(hδ:0<δ)(hδ1:δ≤1)
    (hd:0≤d)(hB:0≤B)(hV:0≤V)(z:ℝ×ℝ)(v:A→ℝ)(L:Finset A)
    (hVb:∀a∈L,|v a|≤V)
    (hCount:∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 →
      ((L.filter (fun l=>v l∈Icc a b)).card:ℝ)≤B*((b-a)/δ)^d)
    (q:ℂ){r:ℝ}(hr:s*δ≤r):
    (volume:Measure ℂ).real (cfjlzShading s δ z v L∩Metric.ball q r)≤
      Real.pi*(s*δ)^2*((⌈2*V⌉₊+1:ℝ)*B*(4*(r/(s*δ)))^d):=by
  have hR:0<r:=(mul_pos hs hδ).trans_le hr
  have hA:=cfjlzShading_projection_area hs hδ z v L (Metric.ball q r) (q.re-r) (q.re+r)
    (fun w hw=>by
      have H:=Metric.mem_ball.mp hw
      rw [dist_eq_norm] at H
      have H':|w.re-q.re|<r:=(Complex.abs_re_le_norm _).trans_lt H
      exact ⟨by linarith [(abs_lt.mp H').1],by linarith [(abs_lt.mp H').2]⟩)
  apply hA.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a:ℝ:=(q.re-r-s*δ)/s
  let b:ℝ:=(q.re+r+s*δ)/s
  have hW:b-a=(2*r+2*(s*δ))/s:=by unfold b a;ring
  have hWlow:δ≤b-a:=by
    rw [hW];apply (le_div_iff₀ hs).2;nlinarith only [hr,mul_pos hs hδ]
  have H:=cfjlzSlope_interval_all hδ hδ1 hd hB hV v L hVb hCount a b hWlow
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hB)
  apply Real.rpow_le_rpow (div_nonneg (hδ.le.trans hWlow) hδ.le) _ hd
  rw [hW]
  have he:((2*r+2*(s*δ))/s)/δ=(2*r+2*(s*δ))/(s*δ):=by rw [div_div]
  rw [he,show 4*(r/(s*δ))=(4*r)/(s*δ) by ring]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hs.le hδ.le)
  linarith

end
end R532
