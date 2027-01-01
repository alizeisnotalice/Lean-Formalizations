module
public import R604.ActualHLCore

/-! ## R604.HL.ActualMaximalComparison -/

@[expose] public section
namespace R604.HL
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

lemma posBallAvg_mono {d:ℕ} {g h:X d→ℝ≥0∞} (x:X d) (r:ℝ) (hh:g≤ h):
    posBallAvg g x r≤ posBallAvg h x r :=
  ENNReal.div_le_div_right (lintegral_mono hh) _

lemma posBallAvg_add {d:ℕ} (g h:X d→ℝ≥0∞) (hg:Measurable g) (x:X d) (r:ℝ):
    posBallAvg (fun z=>g z+h z) x r=posBallAvg g x r+posBallAvg h x r := by
  unfold posBallAvg
  rw [lintegral_add_left hg,ENNReal.add_div]

lemma posBallAvg_dilate_compare {d:ℕ} [Nonempty (Fin d)] (g:X d→ℝ≥0∞)
    {x y:X d} {r s:ℝ} (hr:0< r) (hs:0< s) (hB:ball x r⊆ball y s):
    posBallAvg g x r≤ ENNReal.ofReal ((s/r)^d)*posBallAvg g y s := by
  have Hr:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have Hs:ENNReal.ofReal (s^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs _)
  have Hc:(volume (ball y s))/(volume (ball x r))=ENNReal.ofReal ((s/r)^d):=by
    rw [volume_ball_scale y hs, volume_ball_scale x hr, mul_comm (ENNReal.ofReal (s^d)),
      mul_comm (ENNReal.ofReal (r^d)),ENNReal.mul_div_mul_left _ _ (unitVolume_pos d).ne' (unitVolume_ne_top d)]
    rw [div_pow,ENNReal.ofReal_div_of_pos (pow_pos hr _)]
  have Hy:volume (ball y s)≠0:=(measure_ball_pos volume y hs).ne'
  have Hyt:volume (ball y s)≠⊤:=measure_ball_lt_top.ne
  calc
    posBallAvg g x r = (∫⁻ z in ball x r,g z)/volume (ball x r) := rfl
    _ ≤ (∫⁻ z in ball y s,g z)/volume (ball x r) :=
        ENNReal.div_le_div_right (lintegral_mono_set hB) _
    _ = (volume (ball y s)/volume (ball x r))*posBallAvg g y s := by
      rw [←posAvg_mul_vol g y hs]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := congrArg (fun q:ℝ≥0∞=>q*posBallAvg g y s) Hc

lemma posApertureAvg_le_centered {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) {r:ℝ} (hr:0< r) (x y:X d) (hxy:dist y x≤α*r):
    posBallAvg g y r≤ ENNReal.ofReal ((1+α)^d)*posMax 0 g x := by
  have hs:0<(1+α)*r:=by positivity
  have hB:ball y r⊆ball x ((1+α)*r):=by
    intro z hz
    have H:=dist_triangle z y x
    change dist z x<(1+α)*r
    nlinarith only [H,hxy,show dist z y< r from hz]
  have H:=posBallAvg_dilate_compare g hr hs hB
  rw [show (1+α)*r/r=1+α by field_simp] at H
  exact H.trans (mul_le_mul_right (posAvg_le_max hs (by simp)) _)

theorem posMax_le_centered {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (x:X d):
    posMax α g x≤ ENNReal.ofReal ((1+α)^d)*posMax 0 g x := by
  unfold posMax posApertureAvg
  apply iSup_le;intro r;apply iSup_le;intro y
  split_ifs with h
  · exact posApertureAvg_le_centered hα g h.1 x y h.2
  · exact bot_le

/-- Uniform large-radius comparison using an enlarged admitting ball at x.
Unlike the original manuscript's BV translation route, this works for every
nonnegative measurable datum and directly preserves the actual supremum. -/
lemma large_radius_control {d:ℕ} [Nonempty (Fin d)] {α t r:ℝ} (hα:0<α) (ht:0< t) (hr:t≤ r)
    (g:X d→ℝ≥0∞) (x y z:X d) (hzy:dist z y≤α*r):
    posBallAvg g z r≤ ENNReal.ofReal ((1+dist y x/(α*t))^d)*posMax α g x := by
  have hr0:0< r:=ht.trans_le hr
  let s:=r+dist y x/α
  have hdist:0≤ dist y x:=dist_nonneg
  have hshift:0≤ dist y x/α:=div_nonneg hdist hα.le
  have hs:0< s:=add_pos_of_pos_of_nonneg hr0 hshift
  have hrs:r≤ s:=le_add_of_nonneg_right hshift
  have hzx:dist z x≤α*s:=by
    calc
      dist z x≤ dist z y+dist y x:=dist_triangle _ _ _
      _≤α*r+dist y x:=add_le_add_left hzy _
      _=α*s:=by unfold s;field_simp [hα.ne'] <;> ring
  have H:=posBallAvg_dilate_compare g hr0 hs (ball_subset_ball hrs (x:=z))
  have hS:s/r≤1+dist y x/(α*t):=by
    calc
      s/r=1+(dist y x/α)/r:=by unfold s;rw [add_div,div_self hr0.ne']
      _≤1+(dist y x/α)/t:=add_le_add_right (div_le_div_of_nonneg_left hshift ht hr) _
      _=_:=by ring
  refine H.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hS _))
      (posAvg_le_max hs hzx) (zero_le) (zero_le))

end
end R604.HL

end

/-! ## R604.HL.ActualWeakAperture -/

@[expose] public section
namespace R604.HL
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem aperture_weak_11 {d:ℕ} (hd:0< d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤):
    volume {x:X d|c< posMax α g x}≤
      ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let K:=ENNReal.ofReal ((1+α)^d)
  have hk:0< K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hdiv:0< c/K:=ENNReal.div_pos hc.ne' hKt
  have hdivt:c/K≠⊤:=ENNReal.div_ne_top hct hk.ne'
  have hsub:{x:X d|c< posMax α g x}⊆{x:X d|c/K< posMax 0 g x}:=by
    intro x hx
    have H:=hx.trans_le (posMax_le_centered hα g x)
    change c/K< posMax 0 g x
    exact (ENNReal.div_lt_iff (Or.inl hk.ne') (Or.inl hKt)).mpr (by simpa [mul_comm,K] using H)
  calc
    _ ≤ volume {x:X d|c/K< posMax 0 g x}:=measure_mono hsub
    _ ≤ (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K):=centered_weak_11 hd g hg hdiv hdivt
    _ = _ :=by
      have hInv:(c/K)⁻¹=c⁻¹*K:=by
        rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hc.ne') (Or.inl hct),inv_inv]
      change (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K)=K*3^d*(∫⁻ z,g z)/c
      rw [div_eq_mul_inv,hInv,div_eq_mul_inv]
      ac_rfl

theorem apertureMax_ae_finite {d:ℕ} (hd:0< d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤):
    ∀ᵐ x ∂volume,posMax α g x≠⊤ := by
  let S:Set (X d):={x|posMax α g x=⊤}
  let C:=ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)
  have hCt:C≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hg
  have H(n:ℕ):volume S*(n:ℝ≥0∞)≤ C := by
    by_cases hn:n=0
    · simp [hn]
    have hn':0<(n:ℝ≥0∞):=by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have H:=aperture_weak_11 hd hα g hg hn' (by simp:(n:ℝ≥0∞)≠⊤)
    have hsub:S⊆{x:X d|(n:ℝ≥0∞)< posMax α g x}:=by
      intro x hx
      change posMax α g x=⊤ at hx
      change (n:ℝ≥0∞)< posMax α g x
      rw [hx]
      simp
    exact (ENNReal.le_div_iff_mul_le (Or.inl hn'.ne') (Or.inl (by simp))).mp ((measure_mono hsub).trans H)
  have hh:volume S*⊤≤ C := by
    rw [←ENNReal.iSup_natCast,ENNReal.mul_iSup]
    exact iSup_le H
  have hz:volume S=0 := by
    by_contra hne
    rw [ENNReal.mul_top hne] at hh
    exact hCt (top_le_iff.mp hh)
  rw [ae_iff]
  simpa [S] using hz

end
end R604.HL

end

