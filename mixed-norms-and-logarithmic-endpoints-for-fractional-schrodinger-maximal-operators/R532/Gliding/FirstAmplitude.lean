module
public import R532.Gliding.FirstCandidate

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics
open scoped Classical ENNReal Topology
noncomputable section

def glideFirstAmplitude (L γ κ N:ℝ):ℝ:=L*Real.log (Real.log N)/actualLogWeight 0 γ κ N

theorem glideFirstAmplitude_tends {L γ κ:ℝ}(hL:0<L)
    (hW:actualLogWeight 0 γ κ =o[atTop] actualLogLevel 2):
    Tendsto (glideFirstAmplitude L γ κ) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro C
  let D:=max 1 C
  have hD:0<D:=zero_lt_one.trans_le (le_max_left _ _)
  have H:=hW.bound (show 0<L/(2*D) by positivity)
  let K:=Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1)
  filter_upwards [H,eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop K] with N hN hN' hK
  have hP:=glideLogLevel_two_bounds hN'
  have hW₀:=actualLogWeight_pos 0 γ κ N
  have h2:=actualLogLevel_pos 2 N
  rw [Real.norm_of_nonneg hW₀.le,Real.norm_of_nonneg h2.le] at hN
  change K≤Real.log (Real.log N) at hK
  have hW':actualLogWeight 0 γ κ N≤(L/(2*D))*(2*Real.log (Real.log N)):=
    hN.trans (mul_le_mul_of_nonneg_left (by linarith [hP.2]) (by positivity))
  unfold glideFirstAmplitude
  apply (le_max_right _ _).trans
  apply (le_div_iff₀ hW₀).mpr
  have Hz:=mul_le_mul_of_nonneg_left hW' hD.le
  rwa [show D*(L/(2*D)*(2*Real.log (Real.log N)))=L*Real.log (Real.log N) by field_simp] at Hz

theorem glideFirstCandidate_point_lower {α a A c γ κ B N nL:ℝ}(hα:0<α)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N)
    (hUV:glideLowBand α a c N*N≤A*N)
    (Z:ℤ→ℝ)(n:ℤ)(y t:ℝ)
    (hSum:nL*Real.log (Real.log N)≤
      (glideQuarterRotation*(∑i∈glideCenters B (glidePhysicalStep α N),
        glideScaledAngular α t γ κ (glideLowBand α a c N*N) (A*N) N (y-((i-n:ℤ):ℝ)-Z i))).re):
    glideFirstAmplitude nL γ κ N≤
      ‖glideObserve α t (glideFirstCandidate α a A c γ κ B N Z hR hS) (glidePhysicalStep α N*((n:ℝ)+y))‖:=by
  have H:=glideFirstCandidate_observe hα hR hS hUV Z n y t (B:=B) (γ:=γ) (κ:=κ)
  change _=_ at H
  rw [H] at hSum
  let f:=glideObserve α t (glideFirstCandidate α a A c γ κ B N Z hR hS) (glidePhysicalStep α N*((n:ℝ)+y))
  have hQ:=Complex.re_le_norm (glideQuarterRotation*((actualLogWeight 0 γ κ N:ℂ)*f))
  rw [norm_mul,glideQuarterRotation_norm,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (actualLogWeight_pos _ _ _ _)] at hQ
  unfold glideFirstAmplitude
  apply (div_le_iff₀ (actualLogWeight_pos _ _ _ _)).mpr
  calc
    _≤(glideQuarterRotation*((actualLogWeight 0 γ κ N:ℂ)*f)).re:=hSum
    _≤actualLogWeight 0 γ κ N*‖f‖:=hQ
    _=_:=by ring

end
end R532
