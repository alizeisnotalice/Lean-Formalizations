module
public import R532.CFJLZ36.WeightedLayer

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def ballMass (g:ℝ→ℝ)(x r:ℝ):ℝ≥0∞:=∫⁻y in ball x r,ENNReal.ofReal (g y)

theorem ballMass_measurable {g:ℝ→ℝ}(hg:Measurable g)(r:ℝ):Measurable (fun x=>ballMass g x r):=by
  let F:=fun z:ℝ×ℝ=>({z:ℝ×ℝ|dist z.2 z.1<r}).indicator
    (fun z=>ENNReal.ofReal (g z.2)) z
  have hF:Measurable F:=((hg.comp measurable_snd).ennreal_ofReal).indicator
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have he (x:ℝ):(∫⁻y,F (x,y))=ballMass g x r:=by
    unfold ballMass
    rw [←lintegral_indicator measurableSet_ball]
    rfl
  have hh : Measurable (fun x:ℝ => ∫⁻y,F (x,y)) := Measurable.lintegral_prod_right (f:=fun x y=>F (x,y)) hF
  simpa only [he] using hh

def radiusAverage (g:ℝ→ℝ)(x r:ℝ):ℝ≥0∞:=ballMass g x r / ENNReal.ofReal (2*r)

def truncatedMaxE (g:ℝ→ℝ)(r:ℝ)(x:ℝ):ℝ≥0∞:=
    ⨆a:ℚ,if r≤(a:ℝ) then radiusAverage g x (a:ℝ) else 0

def truncatedMax (g:ℝ→ℝ)(r:ℝ)(x:ℝ):ℝ:=(truncatedMaxE g r x).toReal

theorem truncatedMaxE_measurable {g:ℝ→ℝ}(hg:Measurable g)(r:ℝ):Measurable (truncatedMaxE g r):=by
  unfold truncatedMaxE
  apply Measurable.iSup
  intro a
  by_cases ha:r≤(a:ℝ)
  · simp only [if_pos ha,radiusAverage]
    exact (ballMass_measurable hg _).div measurable_const
  · simp only [if_neg ha];exact measurable_const

theorem truncatedMax_measurable {g:ℝ→ℝ}(hg:Measurable g)(r:ℝ):Measurable (truncatedMax g r):=
  (truncatedMaxE_measurable hg r).ennreal_toReal

theorem truncatedMaxE_le_HL {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r:ℝ}(hr:0<r)(x:ℝ):
    truncatedMaxE g r x≤ENNReal.ofReal (shortInteriorCenteredMax g x):=by
  unfold truncatedMaxE
  apply iSup_le
  intro a
  by_cases ha:r≤(a:ℝ)
  · have ha0:0<(a:ℝ):=hr.trans_le ha
    simp only [if_pos ha,radiusAverage]
    have H:=shortInteriorCenteredMax_avg hg hn hB hb x ha0
    unfold ballMass
    apply (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).2
    rw [←ENNReal.ofReal_mul (show 0 ≤ shortInteriorCenteredMax g x from ENNReal.toReal_nonneg),mul_comm]
    exact H
  · rw [if_neg ha];exact zero_le

theorem truncatedMax_le_HL {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r:ℝ}(hr:0<r)(x:ℝ):
    truncatedMax g r x ≤ shortInteriorCenteredMax g x:=by
  have h:=truncatedMaxE_le_HL hg hn hB hb hr x
  have h':0 ≤ shortInteriorCenteredMax g x:=ENNReal.toReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal h')

theorem truncatedMax_mono_radius {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r s:ℝ}(hr:0<r)(hrs:r ≤ s)(x:ℝ):
    truncatedMax g s x ≤ truncatedMax g r x:=by
  have hTop:truncatedMaxE g r x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (truncatedMaxE_le_HL hg hn hB hb hr x)
  apply ENNReal.toReal_mono hTop
  unfold truncatedMaxE
  apply iSup_le;intro a
  by_cases ha:s≤(a:ℝ)
  · rw [if_pos ha]
    exact le_iSup_of_le a (by rw [if_pos (hrs.trans ha)])
  · rw [if_neg ha];exact zero_le

theorem truncatedMax_ball_bound {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r s:ℝ}(hr:0<r)(hrs:r ≤ s)(x:ℝ):
    ballMass g x s≤ENNReal.ofReal (4*s*truncatedMax g r x):=by
  have hs:0<s:=hr.trans_le hrs
  obtain ⟨a,ha,ha'⟩:=exists_rat_btwn (show s<2*s by linarith)
  have H:radiusAverage g x (a:ℝ) ≤ truncatedMaxE g r x:=
    le_iSup_of_le a (by rw [if_pos (hrs.trans ha.le)])
  have ha0:0<(a:ℝ):=hs.trans ha
  have hTop:truncatedMaxE g r x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (truncatedMaxE_le_HL hg hn hB hb hr x)
  unfold radiusAverage at H
  have H':= (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).1 H
  calc
    _≤ballMass g x (a:ℝ):=lintegral_mono_set (ball_subset_ball ha.le)
    _≤_:=H'
    _=ENNReal.ofReal (truncatedMax g r x*(2*(a:ℝ))):=by
      rw [truncatedMax,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hTop]
    _≤_:=ENNReal.ofReal_le_ofReal (by
      have h:=mul_le_mul_of_nonneg_left (show 2*(a:ℝ)≤4*s by linarith) (ENNReal.toReal_nonneg (a:=truncatedMaxE g r x))
      simpa [truncatedMax,mul_comm] using h)

end
end R532.CFJLZ36
