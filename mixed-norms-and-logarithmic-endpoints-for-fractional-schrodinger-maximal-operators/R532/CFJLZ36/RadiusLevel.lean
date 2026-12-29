module
public import R532.CFJLZ36.RadiusMax
public import R532.CFJLZ36.WeightedError

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem truncatedMax_witness {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r l:ℝ}(hr:0<r)(hl:0<l){x:ℝ}
    (hx:l<truncatedMax g r x):
    ∃ρ≥r,ENNReal.ofReal (2*ρ*l)<ballMass g x ρ:=by
  have ht:truncatedMaxE g r x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (truncatedMaxE_le_HL hg hn hB hb hr x)
  have hh:ENNReal.ofReal l<truncatedMaxE g r x:=by
    rw [←ENNReal.ofReal_toReal ht]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).2 hx
  unfold truncatedMaxE at hh
  obtain ⟨a,ha⟩:=lt_iSup_iff.mp hh
  by_cases ha':r≤(a:ℝ)
  · rw [if_pos ha'] at ha
    refine ⟨(a:ℝ),ha',?_⟩
    have ha0:0<(a:ℝ):=hr.trans_le ha'
    unfold radiusAverage at ha
    have H:ENNReal.ofReal l*ENNReal.ofReal (2*(a:ℝ))<ballMass g x (a:ℝ):=
      by
        by_contra h
        exact (not_le_of_gt ha) ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).2 (le_of_not_gt h))
    rw [←ENNReal.ofReal_mul hl.le] at H
    have he:2*(a:ℝ)*l=l*(2*(a:ℝ)):=by ring
    rw [he];exact H
  · rw [if_neg ha'] at ha;exact False.elim (not_lt_of_ge bot_le ha)

theorem truncatedMax_level_neighbors {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r l c:ℝ}(hr:0<r)(hl:0<l)(hc:0≤c)
    {x y:ℝ}(hx:l<truncatedMax g r x)(hy:dist x y≤c*r):
    y∈levelRegion (shortInteriorCenteredMax g) (1+c) l:=by
  obtain ⟨ρ,hρ,hM⟩:=truncatedMax_witness hg hn hB hb hr hl hx
  have hρ0:0<ρ:=hr.trans_le hρ
  let R:=(1+c)*ρ
  have hR:0<R:=by dsimp [R];positivity
  have hInc:ball x ρ⊆ball y R:=by
    intro z hz
    have H:=dist_triangle z x y
    have Hz:dist z x<ρ:=hz
    have H':c*r≤c*ρ:=mul_le_mul_of_nonneg_left hρ hc
    change dist z y<R
    dsimp [R];linarith
  have hh:=hM.trans_le (lintegral_mono_set (f:=fun x=>ENNReal.ofReal (g x)) hInc)
  have H:=shortInteriorCenteredMax_avg hg hn hB hb y hR
  have he:ENNReal.ofReal (2*ρ*l)<ENNReal.ofReal (2*R*shortInteriorCenteredMax g y):=hh.trans_le H
  have hh':2*ρ*l<2*R*shortInteriorCenteredMax g y:=by
    by_contra h;exact (not_le_of_gt he) (ENNReal.ofReal_le_ofReal (le_of_not_gt h))
  change l<(1+c)*shortInteriorCenteredMax g y
  by_contra h
  have H':=mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0≤2*ρ by positivity)
  have He:2*ρ*((1+c)*shortInteriorCenteredMax g y)=2*R*shortInteriorCenteredMax g y:=by dsimp [R];ring
  rw [He] at H'
  exact (not_le_of_gt hh') H'

end
end R532.CFJLZ36
