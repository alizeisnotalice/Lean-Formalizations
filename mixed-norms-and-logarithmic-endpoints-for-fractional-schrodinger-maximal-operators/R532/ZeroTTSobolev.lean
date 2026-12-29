module
public import R532.ZeroTTMaximal
public import R532.ShortInteriorBesselSobolev

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem zeroTT_bessel_shift (α s D t x:ℝ)(f:GlideSchwartz):
    actualEndpointMultiplier α s 0 0 0 t x (shortWeightedInput (-D) 0 f)=
      actualEndpointMultiplier α (s+D) 0 0 0 t x f:=by
  let v:=𝓕 (shortWeightedInput (-D) 0 f)
  let w:=𝓕 f
  have H:=adjointForward_integral α s t x v
  have H':=adjointForward_integral α (s+D) t x w
  rw [fourierInv_fourier_eq] at H H'
  rw [H,H']
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by
    dsimp only
    unfold v w
    rw [shortInteriorWeighted_fourier,Real.rpow_zero,mul_one]
    have hJ:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
    have hpow:=Real.rpow_add hJ (-s) (-D)
    rw [show -s+(-D)= -(s+D) by ring] at hpow
    rw [hpow,Complex.ofReal_mul]
    ring)

theorem zeroTT_bessel_shift_maximal (α s D:ℝ)(f:GlideSchwartz):
    actualEndpointMaximal α s 0 0 0 (shortWeightedInput (-D) 0 f)=
      actualEndpointMaximal α (s+D) 0 0 0 f:=by
  funext x
  unfold actualEndpointMaximal
  simp_rw [zeroTT_bessel_shift]

theorem zeroTT_lp_norm {p:ℝ}(hp:0<p)(f:GlideSchwartz):
    shortInteriorLpNorm p f=eLpNorm f (ENNReal.ofReal p) volume:=by
  unfold shortInteriorLpNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    f.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]

/-- Genuine Sobolev shift of any already proved zero-time edge.
The input on the intermediate space is an actual Schwartz Bessel smoothing,
and the physical maximal operator has exactly the shifted Fourier order. -/
theorem zeroTT_sobolev_transfer {α p r q:ℝ}(hp:1<p)(hpr:p≤r)
    (hEdge:∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (1/r-1/q) 0 0 0 f) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal r) volume):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (1/p-1/q) 0 0 0 f) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  obtain ⟨A,hA,hSob⟩:=shortInteriorBessel_sobolev hp hpr
  obtain ⟨B,hB,hM⟩:=hEdge
  refine ⟨B*A,mul_pos hB hA,?_⟩
  intro f
  let D:=1/p-1/r
  have hp0:0<p:=by linarith
  have hr0:0<r:=by linarith
  have hV:=hSob f
  rw [zeroTT_lp_norm hr0,zeroTT_lp_norm hp0] at hV
  have hE:1/r-1/q+D=1/p-1/q:=by unfold D;ring
  have H:=hM (shortWeightedInput (-D) 0 f)
  rw [zeroTT_bessel_shift_maximal,hE] at H
  exact H.trans ((mul_le_mul_right hV _).trans_eq (by rw [ENNReal.ofReal_mul hB.le,mul_assoc]))

/-- The entire original finite zero-time region with q≥4 follows
unconditionally from the actual p=2 TT* endpoint. -/
theorem actual_zeroTime_q4plus {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p≤2)(hq:4≤ q):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (1/p-1/q) 0 0 0 f) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=
  zeroTT_sobolev_transfer (r:=2) hp hp2 (by simpa only [ENNReal.ofReal_ofNat] using actual_zeroTime_p2_strong hα hα1 hq)

/-- Exact lower-quadratic physical endpoint still to be supplied
by the separate common-time square-function proof. -/
def ZeroTTQuadraticEdgeInput:Prop:=
  ∀{α r:ℝ},0<α → α<1 → 1<r → r<2 →
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (1/(2*r)) 0 0 0 f) (ENNReal.ofReal (2*r)) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal r) volume

/-- Complete genuine Sobolev transfer of the original p≤2 zero-time region.
The q<4 lower quadratic edge is the only external input, explicitly typed
and not assumed to have been proved in this module. -/
theorem actual_zeroTime_region_of_quadraticEdge (hEdge:ZeroTTQuadraticEdgeInput)
    {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p≤2)(hq:2*p≤ q):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (1/p-1/q) 0 0 0 f) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  by_cases hq4:4≤ q
  · exact actual_zeroTime_q4plus hα hα1 hp hp2 hq4
  · let r:=q/2
    have hpr:p≤r:=by unfold r;linarith
    have hr:1<r:=hp.trans_le hpr
    have hr2:r<2:=by unfold r;linarith [lt_of_not_ge hq4]
    have hQ:2*r=q:=by unfold r;ring
    have hS:1/(2*r)=1/r-1/q:=by
      rw [hQ]
      unfold r
      have hq0:0<q:=by linarith
      field_simp
      <;> ring
    unfold ZeroTTQuadraticEdgeInput at hEdge
    have H:=hEdge hα hα1 hr hr2
    rw [hS,hQ] at H
    exact zeroTT_sobolev_transfer hp hpr H

theorem zeroTT_order_max {α p q:ℝ}(hα:0<α)(hp:1<p)(hp2:p≤2)(hq:2*p≤ q):
    max (1/p-1/q)
      (max ((1-α/2)*(1/p)-(1-α)*(1/q)) (α/2+(1-α)*(1/p)-1/q))=1/p-1/q:=by
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hUp:1/2≤1/p:=one_div_le_one_div_of_le hp0 hp2
  have hV:1/q≤(1/p)/2:=by
    have H:=one_div_le_one_div_of_le (show 0<2*p by positivity) hq
    convert H using 1 <;> field_simp
  rw [max_eq_left]
  apply max_le
  · nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hV)]
  · nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hUp)]

end
end R532
