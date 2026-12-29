module
public import R532.ActualStationaryRow
public import R532.ActualRemainderRow

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Literal two terms of the normalized quadratic TT-star kernel in (4.1). -/
def actualQuadraticEnvelope (T:ℝ→ℝ)(a c C N rho x y:ℝ):ℝ:=
  (actualStationarySet T a c C x).indicator (actualPowerRow x) y + actualRemainderRow N rho x y

def actualRemainderConstant (rho:ℝ):ℝ:=max 1 (2/(1-(1+rho)⁻¹))

theorem actualRemainderConstant_pos (rho:ℝ):0<actualRemainderConstant rho:=
  zero_lt_one.trans_le (le_max_left _ _)

theorem actualQuadraticEnvelope_nonneg {T:ℝ→ℝ}{a c C N rho x y:ℝ}(hN:0<N):
    0≤actualQuadraticEnvelope T a c C N rho x y:=by
  unfold actualQuadraticEnvelope
  exact add_nonneg (indicator_nonneg (fun y _=>actualPowerRow_nonneg x y) _) (actualRemainderRow_nonneg hN)

theorem actualQuadraticEnvelope_measurable {T:ℝ→ℝ}(hT:Measurable T)(a c C N rho x:ℝ):
    Measurable (actualQuadraticEnvelope T a c C N rho x):=
  ((actualPowerRow_measurable x).indicator (actualStationarySet_measurable hT a c C x)).add
    (actualRemainderRow_measurable N rho x)

theorem actualRemainderRow_scaled {N rho L:ℝ}(hN:0<N)(hρ:0<rho)(hL:0<L)
    (x:ℝ)(A:Set ℝ)(hA:MeasurableSet A)(hVol:volume A≤ENNReal.ofReal L):
    (∫⁻y in A,ENNReal.ofReal (actualRemainderRow N rho x y))≤
      ENNReal.ofReal (actualRemainderConstant rho*Real.sqrt L*Real.sqrt (min (N*L) ((N*L)⁻¹))):=by
  let K:=actualRemainderConstant rho
  have hK:0<K:=actualRemainderConstant_pos rho
  have hK1:1≤K:=le_max_left _ _
  have hR:2/(1-(1+rho)⁻¹)≤K:=le_max_right _ _
  have hS:0<Real.sqrt L:=Real.sqrt_pos.2 hL
  have hT:0<Real.sqrt N:=Real.sqrt_pos.2 hN
  have hMul:Real.sqrt (N*L)=Real.sqrt N*Real.sqrt L:=Real.sqrt_mul hN.le L
  have hOne:Real.sqrt N*L=Real.sqrt L*Real.sqrt (N*L):=by
    rw [hMul]
    calc
      _=Real.sqrt N*Real.sqrt L^2:=by rw [Real.sq_sqrt hL.le]
      _=_:=by ring
  have hTwo:(Real.sqrt N)⁻¹=Real.sqrt L*Real.sqrt ((N*L)⁻¹):=by
    rw [Real.sqrt_inv, hMul,mul_inv]
    field_simp [hT.ne',hS.ne']
  have hBound:=actualRemainderRow_bound hN hρ hL.le x A hA hVol
  by_cases h:N*L≤(N*L)⁻¹
  · rw [min_eq_left h]
    refine (hBound.trans (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hOne]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK1) (show 0≤Real.sqrt L*Real.sqrt (N*L) by positivity)]
  · rw [min_eq_right (le_of_not_ge h)]
    refine (hBound.trans (min_le_right _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hTwo]
    exact (mul_le_mul_of_nonneg_right hR (show 0≤Real.sqrt L*Real.sqrt ((N*L)⁻¹) by positivity)).trans_eq (by ring)

theorem actualScaleMin_nonneg {X:ℝ}(hX:0<X):0≤min X X⁻¹:=
  le_min hX.le (inv_nonneg.mpr hX.le)

theorem actualScaleMin_le_one {X:ℝ}(hX:0<X):min X X⁻¹≤1:=by
  by_cases h:X≤1
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans ((inv_le_one₀ hX).2 (le_of_not_ge h))

theorem actualQuadraticEnvelope_row {T:ℝ→ℝ}(hT:Measurable T){a c C N rho L:ℝ}
    (hN:0<N)(hρ:0<rho)(hL:0<L)(x:ℝ)(A:Set ℝ)(hA:MeasurableSet A)(hVol:volume A≤ENNReal.ofReal L):
    (∫⁻y in A,ENNReal.ofReal (actualQuadraticEnvelope T a c C N rho x y))≤
      ENNReal.ofReal ((3+actualRemainderConstant rho)*Real.sqrt L):=by
  let U:=actualStationarySet T a c C x
  have hU:MeasurableSet U:=actualStationarySet_measurable hT a c C x
  have hp:∀y,0≤U.indicator (actualPowerRow x) y:=fun y=>indicator_nonneg (fun _ _=>actualPowerRow_nonneg x _) _
  have hEq:(fun y=>ENNReal.ofReal (actualQuadraticEnvelope T a c C N rho x y))=
      fun y=>ENNReal.ofReal (U.indicator (actualPowerRow x) y)+ENNReal.ofReal (actualRemainderRow N rho x y):=by
    funext y
    exact ENNReal.ofReal_add (hp y) (actualRemainderRow_nonneg hN)
  rw [hEq,lintegral_add_left (((actualPowerRow_measurable x).indicator hU).ennreal_ofReal)]
  have hP:(∫⁻y in A,ENNReal.ofReal (U.indicator (actualPowerRow x) y))≤ENNReal.ofReal (3*Real.sqrt L):=by
    refine (lintegral_mono fun y=>ENNReal.ofReal_le_ofReal ?_).trans (actualPowerRow_bound A hA x hL.le hVol)
    by_cases h:y∈U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h];exact actualPowerRow_nonneg x y
  have hR:=actualRemainderRow_scaled hN hρ hL x A hA hVol
  have hK:=actualRemainderConstant_pos rho
  have hMin:Real.sqrt (min (N*L) ((N*L)⁻¹))≤1:=by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (actualScaleMin_le_one (mul_pos hN hL))
  refine (add_le_add hP (hR.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hMin)))).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem actualQuadraticEnvelope_survivor_row
    {T:ℝ→ℝ}(hT:Measurable T){a c C N rho L δ:ℝ}
    (ha:0<a)(hc:0<c)(hC:0<C)(hN:0<N)(hρ:0<rho)(hL:0<L)(hδ:0<δ)(hδ1:δ<1/8)
    (x:ℝ)(A:Set ℝ)(hA:MeasurableSet A)(hVol:volume A≤ENNReal.ofReal L)
    (hRow:volume {y|y∈A∧c*δ*(L*a)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a)}≤ENNReal.ofReal (δ*L)):
    (∫⁻y in A,ENNReal.ofReal (actualQuadraticEnvelope T a c C N rho x y))≤
      ENNReal.ofReal (9*Real.sqrt (δ*L)+actualRemainderConstant rho*Real.sqrt L*Real.sqrt (min (N*L) ((N*L)⁻¹))):=by
  let U:=actualStationarySet T a c C x
  have hU:MeasurableSet U:=actualStationarySet_measurable hT a c C x
  have hp:∀y,0≤U.indicator (actualPowerRow x) y:=fun y=>indicator_nonneg (fun _ _=>actualPowerRow_nonneg x _) _
  have hEq:(fun y=>ENNReal.ofReal (actualQuadraticEnvelope T a c C N rho x y))=
      fun y=>ENNReal.ofReal (U.indicator (actualPowerRow x) y)+ENNReal.ofReal (actualRemainderRow N rho x y):=by
    funext y
    exact ENNReal.ofReal_add (hp y) (actualRemainderRow_nonneg hN)
  rw [hEq,lintegral_add_left (((actualPowerRow_measurable x).indicator hU).ennreal_ofReal)]
  have hP:(∫⁻y in A,ENNReal.ofReal (U.indicator (actualPowerRow x) y))=
      ∫⁻y in A∩U,ENNReal.ofReal (actualPowerRow x y):=by
    rw [inter_comm A U,←Measure.restrict_restrict hU,←lintegral_indicator hU]
    apply lintegral_congr
    intro y
    by_cases h:y∈U <;> simp[h]
  rw [hP]
  refine (add_le_add (actualStationary_survivor_bound hT ha hc hC hL hδ hδ1 hA hVol x hRow)
    (actualRemainderRow_scaled hN hρ hL x A hA hVol)).trans_eq ?_
  exact (ENNReal.ofReal_add (by positivity) (by positivity [actualRemainderConstant_pos rho])).symm
end
end R532
