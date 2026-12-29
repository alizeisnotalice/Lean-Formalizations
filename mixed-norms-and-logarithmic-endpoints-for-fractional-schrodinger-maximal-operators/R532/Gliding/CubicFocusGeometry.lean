module
public import R532.Gliding.CubicScaleLimits

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem cubicFocus_geometry {α a:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):
    ∀ᶠ N:ℝ in atTop,∀X σ t x X' σ':ℝ,
      let lam:=cubicPacketLambda α a N
      let h:=cubicPacketH α a N
      let r:=cubicPacketR α a N
      let v:=cubicPacketV α N
      let Y:=X+v*σ
      let Y':=X'+v*σ'
      let b':=cubicLinear α N h X' σ' t x
      let c':=cubicQuadratic α N lam σ' t
      a≤σ→σ≤2*a→a≤σ'→σ'≤2*a→
      |t-σ|≤cubicDelayConstant α*a/lam →
      |cubicLinear α N h X σ t x|≤α*Real.pi/lam→
      |cubicQuadratic α N lam σ t|≤cubicDelayConstant α→
      r≤ |Y-Y'|→(σ=σ'∨19*a*v≤ |Y-Y'|)→
      a/2≤t ∧ t≤3*a ∧ |v*t|≤1 ∧
      r/2≤ |x+v*t-Y'| ∧ 0< |b'| ∧2*|c'| *cubicPhaseBound α≤ |b'|:=by
  let K:=cubicPhaseBound α
  let C:=cubicDelayConstant α
  have hK:0≤K:=(show 0≤(1:ℝ) by norm_num).trans (cubicPhaseBound_ge_one α)
  have hC:0<C:=cubicDelayConstant_pos hα
  have hE:∀ᶠ N:ℝ in atTop,cubicPacketV α N≤1/(3*a):=
    (cubicPacketV_zero hα₁).eventually (eventually_le_nhds (by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),hE,
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop
      (max 1 (max (2*C) (max (2*α*Real.pi) (max (1/α) (max (4*K*C) (K/α))))))] with N hN hvL hL
  intro X σ t x X' σ'
  dsimp only
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let r:=cubicPacketR α a N
  let v:=cubicPacketV α N
  let Y:=X+v*σ
  let Y':=X'+v*σ'
  let b':=cubicLinear α N h X' σ' t x
  let c':=cubicQuadratic α N lam σ' t
  intro hs hs' hS hS' ht hb hc hSep hCross
  obtain ⟨hlam0,hh,hr,hv,hhN,hR,hCube,_,hvH,hrv⟩:=cubicPacketScales hα ha hN
  have hL₁:1≤lam:= (le_max_left _ _).trans hL
  have hL₂:2*C≤lam:=(le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₃:2*α*Real.pi≤lam:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL₄:1/α≤lam:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hL₅:4*K*C≤lam:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))))
  have hL₆:K/α≤lam:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))))
  have hDelay:C*a/lam≤a/2:=by
    apply (div_le_iff₀ hlam0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hL₂ ha.le]
  have hT:a/2≤t ∧ t≤3*a:=by
    have H:=abs_le.mp (ht.trans hDelay)
    exact ⟨by linarith only [H.1,hs],by linarith only [H.2,hs',ha]⟩
  have hVt:|v*t|≤1:=by
    rw [abs_mul,abs_of_pos hv,abs_of_nonneg (by linarith only [hT.1,ha])]
    calc
      _≤(1/(3*a))*(3*a):=mul_le_mul hvL hT.2 (by linarith only [hT.1,ha]) (by positivity)
      _=_:=by field_simp
  have hClose:|x+v*t-Y|≤r/2:=by
    have hB:|cubicLinear α N h X σ t x|/lam≤1/2:=by
      refine (div_le_div_of_nonneg_right hb hlam0.le).trans ?_
      rw [div_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hL₃, mul_le_mul_of_nonneg_right hL₁ hlam0.le]
    rw [cubicPacket_b_ratio hα ha hN] at hB
    have H:|x+v*t-Y|≤(1/2)*r:=(div_le_iff₀ hr).mp hB
    linarith
  have hFar:r/2≤ |x+v*t-Y'|:=by
    have H:|Y-Y'|≤ |x+v*t-Y|+|x+v*t-Y'|:=by
      calc
        _=|-(x+v*t-Y)+(x+v*t-Y')|:=by congr 1;ring
        _≤_:=by simpa only [abs_neg] using abs_add_le (-(x+v*t-Y)) (x+v*t-Y')
    linarith only [hClose,hSep,H]
  have hRatio:|b'|/lam=|x+v*t-Y'|/r:=cubicPacket_b_ratio hα ha hN
  have hBl:lam/2≤ |b'|:=by
    have H:(1/2:ℝ)≤ |x+v*t-Y'|/r:=(le_div_iff₀ hr).mpr (by linarith)
    rw [← hRatio] at H
    have H':1/2*lam≤ |b'|:=(le_div_iff₀ hlam0).mp H
    linarith
  refine ⟨hT.1,hT.2,hVt,hFar,(half_pos hlam0).trans_le hBl,?_⟩
  rcases hCross with hSame|hCross
  · have hC':|c'|≤C:=by unfold c';rw [← hSame];exact hc
    have H:=mul_le_mul_of_nonneg_right hC' hK
    linarith only [hBl,hL₅,H]
  · change 19*a*v≤ |Y-Y'| at hCross
    have hrv':r≤a*v:=by
      have H:1≤α*lam:=by linarith only [(div_le_iff₀ hα).mp hL₄]
      have H':r/v≤a:=by rw [hrv];exact div_le_self ha.le H
      exact (div_le_iff₀ hv).mp H'
    have hDist:18*a*v≤ |x+v*t-Y'|:=by
      have H:|Y-Y'|≤ |x+v*t-Y|+|x+v*t-Y'|:=by
        calc
          _=|-(x+v*t-Y)+(x+v*t-Y')|:=by congr 1;ring
          _≤_:=by simpa only [abs_neg] using abs_add_le (-(x+v*t-Y)) (x+v*t-Y')
      linarith only [H,hClose,hCross,hrv',hr]
    have hC':|c'|≤3*lam:=by
      unfold c'
      rw [cubicPacket_c_ratio hα ha hN,abs_mul,abs_div,abs_of_pos ha,abs_of_pos hlam0]
      apply mul_le_mul_of_nonneg_right _ hlam0.le
      apply (div_le_iff₀ ha).mpr
      exact abs_le.mpr ⟨by linarith only [hT.1,hS',ha],by linarith only [hT.2,hS,ha]⟩
    have H:18*α*lam≤ |x+v*t-Y'|/r:=by
      apply (le_div_iff₀ hr).mpr
      have hrvEq: r*(α*lam)=a*v:=by
        have H':r/v=a/(α*lam):=hrv
        field_simp [hv.ne',hα.ne',hlam0.ne'] at H'
        have H'' := (div_eq_iff hv.ne').mp H'
        linarith only [H'']
      rw [show 18*α*lam*r=18*(r*(α*lam)) by ring,hrvEq]
      linarith only [hDist]
    rw [← hRatio] at H
    have Hb:18*α*lam*lam≤ |b'|:=(le_div_iff₀ hlam0).mp H
    have HK:K≤α*lam:=by linarith only [(div_le_iff₀ hα).mp hL₆]
    have H₁:=mul_le_mul_of_nonneg_right hC' hK
    have H₂:=mul_le_mul_of_nonneg_right HK hlam0.le
    nlinarith only [H₁,H₂,Hb,mul_nonneg hK hlam0.le]

end
end R532
