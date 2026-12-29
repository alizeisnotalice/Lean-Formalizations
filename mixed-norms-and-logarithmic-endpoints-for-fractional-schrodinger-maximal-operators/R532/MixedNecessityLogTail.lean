module
public import R532.MixedNecessityCubicFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

def mixedNecessityLogSymbol (D γ u:ℝ):ℝ:=shortInteriorWeight D (-γ) (2*Real.pi*u)

theorem mixedNecessityLogSymbol_smooth (D γ:ℝ):ContDiff ℝ ∞ (mixedNecessityLogSymbol D γ):=
  (shortInteriorWeight_smooth D (-γ)).comp (contDiff_const.mul contDiff_id)

theorem mixedNecessityLogWeight_decay {D:ℝ}(hD:0<D)(γ:ℝ):
    ∃C>0,∀x≥1,shortInteriorWeight D (-γ) x≤C*x^(-D/2):=by
  obtain ⟨C,hC,H⟩:=actualLogWeight_potter γ 0 0 (ε:=D/2) (by positivity)
  let W:=actualLogWeight γ 0 0 1
  have hW:0<W:=actualLogWeight_pos _ _ _ _
  refine ⟨C*W,by positivity,?_⟩
  intro x hx
  have hx0:0<x:=by linarith
  have hPot:=H x 1 hx le_rfl
  rw [div_one,max_eq_left (Real.rpow_le_rpow (one_div_nonneg.mpr hx0.le) ((div_le_one hx0).2 hx |>.trans hx) (by positivity))] at hPot
  have hL:= (div_le_iff₀ hW).mp hPot
  have hJ:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one x)
  have hXJ:x≤actualJapanese x:=(le_abs_self x).trans (actualJapanese_abs_le x)
  have hJpow:actualJapanese x^(-D)≤x^(-D):=Real.rpow_le_rpow_of_nonpos hx0 hXJ (by linarith)
  have hLog:shortInteriorLog x^γ≤C*x^(D/2)*W:=by simpa [actualLogWeight,shortInteriorLog, mul_assoc] using hL
  unfold shortInteriorWeight
  rw [neg_neg]
  calc
    _≤x^(-D)*(C*x^(D/2)*W):=mul_le_mul hJpow hLog (by positivity [shortInteriorLog_pos x]) (by positivity)
    _=(C*W)*(x^(-D)*x^(D/2)):=by ring
    _=_:=by rw [←Real.rpow_add hx0];congr 2;ring

theorem mixedNecessityLogSymbol_tail {D:ℝ}(hD:0<D)(γ:ℝ):
    ∃C>0,∀u≥1,
      0≤ mixedNecessityLogSymbol D γ u ∧
      mixedNecessityLogSymbol D γ u≤C*u^(-D/2) ∧
      |u*deriv (mixedNecessityLogSymbol D γ) u|≤C*u^(-D/2) ∧
      |u^2*deriv (deriv (mixedNecessityLogSymbol D γ)) u|≤C*u^(-D/2):=by
  obtain ⟨B,hB,hDecay⟩:=mixedNecessityLogWeight_decay hD γ
  let m:=mixedNecessityLogSymbol D γ
  let f:=shortInteriorWeight D (-γ)
  let S:=|D|+|γ|
  let E:=2*|D|+5*|γ|
  let C:=B*(1+S+S^2+S+E)
  have hS:0≤S:=by unfold S;positivity
  have hE:0≤E:=by unfold E;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro u hu
  have hu0:0<u:=by linarith
  let x:=2*Real.pi*u
  have hπ:1≤2*Real.pi:=by linarith [Real.pi_gt_three]
  have hx:u≤x:=by unfold x;nlinarith
  have hx0:0<x:=lt_of_lt_of_le hu0 hx
  have hx1:1≤x:=hu.trans hx
  have hF:0<f x:=shortInteriorWeight_pos _ _ _
  have hFB:f x≤B*u^(-D/2):=(hDecay x hx1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu0 hx (by linarith)) hB.le)
  have hderiv:deriv m=fun z=>(2*Real.pi)*deriv f (2*Real.pi*z):=by
    funext z
    have H:=(((shortInteriorWeight_smooth D (-γ)).differentiable (by simp) (2*Real.pi*z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (2*Real.pi))).deriv
    change deriv (fun z=>f (2*Real.pi*z)) z=deriv f (2*Real.pi*z)*(2*Real.pi*1) at H
    change deriv (fun z=>f (2*Real.pi*z)) z=_
    rw [H]
    ring
  have h1:deriv m u=(2*Real.pi)*deriv f x:=congrFun hderiv u
  have h2:deriv (deriv m) u=(2*Real.pi)^2*deriv (deriv f) x:=by
    rw [hderiv]
    have hfd:ContDiff ℝ ∞ (deriv f):=(shortInteriorWeight_smooth D (-γ)).deriv'
    have H:=((hfd.differentiable (by simp) x).hasDerivAt.comp u
      ((hasDerivAt_id u).const_mul (2*Real.pi))).const_mul (2*Real.pi)
    have HH:=H.deriv
    change deriv (fun z=>(2*Real.pi)*deriv f (2*Real.pi*z)) u=_ at HH
    rw [HH]
    ring
  have hs:=shortInteriorWeightSlope_bound hx0 D (-γ)
  rw [abs_neg] at hs
  have hS1:|shortInteriorWeightSlope D (-γ) x|≤S:=hs.1
  have hS2:x*|deriv (shortInteriorWeightSlope D (-γ)) x|≤E:=hs.2
  have hQ:|(shortInteriorWeightSlope D (-γ) x)^2-shortInteriorWeightSlope D (-γ) x+x*deriv (shortInteriorWeightSlope D (-γ)) x|≤S^2+S+E:=by
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hx0]
    have HH:=pow_le_pow_left₀ (abs_nonneg _) hS1 2
    rw [sq_abs] at HH
    linarith
  have hL1:u*deriv m u=f x*shortInteriorWeightSlope D (-γ) x:=by
    rw [h1,←mul_assoc,show u*(2*Real.pi)=x by unfold x;ring]
    exact shortInteriorWeight_deriv hx0 D (-γ)
  have hL2:u^2*deriv (deriv m) u=f x*((shortInteriorWeightSlope D (-γ) x)^2-shortInteriorWeightSlope D (-γ) x+x*deriv (shortInteriorWeightSlope D (-γ)) x):=by
    rw [h2,←mul_assoc,show u^2*(2*Real.pi)^2=x^2 by unfold x;ring]
    exact shortInteriorWeight_deriv2 hx0 D (-γ)
  refine ⟨hF.le,hFB.trans (by unfold C;nlinarith [Real.rpow_nonneg hu0.le (-D/2)]),?_,?_⟩
  · rw [hL1,abs_mul,abs_of_pos hF]
    refine (mul_le_mul hFB hS1 (abs_nonneg _) (by positivity)).trans ?_
    unfold C
    nlinarith [Real.rpow_nonneg hu0.le (-D/2)]
  · rw [hL2,abs_mul,abs_of_pos hF]
    refine (mul_le_mul hFB hQ (abs_nonneg _) (by positivity)).trans ?_
    unfold C
    nlinarith [Real.rpow_nonneg hu0.le (-D/2)]

end
end R532
