module
public import R532.ActualOscillationFirst
public import R532.Gliding.TimeScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology BigOperators
noncomputable section

/-- True oscillatory integral on a single uniform jitter interval, based
on the first derivative bound and exact signed affine distance. -/
theorem glideJitter_affine {β U v e a b D:ℝ}(hβ:0<β)(hU:U≠0)(he:|e|=1)
    (hab:a≤b)(hD:0<D)(hv:∀x∈Icc a b,0<v+e*x ∧ v+e*x≤D):
    ‖∫x in a..b, Complex.exp (((U*(v+e*x)^(-β):ℝ):ℂ)*Complex.I)‖ ≤
      4*D^(β+1)/(|U| *β):=by
  let d:ℝ→ℝ:=fun x=>v+e*x
  let f:ℝ→ℝ:=fun x=>U*(d x)^(-β)
  let f₁:ℝ→ℝ:=fun x=>U*(-β)*(d x)^(-β-1)*e
  let f₂:ℝ→ℝ:=fun x=>U*(-β)*(-β-1)*(d x)^(-β-1-1)*e*e
  let lam:ℝ:=|U| *β*D^(-β-1)
  have hlam:0<lam:=mul_pos (mul_pos (abs_pos.mpr hU) hβ) (Real.rpow_pos_of_pos hD _)
  have hd:Continuous d:=by unfold d;fun_prop
  have hde:∀x∈Icc a b,d x≠0:=fun x hx=>(hv x hx).1.ne'
  have hc(r:ℝ):ContinuousOn (fun x=>d x^r) (Icc a b):=hd.continuousOn.rpow_const (fun x hx=>Or.inl (hde x hx))
  have hf:ContinuousOn f (Icc a b):=continuousOn_const.mul (hc _)
  have hf₁:ContinuousOn f₁ (Icc a b):=(continuousOn_const.mul (hc _)).mul continuousOn_const
  have hf₂:ContinuousOn f₂ (Icc a b):=((continuousOn_const.mul (hc _)).mul continuousOn_const).mul continuousOn_const
  have hdD(x:ℝ):HasDerivAt d e x:=by
    unfold d
    simpa using ((hasDerivAt_id x).const_mul e).const_add v
  have hF(x)(hx:x∈Icc a b):HasDerivAt f (f₁ x) x:=by
    have H:=((Real.hasDerivAt_rpow_const (p:= -β) (Or.inl (hde x hx))).comp x (hdD x)).const_mul U
    convert H using 1 <;> simp only [f,f₁,Function.comp_apply] <;> ring
  have hF₁(x)(hx:x∈Icc a b):HasDerivAt f₁ (f₂ x) x:=by
    have H:=(((Real.hasDerivAt_rpow_const (p:= -β-1) (Or.inl (hde x hx))).comp x (hdD x)).const_mul (U*(-β))).mul_const e
    convert H using 1 <;> simp only [f₁,f₂,Function.comp_apply] <;> ring
  have hLower(x)(hx:x∈Icc a b):lam ≤ |f₁ x|:=by
    unfold lam f₁
    simp only [abs_mul,abs_neg,abs_of_pos hβ,he,mul_one]
    rw [abs_of_nonneg (Real.rpow_nonneg (hv x hx).1.le (-β-1))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hv x hx).1 (hv x hx).2 (by linarith)) (by positivity)
  have hSign:(∀x∈Icc a b,0 ≤ f₂ x)∨∀x∈Icc a b,f₂ x≤0:=by
    by_cases hU':0 ≤ U
    · left;intro x hx
      have heq:f₂ x=U*(β*(β+1))*(d x)^(-β-1-1)*e^2:=by unfold f₂;ring
      rw [heq];exact mul_nonneg (mul_nonneg (mul_nonneg hU' (by positivity)) (Real.rpow_nonneg (hv x hx).1.le _)) (sq_nonneg e)
    · right;intro x hx
      have heq:f₂ x=U*(β*(β+1))*(d x)^(-β-1-1)*e^2:=by unfold f₂;ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hU') (by positivity)) (Real.rpow_nonneg (hv x hx).1.le _)) (by positivity)
  have H:=actualOscillation_first hab hlam f f₁ f₂ hf hf₁ hf₂ hF hF₁ hLower hSign
  have hR:4/lam=4*D^(β+1)/(|U| *β):=by
    unfold lam
    rw [show -β-1=-(β+1) by ring,Real.rpow_neg hD.le]
    field_simp
  exact H.trans_eq hR

/-- On all the original half-cells and all integer offsets |l|≤m, the
distance stays away from zero and the oscillatory average has the stated
uniform first derivative decay. -/
theorem glideJitter_original {β U y:ℝ}(hβ:0<β)(hU:U≠0)
    (hy:y∈Icc (1/4:ℝ) (3/4))(m:ℕ)(l:ℤ)(hl:|l|≤m):
    ‖∫z in (-1/16:ℝ)..(1/16:ℝ),
      Complex.exp (((U*|y-(l:ℝ)-z| ^(-β):ℝ):ℂ)*Complex.I)‖ ≤
      4*((m:ℝ)+1)^(β+1)/(|U| *β):=by
  have hL:|(l:ℝ)| ≤ m:=by exact_mod_cast hl
  have hL':-(m:ℝ) ≤ l ∧ (l:ℝ)≤m:=abs_le.mp hL
  by_cases hSign:l≤0
  · have hSign':(l:ℝ)≤0:=by exact_mod_cast hSign
    have hV:∀ (x:ℝ),x∈Icc (-1/16:ℝ) (1/16) → 0<(y-l)+(-1)*x ∧ (y-l)+(-1)*x≤(m:ℝ)+1:=by
      intro x hx;constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hL'.1]
    have H:=glideJitter_affine hβ hU (show |(-1:ℝ)|=1 by norm_num)
      (a:= -1/16) (b:=1/16) (v:=y-l) (D:=(m:ℝ)+1) (by norm_num) (by positivity) hV
    convert H using 2
    apply intervalIntegral.integral_congr
    intro x hx
    have hx':x∈Icc (-1/16:ℝ) (1/16):=by rwa [uIcc_of_le (by norm_num : (-1/16:ℝ)≤1/16)] at hx
    dsimp only
    rw [abs_of_pos (by linarith [hV x hx' |>.1] : 0<y-(l:ℝ)-x)]
    congr 4 <;> ring
  · have hSign':1≤(l:ℝ):=by exact_mod_cast (show 1≤l by omega)
    have hV:∀ (x:ℝ),x∈Icc (-1/16:ℝ) (1/16) → 0<((l:ℝ)-y)+1*x ∧ ((l:ℝ)-y)+1*x≤(m:ℝ)+1:=by
      intro x hx;constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hL'.2]
    have H:=glideJitter_affine hβ hU (show |(1:ℝ)|=1 by norm_num)
      (a:= -1/16) (b:=1/16) (v:=l-y) (D:=(m:ℝ)+1) (by norm_num) (by positivity) hV
    convert H using 2
    apply intervalIntegral.integral_congr
    intro x hx
    have hx':x∈Icc (-1/16:ℝ) (1/16):=by rwa [uIcc_of_le (by norm_num : (-1/16:ℝ)≤1/16)] at hx
    dsimp only
    rw [abs_of_neg (by linarith [hV x hx' |>.1] : y-(l:ℝ)-x<0)]
    congr 4 <;> ring

end
end R532
