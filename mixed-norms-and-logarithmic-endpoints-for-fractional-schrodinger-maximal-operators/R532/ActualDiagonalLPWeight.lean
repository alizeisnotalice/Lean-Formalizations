module
public import R532.ActualDiagonalLPKernel
public import Mathlib.Analysis.Complex.RealDeriv
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators Topology
noncomputable section

def diagonalWeightBase (a b x:ℝ):ℝ:=a^2+(b*x)^2
def diagonalWeight (a b r:ℝ)(x:ℝ):ℂ:=(diagonalWeightBase a b x ^ r:ℝ)

theorem diagonalWeightBase_pos {a:ℝ}(ha:0<a)(b x:ℝ):0<diagonalWeightBase a b x:=by
  unfold diagonalWeightBase
  nlinarith
theorem diagonalWeightBase_hasDeriv (a b x:ℝ):HasDerivAt (diagonalWeightBase a b) (2*b^2*x) x:=by
  unfold diagonalWeightBase
  convert (((hasDerivAt_id x).const_mul b).pow 2).const_add (a^2) using 1 <;> simp [id] <;> ring

theorem diagonalWeight_smooth {a:ℝ}(ha:0<a)(b r:ℝ):ContDiff ℝ ∞ (diagonalWeight a b r):=by
  apply Complex.ofRealCLM.contDiff.comp
  have H:ContDiff ℝ ∞ (diagonalWeightBase a b):=contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)
  exact H.rpow_const_of_ne (fun x=>(diagonalWeightBase_pos ha b x).ne')

theorem diagonalWeight_deriv {a:ℝ}(ha:0<a)(b r x:ℝ):
    deriv (diagonalWeight a b r) x=(2*b^2*x*r*diagonalWeightBase a b x^(r-1):ℝ):=
  (((diagonalWeightBase_hasDeriv a b x).rpow_const (p:=r) (Or.inl (diagonalWeightBase_pos ha b x).ne')).ofReal_comp).deriv

theorem diagonalWeight_second {a:ℝ}(ha:0<a)(b r x:ℝ):
    iteratedDeriv 2 (diagonalWeight a b r) x=
     (2*b^2*r*diagonalWeightBase a b x^(r-1)+
      (2*b^2*x*r)*(2*b^2*x*(r-1))*diagonalWeightBase a b x^(r-2):ℝ):=by
  rw[show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  have he:deriv (diagonalWeight a b r)=(fun y=>(((2*b^2*y*r)*diagonalWeightBase a b y^(r-1):ℝ):ℂ)):=
    funext (diagonalWeight_deriv ha b r)
  rw[he]
  have H1:HasDerivAt (fun y:ℝ=>2*b^2*y*r) (2*b^2*r) x:=by
    simpa [id] using ((hasDerivAt_id x).const_mul (2*b^2)).mul_const r
  have H2:HasDerivAt (fun y=>diagonalWeightBase a b y^(r-1))
    (2*b^2*x*(r-1)*diagonalWeightBase a b x^(r-2)) x:=by
    convert (diagonalWeightBase_hasDeriv a b x).rpow_const (p:=r-1) (Or.inl (diagonalWeightBase_pos ha b x).ne') using 1
    congr 1
    ring
  have H : HasDerivAt (fun y=>(((2*b^2*y*r)*diagonalWeightBase a b y^(r-1):ℝ):ℂ)) _ x := (H1.mul H2).ofReal_comp
  rw[H.deriv]
  push_cast
  ring

theorem diagonalWeight_uniform_jet {b:ℝ}(hb:0<b)(r:ℝ):
    ∃C≥0,∀a∈Ioc (0:ℝ) 1,∀x,1/2≤|x|→|x|≤2→∀k≤2,‖iteratedDeriv k (diagonalWeight a b r) x‖≤C:=by
  let I:=Icc (b^2/4) (1+4*b^2)
  have hI:∀u∈I,0<u:=fun u hu=>lt_of_lt_of_le (by positivity) hu.1
  have H (v:ℝ):∃A≥0,∀u∈I,u^v≤A:=by
    obtain ⟨A,hA⟩:=isCompact_Icc.exists_bound_of_continuousOn
      (s:=I) (continuousOn_id.rpow_const (fun u hu=>Or.inl (hI u hu).ne') : ContinuousOn (fun u:ℝ=>u^v) I)
    refine ⟨max 0 A,le_max_left _ _,fun u hu=>?_⟩
    exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hA u hu : |u^v|≤A).trans (le_max_right _ _))
  obtain ⟨C0,hC0,h0⟩:=H r
  obtain ⟨C1,hC1,h1⟩:=H (r-1)
  obtain ⟨C2,hC2,h2⟩:=H (r-2)
  let A:=4*b^2*|r|
  let B:=4*b^2*|r-1|
  let C:=C0+(A+2*b^2*|r|)*C1+A*B*C2
  have hA:0≤A:=by dsimp[A];positivity
  have hB:0≤B:=by dsimp[B];positivity
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro a ha x hx1 hx2 k hk
  have ha0:0<a:=ha.1
  have hU:diagonalWeightBase a b x∈I:=by
    have hxs:(1/2:ℝ)^2≤x^2:=by rw[←sq_abs x];exact pow_le_pow_left₀ (by norm_num) hx1 _
    have hxS:x^2≤4:=by rw[←sq_abs x];exact (pow_le_pow_left₀ (abs_nonneg x) hx2 _).trans_eq (by norm_num)
    have haS:a^2≤1:=by nlinarith[ha.1,ha.2,mul_nonneg ha.1.le (sub_nonneg.mpr ha.2)]
    constructor <;> unfold diagonalWeightBase
    · nlinarith only[mul_le_mul_of_nonneg_left hxs (sq_nonneg b),sq_nonneg a]
    · nlinarith only[mul_le_mul_of_nonneg_left hxS (sq_nonneg b),haS]
  have hU0:0<diagonalWeightBase a b x:=diagonalWeightBase_pos ha0 b x
  have hAr:|2*b^2*x*r|≤A:=by
    dsimp[A]
    rw[abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_pow,abs_of_pos hb]
    nlinarith only[mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (show 0≤2*b^2 by positivity)) (abs_nonneg r)]
  have hBr:|2*b^2*x*(r-1)|≤B:=by
    dsimp[B]
    rw[abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_pow,abs_of_pos hb]
    nlinarith only[mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (show 0≤2*b^2 by positivity)) (abs_nonneg (r-1))]
  interval_cases k
  · rw[iteratedDeriv_zero,diagonalWeight,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hU0.le _)]
    exact (h0 _ hU).trans (by dsimp[C];nlinarith only[mul_nonneg (add_nonneg hA (show 0≤2*b^2*|r| by positivity)) hC1,mul_nonneg (mul_nonneg hA hB) hC2])
  · rw[iteratedDeriv_one,diagonalWeight_deriv ha0,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hU0.le _)]
    exact (mul_le_mul hAr (h1 _ hU) (Real.rpow_nonneg hU0.le _) hA).trans (by dsimp[C];nlinarith only[hC0,mul_nonneg (show 0≤2*b^2*|r| by positivity) hC1,mul_nonneg (mul_nonneg hA hB) hC2])
  · rw[diagonalWeight_second ha0,Complex.norm_real,Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    simp only[abs_mul,abs_of_nonneg (Real.rpow_nonneg hU0.le (r-1)),abs_of_nonneg (Real.rpow_nonneg hU0.le (r-2)),
      abs_of_nonneg (by positivity:0≤2*b^2)]
    have H1:=mul_le_mul_of_nonneg_left (h1 _ hU) (show 0≤2*b^2*|r| by positivity)
    have H2:=mul_le_mul (mul_le_mul hAr hBr (abs_nonneg _) hA) (h2 _ hU)
      (Real.rpow_nonneg hU0.le _) (mul_nonneg hA hB)
    have HH:2*b^2*|x| * |r| * (2*b^2*|x| * |r-1|) * diagonalWeightBase a b x^(r-2)≤A*B*C2:=by
      simpa only[abs_mul,abs_of_nonneg (by positivity:0≤2*b^2)] using H2
    dsimp[C]
    nlinarith only[H1,HH,hC0,mul_nonneg hA hC1]
end
end R532
