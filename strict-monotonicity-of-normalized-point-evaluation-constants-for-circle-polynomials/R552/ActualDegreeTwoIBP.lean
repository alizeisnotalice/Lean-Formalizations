module
public import R552.ActualDegreeTwoArcsine
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Interval

def degreeTwoR (l x : ℝ) := Real.sqrt (1-x) / Real.sqrt (x+2*l-1)

theorem degreeTwoR_eq_weight {l x : ℝ} (hl : 1/2<l) (hx : x∈Ioo (0:ℝ) 1) :
    degreeTwoR l x=(1-x)*degreeTwoWeight l x := by
  have h1 : 0<1-x := by linarith [hx.2]
  have h2 : 0<x+2*l-1 := by linarith [hx.1]
  unfold degreeTwoR degreeTwoWeight
  rw [Real.sqrt_mul h1.le]
  field_simp [Real.sqrt_ne_zero'.mpr h1,Real.sqrt_ne_zero'.mpr h2]
  nlinarith [Real.sq_sqrt h1.le]

theorem degreeTwoR_deriv {l x : ℝ} (hl : 1/2<l) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (degreeTwoR l) (-l/(x+2*l-1)*degreeTwoWeight l x) x := by
  have h1 : 0<1-x := by linarith [hx.2]
  have h2 : 0<x+2*l-1 := by linarith [hx.1]
  have hd1 := (Real.hasDerivAt_sqrt h1.ne').comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  have hd2 := (Real.hasDerivAt_sqrt h2.ne').comp x (((hasDerivAt_id x).add_const (2*l)).sub_const 1)
  have hd := hd1.div hd2 (Real.sqrt_ne_zero'.mpr h2)
  convert hd using 1
  · ext y; rfl
  · simp only [Function.comp_apply,id_eq,zero_sub,sub_zero, mul_one,mul_neg,neg_mul,one_div]
    unfold degreeTwoWeight
    rw [Real.sqrt_mul h1.le]
    have ha := Real.sq_sqrt h1.le
    have hb := Real.sq_sqrt h2.le
    field_simp [Real.sqrt_ne_zero'.mpr h1,Real.sqrt_ne_zero'.mpr h2,h2.ne']
    have hswap : x+l*2-1=x+2*l-1 := by ring
    rw [hswap,ha,hb]
    rw [show Real.sqrt (x+2*l-1)^3 = (x+2*l-1)*Real.sqrt (x+2*l-1) by rw [pow_succ,hb] ]
    rw [←neg_div]
    congr 1
    ring

theorem degreeTwo_positive_integrable {l : ℝ} (hl : 1/2<l) {f : ℝ→ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
      IntervalIntegrable (fun x=>f x*degreeTwoWeight l x) volume 0 1 := by
  have h := (degreeTwoWeight_intervalIntegrable l (by linarith)).mono_set
    (show [[(0:ℝ),1]] ⊆ [[1-2*l,1]] by rw [uIcc_of_le zero_le_one,uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1],hx.2⟩)
  apply h.continuousOn_mul
  rwa [uIcc_of_le zero_le_one]

theorem degreeTwoR_continuousOn {l : ℝ} (hl:1/2<l) :
    ContinuousOn (degreeTwoR l) (Icc 0 1) := by
  unfold degreeTwoR
  apply ContinuousOn.div <;> try fun_prop
  intro x hx
  exact Real.sqrt_ne_zero'.mpr (by linarith [hx.1])

def degreeTwoH (p x : ℝ) := x^(p-1)*(1-x)
def degreeTwoM (p x : ℝ) := x^p

theorem degreeTwo_IBP_first {p l : ℝ} (hp : 2≤p) (hl : 1/2<l) :
    (∫ x in (0:ℝ)..1, (p*degreeTwoH p x - l/(x+2*l-1)*degreeTwoM p x)*degreeTwoWeight l x)=0 := by
  let F := fun x=>x^p*degreeTwoR l x
  have hcont : ContinuousOn F (Icc 0 1) :=
    (Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn.mul (degreeTwoR_continuousOn hl)
  have hder (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt F
      ((p*degreeTwoH p x-l/(x+2*l-1)*degreeTwoM p x)*degreeTwoWeight l x) x := by
    have H := (Real.hasDerivAt_rpow_const (x:=x) (p:=p) (Or.inl hx.1.ne')).mul (degreeTwoR_deriv hl hx)
    convert H using 1
    rw [degreeTwoR_eq_weight hl hx]
    unfold degreeTwoH degreeTwoM
    ring
  have hint := degreeTwo_positive_integrable hl (f:=fun x => p*degreeTwoH p x-l/(x+2*l-1)*degreeTwoM p x) (by
    unfold degreeTwoH degreeTwoM
    apply ContinuousOn.sub
    · exact continuousOn_const.mul ((Real.continuous_rpow_const (by linarith : 0≤p-1)).continuousOn.mul (by fun_prop))
    · apply ContinuousOn.mul _ (Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn
      apply ContinuousOn.div <;> try fun_prop
      intro x hx; linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder hint]
  simp [F,degreeTwoR,Real.zero_rpow (by linarith : p≠0)]

theorem degreeTwo_IBP_second {p l : ℝ} (hp : 2≤p) (hl : 1/2<l) :
    (∫ x in (0:ℝ)..1, (p*(1-x)*degreeTwoH p x -
      (1+l/(x+2*l-1))*(1-x)*degreeTwoM p x)*degreeTwoWeight l x)=0 := by
  let F := fun x=>x^p*(1-x)*degreeTwoR l x
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn.mul (by fun_prop)).mul (degreeTwoR_continuousOn hl)
  have hder (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt F
      ((p*(1-x)*degreeTwoH p x-(1+l/(x+2*l-1))*(1-x)*degreeTwoM p x)*degreeTwoWeight l x) x := by
    have H := ((Real.hasDerivAt_rpow_const (x:=x) (p:=p) (Or.inl hx.1.ne')).mul
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).mul (degreeTwoR_deriv hl hx)
    convert H using 1
    · rfl
    rw [degreeTwoR_eq_weight hl hx]
    unfold degreeTwoH degreeTwoM
    simp
    ring
  have hint := degreeTwo_positive_integrable hl (f:=fun x => p*(1-x)*degreeTwoH p x-(1+l/(x+2*l-1))*(1-x)*degreeTwoM p x) (by
    unfold degreeTwoH degreeTwoM
    apply ContinuousOn.sub
    · exact ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.mul
        ((Real.continuous_rpow_const (by linarith : 0≤p-1)).continuousOn.mul (by fun_prop)))
    · apply ContinuousOn.mul _ (Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn
      apply ContinuousOn.mul _ (by fun_prop)
      apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.div <;> try fun_prop
      intro x hx; linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder hint]
  simp [F,degreeTwoR,Real.zero_rpow (by linarith : p≠0)]

end R552
