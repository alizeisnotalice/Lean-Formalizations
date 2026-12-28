module
public import R533.ActualConsecutive
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators ComplexConjugate
noncomputable section

def secondCubic (y:ℝ):ℝ:=8*y^3+5*y^2-8*y+1

def secondInterval:Set ℝ:=Icc (6369205826664535/10^16) (6369205826664536/10^16)

theorem secondCubic_root_exists:∃y∈secondInterval,secondCubic y=0:=by
  have hCont:Continuous secondCubic:=by unfold secondCubic; fun_prop
  have h:=intermediate_value_Icc
    (show (6369205826664535/10^16:ℝ)≤6369205826664536/10^16 by norm_num) hCont.continuousOn
  exact h (show (0:ℝ)∈Icc (secondCubic (6369205826664535/10^16)) (secondCubic (6369205826664536/10^16)) by norm_num[secondCubic])

def secondY:ℝ:=Classical.choose secondCubic_root_exists

theorem secondY_spec:secondY∈secondInterval∧secondCubic secondY=0:=
  Classical.choose_spec secondCubic_root_exists

def secondX(y:ℝ):ℝ:=8*y^2+7*y-7
def secondW(y:ℝ):ℝ:=4*y^2+5*y-3
def secondK(y:ℝ):ℝ:=4*(8*y^2+6*y-7)
def secondMass(y:ℝ):ℝ:=1+2*secondX y+secondW y+y
def secondQ(y:ℝ):ℝ:=1+(2*secondX y)^2+(secondW y)^2+y^2+
  y*(2+2*(secondX y)^2+(secondK y)^2)
def secondSsq(y:ℝ):ℝ:=4*(8*y^2+3*y+1)/9
def secondValue:ℝ:=Real.sqrt (secondSsq secondY)
def secondP(y:ℝ)(z:ℂ):ℂ:=1+(2*secondX y:ℝ)*z-(secondW y:ℂ)*z^2-(y:ℂ)*z^4
def secondZ(y:ℝ)(z:ℂ):ℂ:=1+(secondX y:ℂ)*z+(secondK y:ℂ)*z^2+(secondX y:ℂ)*z^3+z^4

theorem second_sos (y:ℝ)(hy:secondCubic y=0)(z:ℂ)(hz:‖z‖=1):
    ‖secondP y z‖^2+y*‖secondZ y z‖^2=secondQ y:=by
  unfold secondCubic at hy
  have hunit: z.re^2+z.im^2-1=0:=by
    have H:=Complex.sq_norm_sub_sq_re z
    rw[hz] at H
    linarith
  rw[Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  unfold secondP secondZ secondQ secondX secondW secondK
  simp only[Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,pow_succ,pow_zero,
    mul_one,Complex.zero_re,Complex.zero_im]
  -- The exact polynomial identity is checked by the ring normalizer.
  linear_combination (199+9*z.im^2-84*z.re+9*z.re^2+491*y+768*y*z.im^2+112*y*z.im^4+y*z.im^6+994*y*z.re+336*y*z.re*z.im^2-14*y*z.re*z.im^4+840*y*z.re^2+100*y*z.re^2*z.im^2+3*y*z.re^2*z.im^4+392*y*z.re^3-28*y*z.re^3*z.im^2-12*y*z.re^4+3*y*z.re^4*z.im^2-14*y*z.re^5+y*z.re^6-1692*y^2-1302*y^2*z.im^2-155*y^2*z.im^4+y^2*z.im^6-1374*y^2*z.re-672*y^2*z.re*z.im^2+14*y^2*z.re*z.im^4-1578*y^2*z.re^2-194*y^2*z.re^2*z.im^2+3*y^2*z.re^2*z.im^4-728*y^2*z.re^3+28*y^2*z.re^3*z.im^2-39*y^2*z.re^4+3*y^2*z.re^4*z.im^2+14*y^2*z.re^5+y^2*z.re^6-864*y^3-1185*y^3*z.im^2-135*y^3*z.im^4-1376*y^3*z.re-496*y^3*z.re*z.im^2+16*y^3*z.re*z.im^4-1293*y^3*z.re^2-126*y^3*z.re^2*z.im^2-560*y^3*z.re^3+32*y^3*z.re^3*z.im^2+9*y^3*z.re^4+16*y^3*z.re^5+1808*y^4+1440*y^4*z.im^2+112*y^4*z.im^4+1536*y^4*z.re+832*y^4*z.re*z.im^2+1888*y^4*z.re^2+224*y^4*z.re^2*z.im^2+832*y^4*z.re^3+112*y^4*z.re^4+1024*y^5+960*y^5*z.im^2+64*y^5*z.im^4+1024*y^5*z.re+512*y^5*z.re*z.im^2+1216*y^5*z.re^2+128*y^5*z.re^2*z.im^2+512*y^5*z.re^3+64*y^5*z.re^4)*hunit+(-6-112*z.re+12*z.re^2-18*y+112*y*z.re+36*y*z.re^2-16*y^2+128*y^2*z.re+32*y^2*z.re^2)*hy

theorem second_mass_identity (y:ℝ)(hy:secondCubic y=0):
    secondMass y^2=secondSsq y*secondQ y:=by
  unfold secondMass secondSsq secondQ secondX secondW secondK secondCubic at *
  linear_combination ((1480/9:ℝ)+(1760/9:ℝ)*y+(-152/3:ℝ)*y^2+(-6976/9:ℝ)*y^3-512*y^4)*hy

def secondSextic (s:ℝ):ℝ:=27*s^6-243*s^4+568*s^2-288

theorem second_sextic_identity (y:ℝ)(hy:secondCubic y=0):
    27*(secondSsq y)^3-243*(secondSsq y)^2+568*(secondSsq y)-288=0:=by
  unfold secondSsq secondCubic at *
  linear_combination ((-2192/27:ℝ)+(-4288/27:ℝ)*y+(2048/27:ℝ)*y^2+(4096/27:ℝ)*y^3)*hy

theorem second_parameters_positive:
    0<secondY∧0<secondX secondY∧0<secondW secondY∧0<secondQ secondY∧0<secondSsq secondY:=by
  have hy:=secondY_spec.1
  change (6369205826664535/10^16:ℝ)≤secondY∧secondY≤6369205826664536/10^16 at hy
  have h0:0<secondY:=by linarith[hy.1]
  have h₁:0<secondX secondY:=by unfold secondX;nlinarith[sq_nonneg (secondY-6369/10000)]
  have h₂:0<secondW secondY:=by unfold secondW;nlinarith[sq_nonneg (secondY-6369/10000)]
  refine ⟨h0,h₁,h₂,?_,?_⟩
  · unfold secondQ
    positivity
  · unfold secondSsq
    positivity

theorem secondValue_bounds:
    (165409/100000:ℝ)<secondValue∧secondValue<1655/1000:=by
  have hy:=secondY_spec.1
  change (6369205826664535/10^16:ℝ)≤secondY∧secondY≤6369205826664536/10^16 at hy
  have h0:=second_parameters_positive.1
  have he:secondValue^2=secondSsq secondY:=Real.sq_sqrt second_parameters_positive.2.2.2.2.le
  have hq₁:(6369205826664535/10^16:ℝ)^2≤secondY^2:=pow_le_pow_left₀ (by norm_num) hy.1 2
  have hq₂:secondY^2≤(6369205826664536/10^16:ℝ)^2:=pow_le_pow_left₀ h0.le hy.2 2
  have hn:0≤secondValue:=Real.sqrt_nonneg _
  unfold secondSsq at he
  constructor <;> by_contra! h
  · have hh:=pow_le_pow_left₀ hn h 2
    nlinarith
  · have hh:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1655/1000) h 2
    nlinarith

theorem secondValue_sextic:secondSextic secondValue=0:=by
  have H:=second_sextic_identity secondY secondY_spec.2
  have h:secondValue^2=secondSsq secondY:=Real.sq_sqrt second_parameters_positive.2.2.2.2.le
  unfold secondSextic
  rw[show secondValue^6=(secondValue^2)^3 by ring,show secondValue^4=(secondValue^2)^2 by ring,h]
  exact H

theorem secondValue_unique {s:ℝ}(hs:(165409/100000:ℝ)<s∧s<1655/1000)
    (h:secondSextic s=0):s=secondValue:=by
  have hv:=secondValue_bounds
  let a:=s^2
  let b:=secondValue^2
  have ha:(27/10:ℝ)≤a∧a≤28/10:=by
    unfold a
    constructor
    · have H:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤165409/100000) hs.1.le 2
      nlinarith
    · have H:=pow_le_pow_left₀ (by linarith[hs.1] : 0≤s) hs.2.le 2
      nlinarith
  have hb:(27/10:ℝ)≤b∧b≤28/10:=by
    unfold b
    constructor
    · have H:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤165409/100000) hv.1.le 2
      nlinarith
    · have H:=pow_le_pow_left₀ (by linarith[hv.1] : 0≤secondValue) hv.2.le 2
      nlinarith
  have hq:27*(a^2+a*b+b^2)-243*(a+b)+568<0:=by
    have h₁:=mul_le_mul ha.2 ha.2 (by linarith[ha.1]) (by norm_num : (0:ℝ)≤28/10)
    have h₂:=mul_le_mul hb.2 hb.2 (by linarith[hb.1]) (by norm_num : (0:ℝ)≤28/10)
    have h₃:=mul_le_mul ha.2 hb.2 (by linarith[hb.1]) (by norm_num : (0:ℝ)≤28/10)
    nlinarith
  have he:(a-b)*(27*(a^2+a*b+b^2)-243*(a+b)+568)=0:=by
    dsimp[a,b]
    have H:=secondValue_sextic
    unfold secondSextic at H h
    linear_combination h-H
  have hab:= (mul_eq_zero.mp he).resolve_right hq.ne
  exact (sq_eq_sq₀ (by linarith[hs.1]) (by linarith[hv.1])).mp (sub_eq_zero.mp hab)

theorem actual_second_sidon_lower:secondValue≤sidonConstant (fourTuple 1 2 4):=by
  let y:=secondY
  let a:Fin 4→ℂ:=![1,(2*secondX y:ℝ),-(secondW y:ℂ),-(y:ℂ)]
  let M:=Real.sqrt (secondQ y)
  obtain ⟨hy,hx,hw,hQ,hS⟩:=second_parameters_positive
  change 0<y at hy
  change 0<secondX y at hx
  change 0<secondW y at hw
  change 0<secondQ y at hQ
  change 0<secondSsq y at hS
  have hM:0<M:=Real.sqrt_pos.2 hQ
  have hP:laurentBound (fourTuple 1 2 4) a M:=by
    intro z hz
    rw[four_eval]
    simp only[a,Matrix.cons_val_zero,Matrix.cons_val_succ,pow_one]
    change ‖1+(2*secondX y:ℝ)*z+(-(secondW y:ℂ))*z^2+(-(y:ℂ))*z^4‖≤M
    rw[show 1+(2*secondX y:ℝ)*z+(-(secondW y:ℂ))*z^2+(-(y:ℂ))*z^4=secondP y z by unfold secondP;ring]
    apply le_of_sq_le_sq _ hM.le
    change ‖secondP y z‖^2≤(Real.sqrt (secondQ y))^2
    rw[Real.sq_sqrt hQ.le]
    have H:=second_sos y secondY_spec.2 z hz
    nlinarith [mul_nonneg hy.le (sq_nonneg ‖secondZ y z‖)]
  have hmass:coefficientMass a=secondMass y:=by
    rw[four_mass]
    simp[a,secondMass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.le,abs_of_nonneg hw.le,abs_of_nonneg hy.le,abs_mul] <;> ring
  have hW:0≤secondMass y:=by unfold secondMass;positivity
  have he:secondMass y=secondValue*M:=by
    apply (sq_eq_sq₀ hW (mul_nonneg (Real.sqrt_nonneg _) hM.le)).mp
    rw[mul_pow]
    change secondMass y^2=(Real.sqrt (secondSsq y))^2*(Real.sqrt (secondQ y))^2
    rw[Real.sq_sqrt hS.le,Real.sq_sqrt hQ.le]
    exact second_mass_identity y secondY_spec.2
  have H:=(sidonConstant_isLeast (by decide) (fourTuple 1 2 4)
    (fourTuple_injective (by decide) (by decide) (by decide))).1 a M hP
  rw[hmass,he] at H
  exact le_of_mul_le_mul_right H hM
end
end R533.Actual
