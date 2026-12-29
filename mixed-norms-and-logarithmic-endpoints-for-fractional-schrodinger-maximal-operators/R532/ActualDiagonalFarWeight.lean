module
public import R532.ActualDiagonalFarKernel
public import R532.ActualAnnularConvolutionYoung
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff
noncomputable section

theorem diagonalFar_rpow_weight {l x y:ℝ}(hl:0<l)(hd:l≤|y-x|):
    |y-x|^(-2:ℝ)≤4*l^(-3/2:ℝ)*diagonalSoftTimeWeight l x y:=by
  let a:=|y-x|
  have ha:0<a:=hl.trans_le hd
  have hLa:1≤a/l:=(le_div_iff₀ hl).mpr (by simpa using hd)
  have H:1+a/l≤2*(a/l):=by linarith
  have HH:((2:ℝ)*(a/l))^(-3/2:ℝ)≤(1+a/l)^(-3/2:ℝ):=
    Real.rpow_le_rpow_of_nonpos (by positivity) H (by norm_num)
  have he:((2:ℝ)*(a/l))^(-3/2:ℝ)=2^(-3/2:ℝ)*a^(-3/2:ℝ)*l^(3/2:ℝ):=by
    rw[Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow ha.le hl.le,
      show (-3/2:ℝ)= -(3/2:ℝ) by ring,Real.rpow_neg hl.le,div_inv_eq_mul,mul_assoc]
  have h2:(1:ℝ)≤4*2^(-3/2:ℝ):=by
    have h: (2:ℝ)^(-2:ℝ)≤2^(-3/2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw[Real.rpow_neg (by norm_num),Real.rpow_two] at h
    norm_num at h
    linarith
  change a^(-2:ℝ)≤4*l^(-3/2:ℝ)*diagonalSoftTimeWeight l x y
  unfold diagonalSoftTimeWeight actualPowerRow
  rw[←mul_assoc]
  change a^(-2:ℝ)≤4*l^(-3/2:ℝ)*(Real.sqrt a)⁻¹*(1+a/l)^(-3/2:ℝ)
  rw[he] at HH
  refine le_trans ?_ (mul_le_mul_of_nonneg_left HH (by positivity))
  rw[Real.sqrt_eq_rpow,←Real.rpow_neg ha.le]
  calc
    _=1*a^(-2:ℝ):=by ring
    _≤(4*2^(-3/2:ℝ))*a^(-2:ℝ):=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha.le _)
    _=4*l^(-3/2:ℝ)*a^(-(1/2):ℝ)*(2^(-3/2:ℝ)*a^(-3/2:ℝ)*l^(3/2:ℝ)):=by
      conv_rhs=>rw[show 4*l^(-3/2:ℝ)*a^(-(1/2):ℝ)*(2^(-3/2:ℝ)*a^(-3/2:ℝ)*l^(3/2:ℝ))=
        (4*2^(-3/2:ℝ))*(l^(-3/2:ℝ)*l^(3/2:ℝ))*(a^(-(1/2):ℝ)*a^(-3/2:ℝ)) by ring]
      rw[←Real.rpow_add hl,←Real.rpow_add ha,show (-3/2:ℝ)+3/2=0 by ring,
        show -(1/2:ℝ)+(-3/2)=-2 by ring,Real.rpow_zero,mul_one]

theorem diagonalAdjointKernel_far_weight {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃L≥1,∃M≥0,∀N>0,∀l>0,1≤N^(1-α)*l→
      ∀T:ℝ→ℝ,∀x y,|T x|≤1→L*l≤|y-x|→
        ‖diagonalAdjointKernel α N T χ x y‖≤(M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l x y:=by
  obtain ⟨L,hL,M,hM,H⟩:=diagonalAdjointKernel_far hα hα1 χ hχ hs
  refine ⟨L,hL,4*M,by positivity,?_⟩
  intro N hN l hl hScale T x y hT hd
  have hlD:l≤|y-x|:=(show l≤L*l by nlinarith only[mul_le_mul_of_nonneg_right hL hl.le]).trans hd
  calc
    _≤(M/N)*|y-x|^(-2:ℝ):=H N hN l hl hScale T x y hT hd
    _≤(M/N)*(4*l^(-3/2:ℝ)*diagonalSoftTimeWeight l x y):=mul_le_mul_of_nonneg_left (diagonalFar_rpow_weight hl hlD) (by positivity)
    _=_:=by ring

theorem diagonalFar_weight_integral {M N l:ℝ}(hM:0≤M)(hN:0<N)(hl:0<l):
    (∫⁻y,ENNReal.ofReal ((M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l 0 y))=
      ENNReal.ofReal ((M/(N*l))*(∫y,diagonalSoftTimeWeightBase y)):=by
  have H:0≤(M/N)*l^(-3/2:ℝ):=by positivity
  simp_rw[ENNReal.ofReal_mul H]
  rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,diagonalSoftTimeWeight_row_bound hl 0,←ENNReal.ofReal_mul H]
  congr 1
  rw[Real.sqrt_eq_rpow,show M/N*l^(-3/2:ℝ)*(l^(1/2:ℝ)*∫y,diagonalSoftTimeWeightBase y)=
    M/N*(l^(-3/2:ℝ)*l^(1/2:ℝ))*(∫y,diagonalSoftTimeWeightBase y) by ring,
    ←Real.rpow_add hl,show (-3/2:ℝ)+1/2=-1 by ring,Real.rpow_neg hl.le,Real.rpow_one]
  ring

end
end R532
