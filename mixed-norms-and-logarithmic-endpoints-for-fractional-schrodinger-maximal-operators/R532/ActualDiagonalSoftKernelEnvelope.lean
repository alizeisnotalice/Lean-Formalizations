module
public import R532.ActualDiagonalSoftTimeGoodQuadratic
public import R532.ActualFractionalTTstarKernel
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Classical Topology ContDiff
noncomputable section

theorem diagonalSoft_remainder_le {N δ:ℝ}(hN:0<N)(hδ:0<δ)(hNδ:1≤N*δ){x y:ℝ}(hxy:x≠y):
    actualRemainderRow N 1 x y≤diagonalSoftTimeWeight δ x y:=by
  let r:=|y-x|
  have hr:0<r:=abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  have hA:0<1+N*r:=by positivity
  have hR:0≤r/δ:=by positivity
  have hR':1+r/δ≤1+N*r:=by
    have H:1/δ≤N:=(div_le_iff₀ hδ).mpr hNδ
    nlinarith only[mul_le_mul_of_nonneg_left H hr.le,show r*(1/δ)=r/δ by ring]
  have hs:Real.sqrt N≤(Real.sqrt r)⁻¹*Real.sqrt (1+N*r):=by
    rw[←one_div,one_div_mul_eq_div]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mpr
    rw[←Real.sqrt_mul hN.le]
    exact Real.sqrt_le_sqrt (by linarith)
  unfold actualRemainderRow diagonalSoftTimeWeight actualPowerRow
  change Real.sqrt N*(1+N*r)^(-(1+1):ℝ)≤(Real.sqrt r)⁻¹*(1+r/δ)^(-3/2:ℝ)
  refine (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hA.le _)).trans ?_
  rw[mul_assoc]
  simp_rw[Real.sqrt_eq_rpow]
  rw[←Real.rpow_add hA,show 1/2+ -(1+1)=(-3/2:ℝ) by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hR' (by norm_num)) (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))

theorem diagonalSoft_stationary_le {a c l δ:ℝ}(ha:0<a)(hc:0<c)(hl:0<l)(hδ:0<δ)
    (hAl:1≤a*l)(T:ℝ→ℝ)(C:ℝ){x y:ℝ}(hT:|T y-T x|≤δ/l):
    (actualStationarySet T a c C x).indicator (actualPowerRow x) y≤
      (1+1/c)^(3/2:ℝ)*diagonalSoftTimeWeight δ x y:=by
  by_cases H:y∈actualStationarySet T a c C x
  · rw[indicator_of_mem H]
    have hH:c*a*|y-x|≤|T y-T x|:=H.1
    have hr:|y-x|/δ≤1/c:=by
      apply (div_le_div_iff₀ hδ hc).mpr
      have HH:δ≥c*a*|y-x| * l:=(mul_le_mul_of_nonneg_right hH hl.le).trans
        ((mul_le_mul_of_nonneg_right hT hl.le).trans_eq (div_mul_cancel₀ _ hl.ne'))
      have Hh:=mul_le_mul_of_nonneg_left hAl (show 0≤c*|y-x| by positivity)
      nlinarith only[HH,Hh]
    have hK:0≤(1+|y-x|/δ)^(3/2:ℝ):=Real.rpow_nonneg (by positivity) _
    have hKpos:0<(1+|y-x|/δ)^(3/2:ℝ):=Real.rpow_pos_of_pos (by positivity) _
    have hComp: (1+|y-x|/δ)^(3/2:ℝ)≤(1+1/c)^(3/2:ℝ):=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    unfold diagonalSoftTimeWeight
    rw[show (-3/2:ℝ)= -(3/2:ℝ) by ring,Real.rpow_neg (by positivity)]
    have hA':1≤(1+1/c)^(3/2:ℝ)*((1+|y-x|/δ)^(3/2:ℝ))⁻¹:=by
      rw[←div_eq_mul_inv,le_div_iff₀ hKpos,one_mul]
      exact hComp
    calc
      _=actualPowerRow x y*1:=by ring
      _≤actualPowerRow x y*((1+1/c)^(3/2:ℝ)*((1+|y-x|/δ)^(3/2:ℝ))⁻¹):=mul_le_mul_of_nonneg_left hA' (actualPowerRow_nonneg _ _)
      _=_:=by ring
  · rw[indicator_of_notMem H]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (diagonalSoftTimeWeight_nonneg hδ x y)

theorem diagonalSoft_fractional_TTstar {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃C≥0,∀N>0,∀l>0,∀δ>0,1≤N^(1-α)*l→1≤N*δ→
      ∀T:ℝ→ℝ,∀x y,x≠y→|T y-T x|≤δ/l→
        ‖actualFractionalTTstarKernel α N χ T x y‖≤C*diagonalSoftTimeWeight δ x y:=by
  obtain ⟨c,C,M,hc,hC,hM,hKer⟩:=actualFractionalTTstar_envelope hα hα1 χ hχ hs
  refine ⟨M*((1+1/c)^(3/2:ℝ)+1),by positivity,?_⟩
  intro N hN l hl δ hδ hAl hNδ T x y hxy hT
  apply (hKer N hN T x y hxy).trans
  unfold actualQuadraticEnvelope
  have H1:=diagonalSoft_stationary_le (Real.rpow_pos_of_pos hN _) hc hl hδ hAl T C hT
  have H2:=diagonalSoft_remainder_le hN hδ hNδ hxy
  exact (mul_le_mul_of_nonneg_left (add_le_add H1 H2) hM).trans_eq (by ring)
end
end R532
