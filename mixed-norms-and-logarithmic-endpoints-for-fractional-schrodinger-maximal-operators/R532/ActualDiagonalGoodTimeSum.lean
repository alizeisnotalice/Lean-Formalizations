module
public import R532.ActualDiagonalGoodTimeUnion
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalGoodTimeCard_quarter (d:ℕ):
    (((2:ℝ)^(3*d))⁻¹)^(1/4:ℝ)*Real.sqrt ((diagonalDyadicIndices 1 d).card:ℝ)≤
      Real.sqrt 3*(((2:ℝ)^d)⁻¹)^(1/4:ℝ):=by
  have hC:((diagonalDyadicIndices 1 d).card:ℤ)=2*(2:ℤ)^d+1:=by
    unfold diagonalDyadicIndices
    simp only[Nat.cast_one,neg_mul,one_mul]
    rw[Int.card_Icc_of_le (a:=-(2:ℤ)^d) (b:=(2:ℤ)^d) (by
      have H:0≤(2:ℤ)^d:=by positivity
      omega)]
    ring
  have hC':((diagonalDyadicIndices 1 d).card:ℝ)=2*(2:ℝ)^d+1:=by exact_mod_cast hC
  have hD:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
  let R:ℝ:=(2:ℝ)^d
  have hR:0<R:=by positivity
  have hPow:(2:ℝ)^(3*d)=R^3:=by unfold R;rw[Nat.mul_comm,pow_mul]
  rw[hPow]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show ((diagonalDyadicIndices 1 d).card:ℝ)≤3*R by
    rw[hC'];dsimp[R];linarith)) (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
  change (R^3)⁻¹^(1/4:ℝ)*Real.sqrt (3*R)=Real.sqrt 3*(R⁻¹)^(1/4:ℝ)
  rw[Real.sqrt_mul (by norm_num:0≤(3:ℝ)),Real.sqrt_eq_rpow R,
    ←Real.rpow_natCast,←Real.rpow_neg hR.le,←Real.rpow_mul hR.le]
  calc
    _=Real.sqrt 3*(R^(-(3:ℕ)*(1/4:ℝ))*R^(1/2:ℝ)):=by ring
    _=_:=by
      have he:R⁻¹=R^(-1:ℝ):=by rw[Real.rpow_neg hR.le,Real.rpow_one]
      rw[←Real.rpow_add hR,he,←Real.rpow_mul hR.le]
      congr 2
      norm_num

theorem diagonalGoodTimeUnion_Lp_sum (E:Set ℝ)(hE:MeasurableSet E)(K m k d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hT:Measurable T)(hTb:∀x,|T x|≤1)
    (v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1):
    let Q:=diagonalDyadicCell K m i
    let hu:=diagonalGoodTimeUnion_supported E hE K m k d i T hT v hv hV
    let hh:=fun b=>diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV
    (actualSupportedTest_memLp hu (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp ((diagonalGoodTimeUnion E K m k d i T).indicator v)=
    ∑b∈diagonalDyadicIndices 1 d,(actualSupportedTest_memLp (hh b) (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp
      (diagonalGoodTimeTest E K m k d i b T v):=by
  dsimp only
  let Q:=diagonalDyadicCell K m i
  let hu:=diagonalGoodTimeUnion_supported E hE K m k d i T hT v hv hV
  let hh:=fun b=>diagonalGoodTimeTest_supported E hE K m k d i b T hT v hv hV
  let u:= (actualSupportedTest_memLp hu (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp ((diagonalGoodTimeUnion E K m k d i T).indicator v)
  let w:=fun b=>(actualSupportedTest_memLp (hh b) (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp (diagonalGoodTimeTest E K m k d i b T v)
  change u=∑b∈diagonalDyadicIndices 1 d,w b
  apply Lp.ext
  have H:(∀ᵐ x∂(volume:Measure ℝ),∀b∈diagonalDyadicIndices 1 d,w b x=diagonalGoodTimeTest E K m k d i b T v x):=
    (ae_ball_iff (diagonalDyadicIndices 1 d).countable_toSet).mpr (fun b hb=>
      (actualSupportedTest_memLp (hh b) (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).coeFn_toLp)
  filter_upwards [(actualSupportedTest_memLp hu (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).coeFn_toLp,
    Lp.coeFn_finsetSum (diagonalDyadicIndices 1 d) w,H] with x hx hw h
  rw[hx,hw,Finset.sum_apply,Finset.sum_congr rfl (fun b hb=>h b hb),diagonalGoodTimeTest_sum E K m k d i T hTb v x]

theorem diagonalPhysical_good_union_norm {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃C≥0,∀N:ℝ,∀hN:0<N,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K m d:ℕ)(i:ℤ),
      1≤N^(1-α)*((2:ℝ)^m)⁻¹→1≤N*((2:ℝ)^m)⁻¹*((2:ℝ)^d)⁻¹→
      N^(1-α)*((2:ℝ)^m)⁻¹≤2→
      ∀(v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1),
      let Q:=diagonalDyadicCell K m i
      let l:=((2:ℝ)^m)⁻¹
      let h:=(diagonalGoodTimeUnion E K m (3*d) d i T).indicator v
      let hh:=diagonalGoodTimeUnion_supported E hE K m (3*d) d i T hT v hv hV
      let A:=(diagonalPhysicalData hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
      ‖A.adjoint ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp h)‖/(N^(α/4)*Real.sqrt l) ≤
        C*(((2:ℝ)^d)⁻¹)^(1/4:ℝ):=by
  obtain ⟨C₁,hC₁,C₂,hC₂,hBin⟩:=diagonalPhysical_good_bin_norm hα hα1 χ hχ hs
  refine ⟨C₁*Real.sqrt 3+C₂,by positivity,?_⟩
  intro N hN E hE hEV T hT hTb B hB hχB K m d i hAl hNδ hScale v hv hV
  dsimp only
  let Q:=diagonalDyadicCell K m i
  let l:=((2:ℝ)^m)⁻¹
  let P:=N^(α/4)*Real.sqrt l
  have hP:0<P:=by positivity
  let h:=(diagonalGoodTimeUnion E K m (3*d) d i T).indicator v
  let hh:=diagonalGoodTimeUnion_supported E hE K m (3*d) d i T hT v hv hV
  let A:=(diagonalPhysicalData hN α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
  let S:=diagonalDyadicIndices 1 d
  let w:=fun b=>(actualSupportedTest_memLp (diagonalGoodTimeTest_supported E hE K m (3*d) d i b T hT v hv hV) (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp
      (diagonalGoodTimeTest E K m (3*d) d i b T v)
  let r:=fun b=>(∫x in Q,‖diagonalGoodTimeTest E K m (3*d) d i b T v x‖^2)/l
  let q:=fun b=>diagonalConditional (volume.restrict E) Q (diagonalTimeCell T d b)
  let a:=(((2:ℝ)^(3*d))⁻¹)^(1/4:ℝ)
  let z:=(((2:ℝ)^d)⁻¹)^(1/4:ℝ)
  have hr:∀b∈S,0≤r b:=fun _ _=>div_nonneg (integral_nonneg fun _=>sq_nonneg _) (by positivity)
  have hrSum:∑b∈S,r b≤1:=by
    unfold r
    rw[←Finset.sum_div,div_le_one (by positivity:l>0)]
    exact diagonalGoodTimeIntegral_sum E hE K m (3*d) d i T hT hTb v hv hV
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
  have hqSum:∑b∈S,q b≤1:=diagonalGoodTimeConditional_sum_le _ K m d i T hT hTb
  change ‖A.adjoint ((actualSupportedTest_memLp hh (diagonalDyadicCell_measurable K m i) (diagonalDyadicCell_finite K m i)).toLp h)‖/P≤_
  rw[diagonalGoodTimeUnion_Lp_sum E hE K m (3*d) d i T hT hTb v hv hV,map_sum]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hP.le).trans ?_
  rw[Finset.sum_div]
  have HB:∀b∈S,‖A.adjoint (w b)‖/P≤C₁*a*Real.sqrt (r b)+C₂*z*q b:=fun b hb=>
    hBin N hN E hE hEV T hT B hB hχB K m (3*d) d i b hb hAl hNδ hScale v hv hV
  refine (Finset.sum_le_sum HB).trans ?_
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  calc
    _≤C₁*a*Real.sqrt (S.card:ℝ)+C₂*z*1:=add_le_add
      (mul_le_mul_of_nonneg_left (diagonalGood_card_root S r hr hrSum) (by positivity))
      (mul_le_mul_of_nonneg_left hqSum (by positivity))
    _=C₁*(a*Real.sqrt (S.card:ℝ))+C₂*z:=by ring
    _≤C₁*(Real.sqrt 3*z)+C₂*z:=add_le_add_left
      (mul_le_mul_of_nonneg_left (diagonalGoodTimeCard_quarter d) hC₁) _
    _=_:=by ring

end
end R532
