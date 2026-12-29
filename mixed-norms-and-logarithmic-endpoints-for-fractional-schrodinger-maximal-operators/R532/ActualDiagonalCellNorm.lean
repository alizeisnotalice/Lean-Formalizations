module
public import R532.ActualDiagonalGoodInterpEndpoint
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalPhysical_cell_norm {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃θ∈Ioc (0:ℝ) 1,∃v>1/r,∃C≥0,∀N:ℝ,∀hN:1≤N,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K m d:ℕ)(i:ℤ),
      1≤N^(1-α)*((2:ℝ)^m)⁻¹→1≤N*((2:ℝ)^m)⁻¹*((2:ℝ)^d)⁻¹→
      N^(1-α)*((2:ℝ)^m)⁻¹≤2→
      ∀(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1),
      let Q:=diagonalDyadicCell K m i
      let S:=E∩Q
      let l:=((2:ℝ)^m)⁻¹
      let hS:=hE.inter (diagonalDyadicCell_measurable K m i)
      let hSV:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
      let h₀:=S.indicator h
      let hh₀:=diagonalSupported_indicator S hS h hh hV
      let A:=(diagonalPhysicalData (zero_lt_one.trans_le hN) α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
      eLpNorm' ((N^(-α/(2*p)):ℝ)•(A.adjoint ((actualSupportedTest_memLp hh₀ hS hSV).toLp h₀):ℝ→ℂ)) r volume ≤
        ENNReal.ofReal (C*l^(1/r)*((((2:ℝ)^d)⁻¹)^(θ/4)+((volume.real (diagonalCellBad E K m d i T))/l)^v)):=by
  obtain ⟨p₀,r₀,θ,hp₀,hp₀3,hp₀r₀,hθ,hθ1,hRel⟩:=diagonal_good_theta hp hp3 hpr
  obtain ⟨C,hC,hGood⟩:=diagonalPhysical_good_union_norm hα hα1 χ hχ hs
  obtain ⟨J,hJ,hStrong⟩:=diagonalPhysical_adjoint_strong_restricted hα hα1 (hp.trans hp₀.le) hp₀3 hp₀r₀ hBroad χ hχ hs
  let q:=2*p/(p-1)
  let v:=1-1/q
  let e:=1/p-1/q
  have hEpos:0<e:=by dsimp[e,q];field_simp;nlinarith
  have hVrel:v=e+1/r:=by
    have H:=hpr.inv_add_inv_eq_one
    unfold v e
    simp only[one_div]
    linarith
  have hr:=hpr.symm.pos
  have hr₀:=hp₀r₀.symm.pos
  have hr1:1≤r:=hpr.symm.lt.le
  have hv:0≤v:=by rw[hVrel];positivity
  obtain ⟨Jb,hJb,hBad⟩:=diagonalPhysical_adjoint_mass hα hα1 hp hp3 (show q=2*p/(p-1) from rfl) hpr hBroad χ hχ hs
  let Cg:=C^θ*J^(1-θ)
  let Cb:=Jb*2^e
  let D:=Cg+Cb
  have hCg:0≤Cg:=by dsimp[Cg];positivity
  have hCb:0≤Cb:=by dsimp[Cb];positivity
  refine ⟨θ,⟨hθ,hθ1⟩,v,by rw[hVrel];linarith,D,add_nonneg hCg hCb,?_⟩
  intro N hN E hE hEV T hT hTb B hB hχB K m d i hAl hNδ hScale h hh hV
  dsimp only
  have hN0:0<N:=zero_lt_one.trans_le hN
  let Q:=diagonalDyadicCell K m i
  let S:=E∩Q
  let X:=diagonalCellBad E K m d i T
  let U:=diagonalGoodTimeUnion E K m (3*d) d i T
  let l:=((2:ℝ)^m)⁻¹
  have hl:0<l:=by positivity
  have hQ:=diagonalDyadicCell_measurable K m i
  have hQV:=diagonalDyadicCell_finite K m i
  have hS:=hE.inter hQ
  have hSV:volume S≠⊤:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
  have hX:=diagonalCellBad_measurable E hE K m d i T hT
  have hXS:=diagonalCellBad_subset E K m d i T
  have hXV:volume X≠⊤:=ne_top_of_le_ne_top hSV (measure_mono hXS)
  have hU:=diagonalGoodTimeUnion_measurable E hE K m (3*d) d i T hT
  have hUeq:S\X=U:=diagonalCellBad_complement E K m d i T
  let A:=(diagonalPhysicalData hN0 α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
  let s:=α/(2*p)
  let s₀:=α/(2*p₀)
  let sb:=1/p-1/q+α*(1/2-1/p)
  let A':=(N^(-s):ℝ)•A
  let h₀:=S.indicator h
  let hh₀:=diagonalSupported_indicator S hS h hh hV
  let hG:=U.indicator h
  let hGQ:=diagonalGoodTimeUnion_supported E hE K m (3*d) d i T hT h hh hV
  let hBtest:=X.indicator h
  let hBX:=diagonalSupported_indicator X hX h hh hV
  let ug:=(actualSupportedTest_memLp hGQ hQ hQV).toLp hG
  let ub:=(actualSupportedTest_memLp hBX hX hXV).toLp hBtest
  let u:=(actualSupportedTest_memLp hh₀ hS hSV).toLp h₀
  have hGood₂:‖A.adjoint ug‖/(N^(α/4)*Real.sqrt l)≤C*(((2:ℝ)^d)⁻¹)^(1/4:ℝ):=
    hGood N hN0 E hE hEV T hT hTb B hB hχB K m d i hAl hNδ hScale h hh hV
  have Hstrong:=hStrong N hN T hT hTb E hE hEV B hB hχB 0
  simp only[neg_zero,Real.rpow_zero,one_smul] at Hstrong
  have hGood₁:=actualEndpointAdjoint_upper_mass A hr₀ (by positivity:0≤1/r₀) hJ hl Hstrong Q hQ hQV
    (diagonalDyadicCell_volume K m i) hG hGQ
  dsimp only at hGood₁
  rw[actualTTstar_norm_eq,zero_sub] at hGood₁
  have hGoodF:=diagonal_good_interp_endpoint hpr hp₀r₀ hθ hθ1 hRel hN0 hl hC hJ
    (by positivity:0≤(((2:ℝ)^d)⁻¹)^(1/4:ℝ)) (A.adjoint ug) hGood₂
    (by simpa only[s₀,neg_div] using hGood₁)
  rw[←Real.rpow_mul (by positivity:0≤((2:ℝ)^d)⁻¹),show (1/4:ℝ)*θ=θ/4 by ring] at hGoodF
  have Hbad:=hBad N hN T hT hTb E hE hEV B hB hχB 0
  simp only[neg_zero,Real.rpow_zero,one_smul] at Hbad
  have hBad₁:=diagonalAdjoint_mass_zero_or A hN0 hr hJb Hbad X hX hXV hBtest hBX
  have hBadF:=diagonal_bad_scale hp hp3 (show q=2*p/(p-1) from rfl) hpr hN0 hl hJb measureReal_nonneg hScale (A.adjoint ub) hBad₁
  have hSplit:=actualAdjoint_split hh₀ hS hX hXS hSV A' hr1
  dsimp only at hSplit
  have hGid:(S\X).indicator h₀=hG:=by
    unfold hG h₀
    funext x
    by_cases hx:x∈S\X
    · rw[indicator_of_mem hx,indicator_of_mem hx.1,←hUeq,indicator_of_mem hx]
    · rw[indicator_of_notMem hx,←hUeq,indicator_of_notMem hx]
  have hBid:X.indicator h₀=hBtest:=by
    unfold hBtest h₀
    funext x
    by_cases hx:x∈X
    · rw[indicator_of_mem hx,indicator_of_mem (hXS hx),indicator_of_mem hx]
    · rw[indicator_of_notMem hx,indicator_of_notMem hx]
  have hGid':(actualSupportedTest_memLp (actualSupportedTest_diff hh₀ hS hX) (hS.diff hX)
      (ne_top_of_le_ne_top hSV (measure_mono diff_subset))).toLp ((S\X).indicator h₀)=ug:=by
    apply Lp.ext
    filter_upwards [(actualSupportedTest_memLp (actualSupportedTest_diff hh₀ hS hX) (hS.diff hX)
      (ne_top_of_le_ne_top hSV (measure_mono diff_subset))).coeFn_toLp,
      (actualSupportedTest_memLp hGQ hQ hQV).coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun hGid x).trans hy.symm)
  have hBid':(actualSupportedTest_memLp (actualSupportedTest_indicator hh₀ hX hXS) hX hXV).toLp (X.indicator h₀)=ub:=by
    apply Lp.ext
    filter_upwards [(actualSupportedTest_memLp (actualSupportedTest_indicator hh₀ hX hXS) hX hXV).coeFn_toLp,
      (actualSupportedTest_memLp hBX hX hXV).coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun hBid x).trans hy.symm)
  rw[hGid',hBid'] at hSplit
  unfold A' at hSplit
  simp_rw[diagonalScaled_adjoint_eq A hN0 s r] at hSplit
  rw[show -α/(2*p)= -s by unfold s;ring]
  change eLpNorm' ((N^(-s):ℝ)•(A.adjoint u:ℝ→ℂ)) r volume≤_
  have hGoodF':eLpNorm' ((N^(-s):ℝ)•(A.adjoint ug:ℝ→ℂ)) r volume≤
      ENNReal.ofReal (Cg*l^(1/r)*(((2:ℝ)^d)⁻¹)^(θ/4)):=by simpa only[s,neg_div,Cg] using hGoodF
  have hBadF':eLpNorm' ((N^(-s):ℝ)•(A.adjoint ub:ℝ→ℂ)) r volume≤
      ENNReal.ofReal (Cb*l^(1/r)*(volume.real X/l)^v):=by simpa only[s,neg_div,Cb,v,e] using hBadF
  refine hSplit.trans ((add_le_add hGoodF' hBadF').trans ?_)
  rw[←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change Cg*l^(1/r)*(((2:ℝ)^d)⁻¹)^(θ/4)+Cb*l^(1/r)*(volume.real X/l)^v≤(Cg+Cb)*l^(1/r)*((((2:ℝ)^d)⁻¹)^(θ/4)+(volume.real X/l)^v)
  nlinarith only[mul_nonneg (mul_nonneg hCg (Real.rpow_nonneg hl.le (1/r))) (Real.rpow_nonneg (by positivity:0≤volume.real X/l) v),
    mul_nonneg (mul_nonneg hCb (Real.rpow_nonneg hl.le (1/r))) (Real.rpow_nonneg (by positivity:0≤((2:ℝ)^d)⁻¹) (θ/4))]
end
end R532
