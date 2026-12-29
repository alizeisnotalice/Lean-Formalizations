module
public import R532.LargeDiagonalNearPair
public import R532.LargeDiagonalPhysicalMass
public import R532.ActualDiagonalCellPair
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem largeDiagonalCell_bound {α p r L:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)(hL:1≤L)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃A<1/r,0<A∧∃J≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K j:ℕ)(i:ℤ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1),
      let N:ℝ:=2^j
      let l:=((2:ℝ)^(diagonalSpatialDepth α j))⁻¹
      let M:=N*volume.real (E∩diagonalDyadicCell K (diagonalSpatialDepth α j) i)
      let U:=diagonalPhysicalCellAdjoint α (largeDiagonalEffectiveP p) E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K j i h hh hV
      eLpNorm' (largeDiagonalBumpedL2 L l i U:ℝ→ℂ) r volume≤ENNReal.ofReal (J*N^(-1/r)*min M (M^A)):=by
  let C₀:=12*(L+1)
  have hC₀:1≤C₀:=by dsimp[C₀];linarith
  have hSupp:FractionalAnnularSupport χ:=by
    intro ξ hξ
    by_contra hn
    exact hξ (hs (subset_closure (show ξ∈Function.support χ from hn)))
  obtain ⟨A,hA,hA',J,hJ,hMass⟩:=largeDiagonal_physical_mass hα hα1 hp hC₀ hBroad χ hχ hSupp
  have hr:=hpr.symm.pos
  have hp0:=hpr.pos
  have hRel:1/p+1/r=1:=by simpa only[div_one] using hpr.one_div_add_one_div
  refine ⟨A,by linarith,by linarith,J,hJ,?_⟩
  intro E hE hEV T hT hTime B hB hχB K j i h hh hV
  dsimp only
  let N:ℝ:=2^j
  let l:=((2:ℝ)^(diagonalSpatialDepth α j))⁻¹
  let S:=E∩diagonalDyadicCell K (diagonalSpatialDepth α j) i
  let M:=N*volume.real S
  let U:=diagonalPhysicalCellAdjoint α (largeDiagonalEffectiveP p) E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K j i h hh hV
  have hN:1≤N:=one_le_pow₀ (by norm_num)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hl:0<l:=by dsimp[l];positivity
  have hS:=hE.inter (diagonalDyadicCell_measurable K (diagonalSpatialDepth α j) i)
  have hSV:volume S≠⊤:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
  have hVol:volume (largeDiagonalBumpSupport L l i)≤ENNReal.ofReal (C₀*N^(α-1)):=by
    rw[largeDiagonalBumpSupport_volume (zero_le_one.trans hL) hl]
    apply ENNReal.ofReal_le_ofReal
    have H:= (diagonalPhysical_scale hα.le hα1 j).2
    have hPow:N^(1-α)*N^(α-1)=1:=by rw[←Real.rpow_add hN0,show 1-α+(α-1)=0 by ring,Real.rpow_zero]
    have hL':l≤2*N^(α-1):=by
      apply (le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hN0 (1-α)))
      rw[show N^(1-α)*(2*N^(α-1))=2 by rw[←mul_assoc,mul_comm (N^(1-α)) 2,mul_assoc,hPow,mul_one]]
      exact H
    unfold C₀
    nlinarith only[mul_le_mul_of_nonneg_left hL' (show 0≤6*(L+1) by positivity)]
  let D:=J*N^(-1/r)*min M (M^A)
  have hD:0≤D:=by dsimp[D,M];positivity
  apply actualCrossing_dual_norm (show 2≤p by linarith) hpr hD
  intro g
  let v:=largeDiagonalCutPacket (zero_le_one.trans hL) hl i g
  rw[largeDiagonalBumpedL2_pair (zero_le_one.trans hL) hl i U g]
  change ‖⟪U,v.toLp 2 volume⟫_ℂ‖≤_
  unfold U
  rw[diagonalPhysicalCell_pair]
  have hInt:IntegrableOn (fun x=>‖fractionalAnnularPhysical α N T χ v x‖) S:=
    fractionalPhysical_integrableOn hSV α N hN0 T hT χ hχ.continuous.measurable v B hB hχB
  have hProd:IntegrableOn (fun x=>conj (h x)*fractionalAnnularPhysical α N T χ v x) S:=by
    apply hInt.mono' ((Complex.continuous_conj.measurable.comp hh).mul (fractionalPhysical_measurable α N hN0 T hT χ hχ.continuous.measurable v)).aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      change ‖conj (h x)*fractionalAnnularPhysical α N T χ v x‖≤‖fractionalAnnularPhysical α N T χ v x‖
      rw[norm_mul,Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (hV x)
  have h0:‖∫x in S,conj (h x)*fractionalAnnularPhysical α N T χ v x‖≤∫x in S,‖fractionalAnnularPhysical α N T χ v x‖:=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae hProd.norm hInt
      (ae_of_all _ fun x=>by
        change ‖conj (h x)*fractionalAnnularPhysical α N T χ v x‖≤‖fractionalAnnularPhysical α N T χ v x‖
        rw[norm_mul,Complex.norm_conj];exact mul_le_of_le_one_left (norm_nonneg _) (hV x)))
  have HM:=hMass S hS hSV T hT N hN (fun x _=>hTime x) v (largeDiagonalBumpSupport L l i)
    (largeDiagonalBumpSupport_measurable _ _ _) hVol (fun x hx=>largeDiagonalCutPacket_off (zero_le_one.trans hL) hl i g hx)
  have hG:Integrable (fun x=>‖g x‖^p):=by
    simpa [ENNReal.toReal_ofReal hp0.le] using (g.memLp (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hp0) volume).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hvG:Integrable (fun x=>‖v x‖^p):=hG.mono' (v.continuous.measurable.norm.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)];exact Real.rpow_le_rpow (norm_nonneg _) (largeDiagonalCutPacket_norm_le (zero_le_one.trans hL) hl i g x) hp0.le)
  have hNorm:(∫x,‖v x‖^p)^(1/p)≤(∫x,‖g x‖^p)^(1/p):=
    Real.rpow_le_rpow (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))
      (integral_mono hvG hG (fun x=>Real.rpow_le_rpow (norm_nonneg _) (largeDiagonalCutPacket_norm_le (zero_le_one.trans hL) hl i g x) hp0.le))
      (one_div_nonneg.mpr hp0.le)
  change ‖(N^(-α/(2*largeDiagonalEffectiveP p)):ℝ)•(∫x in S,conj (h x)*fractionalAnnularPhysical α N T χ v x)‖≤_
  rw[norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)]
  rw[lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le,←one_div]
  refine (mul_le_mul_of_nonneg_left (h0.trans HM) (Real.rpow_nonneg hN0.le _)).trans ?_
  have hScl:N^(-α/(2*largeDiagonalEffectiveP p))*N^(α*(1/2-1/p))=1:=by
    rw[show -α/(2*largeDiagonalEffectiveP p)= -(α/(2*largeDiagonalEffectiveP p)) by ring,
      largeDiagonalEffectiveP_scale hp α,←Real.rpow_add hN0,neg_add_cancel,Real.rpow_zero]
  have he:N^(1/p-1)=N^(-1/r):=by congr 1;rw[neg_div];linarith only[hRel]
  calc
    _= (N^(-α/(2*largeDiagonalEffectiveP p))*N^(α*(1/2-1/p)))*(J*N^(-1/r)*min M (M^A))*(∫x,‖v x‖^p)^(1/p):=by rw[he];unfold M;ring
    _=D*(∫x,‖v x‖^p)^(1/p):=by rw[hScl,one_mul] <;> rfl
    _≤_:=mul_le_mul_of_nonneg_left hNorm hD
end
end R532
