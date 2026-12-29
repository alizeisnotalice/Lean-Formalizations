module
public import R532.ActualDiagonalCellLevel
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def diagonalPhysicalCellAdjoint (α p:ℝ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K j:ℕ)(i:ℤ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1):ActualL2:=
  let N:ℝ:=2^j
  let hN:0<N:=by dsimp[N];positivity
  let S:=E∩diagonalDyadicCell K (diagonalSpatialDepth α j) i
  let hS:=hE.inter (diagonalDyadicCell_measurable K (diagonalSpatialDepth α j) i)
  let hSV:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
  let A:=(diagonalPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB).physicalOperator
  N^(-α/(2*p))•A.adjoint ((actualSupportedTest_memLp (diagonalSupported_indicator S hS h hh hV) hS hSV).toLp (S.indicator h))

theorem diagonalPhysicalCellAdjoint_norm (α p r:ℝ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K j:ℕ)(i:ℤ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1):
    let N:ℝ:=2^j
    let hN:0<N:=by dsimp[N];positivity
    let S:=E∩diagonalDyadicCell K (diagonalSpatialDepth α j) i
    let hS:=hE.inter (diagonalDyadicCell_measurable K (diagonalSpatialDepth α j) i)
    let hSV:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
    let A:=(diagonalPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB).physicalOperator
    let u:=(actualSupportedTest_memLp (diagonalSupported_indicator S hS h hh hV) hS hSV).toLp (S.indicator h)
    eLpNorm' (diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ hs B hB hχB K j i h hh hV:ℝ→ℂ) r volume=
      eLpNorm' ((N^(-α/(2*p)):ℝ)•(A.adjoint u:ℝ→ℂ)) r volume:=by
  dsimp only
  unfold diagonalPhysicalCellAdjoint
  dsimp only
  exact eLpNorm'_congr_ae (Lp.coeFn_smul _ _)

theorem diagonalPhysical_cell_sum {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃D≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K n:ℕ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1),
      let U:=fun ji:(Σ _j:ℕ,ℤ)=>diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 h hh hV
      (∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≠⊤)∧
      ∑ji∈diagonalCellIndex K n α,((eLpNorm' (U ji:ℝ→ℂ) r volume).toReal)^r≤D*volume.real E:=by
  obtain ⟨θ,hθ,v₁,hv₁,C₁,hC₁,hCell⟩:=diagonalPhysical_cell_norm hα hα1 hp hp3 hpr hBroad χ hχ hs
  let q:=2*p/(p-1)
  let e:=1/p-1/q
  let v₂:=1-1/q
  let v:=min v₁ v₂
  let ρ:ℝ:=2^(-θ/4)
  have hr:=hpr.symm.pos
  have he:0<e:=by dsimp[e,q];field_simp;nlinarith
  have hV₂:v₂=e+1/r:=by
    have H:=hpr.inv_add_inv_eq_one
    unfold v₂ e
    simp only[one_div]
    linarith
  have hv₂:1/r<v₂:=by rw[hV₂];linarith
  have hvGap:1/r<v:=lt_min hv₁ hv₂
  have hv:0<v:=lt_trans (by positivity) hvGap
  have hvR:1/v<r:=by
    rw[one_div]
    have HH:r⁻¹<v:=by simpa only[one_div] using hvGap
    exact ((inv_lt_inv₀ hv (inv_pos.mpr hr)).mpr HH).trans_eq (inv_inv r)
  have hρ:0<ρ:=Real.rpow_pos_of_pos (by norm_num) _
  have hρ1:ρ<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith[hθ.1])
  obtain ⟨J,hJ,hMass⟩:=diagonalPhysical_adjoint_mass hα hα1 hp hp3 (show q=2*p/(p-1) from rfl) hpr hBroad χ hχ hs
  let C₂:=J*2^e
  have hC₂:0≤C₂:=by dsimp[C₂];positivity
  let C:=1+C₁+C₂
  have hC:0<C:=by dsimp[C];linarith
  obtain ⟨D,hD,hAll⟩:=diagonalCellSummation hα hα1 hr hv hvR hρ hρ1 hC
  refine ⟨D,hD,?_⟩
  intro E hE hEV T hT hTb B hB hχB K n h hh hV
  dsimp only
  let U:=fun ji:(Σ _j:ℕ,ℤ)=>diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 h hh hV
  let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹
  let S:=fun ji:(Σ _j:ℕ,ℤ)=>E∩diagonalDyadicCell K (diagonalSpatialDepth α ji.1) ji.2
  let X:=fun ji:(Σ _j:ℕ,ℤ)=>(eLpNorm' (U ji:ℝ→ℂ) r volume).toReal/(l ji)^(1/r)
  have hMassCell:∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≤ENNReal.ofReal (C₂*(l ji)^(1/r)*((volume.real (S ji))/l ji)^v₂):=by
    intro ji
    let N:ℝ:=2^ji.1
    have hN:1≤N:=one_le_pow₀ (by norm_num)
    have hN0:0<N:=zero_lt_one.trans_le hN
    let A:=(diagonalPhysicalData hN0 α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator
    have hS:=hE.inter (diagonalDyadicCell_measurable K (diagonalSpatialDepth α ji.1) ji.2)
    have hSV:volume (S ji)≠⊤:=ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)
    let hh₀:=diagonalSupported_indicator (S ji) hS h hh hV
    let u:=(actualSupportedTest_memLp hh₀ hS hSV).toLp ((S ji).indicator h)
    have HM:=hMass N hN T hT hTb E hE hEV B hB hχB 0
    simp only[neg_zero,Real.rpow_zero,one_smul] at HM
    have HB:=diagonalAdjoint_mass_zero_or A hN0 hr hJ HM (S ji) hS hSV _ hh₀
    have H:=diagonal_bad_scale hp hp3 (show q=2*p/(p-1) from rfl) hpr hN0 (show 0<l ji by dsimp[l];positivity)
      hJ measureReal_nonneg (diagonalPhysical_scale hα.le hα1 ji.1).2 (A.adjoint u) HB
    change eLpNorm' (U ji:ℝ→ℂ) r volume≤_
    unfold U
    rw[diagonalPhysicalCellAdjoint_norm α p r E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 h hh hV]
    exact H
  have hFin:∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≠⊤:=fun ji=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMassCell ji)
  have hSmall:∀ji,X ji≤C₂*((volume.real (S ji))/l ji)^v₂:=by
    intro ji
    unfold X
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (by dsimp[l];positivity) _)).mpr
    have H:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMassCell ji)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    exact H.trans_eq (by ring)
  have hVol:∀ji,volume.real (S ji)/l ji≤1:=by
    intro ji
    apply (div_le_one (by dsimp[l];positivity)).mpr
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono inter_subset_right).trans
      (diagonalDyadicCell_volume K (diagonalSpatialDepth α ji.1) ji.2)))).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hXb:∀ji,X ji≤2*C:=by
    intro ji
    refine (hSmall ji).trans ?_
    have HV:(volume.real (S ji)/l ji)^v₂≤1:=Real.rpow_le_one (by positivity) (hVol ji) ((show 0<1/r by positivity).trans hv₂).le
    have H:=mul_le_mul_of_nonneg_left HV hC₂
    dsimp[C];nlinarith only[H,hC₁,hC₂]
  have hX:∀ji,0≤X ji:=fun _=>by dsimp[X];positivity
  have hBound:∀d:ℕ,∀ji:(Σ _j:ℕ,ℤ),X ji≤C*(ρ^d+(diagonalCellCost E T K α ji.1 d ji.2/l ji)^v):=by
    intro d ji
    have hZ:(((2:ℝ)^d)⁻¹)^(θ/4)=ρ^d:=by
      unfold ρ
      rw[←Real.rpow_natCast,←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,
        ←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1;ring
    by_cases H:(d:ℝ)≤α*ji.1
    · let N:ℝ:=2^ji.1
      have hN:1≤N:=one_le_pow₀ (by norm_num)
      let m:=diagonalSpatialDepth α ji.1
      have HB:=hCell N hN E hE hEV T hT hTb B hB hχB K m d ji.2
        (diagonalPhysical_scale hα.le hα1 ji.1).1 (diagonalPhysical_scale_time hα.le hα1 ji.1 d H)
        (diagonalPhysical_scale hα.le hα1 ji.1).2 h hh hV
      dsimp only at HB
      have HCell:eLpNorm' (U ji:ℝ→ℂ) r volume≤ENNReal.ofReal (C₁*(l ji)^(1/r)*
        (ρ^d+(volume.real (diagonalCellBad E K m d ji.2 T)/l ji)^v₁)):=by
        unfold U
        rw[diagonalPhysicalCellAdjoint_norm α p r E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 h hh hV]
        rw[hZ] at HB
        exact HB
      have hVbad:volume.real (diagonalCellBad E K m d ji.2 T)/l ji≤1:=by
        have HH:volume.real (diagonalCellBad E K m d ji.2 T)≤volume.real (S ji):=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hEV (measure_mono inter_subset_left)) (measure_mono (diagonalCellBad_subset _ _ _ _ _ _))
        exact (div_le_div_of_nonneg_right HH (by dsimp[l];positivity)).trans (hVol ji)
      have Hpow:(volume.real (diagonalCellBad E K m d ji.2 T)/l ji)^v₁≤
        (volume.real (diagonalCellBad E K m d ji.2 T)/l ji)^v:=
        Real.rpow_le_rpow_of_exponent_ge' (by positivity) hVbad hv.le (min_le_left _ _)
      unfold X
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (by dsimp[l];positivity) _)).mpr
      have HH:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top HCell).trans_eq (ENNReal.toReal_ofReal (by positivity))
      simp only[diagonalCellCost,H,if_true]
      refine HH.trans ?_
      have Hc:C₁≤C:=by dsimp[C];linarith
      calc
        _≤C₁*(l ji)^(1/r)*(ρ^d+(volume.real (diagonalCellBad E K m d ji.2 T)/l ji)^v):=by gcongr
        _≤C*(l ji)^(1/r)*(ρ^d+(volume.real (diagonalCellBad E K m d ji.2 T)/l ji)^v):=by gcongr
        _=_:=by dsimp[m];ring
    · have Hpow:(volume.real (S ji)/l ji)^v₂≤(volume.real (S ji)/l ji)^v:=
        Real.rpow_le_rpow_of_exponent_ge' (by positivity) (hVol ji) hv.le (min_le_right _ _)
      have Hc:C₂≤C:=by dsimp[C];linarith
      simp only[diagonalCellCost,H,if_false]
      exact (hSmall ji).trans ((mul_le_mul_of_nonneg_left Hpow hC₂).trans
        ((mul_le_mul_of_nonneg_right Hc (by positivity)).trans (by dsimp[S];nlinarith only[mul_nonneg hC.le (pow_nonneg hρ.le d)])))
  refine ⟨hFin,?_⟩
  have HA:=hAll E hE hEV T hT hTb K n X (fun ji _=>hX ji) (fun ji _=>hXb ji) (fun d ji _=>hBound d ji)
  refine le_trans (le_of_eq ?_) HA
  apply Finset.sum_congr rfl
  intro ji hj
  change ((eLpNorm' (U ji:ℝ→ℂ) r volume).toReal)^r=l ji*(X ji)^r
  unfold X
  have hl:0<l ji:=by dsimp[l];positivity
  rw[Real.div_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hl.le _),←Real.rpow_mul hl.le,
    one_div_mul_cancel hr.ne',Real.rpow_one]
  field_simp
end
end R532
