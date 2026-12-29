module
public import R532.ActualDiagonalTimeGoodCell
public import R532.ActualDiagonalSoftTimeKernelQuadratic
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric Finset
open scoped ENNReal NNReal Classical Topology BigOperators
noncomputable section

theorem diagonalGoodSoftTime_quadratic (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (K m k d:ℕ)(i b:ℤ)(hb:b∈diagonalDyadicIndices 1 d)(T:ℝ→ℝ)(hT:Measurable T)
    (v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1):
    let Q:=diagonalDyadicCell K m i
    let μ:=volume.restrict Q
    let q:=diagonalConditional (volume.restrict E) Q (diagonalTimeCell T d b)
    let l:=((2:ℝ)^m)⁻¹
    let h:=((2:ℝ)^(m+k))⁻¹
    let δ:=l*((2:ℝ)^d)⁻¹
    let g:=diagonalGoodTimeAmplitude E K m k d i b T v
    (∫⁻z,ENNReal.ofReal (diagonalSoftTimeWeight δ z.1 z.2)*ENNReal.ofReal (g z.1)*ENNReal.ofReal (g z.2)∂(μ.prod μ))≤
      ENNReal.ofReal (6*Real.sqrt h)*(∫⁻x,ENNReal.ofReal (g x)^2∂μ)+
      ENNReal.ofReal (32*q^2*l*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z)):=by
  dsimp only
  let Q:=diagonalDyadicCell K m i
  let μ:=volume.restrict Q
  let q:=diagonalConditional (volume.restrict E) Q (diagonalTimeCell T d b)
  let l:=((2:ℝ)^m)⁻¹
  let h:=((2:ℝ)^(m+k))⁻¹
  let δ:=l*((2:ℝ)^d)⁻¹
  let g:=diagonalGoodTimeAmplitude E K m k d i b T v
  have hl:0<l:=by dsimp[l];positivity
  have hh:0≤h:=by dsimp[h];positivity
  have hδ:0<δ:=by dsimp[δ];positivity
  have hq:0≤q:=diagonalConditional_nonneg _ _ _
  have hg:=diagonalGoodTimeAmplitude_measurable E hE K m k d i b T hT v hv
  have hg0:∀x,0≤g x:=fun x=>indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hg1:∀x,g x≤1:=by
    intro x
    change (E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T).indicator (fun x=>‖v x‖) x≤1
    by_cases H:x∈E∩diagonalGoodTimeSet (volume.restrict E) K m k d i b T <;> simp[H,hV x]
  have H:=diagonalSoftTimeWeight_quadratic (diagonalDyadicChildren K m k i) (diagonalDyadicCell K (m+k))
    (fun j _=>diagonalDyadicCell_measurable K (m+k) j) (fun j _=>diagonalDyadicCell_finite K (m+k) j)
    (diagonalDyadicChildren_disjoint K m k i) Q (diagonalDyadicCell_measurable K m i)
    (diagonalDyadicChildren_cover K m k i) (diagonalDyadicCell_finite K m i)
    hδ hh (fun j _=>diagonalDyadicCell_diam K (m+k) j) g hg hg0 hg1 (2*q) (by positivity)
    (fun j hj=>diagonalGoodTimeAmplitude_mass E hE hEV K m k d i b hb T hT v hv hV j hj)
  change _≤ENNReal.ofReal (6*Real.sqrt h)*(∫⁻x,ENNReal.ofReal (g x)^2∂μ)+
      ENNReal.ofReal (32*q^2*l*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z))
  apply H.trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hVol:volume.real Q≤l:=by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (diagonalDyadicCell_volume K m i)).trans_eq (ENNReal.toReal_ofReal hl.le)
  have hB:0≤∫z,diagonalSoftTimeWeightBase z:=integral_nonneg fun z=>diagonalSoftTimeWeight_nonneg (by norm_num) 0 z
  nlinarith only[mul_le_mul_of_nonneg_right hVol (show 0≤32*q^2*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z) by positivity)]
end
end R532
