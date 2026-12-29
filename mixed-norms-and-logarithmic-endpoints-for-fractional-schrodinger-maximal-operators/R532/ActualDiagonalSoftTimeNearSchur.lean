module
public import R532.ActualDiagonalSoftTimeKernelScale
public import R532.ActualAnnularSchur
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal Classical Topology
noncomputable section

def diagonalSoftTimeNearKernel (δ h:ℝ)(z:ℝ×ℝ):ℝ≥0∞:=
  if |z.2-z.1|≤2*h then ENNReal.ofReal (diagonalSoftTimeWeight δ z.1 z.2) else 0

theorem diagonalSoftTimeNearKernel_measurable (δ h:ℝ):Measurable (diagonalSoftTimeNearKernel δ h):=by
  unfold diagonalSoftTimeNearKernel
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (show Measurable (fun z:ℝ×ℝ=>z.2-z.1) from measurable_snd.sub measurable_fst)) measurable_const)
    (diagonalSoftTimeWeight_measurable δ).ennreal_ofReal measurable_const

theorem diagonalSoftTimeWeight_symm (δ x y:ℝ):diagonalSoftTimeWeight δ x y=diagonalSoftTimeWeight δ y x:=by
  unfold diagonalSoftTimeWeight actualPowerRow
  rw[abs_sub_comm]

theorem diagonalSoftTimeNearKernel_symm (δ h x y:ℝ):diagonalSoftTimeNearKernel δ h (x,y)=diagonalSoftTimeNearKernel δ h (y,x):=by
  unfold diagonalSoftTimeNearKernel
  rw[diagonalSoftTimeWeight_symm δ x y,abs_sub_comm]

theorem diagonalSoftTimeNearKernel_row {δ h:ℝ}(hδ:0<δ)(hh:0≤h)(x:ℝ):
    (∫⁻y,diagonalSoftTimeNearKernel δ h (x,y))≤ENNReal.ofReal (6*Real.sqrt h):=by
  let B:=closedBall x (2*h)
  have he:(fun y=>diagonalSoftTimeNearKernel δ h (x,y))=
      B.indicator (fun y=>ENNReal.ofReal (diagonalSoftTimeWeight δ x y)):=by
    funext y
    unfold diagonalSoftTimeNearKernel B
    rw[Set.indicator]
    simp only[mem_closedBall,Real.dist_eq]
  rw[he,lintegral_indicator measurableSet_closedBall]
  apply (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (diagonalSoftTimeWeight_le_power hδ x y))).trans
  have hV:volume B≤ENNReal.ofReal (4*h):=by
    unfold B
    rw[Real.volume_closedBall]
    rw[show 2*(2*h)=4*h by ring]
  have H:=actualPowerRow_bound B measurableSet_closedBall x (by positivity:0≤4*h) hV
  rw[Real.sqrt_mul (by norm_num:0≤(4:ℝ)),show Real.sqrt 4=2 by norm_num] at H
  simpa only [show 3*(2*Real.sqrt h)=6*Real.sqrt h by ring] using H

theorem diagonalSoftTime_near_schur {δ h:ℝ}(hδ:0<δ)(hh:0≤h)
    (g:ℝ→ℝ≥0∞)(hg:Measurable g):
    (∫⁻z,diagonalSoftTimeNearKernel δ h z*g z.1*g z.2∂((volume:Measure ℝ).prod volume))≤
      ENNReal.ofReal (6*Real.sqrt h)*(∫⁻x,g x^2):=by
  apply annular_schur_lintegral volume _ (diagonalSoftTimeNearKernel_measurable δ h) g hg
  · exact diagonalSoftTimeNearKernel_row hδ hh
  · intro y
    simp_rw[diagonalSoftTimeNearKernel_symm δ h _ y]
    exact diagonalSoftTimeNearKernel_row hδ hh y
end
end R532
