module
public import R532.ActualAnnularNarrowSeries

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem fullForward_local2 (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ dA:ℝ→ℂ)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2))(hdA:ContinuousOn dA (Icc (-2:ℝ) 2))
    (hDA:∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B D:ℝ)(hB:0≤B)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSup:∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (g:AnnularL2 baseν):
    let C:=6*(4*D^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B))*Real.sqrt G.W
    ∫u in E,‖P.fullForward G χ g u‖^2≤C*Real.sqrt (volume.real E)*‖g‖^2:=by
  have hf:∀u,P.fullForward G χ g u=annularFiniteForward baseν (P.frequencyKernel G χ) (measurableLpRep g) u:=by
    intro u
    exact P.restrictedForward_eq G χ g (-2) 2 (-2) 2 le_rfl le_rfl (by norm_num)
      (fun ξ hx hn=>False.elim (hn hx)) subset_rfl u
  have hM:volume E≤ENNReal.ofReal (volume.real E):=by
    exact (ENNReal.ofReal_toReal hVol).ge
  have H:=P.graph_local2_square G (by norm_num) χ dA hχ hφ hA hdA hDA D hD hχD E hE subset_rfl (volume.real E)
    measureReal_nonneg hM (measurableLpRep g) (measurableLpRep_measurable g) (measurableLpRep_memLp g)
  have hV:=cutoff_variation_bound (cutoffSquare χ) dA (-2) 2 B (by norm_num) (by norm_num) hB hdA hSup
  have hW:0≤Real.sqrt G.W:=Real.sqrt_nonneg _
  rw[measurableLpRep_energy g] at H
  simp_rw[hf]
  refine H.trans ?_
  have hC:0≤16+10*Real.sqrt ((2*P.M+1)/P.c):=by positivity
  have HC:4*D^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation (cutoffSquare χ) dA (-2) 2≤
      4*D^2+(16+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B):=
    add_le_add (le_rfl) (mul_le_mul_of_nonneg_left hV hC)
  have HC':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HC (by norm_num:0≤(6:ℝ))) hW
  have HFinal:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HC' (Real.sqrt_nonneg (volume.real E))) (sq_nonneg ‖g‖)
  norm_num at *
  nlinarith only [HFinal]
end
end R532.AnnularPhase
