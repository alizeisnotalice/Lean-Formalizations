module
public import R532.ActualAnnularFullLocal2

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}

theorem frequencyLp_L1 (g:AnnularL2 baseν):
    ∫ξ,‖g ξ‖∂baseν≤2*‖g‖:=by
  haveI:IsFiniteMeasure baseν:=by unfold baseν;infer_instance
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (μ:=baseν)
    (by norm_num [Real.holderConjugate_iff])
    (show MemLp (g:ℝ→ℂ) (ENNReal.ofReal 2) baseν by simpa using Lp.memLp g)
    (show MemLp (fun _:ℝ=>(1:ℂ)) (ENNReal.ofReal 2) baseν from memLp_const _)
  simp only[norm_one,mul_one,Real.rpow_two,integral_const,smul_eq_mul] at H
  have hMass:baseν.real univ=4:=by unfold baseν Measure.real;norm_num [Real.volume_Ioc]
  rw[hMass,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  norm_num at H
  rw[←annularLp_norm_square baseν g (Lp.memLp g)] at H
  simpa [Real.sqrt_sq (norm_nonneg _),mul_comm] using H

theorem fullForward_sup (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (g:AnnularL2 baseν)(u:ℝ):
    ‖P.fullForward G χ g u‖≤2*D*‖g‖:=
  (P.fixedForward_bound G χ hχ hφ D hD hχD g _ _ u).trans
    ((mul_le_mul_of_nonneg_left (frequencyLp_L1 g) hD).trans_eq (by ring))
end
end R532.AnnularPhase
