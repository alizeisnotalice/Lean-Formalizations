module
public import R532.ActualAnnularFullSup

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

/-- Actual geometric summation of all narrow widths for the separated
factor. In particular no factor proportional to the number of cuts. -/
theorem narrow_mass_gain (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ ψ:ℝ→ℂ)(hχ:Measurable χ)(hψ:Measurable ψ)(hφ:Measurable P.phi)
    (D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(hψD:∀ξ,‖ψ ξ‖≤D)
    (g f:AnnularL2 baseν)(K β ζ C:ℝ)(hK:1≤K)(hβ:0<β)(hζ:ζ<1/4)(hC:0≤C)(N:ℕ)
    (hBi:∀j,annularFreqWidth j≤1→∀k<2^j,
      ∫u in E,(‖P.dyadicForward G χ g j k u‖*‖P.fullForward G ψ f u‖)^2≤
      C*Real.sqrt (annularFreqWidth j)*((∫ξ in Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1)),‖measurableLpRep g ξ‖^2)*‖f‖^2)):
    ∫u in E,P.broadNarrowSum G χ g K β ζ N u*‖P.fullForward G ψ f u‖≤
      Real.sqrt (volume.real E)*Real.sqrt C*‖g‖*‖f‖*
        (K^(-β*(1/4-ζ))/(1-(2:ℝ)^(-(1/4-ζ)))):=by
  classical
  let μ:=volume.restrict E
  let S:Finset ℕ:=(Finset.range N).filter (fun j=>K^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤K^(-β))
  let W:=fun u=>‖P.fullForward G ψ f u‖
  let C0:=Real.sqrt (volume.real E)*Real.sqrt C*‖g‖*‖f‖
  have hK0:0<K:=by linarith
  have hC0:0≤C0:=by dsimp[C0];positivity
  haveI:IsFiniteMeasure μ:=⟨by dsimp[μ];rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hWm:Measurable W:=(P.intervalLpForward_measurable G ψ hψ hφ _ _ measurable_const measurable_const f).norm
  have hInt(j:ℕ):Integrable (fun u=>(annularFreqWidth j)^(-ζ)*(P.dyadicMax G χ g j u*W u)) μ:=by
    have hM:Measurable (P.dyadicMax G χ g j):=P.dyadicMax_measurable G χ hχ hφ g j
    apply ((Integrable.of_bound (μ:=μ) ((hM.mul hWm).aestronglyMeasurable)
      ((D*(∫ξ,‖g ξ‖∂baseν))*(2*D*‖f‖)) ?_)).const_mul
    exact ae_of_all _ fun u=>by
      change ‖P.dyadicMax G χ g j u*W u‖≤_
      rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P.dyadicMax_nonneg G χ g j u) (norm_nonneg _))]
      exact mul_le_mul (P.dyadicMax_bound G χ hχ hφ D hD hχD g j u) (P.fullForward_sup G ψ hψ hφ D hD hψD f u)
        (norm_nonneg _) (mul_nonneg hD (integral_nonneg fun _=>norm_nonneg _))
  have hEq:(∫u in E,P.broadNarrowSum G χ g K β ζ N u*W u)=
      ∑j∈S,(annularFreqWidth j)^(-ζ)*(∫u in E,P.dyadicMax G χ g j u*W u):=by
    unfold broadNarrowSum
    simp_rw[Finset.sum_mul,mul_assoc]
    rw[integral_finsetSum _ (fun j _=>hInt j)]
    simp_rw[integral_const_mul]
    rfl
  rw[hEq]
  have hOne(j:ℕ)(hj:j∈S):annularFreqWidth j≤1:=
    (Finset.mem_filter.mp hj).2.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith))
  have hBound(j:ℕ)(hj:j∈S):∫u in E,P.dyadicMax G χ g j u*W u≤C0*(annularFreqWidth j)^(1/4:ℝ):=by
    have H:=P.dyadicMax_product_mass G hE hVol χ ψ hχ hψ hφ D hD hχD hψD g f j
      (C*Real.sqrt (annularFreqWidth j)) (by positivity) (hBi j (hOne j hj))
    refine H.trans_eq ?_
    rw[Real.sqrt_mul hC,Real.sqrt_eq_rpow (Real.sqrt (annularFreqWidth j)),
      Real.sqrt_eq_rpow (annularFreqWidth j),←Real.rpow_mul (annularFreqWidth_pos _).le]
    norm_num
    dsimp[C0];ring
  calc
    _≤∑j∈S,(annularFreqWidth j)^(-ζ)*(C0*(annularFreqWidth j)^(1/4:ℝ)):=Finset.sum_le_sum
      fun j hj=>mul_le_mul_of_nonneg_left (hBound j hj) (Real.rpow_nonneg (annularFreqWidth_pos _).le _)
    _=C0*(∑j∈S,(annularFreqWidth j)^(1/4-ζ)):=by
      rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
      rw[show (1/4-ζ:ℝ)= -ζ+1/4 by ring,Real.rpow_add (annularFreqWidth_pos _)]
      ring
    _≤_:=mul_le_mul_of_nonneg_left (by
      have H:=annular_width_power_sum S (K^(-β)) (1/4-ζ) (Real.rpow_pos_of_pos hK0 _) (by linarith) (fun j hj=>(Finset.mem_filter.mp hj).2.2)
      rwa[←Real.rpow_mul hK0.le] at H) hC0
end
end R532.AnnularPhase
