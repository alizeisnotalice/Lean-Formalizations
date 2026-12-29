module
public import R532.ActualAnnularNarrowBilinear

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem dyadicEnergy_sum (g:AnnularL2 baseν)(j:ℕ):
    ∑k∈Finset.range (2^j),∫ξ in Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1)),‖measurableLpRep g ξ‖^2≤‖g‖^2:=by
  let S:=Finset.range (2^j)
  let U(k:ℕ):Set ℝ:=Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1))
  have hIn:∀k∈S,U k⊆Ioc (-2:ℝ) 2:=by
    intro k hk x hx
    have hBds:=annularFreqLeft_bounds j k (Finset.mem_range.mp hk)
    exact ⟨hBds.1.trans_lt hx.1,hx.2.trans hBds.2⟩
  have hDis:Set.Pairwise (↑S) (Disjoint on U):=by
    intro i hi k hk hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hn with h|h
    · exact (not_lt_of_ge ((hx.2.trans (annularFreqLeft_mono j (Nat.succ_le_of_lt h))))) hy.1
    · exact (not_lt_of_ge ((hy.2.trans (annularFreqLeft_mono j (Nat.succ_le_of_lt h))))) hx.1
  have hInt:IntegrableOn (fun ξ=>‖measurableLpRep g ξ‖^2) (Ioc (-2:ℝ) 2):=(measurableLpRep_memLp g).norm.integrable_sq
  have hSum:=integral_biUnion_finset S (fun _ _=>measurableSet_Ioc) hDis (fun k hk=>hInt.mono_set (hIn k hk))
  change ∑k∈S,∫ξ in U k,‖measurableLpRep g ξ‖^2≤‖g‖^2
  rw[←hSum,←measurableLpRep_energy g]
  exact setIntegral_mono_set hInt (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ (iUnion₂_subset hIn))

/-- Finite maximum of true separated products is bounded by the square
sum, then integrated by the exact L² to L¹ mass factor. -/
theorem dyadicMax_product_mass (P:AnnularPhase (-2) 2)(G:AnnularGraph E)
    (hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ ψ:ℝ→ℂ)(hχ:Measurable χ)(hψ:Measurable ψ)(hφ:Measurable P.phi)
    (D:ℝ)(hD:0≤D)(hχB:∀ξ,‖χ ξ‖≤D)(hψB:∀ξ,‖ψ ξ‖≤D)
    (g f:AnnularL2 baseν)(j:ℕ)(C:ℝ)(hC:0≤C)
    (hBilinear:∀k<2^j,∫u in E,(‖P.dyadicForward G χ g j k u‖*‖P.fullForward G ψ f u‖)^2≤
      C*((∫ξ in Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1)),‖measurableLpRep g ξ‖^2)*‖f‖^2)):
    ∫u in E,P.dyadicMax G χ g j u*‖P.fullForward G ψ f u‖≤
      Real.sqrt (volume.real E)*Real.sqrt C*‖g‖*‖f‖:=by
  let μ:=volume.restrict E
  let W:=fun u=>‖P.fullForward G ψ f u‖
  let N:=P.dyadicMax G χ g j
  haveI:IsFiniteMeasure μ:=⟨by dsimp[μ];rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hN0(u:ℝ):0≤N u:=P.dyadicMax_nonneg G χ g j u
  have hW0(u:ℝ):0≤W u:=norm_nonneg _
  have hNm:Measurable N:=P.dyadicMax_measurable G χ hχ hφ g j
  have hWm:Measurable W:=(P.intervalLpForward_measurable G ψ hψ hφ _ _ measurable_const measurable_const f).norm
  let B1:=D*(∫ξ,‖g ξ‖∂baseν)
  let B2:=D*(∫ξ,‖f ξ‖∂baseν)
  have hNbd(u:ℝ):N u≤B1:=P.dyadicMax_bound G χ hχ hφ D hD hχB g j u
  have hWbd(u:ℝ):W u≤B2:=P.fixedForward_bound G ψ hψ hφ D hD hψB f _ _ u
  have hB1:0≤B1:=mul_nonneg hD (integral_nonneg fun _=>norm_nonneg _)
  have hB2:0≤B2:=mul_nonneg hD (integral_nonneg fun _=>norm_nonneg _)
  have hL:MemLp (fun u=>N u*W u) 2 μ:=(memLp_const (B1*B2)).mono'
    ((hNm.mul hWm).aestronglyMeasurable) (ae_of_all _ fun u=>by
      change ‖N u*W u‖≤B1*B2
      rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hN0 u) (hW0 u))]
      exact mul_le_mul (hNbd u) (hWbd u) (hW0 u) hB1)
  have hpoint(u:ℝ):(N u*W u)^2≤∑k∈Finset.range (2^j),(‖P.dyadicForward G χ g j k u‖*W u)^2:=by
    obtain ⟨k,hk,H⟩:=Finset.exists_mem_eq_sup' (s:=Finset.range (2^j))
      (Finset.nonempty_range_iff.mpr (by positivity)) (fun k=>‖P.dyadicForward G χ g j k u‖)
    have he:N u=‖P.dyadicForward G χ g j k u‖:=H
    rw[he]
    exact Finset.single_le_sum (f:=fun k=>(‖P.dyadicForward G χ g j k u‖*W u)^2) (fun _ _=>sq_nonneg _) hk
  have hInt(k:ℕ):Integrable (fun u=>(‖P.dyadicForward G χ g j k u‖*W u)^2) μ:=by
    have hM:Measurable (fun u=>‖P.dyadicForward G χ g j k u‖):=(P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).norm
    apply Integrable.of_bound ((hM.mul hWm).pow_const 2).aestronglyMeasurable ((B1*B2)^2)
    exact ae_of_all _ fun u=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hW0 u))
        (mul_le_mul (P.fixedForward_bound G χ hχ hφ D hD hχB g _ _ u) (hWbd u) (hW0 u) hB1) _
  have hSq:(∫u,(N u*W u)^2∂μ)≤C*(‖g‖^2*‖f‖^2):=by
    calc
      _≤∫u,∑k∈Finset.range (2^j),(‖P.dyadicForward G χ g j k u‖*W u)^2∂μ:=
        integral_mono_ae hL.integrable_sq (integrable_finsetSum _ (fun k _=>hInt k)) (ae_of_all _ hpoint)
      _=∑k∈Finset.range (2^j),∫u,(‖P.dyadicForward G χ g j k u‖*W u)^2∂μ:=integral_finsetSum _ (fun k _=>hInt k)
      _≤∑k∈Finset.range (2^j),C*((∫ξ in Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1)),‖measurableLpRep g ξ‖^2)*‖f‖^2):=
        Finset.sum_le_sum fun k hk=>hBilinear k (Finset.mem_range.mp hk)
      _=C*((∑k∈Finset.range (2^j),∫ξ in Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1)),‖measurableLpRep g ξ‖^2)*‖f‖^2):=by rw[←Finset.mul_sum,←Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (dyadicEnergy_sum g j) (sq_nonneg _)) hC
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (μ:=μ) (by norm_num [Real.holderConjugate_iff])
    (show MemLp (fun u=>N u*W u) (ENNReal.ofReal 2) μ by simpa using hL)
    (show MemLp (fun _:ℝ=>(1:ℝ)) (ENNReal.ofReal 2) μ from memLp_const _)
  simp only[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hN0 _) (hW0 _)),abs_one,mul_one,
    Real.rpow_two,Real.one_rpow,integral_const,smul_eq_mul,one_mul] at H
  rw[←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  have hMass:μ.real univ=volume.real E:=by simp[μ,Measure.real]
  rw[hMass] at H
  refine H.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw[Real.sqrt_mul hC,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  ring
end
end R532.AnnularPhase
