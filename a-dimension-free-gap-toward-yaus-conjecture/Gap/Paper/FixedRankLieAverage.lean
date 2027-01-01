module
public import Gap.Paper.FixedRankSmoothFamily

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {n k:ℕ}

theorem fixedRankLieDerivative_rotation_integral (hn:0<n)(t:NNReal)(K:End n)
    {W:Amb n→End n→FixedRank n k}(hW:ContDiff ℝ ∞ (Function.uncurry W))(x:Amb n):
    fixedRankLieDerivative K (fun y=>∫g:TensorRotationGroup n,W y (g:End n)∂tensorHeatLaw n hn t) x=
      ∫g:TensorRotationGroup n,fixedRankLieDerivative K (fun y=>W y (g:End n)) x∂tensorHeatLaw n hn t:=by
  let μ:=tensorHeatLaw n hn t
  let : IsFiniteMeasure μ:=⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
  let F (A B:End n):FixedRank n k:=fixedRankPullback A (W (A x) B)
  let I:End n×End n→Amb n×End n:=fun q=>(q.1 x,q.2)
  have hI:ContDiff ℝ ∞ I:=(contDiff_fst.clm_apply contDiff_const).prodMk contDiff_snd
  have hF:ContDiff ℝ ∞ (Function.uncurry F):=fixedRankPullback_smooth contDiff_fst
    (show ContDiff ℝ ∞ (Function.uncurry W ∘ I) from hW.comp hI)
  have he:(fun A:End n=>fixedRankPullback A (∫g:TensorRotationGroup n,W (A x) (g:End n)∂μ))=
      fun A=>∫g:TensorRotationGroup n,F A (g:End n)∂μ:=by
    funext A
    let J:TensorRotationGroup n→Amb n×End n:=fun g=>(A x,(g:End n))
    have hj:Continuous J:=continuous_const.prodMk continuous_subtypeVal
    have hC:Continuous (Function.uncurry W ∘ J):=hW.continuous.comp hj
    have hi:Integrable (fun g:TensorRotationGroup n=>W (A x) (g:End n)) μ:=
      hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ((fixedRankPullback A).integral_comp_comm hi).symm
  have hD:=(fixedRankGenericRotation_fderiv hn t hF (1:End n)).fderiv
  letI:NormedAddCommGroup (End n→L[ℝ]FixedRank n k):=ContinuousLinearMap.toNormedAddCommGroup
  let R:TensorRotationGroup n→(End n→L[ℝ]FixedRank n k):=
    fun g=>fderiv ℝ (fun A=>F A (g:End n)) 1
  have hi:Integrable R μ:=fixedRankGenericRotation_fderiv_integrable hn t hF (1:End n)
  unfold fixedRankLieDerivative
  rw [he,hD]
  change (∫g,R g∂μ) K=∫g,R g K∂μ
  exact ContinuousLinearMap.integral_apply hi K

theorem fixedRankLieDerivative_second_rotation_integral (hn : 0 < n) (t : NNReal) (K : End n)
    {W : Amb n → End n → FixedRank n k} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (x : Amb n) :
    fixedRankLieDerivative K
      (fixedRankLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n, fixedRankLieDerivative K
        (fixedRankLieDerivative K (fun y => W y (g : End n))) x ∂tensorHeatLaw n hn t := by
  let U : Amb n → End n → FixedRank n k := fun x B => fixedRankLieDerivative K (fun y => W y B) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := fixedRankLieDerivative_smooth_family K hW
  have he : fixedRankLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
      ∂tensorHeatLaw n hn t) = fun x => ∫ g : TensorRotationGroup n, U x (g : End n) ∂tensorHeatLaw n hn t :=
    funext fun x => fixedRankLieDerivative_rotation_integral hn t K hW x
  rw [he]
  exact fixedRankLieDerivative_rotation_integral hn t K hU x

theorem fixedRankLieDerivative_heat_joint_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fixedRankLieDerivative K
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  let W : Amb n → End n → FixedRank n k := fun x A => fixedRankPullback A (V (A x))
  let U : Amb n → End n → FixedRank n k := fun x A => fixedRankLieDerivative K (fun y => W y A) x
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := fixedRankPullback_contDiff_param hV
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := fixedRankLieDerivative_smooth_family K hW
  let I : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hI : Continuous I := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => U p.1 (p.2 : End n)) :=
    Continuous.comp (g := Function.uncurry U) (f := I) hU.continuous hI
  have he (p : ℝ × Amb n) : fixedRankLieDerivative K (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2 =
      ∫ g : TensorRotationGroup n, U p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    fixedRankLieDerivative_rotation_integral hn (Real.toNNReal p.1) K hW p.2
  simp_rw [he]
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem fixedRankLieDerivative_second_heat_joint_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fixedRankLieDerivative K (fixedRankLieDerivative K
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let W : Amb n → End n → FixedRank n k := fun x A => fixedRankPullback A (V (A x))
  let U : Amb n → End n → FixedRank n k := fun x A => fixedRankLieDerivative K (fun y => W y A) x
  let U' : Amb n → End n → FixedRank n k := fun x A => fixedRankLieDerivative K (fun y => U y A) x
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := fixedRankPullback_contDiff_param hV
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := fixedRankLieDerivative_smooth_family K hW
  have hU' : ContDiff ℝ ∞ (Function.uncurry U') := fixedRankLieDerivative_smooth_family K hU
  let I : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hI : Continuous I := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => U' p.1 (p.2 : End n)) :=
    Continuous.comp (g := Function.uncurry U') (f := I) hU'.continuous hI
  have he (p : ℝ × Amb n) : fixedRankLieDerivative K (fixedRankLieDerivative K
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, U' p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    fixedRankLieDerivative_second_rotation_integral hn (Real.toNNReal p.1) K hW p.2
  simp_rw [he]
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem fixedRankCasimir_heat_joint_continuous (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fixedRankCasimir
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  unfold fixedRankCasimir
  dsimp only
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    fixedRankLieDerivative_second_heat_joint_continuous hn _ hV).const_smul (1/(2*(n : ℝ)))

end YauGap.Geometry
