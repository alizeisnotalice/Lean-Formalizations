module
public import Gap.Paper.FixedRankHeatPDE
public import Gap.Geometry.TensorHeatDifferentiation

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
variable {n k:ℕ}

theorem fixedRankPullback_smooth {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {A:E→End n}{V:E→FixedRank n k}(hA:ContDiff ℝ ∞ A)(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fun p=>fixedRankPullback (A p) (V p)):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  intro a
  have he(p:E):(fixedRankPullback (A p) (V p)).ofLp a=
      ∑b,(V p).ofLp b*∏j,⟪e (b j),A p (e (a j))⟫_ℝ:=by
    rw [fixedRankPullback_apply]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact fixedRankAmbientMatrix_apply (A p) (b j) (a j)
  simp_rw [he]
  apply ContDiff.sum
  intro b _
  refine ((contDiff_euclidean.mp hV) b).mul (contDiff_prod fun j _=>?_)
  exact (contDiff_const (c:=e (b j))).inner ℝ (hA.clm_apply contDiff_const)

theorem fixedRankLieDerivative_smooth_family (K:End n)
    {W:Amb n→End n→FixedRank n k}(hW:ContDiff ℝ ∞ (Function.uncurry W)):
    ContDiff ℝ ∞ (Function.uncurry (fun x B=>fixedRankLieDerivative K (fun y=>W y B) x)):=by
  let H:End n×(Amb n×End n)→FixedRank n k:=fun p=>fixedRankPullback p.1 (W (p.1 p.2.1) p.2.2)
  let I:End n×(Amb n×End n)→Amb n×End n:=fun p=>(p.1 p.2.1,p.2.2)
  have hI:ContDiff ℝ ∞ I:=(contDiff_fst.clm_apply contDiff_snd.fst).prodMk contDiff_snd.snd
  have hH:ContDiff ℝ ∞ H:=fixedRankPullback_smooth contDiff_fst
    (show ContDiff ℝ ∞ (Function.uncurry W ∘ I) from hW.comp hI)
  have hF:ContDiff ℝ ∞ (fun p:Amb n×End n=>fderiv ℝ (fun A:End n=>H (A,p)) 1):=
    contDiff_fderiv_prod_left hH 1
  change ContDiff ℝ ∞ (fun p:Amb n×End n=> (fderiv ℝ (fun A:End n=>H (A,p)) 1) K)
  exact hF.clm_apply contDiff_const

section
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup F][NormedSpace ℝ F]
theorem fixedRankGenericRotation_fderiv (hn : 0 < n) (t : NNReal)
    {k : E → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : E) :
    HasFDerivAt (fun y => ∫ g : TensorRotationGroup n, k y (g : End n) ∂tensorHeatLaw n hn t)
      (∫ g : TensorRotationGroup n,
        fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x := by
  let U := fun y (g : TensorRotationGroup n) => k y (g : End n)
  let μ := tensorHeatLaw n hn t
  have hC : Continuous (Function.uncurry U) :=
    hk.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hD : Continuous (fun p : E × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hD' : Continuous (fun p : E × TensorRotationGroup n =>
      fderiv ℝ (fun y => U y p.2) p.1) :=
    hD.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hSlice (g : TensorRotationGroup n) : Differentiable ℝ (fun y => U y g) :=
    (hk.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hM : μ (univ : Set (TensorRotationGroup n)) ≠ ⊤ := by
    dsimp only [μ]
    rw [measure_univ]
    exact ENNReal.one_ne_top
  have hh := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ)
    (F := U) (x₀ := x) (u := univ) (k := univ) (s := univ) univ_mem
    isCompact_univ MeasurableSet.univ hM Subset.rfl hC.continuousOn
    (fun g _ => (hSlice g).differentiableOn) hD'.continuousOn
  simpa only [Measure.restrict_univ] using hh

theorem fixedRankGenericRotation_fderiv_integrable (hn : 0 < n) (t : NNReal)
    {k : E → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : E) :
    Integrable (fun g : TensorRotationGroup n => fderiv ℝ (fun y => k y (g : End n)) x)
      (tensorHeatLaw n hn t) := by
  have hD : Continuous (fun p : E × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  exact (rotationHeat_compact_param hn t).integrable
    (hD.comp (continuous_const.prodMk continuous_id))

end

end YauGap.Geometry
