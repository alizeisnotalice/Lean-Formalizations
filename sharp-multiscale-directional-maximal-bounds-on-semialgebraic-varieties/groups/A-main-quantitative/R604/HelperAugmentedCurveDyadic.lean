module
public import R604.ActualCurveResiduals
public import R604.HelperAugmentedCurveLocal
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

def augmentedCurveLevelSq {n s p N:ℕ} {a c:ℝ} (Ψ:AmbientPacket s)(D:Fin (s+p)→FiberChainData n a c) (hac:a<c)
    (t:Fin N→ℝ) (h k:ℕ) (f:AmbientL2 n) (x:Ambient n):ℝ≥0∞:=
  ∑q∈curveLevelNodes N k,
    (augmentedPsiMaxRat Ψ (curveNodeLabels t k q) (curveDirections (augmentedCurveSmooth (q:=p) D)) (curveDirections (augmentedCurveSign (s:=s) D)) (curveNodeInput D hac t h k q f) x)^2

theorem augmentedCurveLevelSq_measurable {n s p N:ℕ} {a c:ℝ} (Ψ:AmbientPacket s)(D:Fin (s+p)→FiberChainData n a c) (hac:a<c)
    (t:Fin N→ℝ) (h k:ℕ) (f:AmbientL2 n):Measurable (augmentedCurveLevelSq Ψ D hac t h k f):=
  Finset.measurable_sum _ (fun q _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2)

theorem augmentedCurveLevelSq_term_le {n s p N:ℕ} {a c:ℝ} (Ψ:AmbientPacket s)(D:Fin (s+p)→FiberChainData n a c) (hac:a<c)
    (t:Fin N→ℝ) (h k:ℕ) (i:Fin N) (r:Fin s→ℚ) (hr:∀i,0<r i) (f:AmbientL2 n) (x:Ambient n):
    (ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections (augmentedCurveSmooth (q:=p) D) (t i)) (curveDirections (augmentedCurveSign (s:=s) D) (t i)) (fun j=>(r j:ℝ)))
      (curveNodeInput D hac t h k (curveNodeIndex k i.val) f) x‖)^2≤augmentedCurveLevelSq Ψ D hac t h k f x:=by
  let q:=curveNodeIndex k i.val
  have hq:q∈curveLevelNodes N k:=curveNode_mem i.isLt
  have hE:t i∈curveNodeLabels t k q:=curveNodeLabel_mem t k i
  have hMax:ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections (augmentedCurveSmooth (q:=p) D) (t i)) (curveDirections (augmentedCurveSign (s:=s) D) (t i)) (fun j=>(r j:ℝ)))
      (curveNodeInput D hac t h k q f) x‖≤augmentedPsiMaxRat Ψ (curveNodeLabels t k q) (curveDirections (augmentedCurveSmooth (q:=p) D)) (curveDirections (augmentedCurveSign (s:=s) D))
        (curveNodeInput D hac t h k q f) x:=by
    unfold augmentedPsiMaxRat
    exact le_iSup_of_le (t i) (le_iSup_of_le hE (le_iSup_of_le r
      (le_iSup (fun _:∀i,0<r i=>ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections (augmentedCurveSmooth (q:=p) D) (t i)) (curveDirections (augmentedCurveSign (s:=s) D) (t i)) (fun j=>(r j:ℝ)))
        (curveNodeInput D hac t h k q f) x‖) hr)))
  apply (pow_le_pow_left' hMax 2).trans
  exact Finset.single_le_sum (f:=fun q:ℕ=>(augmentedPsiMaxRat Ψ (curveNodeLabels t k q) (curveDirections (augmentedCurveSmooth (q:=p) D)) (curveDirections (augmentedCurveSign (s:=s) D)) (curveNodeInput D hac t h k q f) x)^2) (fun _ _=>zero_le) hq

theorem augmentedCurveDyadic_pointwise {n s p N:ℕ} {a c:ℝ} (Ψ:AmbientPacket s)(D:Fin (s+p)→FiberChainData n a c) (hac:a<c)
    (t:Fin N→ℝ) (h:ℕ) (f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,
    (augmentedPsiMaxRat Ψ (Finset.univ.image t) (curveDirections (augmentedCurveSmooth (q:=p) D)) (curveDirections (augmentedCurveSign (s:=s) D)) f x)^2≤
      ((h+1:ℕ):ℝ≥0∞)*∑k∈Finset.range (h+1),augmentedCurveLevelSq Ψ D hac t h k f x:=by
  have hAll:∀ᵐx:Ambient n∂volume,∀i:Fin N,∀r:Fin s→ℚ,
    (∀i,0<r i)→(ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections (augmentedCurveSmooth (q:=p) D) (t i)) (curveDirections (augmentedCurveSign (s:=s) D) (t i)) (fun j=>(r j:ℝ))) f x‖)^2≤
      ((h+1:ℕ):ℝ≥0∞)*∑k∈Finset.range (h+1),augmentedCurveLevelSq Ψ D hac t h k f x:=by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro r
    let A:=actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections (augmentedCurveSmooth (q:=p) D) (t i)) (curveDirections (augmentedCurveSign (s:=s) D) (t i)) (fun j=>(r j:ℝ)))
    let U:=fun k=>curveNodeInput D hac t h k (curveNodeIndex k i.val) f
    have hTel:A f=∑k∈Finset.range (h+1),A (U k):=by
      rw [←map_sum]
      congr 1
      exact (curveNodeInput_telescoping D hac t h i f).symm
    have hPoint:∀ᵐx:Ambient n∂volume,A f x=∑k∈Finset.range (h+1),A (U k) x:=by
      rw [hTel]
      filter_upwards [Lp.coeFn_finsetSum (Finset.range (h+1)) (fun k=>A (U k))] with x hx
      rw [hx,Finset.sum_apply]
    filter_upwards [hPoint] with x hx
    intro hr
    change (ENNReal.ofReal ‖A f x‖)^2≤_
    rw [hx]
    have H:‖∑k∈Finset.range (h+1),A (U k) x‖^2≤
      ((h+1:ℕ):ℝ)*∑k∈Finset.range (h+1),‖A (U k) x‖^2:=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (by simpa using sq_sum_le_card_mul_sum_sq (s:=Finset.range (h+1)) (f:=fun k=>‖A (U k) x‖))
    have H':(ENNReal.ofReal ‖∑k∈Finset.range (h+1),A (U k) x‖)^2≤
      ((h+1:ℕ):ℝ≥0∞)*∑k∈Finset.range (h+1),(ENNReal.ofReal ‖A (U k) x‖)^2:=by
      have hH:=ENNReal.ofReal_le_ofReal H
      rw [ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at hH
      simp only [ENNReal.ofReal_pow (norm_nonneg _)] at hH
      exact hH
    exact H'.trans (mul_le_mul' le_rfl (Finset.sum_le_sum (fun k hk=>augmentedCurveLevelSq_term_le Ψ D hac t h k i r hr f x)))
  filter_upwards [hAll] with x hx
  unfold augmentedPsiMaxRat
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
  exact hx i r hr

end
end R604
