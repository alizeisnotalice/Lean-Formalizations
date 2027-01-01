module
public import R604.HelperAugmentedCanonicalReindex

@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def augmentedCanonicalDyadicLevel {m n s q E J:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (x:Fin (2^J)→Ambient n×ℝ)(j:ℕ):ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P):=
  if h:j≤J then canonicalAugmentedTotalFamily src Ψ hΨ (spectralSamplePrefix (r:=2^j) (pow_le_pow_right' (by decide:1≤(2:ℕ)) h) x)
  else canonicalAugmentedTotalFamily src Ψ hΨ (fun i:Fin 0=>i.elim0)

theorem augmentedCanonicalDyadicLevel_eq {m n s q E J:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (x:Fin (2^J)→Ambient n×ℝ)(j:ℕ)(h:j≤J):
    augmentedCanonicalDyadicLevel src Ψ hΨ x j=canonicalAugmentedTotalFamily src Ψ hΨ
      (spectralSamplePrefix (r:=2^j) (pow_le_pow_right' (by decide:1≤(2:ℕ)) h) x):=by
  simp [augmentedCanonicalDyadicLevel,h]

theorem augmentedCanonicalDyadicLevel_pair_eq {m n s q E J:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n (s+q) E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (x:Fin (2^J)→Ambient n×ℝ)(j:ℕ)(hj:j<J):
    let h:2^j+2^j≤2^J:= (dyadic_two_pow_add j).le.trans (pow_le_pow_right' (by decide:1≤(2:ℕ)) (by omega))
    let w:=samplePair h x
    augmentedCanonicalDyadicLevel src Ψ hΨ x j=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicOldSpectral w.1)∧
      augmentedCanonicalDyadicLevel src Ψ hΨ x (j+1)=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicFullSpectral w.1 w.2):=by
  dsimp only
  rw [augmentedCanonicalDyadicLevel_eq src Ψ hΨ x j hj.le,augmentedCanonicalDyadicLevel_eq src Ψ hΨ x (j+1) (by omega)]
  constructor
  · rw [dyadicOldSpectral_pair_eq_prefix]
  · rw [dyadicFullSpectral_pair_eq_prefix]
    apply augmented_canonical_total_eq_range
    exact spectralSamplePrefix_range_eq _ _ (dyadic_two_pow_add j).symm x

end
end R604
