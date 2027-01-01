module
public import R604.ActualCanonicalSampleReindex

@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def spectralSamplePrefix {n N r:ℕ}(h:r≤N)(x:Fin N→Ambient n×ℝ):Fin r→Ambient n:=
  fun i=>(samplePrefix h x i).1

theorem measurePreserving_spectralSamplePrefix {n N r:ℕ}(μ:Measure (Ambient n))[IsProbabilityMeasure μ]
    (h:r≤N):
    MeasurePreserving (spectralSamplePrefix h)
      (Measure.pi (fun _:Fin N=>μ.prod conflictUniformPriority)) (Measure.pi (fun _:Fin r=>μ)):=
  (measurePreserving_pi (fun _:Fin r=>μ.prod conflictUniformPriority) (fun _:Fin r=>μ)
    (fun _=>measurePreserving_fst)).comp (measurePreserving_samplePrefix (μ.prod conflictUniformPriority) h)

theorem dyadicFullSpectral_pair_eq_prefix {n N r:ℕ}(h:r+r≤N)(x:Fin N→Ambient n×ℝ):
    dyadicFullSpectral (samplePair h x).1 (samplePair h x).2=spectralSamplePrefix h x:=by
  funext i
  have hE:finSumFinEquiv (finSumFinEquiv.symm i)=i:=Equiv.apply_symm_apply _ _
  rcases hI:finSumFinEquiv.symm i with j|j
  · rw [hI] at hE
    have hVal:i.val=j.val:=(congrArg Fin.val hE).symm
    unfold dyadicFullSpectral
    rw [hI]
    change (x ⟨j.val,_⟩).1=(x ⟨i.val,_⟩).1
    congr 2
    exact Fin.ext hVal.symm
  · rw [hI] at hE
    have hVal:i.val=r+j.val:=(congrArg Fin.val hE).symm
    unfold dyadicFullSpectral
    rw [hI]
    change (x ⟨r+j.val,_⟩).1=(x ⟨i.val,_⟩).1
    congr 2
    exact Fin.ext hVal.symm

theorem dyadicOldSpectral_pair_eq_prefix {n N r:ℕ}(h:r+r≤N)(x:Fin N→Ambient n×ℝ):
    dyadicOldSpectral (samplePair h x).1=spectralSamplePrefix (r:=r) (by omega) x:=rfl

theorem spectralSamplePrefix_range_eq {n N r r':ℕ}(hr:r≤N)(hr':r'≤N)(he:r=r')
    (x:Fin N→Ambient n×ℝ):
    Set.range (spectralSamplePrefix hr x)=Set.range (spectralSamplePrefix hr' x):=by subst r';rfl

theorem dyadic_two_pow_add (j:ℕ):2^j+2^j=2^(j+1):=by rw [pow_succ];omega

def canonicalDyadicLevel {m n s E J:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (x:Fin (2^J)→Ambient n×ℝ)(j:ℕ):ActualComparisonFamily n s (s*n) 1 α P.original:=
  if h:j≤J then src.totalFamily (spectralSamplePrefix (r:=2^j) (pow_le_pow_right' (by decide:1≤(2:ℕ)) h) x)
  else src.totalFamily (fun i:Fin 0=>i.elim0)

theorem canonicalDyadicLevel_eq {m n s E J:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (x:Fin (2^J)→Ambient n×ℝ)(j:ℕ)(h:j≤J):
    canonicalDyadicLevel src x j=src.totalFamily
      (spectralSamplePrefix (r:=2^j) (pow_le_pow_right' (by decide:1≤(2:ℕ)) h) x):=by
  simp [canonicalDyadicLevel,h]

theorem canonicalDyadicLevel_pair_eq {m n s E J:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (x:Fin (2^J)→Ambient n×ℝ)(j:ℕ)(hj:j<J):
    let h:2^j+2^j≤2^J:= (dyadic_two_pow_add j).le.trans (pow_le_pow_right' (by decide:1≤(2:ℕ)) (by omega))
    let w:=samplePair h x
    canonicalDyadicLevel src x j=src.totalFamily (dyadicOldSpectral w.1)∧
      canonicalDyadicLevel src x (j+1)=src.totalFamily (dyadicFullSpectral w.1 w.2):=by
  dsimp only
  rw [canonicalDyadicLevel_eq src x j hj.le,canonicalDyadicLevel_eq src x (j+1) (by omega)]
  constructor
  · rw [dyadicOldSpectral_pair_eq_prefix]
  · rw [dyadicFullSpectral_pair_eq_prefix]
    apply canonical_totalFamily_eq_range
    exact spectralSamplePrefix_range_eq _ _ (dyadic_two_pow_add j).symm x

end
end R604
