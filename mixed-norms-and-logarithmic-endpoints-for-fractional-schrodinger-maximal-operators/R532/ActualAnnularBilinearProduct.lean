module
public import R532.ActualAnnularBilinearKernel

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped Interval
noncomputable section

namespace AnnularPhase
variable {a b a' b':ℝ}

def oscillation (P:AnnularPhase a b)(A:ℝ→ℂ)(X T:ℝ):ℂ:=
  ∫x in a..b,A x*actualPhaseExp (P.phase X T) x

/-- True product Fourier kernel from two separated arbitrary smooth
amplitudes. Only first derivative variation is needed for the improved
integrable envelope. The length r is that of the first actual interval. -/
theorem separated_product_bound (P:AnnularPhase a b)(Q:AnnularPhase a' b')
    (hab:a≤b)(ha'b':a'≤b')(r M c:ℝ)(hr:0<r)(hr1:r≤1)(hLen:b-a≤r)(hLen':b'-a'≤4)
    (hM:1≤M)(hc:0<c)(hP:P.M≤M)(hQ:Q.M≤M)
    (hSep:∀x∈Icc a b,∀y∈Icc a' b',c≤ |P.dphi x-Q.dphi y|)
    (A dA A' dA':ℝ→ℂ)
    (hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)
    (hA':ContinuousOn A' (Icc a' b'))(hdA':ContinuousOn dA' (Icc a' b'))
    (hDA':∀x∈Icc a' b',HasDerivAt A' (dA' x) x)
    (B C:ℝ)(hB:0≤B)(hC:0≤C)
    (hSup:∀x∈Icc a b,‖A x‖≤B)(hSup':∀x∈Icc a' b',‖A' x‖≤B)
    (hVar:variation A dA a b≤B)(hVar':variation A' dA' a' b'≤B)
    (hC0:B≤C)
    (hC₁:(20+10*Real.sqrt ((2*P.M+1)/P.c))*B≤C)
    (hC₂:(20+10*Real.sqrt ((2*Q.M+1)/Q.c))*B≤C)
    (hC₃:4/annularSeparationConstant M c*B≤C)
    (X T:ℝ)(hD:0< |X| +|T|):
    ‖P.oscillation A X T*Q.oscillation A' X T‖≤
      C^2*min (r/Real.sqrt (|X| +|T|)) (1/((|X| +|T|)*Real.sqrt (|X| +|T|))):=by
  let D:=|X| +|T|
  let δ:=annularSeparationConstant M c
  have hδ:0<δ:=by
    unfold δ annularSeparationConstant
    have H:0≤M+1:=by linarith
    positivity
  have hShort:‖P.oscillation A X T‖≤r*C:=by
    refine (P.integral_trivial hab A B hSup X T).trans ?_
    exact mul_le_mul hLen hC0 hB hr.le
  have hCurv₁:‖P.oscillation A X T‖≤C/Real.sqrt D:=
    (P.integral_decay_all hab (hLen.trans (hr1.trans (by norm_num))) A dA hA hdA hDA B hB hSup hVar X T hD).trans
      (div_le_div_of_nonneg_right hC₁ (Real.sqrt_nonneg _))
  have hCurv₂:‖Q.oscillation A' X T‖≤C/Real.sqrt D:=
    (Q.integral_decay_all ha'b' hLen' A' dA' hA' hdA' hDA' B hB hSup' hVar' X T hD).trans
      (div_le_div_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
  have hn:‖P.oscillation A X T‖≤C/D∨‖Q.oscillation A' X T‖≤C/D:=by
    rcases annular_separated_nonstationary P Q M c hM hc hP hQ hSep X T hD with h|h
    · left
      exact (P.integral_nonstationary_bound hab A dA hA hdA hDA X T δ hδ hD h).trans
        (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hVar (by positivity)).trans hC₃) hD.le)
    · right
      exact (Q.integral_nonstationary_bound ha'b' A' dA' hA' hdA' hDA' X T δ hδ hD h).trans
        (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hVar' (by positivity)).trans hC₃) hD.le)
  rw[norm_mul]
  exact annular_product_envelope r D C _ _ hr.le hD hC (norm_nonneg _) (norm_nonneg _) hShort hCurv₁ hCurv₂ hn

end AnnularPhase
end
end R532
