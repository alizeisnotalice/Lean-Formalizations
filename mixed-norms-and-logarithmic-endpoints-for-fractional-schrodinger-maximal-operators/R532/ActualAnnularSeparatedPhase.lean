module
public import R532.ActualAnnularPhysicalL2

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped Interval
noncomputable section

def annularSeparationConstant (M c:ℝ):ℝ:=1/(2*(1+2*(M+1)/c))

/-- Separation of velocities gives a single uniformly nonstationary
factor on its whole interval, not a pointwise choice changing with ξ. -/
theorem annular_separated_nonstationary {a b a' b':ℝ}
    (P:AnnularPhase a b)(Q:AnnularPhase a' b')
    (M c:ℝ)(hM:1≤M)(hc:0<c)(hP:P.M≤M)(hQ:Q.M≤M)
    (hSep:∀x∈Icc a b,∀y∈Icc a' b',c≤ |P.dphi x-Q.dphi y|)
    (X T:ℝ)(hD:0< |X| +|T|):
    (∀x∈Icc a b,annularSeparationConstant M c*(|X| +|T|)≤ |P.slope X T x|)∨
    (∀y∈Icc a' b',annularSeparationConstant M c*(|X| +|T|)≤ |Q.slope X T y|):=by
  let D:=|X| +|T|
  let δ:=annularSeparationConstant M c
  have hδ:0<δ:=by
    unfold δ annularSeparationConstant
    have H:0≤M+1:=by linarith
    positivity
  by_contra! H
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩:=H
  have he:P.slope X T x-Q.slope X T y=T*(P.dphi x-Q.dphi y):=by
    unfold AnnularPhase.slope;ring
  have hT:c*|T|≤2*δ*D:=by
    calc
      _≤ |T| *|P.dphi x-Q.dphi y|:=by rw[mul_comm];exact mul_le_mul_of_nonneg_left (hSep x hx y hy) (abs_nonneg _)
      _=|P.slope X T x-Q.slope X T y|:=by rw[he,abs_mul]
      _≤ |P.slope X T x| +|Q.slope X T y|:=abs_sub _ _
      _≤_:=by change _≤2*(annularSeparationConstant M c)*(|X| +|T|);linarith
  have hX:|X|≤δ*D+M*|T|:=by
    have he':X=P.slope X T x-T*P.dphi x:=by unfold AnnularPhase.slope;ring
    have H:|X|≤ |P.slope X T x| +|T*P.dphi x|:=(congrArg abs he').le.trans (abs_sub _ _)
    rw[abs_mul] at H
    have H' := mul_le_mul_of_nonneg_left ((P.hFirst x hx).trans hP) (abs_nonneg T)
    change |P.slope X T x|<δ*D at hx'
    linarith
  have hTD:|T|≤2*δ*D/c:= (le_div_iff₀ hc).mpr (by linarith)
  have hI:D≤δ*D+(M+1)*(2*δ*D/c):=by
    have H:=mul_le_mul_of_nonneg_left hTD (show 0≤M+1 by linarith)
    dsimp[D] at hX ⊢
    nlinarith only [hX,H]
  have hEq:δ*D+(M+1)*(2*δ*D/c)=D/2:=by
    unfold δ annularSeparationConstant
    have hPos:0<1+2*(M+1)/c:=by
      have HM:0≤M+1:=by linarith
      positivity
    field_simp [hc.ne',hPos.ne']
    <;> ring
  rw[hEq] at hI
  exact (not_le_of_gt (by dsimp[D];linarith :D/2<D)) hI

end
end R532
