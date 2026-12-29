module
public import R532.ActualOtherEdgeFiniteStrong
public import R532.OtherEdge.WeightedLPSchwartz
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.OtherEdge R532.CFJLZ36
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeHighPartial (α v:ℝ)(T:ℝ→ℝ)(f:LinePacket)(n:ℕ)(x:ℝ):ℂ:=
  ∫η,((actualEndpointCutoff (2*Real.pi*η/(2:ℝ)^n)-actualEndpointCutoff (2*Real.pi*η))*actualJapanese (2*Real.pi*η)^(-v):ℝ)*
    Complex.exp ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)*(𝓕 f) η

theorem otherEdgeWide_lpSpectrum (s:ℝ)(j:ℕ)(f:LinePacket)(η:ℝ):
    otherEdgeWide (2*Real.pi*η/(2:ℝ)^j)*lpSpectrum s j f η=lpSpectrum s j f η:=by
  by_cases hlo:1/2≤|2*Real.pi*η/(2:ℝ)^j|
  · by_cases hhi:|2*Real.pi*η/(2:ℝ)^j|≤3
    · rw[otherEdgeWide_one hlo hhi,one_mul]
    · rw[lpSpectrum_zero s j f (lt_of_not_ge hhi),mul_zero]
  · rw[lpSpectrum_small s j f (le_of_lt (lt_of_not_ge hlo)),mul_zero]

theorem otherEdgeForward_lpInput (α s:ℝ)(T:ℝ→ℝ)(f:LinePacket)(j:ℕ)(x:ℝ):
    (2:ℝ)^(-(j:ℝ)*s) • otherEdgeForward α (2^j) T (lpInput s j f) x=
      ∫η,((dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)*actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*
       Complex.exp ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)*(𝓕 f) η:=by
  unfold otherEdgeForward
  rw[←integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by
    dsimp only
    rw[lpInput_fourier]
    have HH:=otherEdgeWide_lpSpectrum s j f η
    rw[mul_assoc, mul_comm (Complex.exp _) _,←mul_assoc,HH]
    unfold lpSpectrum
    simp_rw[Complex.real_smul,Complex.ofReal_mul]
    have HE:(2:ℝ)^(-(j:ℝ)*s)*((2:ℝ)^j)^s=1:=by
      rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
      rw[show -(j:ℝ)*s+(j:ℝ)*s=0 by ring,Real.rpow_zero]
    have HC:=congrArg (fun t:ℝ=>(t:ℂ)) HE
    push_cast at HC
    calc
      _=(((2:ℝ)^(-(j:ℝ)*s):ℝ):ℂ)*((((2:ℝ)^j)^s:ℝ):ℂ)*
        ((dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)*actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*
        Complex.exp ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)*(𝓕 f) η:=by push_cast;ring
      _=_:=by rw[HC,one_mul,Complex.ofReal_mul]

theorem otherEdgeCutoff_telescope (ξ:ℝ)(n:ℕ):
    ∑j∈Finset.range n,dyadicCutoff (ξ/(2:ℝ)^(j+1))=
      actualEndpointCutoff (ξ/(2:ℝ)^n)-actualEndpointCutoff ξ:=by
  induction n with
  | zero=>simp
  | succ n IH=>
    rw[Finset.sum_range_succ,IH]
    unfold dyadicCutoff
    rw[show 2*(ξ/(2:ℝ)^(n+1))=ξ/(2:ℝ)^n by rw[pow_succ];ring]
    ring


def otherEdgeLPIndices (n:ℕ):Finset ℤ:=(Finset.range n).image (fun j:ℕ=>((j+1:ℕ):ℤ))

theorem otherEdgeLPIndices_nonneg (n:ℕ):∀j∈otherEdgeLPIndices n,0≤j:=by
  intro j hj
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
  positivity

end
end R532
