module
public import Gap.Recovery.Section10.ActualPhaseP27Row
public import Gap.Recovery.Section10.ActualPhaseResidualEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def p27Z (i:ℕ)(t:ℝ):ℝ:=∫x in P.phaseSupportBand i t,‖roundGraphCorrectedTensor (I k).A
  (I k).pair.2.1.continuous (r.s k) (P.phasePredecessor i) x‖^2∂round (I k).dim
def p27Y (i:ℕ)(t:ℝ):ℝ:=∫x in P.phaseSupportBand i t,‖roundH2Gradient (P.phasePredecessor i) x‖^2∂round (I k).dim
def p27Normal (i:ℕ)(t:ℝ):ℝ:=∫x in P.phaseSupportBand i t,
  ((I k).ρ x*P.list.f i x)^2*(1-hsSq (complement (I k).A x))∂round (I k).dim
def p27Fisher (i:ℕ)(t:ℝ):ℝ:=∫x,currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x∂weighted (I k).ρ
def p27Current (N Q b:ℝ)(i:ℕ)(t:ℝ):ℝ:=
  3*(2*(3*Q+N^2)*p27Z (P:=P) i t+N^2*(r.s k)^2*t*p27Y (P:=P) i t+traceConstant 16*(r.s k)*b^(49/100:ℝ)*S.p27Fisher i t)
def p27Curl (N Q b:ℝ)(i:ℕ)(t:ℝ):ℝ:=
  30*((3*N+2*Real.sqrt (2*Q))^2*p27Z (P:=P) i t+4*N^2*(r.s k)^2*t*p27Y (P:=P) i t+
      2*traceConstant 16*(r.s k)*b^(49/100:ℝ)*S.p27Fisher i t)

theorem p27Fisher_nonneg (i:ℕ)(t:ℝ):0≤S.p27Fisher i t:=by
  unfold p27Fisher
  apply integral_nonneg_of_ae
  filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hx
  exact div_nonneg (hx.2.2.1 _) (((P.Q i).weight_bounded (r.scale_pos k).le).1 x)

theorem p27Current_nonneg {N Q b t:ℝ}(hQ:0≤Q)(hb:0≤b)(ht:0≤t)(i:ℕ):
    0≤S.p27Current N Q b i t:=by
  have hZ:0≤p27Z (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
  have hY:0≤p27Y (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
  have hF:=S.p27Fisher_nonneg i t
  have htc:0≤traceConstant 16:=traceConstant_nonneg (by norm_num)
  have hs:0≤r.s k:=(r.scale_pos k).le
  unfold p27Current
  positivity

theorem p27Curl_nonneg {N Q b t:ℝ}(hb:0≤b)(ht:0≤t)(i:ℕ):
    0≤S.p27Curl N Q b i t:=by
  have hZ:0≤p27Z (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
  have hY:0≤p27Y (P:=P) i t:=integral_nonneg fun _=>sq_nonneg _
  have hF:=S.p27Fisher_nonneg i t
  have htc:0≤traceConstant 16:=traceConstant_nonneg (by norm_num)
  have hs:0≤r.s k:=(r.scale_pos k).le
  unfold p27Curl
  positivity

end ActualPhaseP18Data
end YauGap.Recovery
